{-# LANGUAGE BangPatterns #-}

module Main (main) where

import Control.Concurrent (forkOn, myThreadId, newEmptyMVar, putMVar, takeMVar, threadCapability)
import Control.Exception (SomeException, evaluate, throwIO, try)
import Control.Monad (forM, forM_, unless)
import Data.Bits (rotateL, shiftR, xor, (.&.))
import Data.GPU.Emit.WGSL (emitWGSL)
import Data.GPU.INet.Bridge
import Data.GPU.Kernel.Dependent (inetGatherRootsKernel)
import Data.GPU.Runtime.Native
import Data.List (findIndex)
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Conc (getNumCapabilities, getNumProcessors)
import SynthDemo (
    BinOp (..),
    SynthExpr (..),
    UnaryOp (..),
    buildSynthBatchNet,
    enumerateCandidates,
    scoreCandidateHs,
    targetExpr,
 )
import System.Environment (getArgs)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import Text.Printf (printf)
import Text.Read (readMaybe)

interpret :: Word32 -> SynthExpr -> Word32
interpret x SArg = x
interpret _ (SConst c) = c
interpret x (SUnary op e) = case op of
    UId -> v
    USq -> v * v
    UShr1 -> v `shiftR` 1
    UDbl -> 2 * v
  where
    v = interpret x e
interpret x (SBin op a b) = case op of
    BAdd -> u + v
    BSub -> u - v
    BMul -> u * v
    BXor -> u `xor` v
    BAnd -> u .&. v
  where
    u = interpret x a
    v = interpret x b

examples :: Word32 -> [(Word32, Word32)]
examples seed =
    [(x, interpret x targetExpr) | x <- [seed .&. 7, (seed `shiftR` 3) .&. 31, seed, rotateL seed 13]]

reference :: [(Word32, Word32)] -> SynthExpr -> Word32
reference training c = fromIntegral (length (filter (\(x, y) -> interpret x c /= y) training))

timeMs :: IO a -> IO (a, Double)
timeMs action = do
    start <- getMonotonicTimeNSec
    r <- action
    finish <- getMonotonicTimeNSec
    pure (r, fromIntegral (finish - start) / 1e6)

forceWords :: [Word32] -> ()
forceWords = foldl' (\() v -> v `seq` ()) ()

forceCandidates :: [SynthExpr] -> ()
forceCandidates = foldl' (\() v -> forceCandidate v) ()
  where
    forceCandidate SArg = ()
    forceCandidate (SConst v) = v `seq` ()
    forceCandidate (SUnary op x) = op `seq` forceCandidate x
    forceCandidate (SBin op x y) = op `seq` forceCandidate x `seq` forceCandidate y

forceTraining :: [(Word32, Word32)] -> ()
forceTraining = foldl' (\() (x, y) -> x `seq` y `seq` ()) ()

forceNet :: FlatINet -> ()
forceNet net =
    foldl'
        (\() ws -> forceWords ws)
        ()
        [fiTags net, fiPorts net, fiActive net, fiScalarCode net, fiRootCells net]

checkedScores :: [Word32] -> [Word32] -> Either String ()
checkedScores want got
    | length want /= length got = Left "score count"
    | otherwise = case findIndex (uncurry (/=)) (zip want got) of
        Nothing -> Right ()
        Just i -> Left ("score mismatch at index " ++ show i ++ ": " ++ show (want !! i, got !! i))

{-# NOINLINE collect #-}
collect :: [(Word32, Word32)] -> [SynthExpr] -> IO [Word32]
collect training cs = do
    let scores = map (scoreCandidateHs training) cs
    evaluate (forceWords scores)
    pure scores

scoreChunks :: Int -> Int -> [(Word32, Word32)] -> [SynthExpr] -> IO ([Word32], [Int])
scoreChunks caps n training cs
    | caps == 1 = do
        scores <- collect training cs
        pure (scores, [0])
    | otherwise = do
        let ends = [i * n `div` caps | i <- [0 .. caps]]
            split [] _ = []
            split (width : rest) xs = let (h, t) = splitAt width xs in h : split rest t
            chunks = filter (not . null . snd) $ zip [0 ..] (split (zipWith (-) (drop 1 ends) ends) cs)
        workers <- forM chunks $ \(cap, batch) -> do
            result <- newEmptyMVar
            _ <- forkOn cap $ do
                r <- try $ do
                    (actualCap, _) <- myThreadId >>= threadCapability
                    scores <- collect training batch
                    pure (scores, actualCap)
                putMVar result (r :: Either SomeException ([Word32], Int))
            pure result
        rs <- mapM (\worker -> takeMVar worker >>= either throwIO pure) workers
        let scores = concatMap fst rs
        evaluate (forceWords scores)
        let actual = map snd rs
        unless (actual == map fst chunks) $ fail "unexpected worker capability placement"
        pure (scores, actual)

type Measure = Int -> [(Word32, Word32)] -> [SynthExpr] -> IO ([Word32], Double, Double, Double, Double, Int, Int, Int, [Int])

measureCPU :: Int -> Measure
measureCPU caps n training cs = do
    ((scores, workers), wall) <- timeMs (scoreChunks caps n training cs)
    pure (scores, 0, wall, 0, 0, 0, 0, 0, workers)

measureNative :: INetProg -> Measure
measureNative program _ training cs = do
    let net = buildSynthBatchNet training cs
    (_, build) <- timeMs $ evaluate (forceNet net)
    let cells = length (fiTags net)
        maxCells = max 1024 (12 * cells)
        maxPairs = max 1024 (6 * cells)
    (r, wall) <- timeMs $ do
        result <- execINetRoots program net maxCells maxPairs 128
        evaluate (forceWords (irrRootTags result))
        evaluate (forceWords (irrRootVals result))
        pure result
    let scores = irrRootVals r
    unless
        ( irrRootTags r == replicate (length scores) tagNum
            && irrSupersteps r > 0
            && irrSupersteps r < 128
            && irrInteractions r > 0
        )
        $ fail ("invalid native result: " ++ show (irrSupersteps r, irrInteractions r, take 8 (irrRootTags r)))
    pure (scores, build, wall, irrE2EMs r, irrGpuMs r, cells, irrSupersteps r, irrInteractions r, [])

{-# NOINLINE runRows #-}
runRows :: String -> Word32 -> [Int] -> Int -> Measure -> IO ()
runRows name base sizes warmSamples run = forM_ sizes $ \n -> do
    let cs = enumerateCandidates n
    (_, enumMs) <- timeMs $ evaluate (forceCandidates cs)
    unless (length cs == n) $ fail "unexpected candidate count"
    printf "enumeration,%s,%d,%.6f\n" name n enumMs
    forM_ [0 .. warmSamples] $ \sample -> do
        let seed = base + 0x9E3779B9 * fromIntegral n + 0x10AAFFFF * fromIntegral sample
            training = examples seed
            expected = map (reference training) cs
        evaluate (forceTraining training)
        (_, refMs) <- timeMs $ evaluate (forceWords expected)
        unless (0 `elem` expected && any (/= 0) expected) $ fail "fixture requires winners and nonwinners"
        (result, build, wall, native, reduction, cells, steps, interactions, workers) <- run n training cs
        (_, verifyMs) <- timeMs $ either fail pure (checkedScores expected result)
        let checksum = foldl' (\acc score -> (acc * 16777619) `xor` score) (2166136261 :: Word32) result
        printf
            "row,%s,%d,%d,%u,%.6f,%.6f,%.6f,%.6f,%.6f,%.6f,%d,%d,%d,%u,%s\n"
            name
            n
            sample
            seed
            build
            wall
            native
            reduction
            refMs
            verifyMs
            cells
            steps
            interactions
            checksum
            (if null workers then "-" else show (length workers))

nat :: Int -> Nat
nat n = foldr (const Succ) Zero [1 .. n]

mini :: String -> Word32 -> IO ()
mini dir seed = do
    let training = examples seed
        cs = enumerateCandidates 8
        expected = map (reference training) cs
        net = buildSynthBatchNet training cs
        cpu = reduceINetCPU (nat 128) net
        trees = readoutAllRoots (nat 8) (cpuTags cpu) (cpuPorts cpu) (fiRootCells net)
    (_, replayMs) <- timeMs $ unless (trees == map RTNum expected) $ fail "CPU reducer mismatch"
    let loser = [(i, s) | (i, s) <- zip [0 :: Int ..] expected, s /= 0]
        winners = [i | (i, 0) <- zip [0 :: Int ..] expected]
    case (loser, winners) of
        ((i, s) : _, j : _) -> do
            let replace k item xs = take k xs ++ [item] ++ drop (k + 1) xs
                swapped = replace i 0 (replace j s expected)
                wrongWinner = replace i 0 expected
                wrongLoser = replace i (if s == 4 then 3 else 4) expected
                dropped = take i expected ++ drop (i + 1) expected
            forM_ [("dropped", dropped), ("swapped", swapped), ("wrong_winner", wrongWinner), ("wrong_nonwinner", wrongLoser)] $
                \(label, mutation) -> case checkedScores expected mutation of
                    Left _ -> putStrLn ("mutation," ++ label ++ ",rejected")
                    Right () -> fail ("missed mutation: " ++ label)
        _ -> fail "miniature requires a winner and a nonwinner"

    -- Preserve the original cell indices and the words read by the gather.
    let gatherWords (tag : ts) (port : _ : _ : payload : ps) =
            let packedPort = if port >= epNone - 1 then port else port + 1
             in [tag, packedPort, if tag == tagNum then payload else 0, 0] ++ gatherWords ts ps
        gatherWords [] [] = []
        gatherWords _ _ = error "CPU arena shape"
        roots = fiRootCells net
    writeFile (dir ++ "/gather.wgsl") (emitWGSL inetGatherRootsKernel)
    writeFile (dir ++ "/gather.json") $
        "{\"cells\":"
            ++ show (gatherWords (cpuTags cpu) (cpuPorts cpu))
            ++ ",\"roots\":"
            ++ show roots
            ++ ",\"tags\":"
            ++ show (replicate (length roots) tagNum)
            ++ ",\"values\":"
            ++ show expected
            ++ "}\n"
    printf "mini,%u,%.6f,%s\n" seed replayMs (show expected)

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    args <- getArgs
    [mode, seedText, dir, warmText, sizesText] <- pure args
    seed <- maybe (fail "invalid Word32 seed") pure (readMaybe seedText)
    warmSamples <- maybe (fail "invalid sample count") pure (readMaybe warmText)
    sizes <- maybe (fail "invalid input sizes") pure (readMaybe sizesText)
    unless (warmSamples >= 1 && not (null sizes) && all (> 0) sizes) $ fail "invalid run matrix"
    caps <- getNumCapabilities
    cores <- getNumProcessors
    printf "rts,%s,%d,%d\n" mode caps cores
    case mode of
        "mini" -> mini dir seed
        "hs" -> runRows ("hs-N" ++ show caps) seed sizes warmSamples (measureCPU caps)
        "avx512" -> runBackend BackendAVX512 seed sizes warmSamples
        "cuda" -> runBackend BackendCUDA seed sizes warmSamples
        _ -> fail "unknown mode"
  where
    runBackend bk seed sizes warmSamples = do
        start <- getMonotonicTimeNSec
        let name = show bk
            since t = do
                end <- getMonotonicTimeNSec
                pure (fromIntegral (end - t) / 1e6 :: Double)
        withGpuCtx bk $ \ctx adapter -> do
            context <- since start
            printf "context,%s,%.6f,%s\n" name context adapter
            startCompile <- getMonotonicTimeNSec
            withINetProg ctx $ \program compile -> do
                compileWall <- since startCompile
                prepared <- since start
                printf "jit,%s,%.6f,%.6f,%.6f\n" name compile compileWall prepared
                runRows name seed sizes warmSamples (measureNative program)
