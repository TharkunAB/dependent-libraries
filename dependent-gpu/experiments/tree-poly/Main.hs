{-# LANGUAGE BangPatterns #-}

module Main (main) where

import Control.Exception (evaluate)
import Control.Monad (forM, forM_, unless)
import Data.Bits (shiftL, shiftR, xor)
import Data.GPU.INet.Bridge
import Data.GPU.INet.Compile (compileProgram)
import Data.GPU.Runtime.Native
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Conc (getNumCapabilities, getNumProcessors)
import System.Environment (getArgs)
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import Text.Printf (printf)
import TreeWorkload (mkTreePolyProg, treePolyHsPar, treePolyHsSeq)

timeMs :: IO a -> IO (a, Double)
timeMs action = do
    start <- getMonotonicTimeNSec
    result <- action
    finish <- getMonotonicTimeNSec
    pure (result, fromIntegral (finish - start) / 1e6)

reference :: Int -> Word32 -> Word32
reference depth seed = go leafCount (seed `shiftL` depth) 0
  where
    leafCount = (1 :: Int) `shiftL` depth
    bound = 4294967296 :: Integer
    mix n k = n `xor` (n `shiftR` k)
    hash n =
        let a = mix (toInteger n) 16 * 2246822507 `mod` bound
            b = mix a 13 * 3266489909 `mod` bound
            c = (mix b 16 + 2654435769) `mod` bound
            d = mix c 15 * 668265261 `mod` bound
         in fromInteger (mix d 16)
    go 0 _ !acc = acc
    go left !n !acc = go (left - 1) (n + 1) (acc + hash n)

nat :: Int -> Nat
nat n = foldr (const Succ) Zero [1 .. n]

forceNet :: FlatINet -> ()
forceNet net =
    foldr
        (\ws acc -> foldr seq acc ws)
        ()
        [fiTags net, fiPorts net, fiActive net, fiScalarCode net, fiRootCells net]

argsFor :: Int -> (Int, Int)
argsFor depth
    | depth <= 12 = (1000000, 500000)
    | depth <= 14 = (3000000, 1500000)
    | depth <= 16 = (10000000, 3000000)
    | otherwise = (36000000, 8000000)

mini :: Word32 -> IO ()
mini base = forM_ [(0, base), (2, maxBound), (4, base)] $ \(depth, seed) -> do
    let flat = compileProgram (mkTreePolyProg (fromIntegral depth) seed)
        model = reduceINetCPU (nat 256) flat
        result = readoutAllRoots (nat 4) (cpuTags model) (cpuPorts model) (fiRootCells flat)
        expected = reference depth seed
    unless (result == [RTNum expected] && treePolyHsSeq (fromIntegral depth) seed == expected) $
        fail ("mini replay mismatch at " ++ show (depth, seed, result, expected))
    printf "mini,%d,%u,%u\n" depth seed expected

native :: INetProg -> Int -> Word32 -> IO (Word32, Double, Double, Double, Int, Int, Int, Int)
native program depth seed = do
    let (cells, pairs) = argsFor depth
        flat = compileProgram (mkTreePolyProg (fromIntegral depth) seed)
    (_, build) <- timeMs (evaluate (forceNet flat))
    (result, call) <- timeMs (execINetRoots program flat cells pairs 512)
    case (irrRootTags result, irrRootVals result) of
        ([tag], [value])
            | tag == tagNum
            , irrSupersteps result > 0
            , irrSupersteps result < 512
            , irrInteractions result > 0 ->
                pure (value, build, call, irrGpuMs result, length (fiTags flat), irrFinalCells result, irrSupersteps result, irrInteractions result)
        _ -> fail ("native root did not reduce: " ++ show (depth, seed, irrRootTags result, irrSupersteps result))

withProgram :: Backend -> (INetProg -> IO ()) -> IO ()
withProgram backend run = do
    start <- getMonotonicTimeNSec
    withGpuCtx backend $ \ctx adapter -> do
        opened <- getMonotonicTimeNSec
        printf "context,%s,%.6f,%s\n" (show backend) (fromIntegral (opened - start) / 1e6 :: Double) adapter
        ((), _) <- timeMs $ withINetProg ctx $ \program shimMs -> do
            compiled <- getMonotonicTimeNSec
            printf "jit,%s,%.6f,%.6f\n" (show backend) shimMs (fromIntegral (compiled - opened) / 1e6 :: Double)
            run program
        pure ()

nativeRows :: INetProg -> Int -> Int -> Word32 -> [Int] -> IO Double
nativeRows program depth splitDepth base samples = do
    runs <- forM samples $ \sample -> do
        let seed = base + 0x9E3779B9 * fromIntegral sample
            subtreeCount = (1 :: Int) `shiftL` splitDepth
            inputs = take subtreeCount (iterate (+ 1) (seed `shiftL` splitDepth))
        ((rows, value), wall) <- timeMs $ do
            subtrees <- forM inputs (native program depth)
            score <- evaluate (sum [x | (x, _, _, _, _, _, _, _) <- subtrees])
            pure (subtrees, score)
        (_, verify) <- timeMs $ do
            forM_ (zip inputs rows) $ \(key, (actual, _, _, _, _, _, _, _)) ->
                unless (actual == reference depth key) $ fail ("native score mismatch: " ++ show (depth, key, actual))
            unless (value == reference (depth + splitDepth) seed) $ fail ("split aggregation mismatch: " ++ show (depth, splitDepth, seed, value))
        forM_ (zip inputs rows) $ \(key, (actual, build, call, reduction, initial, final, steps, interactions)) ->
            printf "subtree,%d,%d,%u,%u,%.6f,%.6f,%.6f,%d,%d,%d,%d\n" depth sample key actual build call reduction initial final steps interactions
        let build = sum [x | (_, x, _, _, _, _, _, _) <- rows]
            call = sum [x | (_, _, x, _, _, _, _, _) <- rows]
            reduction = sum [x | (_, _, _, x, _, _, _, _) <- rows]
            initial = sum [x | (_, _, _, _, x, _, _, _) <- rows]
            final = maximum [x | (_, _, _, _, _, x, _, _) <- rows]
            steps = maximum [x | (_, _, _, _, _, _, x, _) <- rows]
            interactions = sum [x | (_, _, _, _, _, _, _, x) <- rows]
        printf
            "native,%d,%d,%d,%u,%u,%.6f,%.6f,%.6f,%.6f,%.6f,%d,%d,%d,%d\n"
            depth
            splitDepth
            sample
            seed
            value
            wall
            build
            call
            reduction
            verify
            initial
            final
            steps
            interactions
        pure reduction
    pure (maximum runs)

cpuRows :: Int -> Int -> Word32 -> IO ()
cpuRows caps depth base = forM_ [0 .. 3 :: Int] $ \sample -> do
    let seed = base + 0x9E3779B9 * fromIntegral sample
        score
            | caps == 1 = treePolyHsSeq (fromIntegral depth) seed
            | otherwise = treePolyHsPar 6 (fromIntegral depth) seed
    (value, wall) <- timeMs (evaluate score)
    (_, verify) <- timeMs $ unless (value == reference depth seed) $ fail "Haskell score mismatch"
    printf "haskell,%d,%d,%d,%u,%u,%.6f,%.6f\n" caps depth sample seed value wall verify

pilot :: INetProg -> Word32 -> [Int] -> IO ()
pilot _ _ [] = fail "no pilot depth"
pilot program seed (depth : rest) = do
    ms <- nativeRows program depth 0 seed [0]
    if ms >= 1000
        then printf "chosen,%d,0\n" depth
        else case rest of
            [] -> do
                let splitDepth = length (takeWhile (< 1200) (take 4 (iterate (* 2) ms)))
                printf "chosen,%d,%d\n" depth splitDepth
            _ -> pilot program seed rest

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    args <- getArgs
    [mode, seedText, depthText, splitText] <- pure args
    let seed = read seedText
        depth = read depthText
        splitDepth = read splitText
    caps <- getNumCapabilities
    cores <- getNumProcessors
    printf "rts,%s,%d,%d\n" mode caps cores
    unless (depth >= 0 && depth <= 18 && splitDepth >= 0 && splitDepth <= 4) $ fail "unsupported calibration parameters"
    case mode of
        "mini" -> mini seed
        "pilot" -> withProgram BackendAVX512 $ \prog -> pilot prog seed [14, 16, 18]
        "hs" -> cpuRows caps (depth + splitDepth) seed
        "avx" -> withProgram BackendAVX512 $ \prog -> nativeRows prog depth splitDepth seed [0 .. 3] >> pure ()
        "cuda" -> withProgram BackendCUDA $ \prog -> nativeRows prog depth splitDepth seed [0 .. 3] >> pure ()
        _ -> fail "unknown mode"
