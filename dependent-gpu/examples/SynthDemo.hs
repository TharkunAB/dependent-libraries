{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ScopedTypeVariables #-}

{- | Practical heterogeneous parallel program synthesis demo built on "Data.GPU.GoI".

Enumerates @N@ (16,384 to 65,536) distinct candidate functional programs over a
typed arithmetic/bitwise/sharing expression DSL, scores every candidate against
4 training input-output examples in a single parallel batch without compile-time
constant folding (via a shared @FRef@ harness that @DUP@-shares each candidate
lambda across the training inputs on the device), compares wall-clock latency
and candidates/sec across CUDA, AVX-512, WebGPU, Pure CPU, and strict native
GHC @-O2@ (@-N1@ and @-N24@), and verifies the winning synthesized program on
6 unseen held-out test inputs.
-}
module Main (main) where

import Control.Concurrent (forkIO, getNumCapabilities, newEmptyMVar, putMVar, takeMVar)
import Control.Exception (evaluate)
import Control.Monad (forM_)
import Data.Bits (shiftR, xor, (.&.))
import Data.GPU.GoI (
    GoIBackend (..),
    GoIConfig (..),
    GoIEngine (..),
    GoIExpr,
    GoIMode (..),
    defaultGoIConfig,
    gAdd,
    gAnd,
    gMul,
    gShr,
    gSub,
    gWord32,
    gXor,
    letShare,
    runViaGoIBatchWith,
 )
import Data.GPU.INet.Bridge (CPUResult (..), FlatINet (..), epCell, reduceINetCPU, tagNum)
import Data.GPU.INet.Compile (CombLoweringMode (..), FExpr (..), FOp (..), compileBatchProgramsWith)
import Data.GPU.Runtime.Native (
    Backend (..),
    INetRootResult (..),
    execINetRoots,
    supportedBackends,
    withGpuCtx,
    withINetProg,
 )
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)
import GHC.Clock (getMonotonicTimeNSec)
import System.Environment (getArgs, lookupEnv)
import System.Exit (exitFailure)
import Text.Printf (printf)

--------------------------------------------------------------------------------
-- Small Typed Candidate Expression DSL
--------------------------------------------------------------------------------

data BinOp = BAdd | BSub | BMul | BXor | BAnd
    deriving (Eq, Show)

data UnaryOp = UId | USq | UShr1 | UDbl
    deriving (Eq, Show)

-- | Heterogeneous unary @Word32 -> Word32@ candidate AST.
data SynthExpr
    = SArg
    | SConst !Word32
    | SUnary !UnaryOp !SynthExpr
    | SBin !BinOp !SynthExpr !SynthExpr
    deriving (Eq, Show)

-- | Pretty-print a synthesized candidate as a readable Haskell lambda.
prettySynth :: SynthExpr -> String
prettySynth e = "\\x -> " ++ go e
  where
    go SArg = "x"
    go (SConst c) = show c
    go (SUnary UId a) = go a
    go (SUnary USq a) = "(let t = " ++ go a ++ " in t * t)"
    go (SUnary UShr1 a) = "(" ++ go a ++ " `shiftR` 1)"
    go (SUnary UDbl a) = "(let t = " ++ go a ++ " in t + t)"
    go (SBin op a b) = "(" ++ go a ++ " " ++ opS op ++ " " ++ go b ++ ")"
    opS BAdd = "+"
    opS BSub = "-"
    opS BMul = "*"
    opS BXor = "`xor`"
    opS BAnd = ".&."

-- | Strict unboxed native Haskell reference evaluator (fair GHC -O2 baseline).
{-# NOINLINE evalSynthHs #-}
evalSynthHs :: SynthExpr -> Word32 -> Word32
evalSynthHs SArg !x = x
evalSynthHs (SConst c) !_ = c
evalSynthHs (SUnary UId a) !x = evalSynthHs a x
evalSynthHs (SUnary USq a) !x =
    let !v = evalSynthHs a x
     in v * v
evalSynthHs (SUnary UShr1 a) !x = evalSynthHs a x `shiftR` 1
evalSynthHs (SUnary UDbl a) !x =
    let !v = evalSynthHs a x
     in v + v
evalSynthHs (SBin op a b) !x =
    let !va = evalSynthHs a x
        !vb = evalSynthHs b x
     in case op of
            BAdd -> va + vb
            BSub -> va - vb
            BMul -> va * vb
            BXor -> va `xor` vb
            BAnd -> va .&. vb

-- | Compile a candidate AST to a HOAS 'GoIExpr' (for held-out verification via 'runViaGoIBatchWith').
synthToGoI :: SynthExpr -> GoIExpr Word32 -> GoIExpr Word32
synthToGoI SArg x = x
synthToGoI (SConst c) _ = gWord32 c
synthToGoI (SUnary UId a) x = synthToGoI a x
synthToGoI (SUnary USq a) x = letShare (synthToGoI a x) (\t -> gMul t t)
synthToGoI (SUnary UShr1 a) x = gShr (synthToGoI a x) (gWord32 1)
synthToGoI (SUnary UDbl a) x = letShare (synthToGoI a x) (\t -> gAdd t t)
synthToGoI (SBin op a b) x = binOp op (synthToGoI a x) (synthToGoI b x)
  where
    binOp BAdd = gAdd
    binOp BSub = gSub
    binOp BMul = gMul
    binOp BXor = gXor
    binOp BAnd = gAnd

-- | Lower a candidate AST directly to a closed lambda @\x -> ...@ 'FExpr' (zero constant folding).
synthToLamFExpr :: SynthExpr -> FExpr
synthToLamFExpr expr = FLam "x" (go (0 :: Int) expr)
  where
    go _ SArg = FVar "x"
    go _ (SConst c) = FNum c
    go d (SUnary UId a) = go d a
    go d (SUnary USq a) =
        let v = "t" ++ show d
         in FLet v (go (d + 1) a) (FOp2 FMul (FVar v) (FVar v))
    go d (SUnary UShr1 a) = FOp2 FShr (go d a) (FNum 1)
    go d (SUnary UDbl a) =
        let v = "t" ++ show d
         in FLet v (go (d + 1) a) (FOp2 FAdd (FVar v) (FVar v))
    go d (SBin op a b) = FOp2 (toFOp op) (go (d * 2 + 1) a) (go (d * 2 + 2) b)
    toFOp BAdd = FAdd
    toFOp BSub = FSub
    toFOp BMul = FMul
    toFOp BXor = FXor
    toFOp BAnd = FAnd

--------------------------------------------------------------------------------
-- Target Specification & Deterministic Heterogeneous Candidate Enumeration
--------------------------------------------------------------------------------

-- | Hidden target function: @\x -> ((x * 3) + 5) `xor` (let t = x + 1 in t * t)@.
targetExpr :: SynthExpr
targetExpr =
    SBin
        BXor
        (SBin BAdd (SBin BMul SArg (SConst 3)) (SConst 5))
        (SUnary USq (SBin BAdd SArg (SConst 1)))

trainExamples :: [(Word32, Word32)]
trainExamples =
    [ (x, evalSynthHs targetExpr x)
    | x <- [0, 1, 7, 19]
    ]

heldOutInputs :: [Word32]
heldOutInputs = [2, 5, 13, 42, 100, 12345]

-- | Enumerate @n@ distinct heterogeneous depth-3 functional candidate programs.
enumerateCandidates :: Int -> [SynthExpr]
enumerateCandidates n =
    let atoms = [SArg, SConst 1, SConst 2, SConst 3, SConst 5, SConst 7]
        d1 =
            [ SBin op SArg (SConst c)
            | op <- [BAdd, BSub, BMul, BXor, BAnd]
            , c <- [1, 2, 3, 5, 7]
            ]
                ++ [SUnary u SArg | u <- [USq, UShr1, UDbl]]
        -- Distinct left and right subtrees of depth 2 (20 left x 16 right x 5 ops = 1,600 x 50+ = >80K)
        leftPool =
            [ SBin op1 a b
            | op1 <- [BAdd, BSub, BMul, BXor]
            , a <- take 16 d1
            , b <- take 5 (drop 1 atoms)
            ]
        rightPool =
            [ SUnary u a
            | u <- [UId, USq, UShr1, UDbl]
            , a <- take 24 d1
            ]
        allCands =
            [ SBin topOp l r
            | topOp <- [BAdd, BSub, BMul, BXor, BAnd]
            , l <- leftPool
            , r <- rightPool
            ]
        base = take n allCands
        -- Ensure the hidden target sits at ~70% depth in the batch (never at index 0).
        insertIdx = (n * 7) `div` 10
     in if targetExpr `elem` base
            then base
            else take insertIdx base ++ [targetExpr] ++ drop (insertIdx + 1) base

{- | Build one heterogeneous FlatINet scoring all @N@ candidates against all 4 training examples.
The shared @FRef "$score4"@ harness prevents compile-time constant folding: every candidate
lambda is duplicated 4x via @DUP@ and evaluated on all 4 training inputs on the device.
-}
buildSynthBatchNet :: [(Word32, Word32)] -> [SynthExpr] -> FlatINet
buildSynthBatchNet [(x0, y0), (x1, y1), (x2, y2), (x3, y3)] cands =
    let mismatch e y = FOp2 FSub (FNum 1) (FOp2 FEq e (FNum y))
        scoreDef =
            ( "$score4"
            , FLam "f" $
                FOp2
                    FAdd
                    ( FOp2
                        FAdd
                        (mismatch (FApp (FVar "f") (FNum x0)) y0)
                        (mismatch (FApp (FVar "f") (FNum x1)) y1)
                    )
                    ( FOp2
                        FAdd
                        (mismatch (FApp (FVar "f") (FNum x2)) y2)
                        (mismatch (FApp (FVar "f") (FNum x3)) y3)
                    )
            )
        roots = [FApp (FRef "$score4") (synthToLamFExpr c) | c <- cands]
     in compileBatchProgramsWith HardwarePrimops [scoreDef] roots
buildSynthBatchNet _ _ = error "buildSynthBatchNet expects exactly 4 training examples"

--------------------------------------------------------------------------------
-- Timing, CPU Baselines, and Multi-Backend Synthesis Benchmark
--------------------------------------------------------------------------------

nowMs :: IO Double
nowMs = do
    ns <- getMonotonicTimeNSec
    pure (fromIntegral ns / 1.0e6)

{-# NOINLINE scoreCandidateHs #-}
scoreCandidateHs :: [(Word32, Word32)] -> SynthExpr -> Word32
scoreCandidateHs exs !cand = go exs 0
  where
    go [] !acc = acc
    go ((x, y) : rest) !acc =
        let !got = evalSynthHs cand x
            !miss = if got == y then 0 else 1
         in go rest (acc + miss)

{-# NOINLINE scoreBatchSeqHs #-}
scoreBatchSeqHs :: [(Word32, Word32)] -> [SynthExpr] -> (Int, Int)
scoreBatchSeqHs exs = go 0 0 (-1)
  where
    go !_ !hits !firstHit [] = (hits, firstHit)
    go !i !hits !firstHit (c : cs) =
        let !sc = scoreCandidateHs exs c
         in if sc == 0
                then go (i + 1) (hits + 1) (if firstHit < 0 then i else firstHit) cs
                else go (i + 1) hits firstHit cs

scoreBatchParHs :: Int -> [(Word32, Word32)] -> [SynthExpr] -> IO (Int, Int)
scoreBatchParHs chunks exs cands
    | chunks <= 1 = pure $! scoreBatchSeqHs exs cands
    | otherwise = do
        let total = length cands
            chunkSize = max 1 ((total + chunks - 1) `div` chunks)
            splitChunks _ [] = []
            splitChunks !off xs =
                let (h, t) = splitAt chunkSize xs
                 in (off, h) : splitChunks (off + length h) t
            parts = splitChunks 0 cands
        mvars <- mapM (\_ -> newEmptyMVar) parts
        forM_ (zip parts mvars) $ \((off, cs), mv) ->
            forkIO $ do
                let (!h, !fh) = scoreBatchSeqHs exs cs
                    !adj = if fh < 0 then -1 else off + fh
                putMVar mv (h, adj)
        rs <- mapM takeMVar mvars
        let totHits = sum (map fst rs)
            bestIdx = case [idx | (_, idx) <- rs, idx >= 0] of
                (i : _) -> i
                [] -> -1
        pure (totHits, bestIdx)

natFromIntS :: Int -> Nat
natFromIntS k
    | k <= 0 = Zero
    | otherwise = Succ (natFromIntS (k - 1))

verifyWinner :: String -> GoIBackend -> SynthExpr -> IO ()
verifyWinner label bk winner = do
    let expected = map (evalSynthHs targetExpr) heldOutInputs
        gotHs = map (evalSynthHs winner) heldOutInputs
        cfg = defaultGoIConfig{goiBackend = bk, goiEngine = INet, goiMode = Primops, goiSuperopt = True}
    gotGoI <- runViaGoIBatchWith cfg (synthToGoI winner) heldOutInputs
    if gotHs == expected && gotGoI == expected
        then printf "  VERIFIED [%s] held-out 6/6 exact match: %s\n" label (prettySynth winner)
        else do
            printf "  FAIL [%s]: held-out mismatch! expected=%s hs=%s goi=%s\n" label (show expected) (show gotHs) (show gotGoI)
            exitFailure

runNativeSynth :: Backend -> [Int] -> IO ()
runNativeSynth bk sizes = withGpuCtx bk $ \ctx adapterInfo ->
    withINetProg ctx $ \prog compileMs -> do
        let isWgsl = bk == BackendWGSL
            isSw = isInfixOf "llvmpipe" adapterInfo || isInfixOf "Lavapipe" adapterInfo
            goiBk = case bk of
                BackendCUDA -> CUDA
                BackendAVX512 -> AVX512
                BackendWGSL -> WebGPU
            runSizes = if isSw then filter (<= 4096) sizes else if isWgsl then filter (<= 16384) sizes else sizes
        printf "\n=== Heterogeneous Parallel Program Synthesis (%s | %s) ===\n" (show bk) adapterInfo
        printf "  One-time kernel compile: %.2f ms\n" compileMs
        forM_ runSizes $ \n -> do
            let cands = enumerateCandidates n
                !_ = length cands
            tc0 <- nowMs
            let net = buildSynthBatchNet trainExamples cands
                !initCells = length (fiTags net)
                !_ = length (fiPorts net) + length (fiActive net)
            tc1 <- nowMs
            let buildMs = tc1 - tc0
                capC = if isWgsl then 7500000 else 48000000
                capP = if isWgsl then 3500000 else 16000000
                maxC = max 262144 (min capC (initCells * 12))
                maxP = max 131072 (min capP (initCells * 6))
            -- Warmup (3 runs on CUDA to reach P0 boost clocks)
            let warmRuns = (if bk == BackendCUDA then 3 else 1) :: Int
            mapM_ (\_ -> execINetRoots prog net maxC maxP 128) [1 .. warmRuns]
            let iters = (if isSw then 1 else 3) :: Int
            rs <- mapM (\_ -> execINetRoots prog net maxC maxP 128) [1 .. iters]
            let r = case rs of (x : _) -> x; [] -> error "empty"
                gpuMs = minimum (map irrGpuMs rs)
                e2eMs = minimum (map irrE2EMs rs)
                scores = irrRootVals r
                tags = irrRootTags r
                allNum = length scores == n && all (== tagNum) tags
                winners = [i | (i, sc) <- zip [0 ..] scores, sc == 0]
                candPerSecGpu = (fromIntegral n :: Double) / max 1.0e-6 (gpuMs / 1000.0)
                candPerSecE2E = (fromIntegral n :: Double) / max 1.0e-6 (e2eMs / 1000.0)
                (expHits, _) = scoreBatchSeqHs trainExamples cands
            if not allNum || length winners /= expHits || null winners || irrSupersteps r == 0 || irrInteractions r == 0
                then do
                    printf
                        "  FAIL: N=%d allNum=%s hits=%d expHits=%d steps=%d inter=%d\n"
                        n
                        (show allNum)
                        (length winners)
                        expHits
                        (irrSupersteps r)
                        (irrInteractions r)
                    exitFailure
                else do
                    printf
                        "  N=%5d  initCells=%7d  steps=%2d  inter=%7d  hits=%2d  gpu=%7.3f ms (%6.2fM cand/s)  e2e=%7.3f ms (%5.2fM cand/s)  netBuild=%.1f ms\n"
                        n
                        initCells
                        (irrSupersteps r)
                        (irrInteractions r)
                        (length winners)
                        gpuMs
                        (candPerSecGpu / 1.0e6)
                        e2eMs
                        (candPerSecE2E / 1.0e6)
                        buildMs
                    let winIdx = case winners of (w : _) -> w; [] -> 0
                    case runSizes of
                        (s0 : _) | n == s0 -> verifyWinner (show bk) goiBk (cands !! winIdx)
                        _ -> pure ()

runPureCpuGoISynth :: Int -> IO ()
runPureCpuGoISynth n = do
    let cands = enumerateCandidates n
        net = buildSynthBatchNet trainExamples cands
    t0 <- nowMs
    let cpuRes = reduceINetCPU (natFromIntS 128) net
        tags = cpuTags cpuRes
        ports = cpuPorts cpuRes
        readScore rc =
            let ep = ports !! (fromIntegral rc * 4)
                c = fromIntegral (epCell ep)
             in if tags !! c == tagNum then ports !! (c * 4 + 3) else 999
        scores = map readScore (fiRootCells net)
        winners = [i | (i, sc) <- zip [0 ..] scores, sc == 0]
    !_ <- evaluate (length winners + fromIntegral (sum scores))
    t1 <- nowMs
    let ms = t1 - t0
        (expHits, _) = scoreBatchSeqHs trainExamples cands
    if length winners /= expHits || null winners
        then putStrLn "  FAIL: Pure CPU INet synthesis mismatch" >> exitFailure
        else do
            printf
                "\n=== Pure Haskell CPU INet Reference (N=%d) ===\n  N=%5d  hits=%2d  time=%.2f ms (%.3fM cand/s)\n"
                n
                n
                (length winners)
                ms
                ((fromIntegral n / (ms / 1000.0)) / 1.0e6)
            case winners of
                (w : _) -> verifyWinner "PureCPU" CPU (cands !! w)
                [] -> pure ()

runGhcBaselines :: [Int] -> IO ()
runGhcBaselines sizes = do
    caps <- getNumCapabilities
    printf "\n=== Strict Native GHC -O2 Baseline (caps=%d) ===\n" caps
    forM_ sizes $ \n -> do
        cands <- evaluate (enumerateCandidates n)
        !_ <- evaluate (length cands)
        exs <- evaluate trainExamples
        -- Warmup 1 pass
        _ <- evaluate (scoreBatchSeqHs exs cands)
        t0 <- nowMs
        (!h1, !fh1) <- evaluate (scoreBatchSeqHs exs cands)
        t1 <- nowMs
        let seqMs = t1 - t0
        tp0 <- nowMs
        (!hp, !fhp) <- scoreBatchParHs caps exs cands
        tp1 <- nowMs
        let parMs = tp1 - tp0
        if h1 /= hp || fh1 /= fhp || fh1 < 0
            then putStrLn "  FAIL: GHC seq vs par mismatch" >> exitFailure
            else
                printf
                    "  N=%5d  hits=%2d  winnerIdx=%5d  GHC-N1=%7.3f ms (%5.2fM cand/s)  GHC-N%d=%7.3f ms (%5.2fM cand/s)\n"
                    n
                    h1
                    fh1
                    seqMs
                    ((fromIntegral n / max 1.0e-6 (seqMs / 1000.0)) / 1.0e6)
                    caps
                    parMs
                    ((fromIntegral n / max 1.0e-6 (parMs / 1000.0)) / 1.0e6)

main :: IO ()
main = do
    args <- getArgs
    mMode <- lookupEnv "SYNTH_MODE"
    let sizes = [16384, 32768, 65536]
        mode = case (args, mMode) of
            (m : _, _) -> m
            ([], Just m) -> m
            _ -> "all"
    printf "Target expression: %s\n" (prettySynth targetExpr)
    printf "Training I/O examples (4): %s\n" (show trainExamples)
    case mode of
        "cpu" -> runGhcBaselines sizes
        "pure-inet" -> runPureCpuGoISynth 256
        "cuda" -> runNativeSynth BackendCUDA sizes
        "avx512" -> runNativeSynth BackendAVX512 sizes
        "wgsl" -> runNativeSynth BackendWGSL sizes
        _ -> do
            runGhcBaselines sizes
            runPureCpuGoISynth 256
            forM_ supportedBackends (\bk -> runNativeSynth bk sizes)
