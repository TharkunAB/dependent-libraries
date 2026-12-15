{-# LANGUAGE BangPatterns #-}

{- | GPU-offloaded dependent typechecking and optimal-sharing conversion demo.

Demonstrates three real typechecking workloads on "Data.GPU.GoI.Typecheck":

1. Optimal-sharing dependent conversion checking (@TLetIter k@ over 5-axis
   vector shape permutations, @k = 16, 20, 24, 28@, plus @B = 256, 1024@
   batches of mixed valid and tampered queries), comparing GHC @-O2@
   (@-N1@ and @-N24@) against Lafont @DUP@ optimal sharing on CUDA SM 8.9,
   AVX-512 Zen 4, and WebGPU WGSL.
2. Massively parallel batched bidirectional derivation checking (@N = 4,096@
   and @16,384@ heterogeneous obligations mixing 6 valid derivation families
   and 4 tampered/ill-typed error modes) running @$tc_lookup@, @$tc_conv@,
   @$tc_infer@, and @$tc_check@ directly on the GPU via Lafont Interaction
   Nets and verified 100% bit-exact against 'checkObligationHs'.
3. Pure zero-ALU dependent vector-length conversion checked by the certified
   6-layer looped transformer VM ('DeltaVM', @GoIMode = Pure@).
-}
module Main (main) where

import Control.Concurrent (forkIO, getNumCapabilities, newEmptyMVar, putMVar, takeMVar)
import Control.Exception (evaluate)
import Control.Monad (forM_)
import Data.GPU.GoI (
    GoIBackend (..),
    GoIConfig (..),
    GoIEngine (..),
    GoIMode (..),
    defaultGoIConfig,
    reifyGoIExpr,
    runViaGoIProgramsWith,
 )
import Data.GPU.GoI.Typecheck (
    ConvQuery (..),
    Obligation (..),
    checkObligationHs,
    convCheckHs,
    convQueryToGoI,
    encodeObligationCheckFExpr,
    generateObligations,
    mkExpConvQuery,
    mkTamperedExpConvQuery,
    obligationToGoI,
    pureVecConvToGoI,
    tcKernelDefs,
 )
import Data.GPU.INet.Bridge (
    fiActive,
    fiPorts,
    fiTags,
    tagNum,
 )
import Data.GPU.INet.Compile (FExpr (..), FProg (..), compileBatchPrograms)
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
import GHC.Clock (getMonotonicTimeNSec)
import System.Environment (getArgs, lookupEnv)
import System.Exit (exitFailure)
import System.IO (BufferMode (..), hSetBuffering, stdout)
import Text.Printf (printf)

nowMs :: IO Double
nowMs = do
    ns <- getMonotonicTimeNSec
    pure (fromIntegral ns / 1.0e6)

natFromInt :: Int -> Nat
natFromInt k
    | k <= 0 = Zero
    | otherwise = Succ (natFromInt (k - 1))

mkMixedConvBatch :: Int -> Int -> [ConvQuery]
mkMixedConvBatch k n =
    let kn = natFromInt k
     in [ if even i
            then mkExpConvQuery kn (100 + fromIntegral i)
            else mkTamperedExpConvQuery kn (100 + fromIntegral i) (i `mod` 4 == 3)
        | i <- [0 .. n - 1]
        ]

{-# NOINLINE checkConvListSeq #-}
checkConvListSeq :: [ConvQuery] -> (Int, Int)
checkConvListSeq = go 0 0
  where
    go !ok !rej [] = (ok, rej)
    go !ok !rej (MkConvQuery l r : qs) =
        if convCheckHs l r
            then go (ok + 1) rej qs
            else go ok (rej + 1) qs

checkConvListPar :: Int -> [ConvQuery] -> IO (Int, Int)
checkConvListPar chunks qs
    | chunks <= 1 = pure $! checkConvListSeq qs
    | otherwise = do
        let total = length qs
            chunkSize = max 1 ((total + chunks - 1) `div` chunks)
            splitC [] = []
            splitC xs = let (h, t) = splitAt chunkSize xs in h : splitC t
            parts = splitC qs
        mvars <- mapM (\_ -> newEmptyMVar) parts
        forM_ (zip parts mvars) $ \(part, mv) ->
            forkIO $ do
                let !res = checkConvListSeq part
                putMVar mv res
        rs <- mapM takeMVar mvars
        pure (sum (map fst rs), sum (map snd rs))

{-# NOINLINE checkOblListSeq #-}
checkOblListSeq :: [Obligation] -> (Int, Int)
checkOblListSeq = go 0 0
  where
    go !ok !rej [] = (ok, rej)
    go !ok !rej (o : os) =
        if checkObligationHs o
            then go (ok + 1) rej os
            else go ok (rej + 1) os

checkOblListPar :: Int -> [Obligation] -> IO (Int, Int)
checkOblListPar chunks obs
    | chunks <= 1 = pure $! checkOblListSeq obs
    | otherwise = do
        let total = length obs
            chunkSize = max 1 ((total + chunks - 1) `div` chunks)
            splitC [] = []
            splitC xs = let (h, t) = splitAt chunkSize xs in h : splitC t
            parts = splitC obs
        mvars <- mapM (\_ -> newEmptyMVar) parts
        forM_ (zip parts mvars) $ \(part, mv) ->
            forkIO $ do
                let !res = checkOblListSeq part
                putMVar mv res
        rs <- mapM takeMVar mvars
        pure (sum (map fst rs), sum (map snd rs))

convQueryToNumExpr :: ConvQuery -> FExpr
convQueryToNumExpr q =
    case reifyGoIExpr (convQueryToGoI q) of
        FProg _ e -> FApp (FApp e (FNum 0)) (FNum 1)

--------------------------------------------------------------------------------
-- Strict Native GHC -O2 Baselines (-N1 and -N24)
--------------------------------------------------------------------------------

runGhcBaselines :: IO ()
runGhcBaselines = do
    caps <- getNumCapabilities
    printf "\n=== Part 1: Optimal-Sharing Dependent Conversion Checking (GHC -O2, caps=%d) ===\n" caps
    forM_ [16, 20, 24, 28 :: Int] $ \k -> do
        let qPos = mkExpConvQuery (natFromInt k) 42
            qNeg = mkTamperedExpConvQuery (natFromInt k) 42 False
            iters = (if k >= 28 then 1 else if k >= 24 then 2 else 5) :: Int
        t0 <- nowMs
        resPos <- mapM (\_ -> evaluate (convCheckHs (cqLhs qPos) (cqRhs qPos))) [1 .. iters]
        t1 <- nowMs
        resNeg <- evaluate (convCheckHs (cqLhs qNeg) (cqRhs qNeg))
        let msPos = (t1 - t0) / fromIntegral iters
        if not (all id resPos) || resNeg
            then putStrLn ("  FAIL: GHC convCheckHs mismatch at k=" ++ show k) >> exitFailure
            else
                printf
                    "  k=%2d (2^%d steps)  pos=True neg=False  GHC-N1=%9.3f ms\n"
                    k
                    k
                    msPos

    forM_ [(16 :: Int, 256 :: Int), (16, 1024)] $ \(k, b) -> do
        qs <- evaluate (mkMixedConvBatch k b)
        !_ <- evaluate (length qs)
        t0 <- nowMs
        (!ok1, !rj1) <- evaluate (checkConvListSeq qs)
        t1 <- nowMs
        tp0 <- nowMs
        (!okp, !rjp) <- checkConvListPar caps qs
        tp1 <- nowMs
        if ok1 /= okp || rj1 /= rjp || ok1 /= (b `div` 2) || rj1 /= (b `div` 2)
            then putStrLn "  FAIL: GHC batched convCheckHs mismatch" >> exitFailure
            else
                printf
                    "  Batch k=%2d B=%4d  valid=%4d tampered=%4d  GHC-N1=%8.3f ms  GHC-N%d=%8.3f ms\n"
                    k
                    b
                    ok1
                    rj1
                    (t1 - t0)
                    caps
                    (tp1 - tp0)

    printf "\n=== Part 2: Batched Bidirectional Derivation Checking (GHC -O2, caps=%d) ===\n" caps
    forM_ [4096, 16384 :: Int] $ \n -> do
        obs <- evaluate (generateObligations (natFromInt n))
        !_ <- evaluate (length obs)
        _ <- evaluate (checkOblListSeq obs)
        t0 <- nowMs
        (!ok1, !rj1) <- evaluate (checkOblListSeq obs)
        t1 <- nowMs
        tp0 <- nowMs
        (!okp, !rjp) <- checkOblListPar caps obs
        tp1 <- nowMs
        let seqMs = t1 - t0
            parMs = tp1 - tp0
        if ok1 /= okp || rj1 /= rjp || ok1 + rj1 /= n
            then putStrLn "  FAIL: GHC derivation batch mismatch" >> exitFailure
            else
                printf
                    "  N=%5d  valid=%5d tampered=%5d  GHC-N1=%7.3f ms (%5.2fM obl/s)  GHC-N%d=%7.3f ms (%5.2fM obl/s)\n"
                    n
                    ok1
                    rj1
                    seqMs
                    ((fromIntegral n / max 1.0e-6 (seqMs / 1000.0)) / 1.0e6)
                    caps
                    parMs
                    ((fromIntegral n / max 1.0e-6 (parMs / 1000.0)) / 1.0e6)

--------------------------------------------------------------------------------
-- Pure CPU INet + Certified DeltaVM (Pure 0-ALU) Verification
--------------------------------------------------------------------------------

runPureCpuVerification :: IO ()
runPureCpuVerification = do
    putStrLn "\n=== Pure CPU Verification (Data.GPU.GoI INet + Certified DeltaVM 0-ALU) ==="
    let cfgCpu = defaultGoIConfig{goiBackend = CPU, goiEngine = INet, goiMode = Primops, goiSuperopt = True}
    forM_ [16, 20, 24, 28 :: Int] $ \k -> do
        let qs =
                [ mkExpConvQuery (natFromInt k) 42
                , mkTamperedExpConvQuery (natFromInt k) 42 False
                , mkTamperedExpConvQuery (natFromInt k) 42 True
                ]
        got <- runViaGoIProgramsWith cfgCpu (map convQueryToGoI qs)
        if got /= [True, False, False]
            then putStrLn ("  FAIL: Pure CPU GoI conv mismatch at k=" ++ show k ++ ": " ++ show got) >> exitFailure
            else printf "  PASS [PureCPU INet] optimal-sharing conv k=%2d: pos=True, badIdx=False, badElem=False\n" k

    let obs10 = generateObligations (natFromInt 10)
        exp10 = map checkObligationHs obs10
    got10 <- runViaGoIProgramsWith cfgCpu (map obligationToGoI obs10)
    if got10 /= exp10
        then putStrLn "  FAIL: Pure CPU GoI bidirectional derivation checker mismatch on N=10" >> exitFailure
        else do
            let okN = length (filter id got10)
                rjN = length (filter not got10)
            printf "  PASS [PureCPU INet] bidirectional checkTerm N=10 (all 10 families) via runViaGoIProgramsWith: valid=%d tampered=%d (100%% exact)\n" okN rjN

    -- Part 3 Bonus: Certified 6-layer DeltaLoopedTP (DeltaVM, Pure 0-ALU)
    let cfgDvm =
            defaultGoIConfig
                { goiBackend = CPU
                , goiEngine = DeltaVM
                , goiMode = Pure
                , goiSuperopt = True
                , goiDeltaCap = 40
                , goiDeltaTicks = 1024
                }
        dvmProgs =
            [ pureVecConvToGoI (natFromInt 1) (natFromInt 2) (natFromInt 3)
            , pureVecConvToGoI (natFromInt 1) (natFromInt 2) (natFromInt 2)
            ]
    gotDvm <- runViaGoIProgramsWith cfgDvm dvmProgs
    if gotDvm /= [True, False]
        then putStrLn ("  FAIL: Pure CPU DeltaVM 0-ALU conv mismatch: " ++ show gotDvm) >> exitFailure
        else putStrLn "  PASS [PureCPU DeltaVM 0-ALU] Vec (1+2) Nat ~= Vec 3 Nat -> True; Vec (1+2) Nat ~= Vec 2 Nat -> False"

--------------------------------------------------------------------------------
-- Live Native Backends (CUDA SM 8.9, AVX-512 Zen 4, WebGPU WGSL Dozen/Lavapipe)
--------------------------------------------------------------------------------

runNativeTypecheck :: Backend -> IO ()
runNativeTypecheck bk = withGpuCtx bk $ \ctx adapterInfo ->
    withINetProg ctx $ \prog compileMs -> do
        let isWgsl = bk == BackendWGSL
            isSw = isInfixOf "llvmpipe" adapterInfo || isInfixOf "Lavapipe" adapterInfo
            goiBk = case bk of
                BackendCUDA -> CUDA
                BackendAVX512 -> AVX512
                BackendWGSL -> WebGPU
            cfgBk = defaultGoIConfig{goiBackend = goiBk, goiEngine = INet, goiMode = Primops, goiSuperopt = True}
        printf "\n=== GPU-Offloaded Dependent Typechecker (%s | %s) ===\n" (show bk) adapterInfo
        printf "  One-time kernel compile: %.2f ms\n" compileMs

        -- Part 1a: Single-query optimal-sharing conversion checks (k = 16, 20, 24, 28; pos + neg)
        putStrLn "  --- Part 1a: Optimal-Sharing Conversion Checking (Single Query, Pos + Neg) ---"
        forM_ [16, 20, 24, 28 :: Int] $ \k -> do
            let qPos = mkExpConvQuery (natFromInt k) 42
                qs =
                    [ qPos
                    , mkTamperedExpConvQuery (natFromInt k) 42 False
                    , mkTamperedExpConvQuery (natFromInt k) 42 True
                    ]
                netPos = compileBatchPrograms [] [convQueryToNumExpr qPos]
                netAll = compileBatchPrograms [] (map convQueryToNumExpr qs)
                maxC = 262144
                maxP = 131072
            -- Warmup GPU P0 clocks
            let warmRuns = (if bk == BackendCUDA then 3 else 1) :: Int
            mapM_ (\_ -> execINetRoots prog netPos maxC maxP 512) [1 .. warmRuns]
            let iters = (if isSw then 1 else 5) :: Int
            rs <- mapM (\_ -> execINetRoots prog netPos maxC maxP 512) [1 .. iters]
            rAll <- execINetRoots prog netAll maxC maxP 512
            let r0 = case rs of (x : _) -> x; [] -> error "empty"
                gpuMs = minimum (map irrGpuMs rs)
                e2eMs = minimum (map irrE2EMs rs)
                gotAll = map (/= 0) (irrRootVals rAll)
                allNum = length (irrRootTags rAll) == 3 && all (== tagNum) (irrRootTags rAll)
            if not allNum || gotAll /= [True, False, False]
                then putStrLn ("  FAIL: Part 1a conv mismatch at k=" ++ show k ++ " got=" ++ show gotAll) >> exitFailure
                else
                    printf
                        "    k=%2d (2^%d steps)  pos=True badIdx=False badElem=False  steps=%3d inter=%5d  gpu=%7.3f ms  e2e=%7.3f ms\n"
                        k
                        k
                        (irrSupersteps r0)
                        (irrInteractions r0)
                        gpuMs
                        e2eMs

        -- Part 1b: Batched optimal-sharing conversion checks (B = 256, 1024; 50% valid, 50% tampered)
        putStrLn "  --- Part 1b: Batched Optimal-Sharing Conversion Checking (Valid + Tampered) ---"
        let convBatches = if isSw then [(16 :: Int, 256 :: Int)] else [(16, 256), (16, 1024)]
        forM_ convBatches $ \(k, b) -> do
            let qs = mkMixedConvBatch k b
                expFlags = map (\i -> even i) [0 .. b - 1]
            tc0 <- nowMs
            let net = compileBatchPrograms [] (map convQueryToNumExpr qs)
                !initCells = length (fiTags net)
                !_ = length (fiPorts net) + length (fiActive net)
            tc1 <- nowMs
            let buildMs = tc1 - tc0
                capC = if isWgsl then 7500000 else 48000000
                capP = if isWgsl then 3500000 else 16000000
                maxC = max 262144 (min capC (initCells * 8))
                maxP = max 131072 (min capP (initCells * 4))
            _ <- execINetRoots prog net maxC maxP 512
            let iters = (if isSw then 1 else 3) :: Int
            rs <- mapM (\_ -> execINetRoots prog net maxC maxP 512) [1 .. iters]
            let r0 = case rs of (x : _) -> x; [] -> error "empty"
                gpuMs = minimum (map irrGpuMs rs)
                e2eMs = minimum (map irrE2EMs rs)
                gotFlags = map (/= 0) (irrRootVals r0)
                allNum = length (irrRootTags r0) == b && all (== tagNum) (irrRootTags r0)
            if not allNum || gotFlags /= expFlags
                then putStrLn ("  FAIL: Part 1b batch conv mismatch at B=" ++ show b) >> exitFailure
                else
                    printf
                        "    Batch k=%2d B=%4d  valid=%4d tampered=%4d  steps=%3d inter=%8d  gpu=%7.3f ms  e2e=%7.3f ms  netBuild=%.1f ms\n"
                        k
                        b
                        (length (filter id gotFlags))
                        (length (filter not gotFlags))
                        (irrSupersteps r0)
                        (irrInteractions r0)
                        gpuMs
                        e2eMs
                        buildMs

        -- Verify high-level runViaGoIProgramsWith API on a mixed batch of 256 obligations!
        let obsApi = generateObligations (natFromInt 256)
            expApi = map checkObligationHs obsApi
        gotApi <- runViaGoIProgramsWith cfgBk (map obligationToGoI obsApi)
        if gotApi /= expApi
            then putStrLn "  FAIL: high-level runViaGoIProgramsWith derivation mismatch on N=256" >> exitFailure
            else printf "  PASS [runViaGoIProgramsWith API] N=256 bidirectional obligations: 100%% exact (valid=%d tampered=%d)\n" (length (filter id gotApi)) (length (filter not gotApi))

        -- Part 2: Massively parallel batched bidirectional derivation checking (N = 4,096 and 16,384)
        putStrLn "  --- Part 2: Batched Bidirectional Derivation Checking ($tc_infer/$tc_conv/$tc_check on Device) ---"
        let oblSizes = if isSw then [1024 :: Int] else if isWgsl then [4096] else [4096, 16384]
        forM_ oblSizes $ \n -> do
            let obs = generateObligations (natFromInt n)
                expFlags = map checkObligationHs obs
                !_ = length expFlags
            tc0 <- nowMs
            let net = compileBatchPrograms tcKernelDefs (map encodeObligationCheckFExpr obs)
                !initCells = length (fiTags net)
                !_ = length (fiPorts net) + length (fiActive net)
            tc1 <- nowMs
            let buildMs = tc1 - tc0
                capC = if isWgsl then 7500000 else 48000000
                capP = if isWgsl then 3500000 else 16000000
                maxC = max 524288 (min capC (initCells * 10 + n * 256))
                maxP = max 262144 (min capP (initCells * 5 + n * 128))
            let warmRuns = (if bk == BackendCUDA then 2 else 1) :: Int
            mapM_ (\_ -> execINetRoots prog net maxC maxP 2048) [1 .. warmRuns]
            let iters = (if isSw then 1 else 3) :: Int
            rs <- mapM (\_ -> execINetRoots prog net maxC maxP 2048) [1 .. iters]
            let r0 = case rs of (x : _) -> x; [] -> error "empty"
                gpuMs = minimum (map irrGpuMs rs)
                e2eMs = minimum (map irrE2EMs rs)
                gotFlags = map (/= 0) (irrRootVals r0)
                allNum = length (irrRootTags r0) == n && all (== tagNum) (irrRootTags r0)
                oblPerSecGpu = (fromIntegral n :: Double) / max 1.0e-6 (gpuMs / 1000.0)
                oblPerSecE2E = (fromIntegral n :: Double) / max 1.0e-6 (e2eMs / 1000.0)
                interPerSec = (fromIntegral (irrInteractions r0) :: Double) / max 1.0e-6 (gpuMs / 1000.0)
            if not allNum || gotFlags /= expFlags
                then do
                    let mismatches = length [() | (g, e) <- zip gotFlags expFlags, g /= e]
                    printf
                        "  FAIL: Part 2 derivation mismatch at N=%d (allNum=%s, mismatches=%d, steps=%d, inter=%d)\n"
                        n
                        (show allNum)
                        mismatches
                        (irrSupersteps r0)
                        (irrInteractions r0)
                    exitFailure
                else
                    printf
                        "    N=%5d  valid=%5d tampered=%5d  steps=%3d inter=%8d (%5.1fM int/s)  gpu=%7.3f ms (%5.2fM obl/s)  e2e=%7.3f ms (%5.2fM obl/s)  netBuild=%.1f ms\n"
                        n
                        (length (filter id gotFlags))
                        (length (filter not gotFlags))
                        (irrSupersteps r0)
                        (irrInteractions r0)
                        (interPerSec / 1.0e6)
                        gpuMs
                        (oblPerSecGpu / 1.0e6)
                        e2eMs
                        (oblPerSecE2E / 1.0e6)
                        buildMs

        -- Part 3 Bonus: Certified 6-layer DeltaLoopedTP (DeltaVM, Pure 0-ALU) on CUDA / AVX512
        if not isWgsl
            then do
                let cfgDvm =
                        defaultGoIConfig
                            { goiBackend = goiBk
                            , goiEngine = DeltaVM
                            , goiMode = Pure
                            , goiSuperopt = True
                            , goiDeltaCap = 40
                            , goiDeltaTicks = 1024
                            }
                    dvmProgs =
                        [ pureVecConvToGoI (natFromInt 1) (natFromInt 2) (natFromInt 3)
                        , pureVecConvToGoI (natFromInt 1) (natFromInt 2) (natFromInt 2)
                        ]
                gotDvm <- runViaGoIProgramsWith cfgDvm dvmProgs
                if gotDvm /= [True, False]
                    then putStrLn ("  FAIL: DeltaVM 0-ALU conv mismatch on " ++ show bk) >> exitFailure
                    else printf "  PASS [%s DeltaVM 0-ALU] Vec (1+2) Nat ~= Vec 3 Nat -> True; Vec (1+2) Nat ~= Vec 2 Nat -> False\n" (show bk)
            else pure ()

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    args <- getArgs
    mMode <- lookupEnv "TYPECHECK_MODE"
    let mode = case (args, mMode) of
            (m : _, _) -> m
            ([], Just m) -> m
            _ -> "all"
    case mode of
        "cpu" -> runGhcBaselines
        "pure-inet" -> runPureCpuVerification
        "cuda" -> runNativeTypecheck BackendCUDA
        "avx512" -> runNativeTypecheck BackendAVX512
        "wgsl" -> runNativeTypecheck BackendWGSL
        _ -> do
            runGhcBaselines
            runPureCpuVerification
            forM_ supportedBackends runNativeTypecheck
