{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Law and verification suite for @dependent-gpu@.

Always verifies the pure functional core (WGSL and CUDA emitters, static
proofs, and total Lafont Interaction Combinator CPU reduction). When built
with @-f+wgpu@ and/or @-f+cuda@, also runs live GPU/Vulkan parity checks.
-}
module Main (main) where

import Data.Bits ((.&.))
import Data.GPU.DeltaVM (
    GoIGraphFlat (..),
    GoIVMStateFlat (..),
    StackTag (..),
    VMStatus (..),
    compileDeltaVMWeights,
    deltaVMPort,
    deltaVMStatus,
    evalDeltaLoopedTPCompiled,
    evalDeltaLoopedTPRef,
    flatINetToGoIGraph,
    goiGraphSize,
    goiNetB,
    goiNetBIII,
    goiNetC,
    goiNetCycle,
    goiNetDupEra,
    goiNetI,
    goiNetII,
    loadDeltaVMState,
    minDeltaAlphabet,
    prepareDeltaVMWeights,
    readDeltaVMStack,
    runGoIVMRef,
 )
import Data.GPU.DeltaVM.Comb (
    bciTermBIII,
    bciTermToGoIGraph,
    bciTermTower,
    combModuleToGoIGraph,
    combModuleToUnreducedFlatINet,
    decodeGoIScottBool,
    decodeGoIScottNatAt,
    fexprToUnreducedFlatINet,
    goiProbeIdentityL,
    goiProbeIdentityR,
    goiProbeScottBool,
    goiProbeScottNatAt,
 )
import Data.GPU.Emit.AVX512 (emitAVX512, emitDeltaVMAVX512)
import Data.GPU.Emit.CUDA (emitCUDA, emitDeltaVMWarpCUDA)
import Data.GPU.Emit.WGSL (emitWGSL)
import Data.GPU.GoI (
    GoIBackend (..),
    GoIConfig (..),
    GoIEngine (..),
    GoIExpr,
    GoIMode (..),
    GoITree (..),
    defaultGoIConfig,
    deserializeFProg,
    gAdd,
    gAddI,
    gAddNat,
    gAndB,
    gApp,
    gBool,
    gIf0,
    gInt,
    gIterExp2,
    gLam,
    gLetPair,
    gListFold,
    gLt,
    gMul,
    gMulI,
    gMulNat,
    gNat,
    gNot,
    gPair,
    gRec,
    gSub,
    gTreeFold,
    gWord32,
    letShare,
    reifyGoIFun,
    runFProgWith,
    runGoISession,
    runGoISessionBatch,
    runGoISessionPrograms,
    runSerializedFProgBatchWith,
    runViaGoIBatchWith,
    runViaGoIProgramsWith,
    runViaGoIWith,
    serializeFProg,
    withGoISession,
 )
import Data.GPU.GoI.Typecheck (
    checkObligationHs,
    convQueryToGoI,
    generateObligations,
    mkExpConvQuery,
    mkTamperedExpConvQuery,
    obligationToGoI,
    pureVecConvToGoI,
 )
import Data.GPU.Hybrid (
    Circuit (..),
    GateOp (..),
    circuitToDeltaVMState,
    circuitToFExpr,
    decodeHybridDeltaVM,
    evalCircuitHs,
    evalHybridDeltaVMRef,
 )
import Data.GPU.INet.Bridge (
    BCITerm (..),
    CPUResult (..),
    FlatINet (..),
    ReadoutTree (..),
    compileBCIToFlat,
    netDupOfChurch2,
    netDupOfI,
    netEraOfBII,
    packBatchNets,
    readoutAllRoots,
    reduceINetCPU,
    tagDupBase,
    tagEra,
    tagFwd,
    tagNum,
    tagOp1Base,
    tagOp2,
    tagSc1,
    tagSc1CBase,
    tagSc2,
    tagSwi,
 )
import Data.GPU.INet.CombLoader (
    CombLoweringMode (..),
    LoadedCombExpr (..),
    LoadedCombModule (..),
    combModuleToFProg,
    combModuleToFProgWith,
    observeScottBool,
    observeScottNat,
    parseCombJson,
    parseCombV84,
 )
import Data.GPU.INet.Compile (
    CombExpr (..),
    CombOp (..),
    CombTier (..),
    FExpr (..),
    FOp (..),
    FProg (..),
    FVal (..),
    classifyExprTier,
    classifyProgTier,
    compileBatchPrograms,
    compileProgram,
    compileProgramWith,
    evalFProg,
    lowerComb,
 )
import Data.GPU.Kernel.Dependent (
    AssocOp (..),
    CanAtomic (..),
    CanRead (..),
    CanWrite (..),
    HasBinding (..),
    NonZero (..),
    atomicCountKernel,
    deltaLoopedVMKernel,
    inetLinkDiscoverKernel,
    inetRewriteKernel,
    natToString,
    reduceSumKernel,
    saxpyKernel,
    snatToNat,
    vecAddKernel,
    wg64,
 )
import Data.GPU.Runtime.Native (
    Backend (..),
    DVec,
    DeltaVMRunResult (..),
    INetRootResult (..),
    INetRunResult (..),
    dVecFromList,
    dVecToList,
    execDeltaVMBatch,
    execINetRoots,
    runAtomicCount,
    runINetGPU,
    runReduceSum,
    runSaxpy,
    runVecAdd,
    supportedBackends,
    withDeltaVMProg,
    withGpuCtx,
    withINetProg,
 )
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Dependent.Properties (plusAssoc)
import Data.Word (Word32)
import System.Environment (lookupEnv)
import System.Exit (exitFailure)
import System.IO.Error (tryIOError)
import Text.Printf (printf)

type Len64K = Succ Zero

natFromInt :: Int -> Nat
natFromInt n
    | n <= 0 = Zero
    | otherwise = Succ (natFromInt (n - 1))

natToInt :: Nat -> Int
natToInt Zero = 0
natToInt (Succ n) = 1 + natToInt n

assertTrue :: String -> Bool -> IO ()
assertTrue label True = putStrLn ("  PASS: " ++ label)
assertTrue label False = do
    putStrLn ("  FAIL: " ++ label)
    exitFailure

maxAbsErr :: [Float] -> [Float] -> Float
maxAbsErr xs ys = go 0.0 xs ys
  where
    go !acc [] [] = acc
    go !acc (a : as) (b : bs) =
        let d = abs (a - b)
         in go (if d > acc then d else acc) as bs
    go _ _ _ = 1.0e30

testPureCore :: IO ()
testPureCore = do
    putStrLn "=== Pure Core Checks (WGSL + CUDA Emitters & Lafont CPU Reference) ==="

    -- Verify compile-time witnesses construct cleanly.
    let _assocF32 = AssocAddF32 plusAssoc
        _assocU32 = AssocAddU32 plusAssoc
        _ro = ReadFromRO
        _rw = WriteToRW
        _at = AtomicOnU32
        _nz = IsNonZero :: NonZero (Succ Zero)
        _ = (BHere, _assocF32, _assocU32, _ro, _rw, _at, _nz)

    assertTrue "wg64 decimal formatting == 64" (natToString (snatToNat wg64) == "64")

    -- Check emitted WGSL and CUDA structural markers across all 6 kernels.
    let wVec = emitWGSL vecAddKernel
        cVec = emitCUDA vecAddKernel
        wSax = emitWGSL saxpyKernel
        cSax = emitCUDA saxpyKernel
        wRed = emitWGSL reduceSumKernel
        cRed = emitCUDA reduceSumKernel
        wAtm = emitWGSL atomicCountKernel
        cAtm = emitCUDA atomicCountKernel
        wRw = emitWGSL inetRewriteKernel
        cRw = emitCUDA inetRewriteKernel
        wLk = emitWGSL inetLinkDiscoverKernel
        cLk = emitCUDA inetLinkDiscoverKernel

    assertTrue "emitWGSL vecAddKernel has workgroup_size(64) and arrayLength guard" $
        "@workgroup_size(64)" `isInfixOf` wVec && "arrayLength(&buf_2)" `isInfixOf` wVec
    assertTrue "emitCUDA vecAddKernel has __launch_bounds__(64) and len_2 guard" $
        "__launch_bounds__(64)" `isInfixOf` cVec && "len_2" `isInfixOf` cVec
    assertTrue "emitWGSL/CUDA saxpyKernel emit 5/2 rational factor" $
        "(f32(5u) / f32(2u))" `isInfixOf` wSax && "((float)5u / (float)2u)" `isInfixOf` cSax
    assertTrue "emitWGSL reduceSumKernel emits workgroup shared_mem + workgroupBarrier" $
        "var<workgroup> shared_mem : array<f32, 64>;" `isInfixOf` wRed && "workgroupBarrier();" `isInfixOf` wRed
    assertTrue "emitCUDA reduceSumKernel emits __shared__ + __syncthreads" $
        "__shared__ float shared_mem[64];" `isInfixOf` cRed && "__syncthreads();" `isInfixOf` cRed
    assertTrue "emitWGSL/CUDA atomicCountKernel emit atomicAdd / warp-aggregated atomicAdd" $
        "array<atomic<u32>>" `isInfixOf` wAtm
            && "atomicAdd(&buf_1[bin], 1u);" `isInfixOf` wAtm
            && "dgpu_warp_atomic_add_d1(&buf_1[bin]);" `isInfixOf` cAtm
    assertTrue "emitWGSL/CUDA inetRewriteKernel emit compact allocator + freeRing + FWD tombstone" $
        "0xFFFFFFFEu" `isInfixOf` wRw
            && "0xFFFFFFFEu" `isInfixOf` cRw
            && "atomicAdd(&buf_2[0u], 4u)" `isInfixOf` wRw
            && "dgpu_warp_atomic_add_uc(&buf_2[0u], 4u)" `isInfixOf` cRw
            && "atomicAdd(&buf_2[448u]" `isInfixOf` wRw
            && "dgpu_warp_atomic_add_uc(&buf_2[512u]" `isInfixOf` cRw
    let aVec = emitAVX512 vecAddKernel
        aRed = emitAVX512 reduceSumKernel
        aRw = emitAVX512 inetRewriteKernel
        aDvm = emitDeltaVMAVX512
    assertTrue "emitAVX512 emits OpenMP SIMD, phased reduceSum, lock-free atomic INet, and 16-wide AVX-512 DeltaVM" $
        "#pragma omp simd" `isInfixOf` aVec
            && "shared_mem[64];" `isInfixOf` aRed
            && "atomic_fetch_add_explicit(&buf_2[0u], 4u" `isInfixOf` aRw
            && "_mm512_i32gather_epi32" `isInfixOf` aDvm
            && "delta_looped_vm_avx512(" `isInfixOf` aDvm
    assertTrue "emitWGSL/CUDA inetLinkDiscoverKernel emit atomicLoad/in-place FWD chase" $
        "atomicLoad(&buf_2[0u])" `isInfixOf` wLk
            && "0xFFFFFFFCu" `isInfixOf` wLk
            && "0xFFFFFFFCu" `isInfixOf` cLk
            && "0xFFFFFFFEu" `isInfixOf` cLk

    -- Pure CPU Lafont reduction verification across all 6 canonical nets.
    let fuel = natFromInt 64
        roFuel = natFromInt 32
        idTree = RTCon (RTBack 2) (RTBack 1)
        church2Tree =
            RTCon
                (RTDup 1 (RTCon (RTBack 2) (RTBack 2)) (RTCon (RTBack 1) (RTBack 1)))
                (RTCon (RTBack 1) (RTBack 2))

        checkNet label net expSteps expInter expRoots = do
            let r = reduceINetCPU fuel net
                gotRoots = readoutAllRoots roFuel (cpuTags r) (cpuPorts r) (fiRootCells net)
            assertTrue
                (label ++ " (steps=" ++ show (natToInt (cpuSupersteps r)) ++ ", inter=" ++ show (natToInt (cpuInteractions r)) ++ ")")
                (natToInt (cpuSupersteps r) == expSteps && natToInt (cpuInteractions r) == expInter && gotRoots == expRoots)

    checkNet "BCI I I -> I" (compileBCIToFlat (TApp TI TI)) 1 1 [idTree]

    -- The absent root at cell 2^20 shares the low 22 bits of root zero's port key.
    let identity = compileBCIToFlat TI
    assertTrue "readout distinguishes an absent root at cell 2^20" $
        readoutAllRoots roFuel (fiTags identity) (fiPorts identity) [0, 1048576] == [idTree, RTBlocked]
    checkNet "BCI B I I I -> I" (compileBCIToFlat (TApp (TApp (TApp TB TI) TI) TI)) 3 5 [idTree]
    checkNet "BCI C (B I I) I I -> I" (compileBCIToFlat (TApp (TApp (TApp TC (TApp (TApp TB TI) TI)) TI) TI)) 4 9 [idTree]
    checkNet "Lafont DUP_0(I) -> (I, I)" netDupOfI 2 2 [idTree, idTree]
    let rEra = reduceINetCPU fuel netEraOfBII
        liveEra = length [t | t <- cpuTags rEra, t >= tagEra && t /= tagFwd]
    assertTrue "Lafont ERA(B I I) erases entire B I I graph" $
        natToInt (cpuSupersteps rEra) == 4
            && natToInt (cpuInteractions rEra) == 6
            && liveEra == 1
            && readoutAllRoots roFuel (cpuTags rEra) (cpuPorts rEra) (fiRootCells netEraOfBII) == [RTEra]
    checkNet "Lafont DUP_0(Church2) -> (Church2, Church2)" netDupOfChurch2 4 8 [church2Tree, church2Tree]

    -- Verify batch packing preserves all roots on a 16-net multi-rule batch.
    let batchSmall = packBatchNets (concat (replicate 4 [compileBCIToFlat (TApp TI TI), netDupOfI, netEraOfBII, netDupOfChurch2]))
        rBatch = reduceINetCPU fuel batchSmall
        gotBatch = readoutAllRoots roFuel (cpuTags rBatch) (cpuPorts rBatch) (fiRootCells batchSmall)
        expBatch = concat (replicate 4 [idTree, idTree, idTree, RTEra, church2Tree, church2Tree])
    assertTrue "packBatchNets 16-net CPU reduction matches all 24 roots" (gotBatch == expBatch)

    -- Verify functional compiler (NUM, OP2, SWI, REF, pairs, SKI) against evalFProg.
    let checkProgNum label prog = do
            expV <- case evalFProg prog of
                VNum v -> pure v
                _ -> do
                    putStrLn ("  FAIL: evalFProg did not return VNum for " ++ label)
                    exitFailure
            let net = compileProgram prog
                r = reduceINetCPU (natFromInt 128) net
                got = readoutAllRoots roFuel (cpuTags r) (cpuPorts r) (fiRootCells net)
            assertTrue
                ( printf
                    "compileProgram %s == %u (steps=%d, inter=%d)"
                    label
                    expV
                    (natToInt (cpuSupersteps r))
                    (natToInt (cpuInteractions r))
                )
                (got == [RTNum expV])

    checkProgNum "arith + let + pair" $
        FProg
            []
            ( FLet
                "x"
                (FOp2 FMul (FNum 7) (FNum 6))
                ( FLetPair
                    "a"
                    "b"
                    (FPair (FOp2 FAdd (FVar "x") (FNum 1)) (FOp2 FXor (FVar "x") (FNum 15)))
                    (FOp2 FAdd (FOp2 FMin (FVar "a") (FVar "b")) (FOp2 FMax (FVar "a") (FVar "b")))
                )
            )

    checkProgNum "recursive treeSum(4, 3)" (mkTreeSumProg 4 3)
    checkProgNum "recursive fib(7)" (mkFibProg 7)
    checkProgNum "bitonicSort(depth=3, N=8, seed=17) sorted+checksum" (mkBitonicCheckProg 3 17)
    -- Verify O(k) optimal DUP sharing on 2^16 = 65,536 compositions of period-5 permutation rot5:
    let rot5E =
            FLam "t"
                $ FLetPair "a" "r1" (FVar "t")
                $ FLetPair "b" "r2" (FVar "r1")
                $ FLetPair "c" "r3" (FVar "r2")
                $ FLetPair "d" "e" (FVar "r3")
                $ FPair (FVar "b") (FPair (FVar "c") (FPair (FVar "d") (FPair (FVar "e") (FVar "a"))))
        buildExp2 0 f inpE = FLetPair "x0" "_r" (FApp f inpE) (FVar "x0")
        buildExp2 i f inpE =
            let nm = "f" ++ show i
             in FLet nm f (buildExp2 (i - 1) (FLam "x" (FApp (FVar nm) (FApp (FVar nm) (FVar "x")))) inpE)
        inp5E = FPair (FNum 100) (FPair (FNum 101) (FPair (FNum 102) (FPair (FNum 103) (FNum 104))))
        church16Net = compileProgram (FProg [] (buildExp2 (16 :: Int) rot5E inp5E))
        church16Res = reduceINetCPU (natFromInt 64) church16Net
        church16Got = readoutAllRoots roFuel (cpuTags church16Res) (cpuPorts church16Res) (fiRootCells church16Net)
    assertTrue
        ( printf
            "Optimal DUP sharing churchExp2(k=16, 2^16=65536 rot5) == 101 in O(k) (steps=%d, inter=%d)"
            (natToInt (cpuSupersteps church16Res))
            (natToInt (cpuInteractions church16Res))
        )
        (church16Got == [RTNum 101] && natToInt (cpuSupersteps church16Res) <= 32 && natToInt (cpuInteractions church16Res) <= 400)
    checkProgNum "MicroHs SKI combinator arithmetic S' (+) (S' (+) (* 3) (+ 5)) (C (-) 2) 11" $
        FProg
            []
            ( lowerComb
                ( CApp
                    ( CApp
                        ( CApp
                            (CApp (CComb CS') (COp2 FAdd))
                            ( CApp
                                (CApp (CApp (CComb CS') (COp2 FAdd)) (CApp (COp2 FMul) (CNum 3)))
                                (CApp (COp2 FAdd) (CNum 5))
                            )
                        )
                        (CApp (CApp (CComb CC) (COp2 FSub)) (CNum 2))
                    )
                    (CNum 11)
                )
            )

    -- Verify CombLoader (both Combinate JSON and MicroHs .comb v8.4) on real verified closures.
    let checkLoaded label eMod obs expV = case eMod of
            Left err -> do
                putStrLn ("  FAIL: parse " ++ label ++ ": " ++ err)
                exitFailure
            Right m -> do
                let prog = obs (combModuleToFProg m)
                    net = compileProgram prog
                    r = reduceINetCPU (natFromInt 1024) net
                    got = readoutAllRoots roFuel (cpuTags r) (cpuPorts r) (fiRootCells net)
                assertTrue
                    ( printf
                        "CombLoader %s == %u (steps=%d, inter=%d)"
                        label
                        expV
                        (natToInt (cpuSupersteps r))
                        (natToInt (cpuInteractions r))
                    )
                    (got == [RTNum expV])

    checkLoaded "JSON DepPlus.tagSuccOne (Scott Bool=False)" (parseCombJson sampleTagSuccOneJson) observeScottBool 0
    checkLoaded ".comb v8.4 DepPlus.tagSuccOne (Scott Bool=False)" (parseCombV84 sampleTagSuccOneComb) observeScottBool 0
    checkLoaded "JSON DepLinkTop.twoViaId (Scott Nat=2)" (parseCombJson sampleTwoViaIdJson) observeScottNat 2
    checkLoaded "JSON DepLinkTop.topAppendHead (Scott Bool=True)" (parseCombJson sampleTopAppendHeadJson) observeScottBool 1
    checkLoaded "JSON DepLinkTop.topEval (Scott Bool=False)" (parseCombJson sampleTopEvalJson) observeScottBool 0
    checkLoaded ".comb v8.4 DepLinkTop.topEval (Scott Bool=False)" (parseCombV84 sampleTopEvalComb) observeScottBool 0

    -- Real proof-carrying Dependent Haskell tree-and-vector pipeline (VerifiedTreeVec.hs):
    -- exported, kernel-checked with 0 assumed / 0 skipped, and lowered without manual edits.
    v4Json <- loadExampleFile "verifiedDepth4.json"
    v4Comb <- loadExampleFile "verifiedDepth4.comb"
    v6Json <- loadExampleFile "verifiedTreeCount6.json"
    v6Comb <- loadExampleFile "verifiedTreeCount6.comb"
    v8Json <- loadExampleFile "verifiedTreeCount8.json"
    v8Comb <- loadExampleFile "verifiedTreeCount8.comb"
    let checkLoadedEval label eMod obs expV = case eMod of
            Left err -> do
                putStrLn ("  FAIL: parse " ++ label ++ ": " ++ err)
                exitFailure
            Right m -> do
                let prog = obs (combModuleToFProg m)
                    net = compileProgram prog
                    ok = case evalFProg prog of
                        VNum v -> v == expV && length (fiTags net) > 0
                        _ -> False
                assertTrue (printf "CombLoader evalFProg+compile %s == %u (initCells=%d)" label expV (length (fiTags net))) ok
    checkLoadedEval "JSON VerifiedTreeVec.verifiedDepth4 (16 leaves + revVec proof)" (parseCombJson v4Json) observeScottNat 4
    checkLoadedEval ".comb v8.4 VerifiedTreeVec.verifiedDepth4 (16 leaves + revVec proof)" (parseCombV84 v4Comb) observeScottNat 4
    checkLoadedEval "JSON VerifiedTreeVec.verifiedTreeCount6 (64 leaves)" (parseCombJson v6Json) observeScottNat 28
    checkLoadedEval ".comb v8.4 VerifiedTreeVec.verifiedTreeCount6 (64 leaves)" (parseCombV84 v6Comb) observeScottNat 28
    checkLoadedEval "JSON VerifiedTreeVec.verifiedTreeCount8 (256 leaves)" (parseCombJson v8Json) observeScottNat 84
    checkLoadedEval ".comb v8.4 VerifiedTreeVec.verifiedTreeCount8 (256 leaves)" (parseCombV84 v8Comb) observeScottNat 84

    v4Sup <- loadExampleFile "verifiedDepth4_superopt.comb"
    v6Sup <- loadExampleFile "verifiedTreeCount6_superopt.comb"
    v8Sup <- loadExampleFile "verifiedTreeCount8_superopt.comb"
    checkLoadedEval ".comb v8.4 --superopt VerifiedTreeVec.verifiedDepth4" (parseCombV84 v4Sup) observeScottNat 4
    checkLoadedEval ".comb v8.4 --superopt VerifiedTreeVec.verifiedTreeCount6" (parseCombV84 v6Sup) observeScottNat 28
    checkLoadedEval ".comb v8.4 --superopt VerifiedTreeVec.verifiedTreeCount8" (parseCombV84 v8Sup) observeScottNat 84

    -- Verify CombLoweringMode: PureCombinators emits zero hardware ALU/scalar cells and empty scalarCode.
    let hasHwAluTag t =
            t == tagNum
                || t == tagOp2
                || t == tagSwi
                || t == tagSc1
                || t == tagSc2
                || (t >= tagOp1Base && t < tagDupBase)
    case parseCombV84 v6Comb >>= combModuleToFProgWith PureCombinators of
        Left err -> do
            putStrLn ("  FAIL: PureCombinators VerifiedTreeVec.verifiedTreeCount6: " ++ err)
            exitFailure
        Right pureProg ->
            let pureNet = compileProgramWith PureCombinators pureProg
             in assertTrue
                    "CombLoweringMode PureCombinators emits 0 hardware ALU/scalar cells and empty scalarCode on VerifiedTreeVec.count6"
                    (not (any hasHwAluTag (fiTags pureNet)) && null (fiScalarCode pureNet))
    let hwSampleMod = LoadedCombModule "main" [("main", LCApp (LCApp (LCPrim "+") (LCInt 19)) (LCInt 23))]
    assertTrue
        "CombLoweringMode PureCombinators rejects hardware integer/primop module"
        (case combModuleToFProgWith PureCombinators hwSampleMod of Left _ -> True; Right _ -> False)
    assertTrue
        "CombLoweringMode HardwarePrimops lowers (+ 19 23) == 42 cleanly"
        ( case combModuleToFProgWith HardwarePrimops hwSampleMod of
            Right p ->
                let n = compileProgram p
                    r = reduceINetCPU (natFromInt 32) n
                    got = readoutAllRoots roFuel (cpuTags r) (cpuPorts r) (fiRootCells n)
                 in any (== tagNum) (fiTags n) && got == [RTNum 42]
            Left _ -> False
        )

    -- Verify linear-tier (CombTier) classification and zero-DUP / zero-ERA guarantees.
    let bciSwapExpr = FLam "p" (FLetPair "a" "b" (FVar "p") (FPair (FVar "b") (FVar "a")))
        bciProg =
            FProg
                [ ("idFn", lowerComb (CComb CI))
                , ("compFn", lowerComb (CComb CB))
                , ("flipFn", lowerComb (CComb CC))
                , ("swapPair", bciSwapExpr)
                ]
                (FApp (FApp (FApp (FRef "flipFn") (FApp (FApp (FRef "compFn") (FRef "idFn")) (FRef "idFn"))) (FRef "idFn")) (FRef "swapPair"))
        bckExpr = lowerComb (CComb CK)
        bciwExpr = lowerComb (CComb CS)
        skiExpr = FApp (lowerComb (CComb CS)) (lowerComb (CComb CK))
        isDupTag t = t >= tagDupBase && t /= tagFwd
        bciNet = compileProgramWith PureCombinators bciProg
        bckNet = compileProgramWith PureCombinators (FProg [] bckExpr)
        bciwNet = compileProgramWith PureCombinators (FProg [] bciwExpr)
    assertTrue
        "CombTier classifies linear BCI program as TierBCI and emits 0 DUP and 0 ERA cells"
        ( classifyProgTier bciProg == TierBCI
            && not (any isDupTag (fiTags bciNet))
            && not (any (== tagEra) (fiTags bciNet))
        )
    assertTrue
        "CombTier classifies affine K as TierBCK and emits 0 DUP cells"
        (classifyExprTier bckExpr == TierBCK && not (any isDupTag (fiTags bckNet)))
    assertTrue
        "CombTier classifies relevant S as TierBCIW and emits 0 ERA cells"
        (classifyExprTier bciwExpr == TierBCIW && not (any (== tagEra) (fiTags bciwNet)))
    assertTrue
        "CombTier classifies unrestricted (S K) as TierSKI"
        (classifyExprTier skiExpr == TierSKI)

    -- Verify single-op immediate OP1 fusion (shrR, shlR, subR, ltR, subL) when unfused (1 op each).
    let op1SingleProg =
            FProg
                [ ("fShr", FLam "x" (FOp2 FShr (FVar "x") (FNum 3)))
                , ("fShl", FLam "x" (FOp2 FShl (FVar "x") (FNum 2)))
                , ("fSubR", FLam "x" (FOp2 FSub (FVar "x") (FNum 5)))
                , ("fLtR", FLam "x" (FOp2 FLt (FVar "x") (FNum 50)))
                , ("fSubL", FLam "x" (FOp2 FSub (FNum 100) (FVar "x")))
                ]
                ( FOp2
                    FAdd
                    (FApp (FRef "fSubL") (FApp (FRef "fSubR") (FApp (FRef "fShl") (FApp (FRef "fShr") (FNum 73)))))
                    (FApp (FRef "fLtR") (FNum 31))
                )
        op1SingleNet = compileProgram op1SingleProg
        op1Count = length (filter (\t -> t >= tagOp1Base && t < tagSc1CBase) (fiTags op1SingleNet))
        op2Count = length (filter (== tagOp2) (fiTags op1SingleNet))
    assertTrue
        "OP1 fusion lowers all 5 single-op immediate ALU ops (shrR/shlR/subR/ltR/subL) and keeps 1 dynamic OP2"
        (op1Count == 5 && op2Count == 1)
    checkProgNum "OP1 fused left+right immediates chain(73)" op1SingleProg

    -- Verify automatic fused register-only scalar supercombinators (SC1, SC2, SC_SEL) + PureCombinators bypass.
    let sc1Prog =
            FProg
                [
                    ( "f"
                    , FLam "x"
                        $ FLet "a" (FOp2 FShr (FVar "x") (FNum 3))
                        $ FLet "b" (FOp2 FShl (FVar "a") (FNum 2))
                        $ FLet "c" (FOp2 FSub (FVar "b") (FNum 5))
                        $ FLet "d" (FOp2 FLt (FVar "c") (FNum 50))
                        $ FOp2 FAdd (FOp2 FSub (FNum 100) (FVar "c")) (FVar "d")
                    )
                ]
                (FApp (FRef "f") (FNum 73))
        sc1Net = compileProgram sc1Prog
        sc1PureNet = compileProgramWith PureCombinators sc1Prog
    assertTrue
        "Scalar supercombinator hoisting fuses 1-arg multi-op body into 1 SC1 cell with non-empty scalarCode"
        (length (filter (== tagSc1) (fiTags sc1Net)) == 1 && not (null (fiScalarCode sc1Net)))
    assertTrue
        "PureCombinators bypasses scalar supercombinator hoisting (0 SC1/SC2 cells, empty scalarCode)"
        (not (any (\t -> t == tagSc1 || t == tagSc2) (fiTags sc1PureNet)) && null (fiScalarCode sc1PureNet))
    checkProgNum "SC1 fused 1-arg scalar supercombinator f(73)" sc1Prog

    let scSelProg =
            FProg
                [
                    ( "colStep"
                    , FLam "n" $
                        FIf
                            (FOp2 FAnd (FVar "n") (FNum 1))
                            (FOp2 FAdd (FOp2 FMul (FVar "n") (FNum 3)) (FNum 1))
                            (FOp2 FShr (FVar "n") (FNum 1))
                    )
                ]
                (FOp2 FAdd (FApp (FRef "colStep") (FNum 27)) (FApp (FRef "colStep") (FNum 40)))
        scSelNet = compileProgram scSelProg
    assertTrue
        "Scalar supercombinator hoisting fuses branchless FIf into SC1 with SC_SEL (0 SWI cells)"
        (length (filter (== tagSc1) (fiTags scSelNet)) == 1 && not (any (== tagSwi) (fiTags scSelNet)))
    checkProgNum "SC1+SC_SEL branchless collatz step (27, 40)" scSelProg

    let sc2Prog =
            FProg
                [
                    ( "mix2"
                    , FLam "a"
                        $ FLam "b"
                        $ FOp2 FXor (FOp2 FAdd (FOp2 FMul (FVar "a") (FNum 3)) (FVar "b")) (FOp2 FShr (FVar "a") (FNum 2))
                    )
                ]
                (FApp (FApp (FRef "mix2") (FNum 97)) (FNum 41))
        sc2Net = compileProgram sc2Prog
    assertTrue
        "Scalar supercombinator hoisting fuses 2-arg multi-op body into 1 SC2 cell"
        (length (filter (== tagSc2) (fiTags sc2Net)) == 1 && not (null (fiScalarCode sc2Net)))
    checkProgNum "SC2 fused 2-arg scalar supercombinator mix2(97, 41)" sc2Prog

    -- Verify certified DeltaLoopedTP (6-layer LoopedTProgram + orthogonal-key DeltaNet RAM) pure core:
    let dvmWgsl = emitWGSL deltaLoopedVMKernel
        dvmCuda = emitCUDA deltaLoopedVMKernel
        dvmWarpCuda = emitDeltaVMWarpCUDA
    assertTrue
        "emitWGSL deltaLoopedVMKernel emits 3-buffer WebGPU 1.0 shader"
        ("fn delta_looped_vm" `isInfixOf` dvmWgsl && "@binding(2)" `isInfixOf` dvmWgsl)
    assertTrue
        "emitCUDA deltaLoopedVMKernel + emitDeltaVMWarpCUDA emit CUDA C kernels"
        ( "delta_looped_vm(" `isInfixOf` dvmCuda
            && "extern \"C\" __global__" `isInfixOf` dvmCuda
            && "delta_looped_vm_warp(" `isInfixOf` dvmWarpCuda
        )

    let checkDvmPure label graph cap ticks initStk expSt expPort expStk = do
            let g = goiGraphSize graph
                dk = minDeltaAlphabet g cap
                w = compileDeltaVMWeights g cap dk
                cw = prepareDeltaVMWeights w
                initVM = MkGoIVMStateFlat VMRun (ggEntryPort graph) initStk
                refEnd = runGoIVMRef (natFromInt ticks) cap graph initVM
                d0 = loadDeltaVMState dk graph initVM
                dT = evalDeltaLoopedTPCompiled (natFromInt ticks) cw d0
                dExtra = evalDeltaLoopedTPCompiled (natFromInt (ticks + 4)) cw d0
                ok =
                    refEnd == MkGoIVMStateFlat expSt expPort expStk
                        && deltaVMStatus dT == expSt
                        && deltaVMPort dT == expPort
                        && readDeltaVMStack g dT == expStk
                        && dExtra == dT
            assertTrue (printf "Pure DeltaLoopedTP %s (g=%u, dk=%u, ticks=%d, +4 stable)" label g dk ticks) ok

    checkDvmPure "netI (R)" goiNetI 3 3 goiProbeIdentityR VMExit 0 [TagConL]
    checkDvmPure "netI (L)" goiNetI 3 3 goiProbeIdentityL VMExit 0 [TagConR]
    checkDvmPure "netII (R)" goiNetII 4 11 goiProbeIdentityR VMExit 0 [TagConL]
    checkDvmPure "netII (L)" goiNetII 4 11 goiProbeIdentityL VMExit 0 [TagConR]
    checkDvmPure "netII (overflow cap=1)" goiNetII 1 2 goiProbeIdentityR VMStuck 3 [TagConR]
    -- All 6 partial-injection clauses of Lafont 5-cell B and C gadgets:
    mapM_
        ( \(lbl, g, ticks, inp, out) ->
            checkDvmPure lbl g 6 ticks inp VMExit 0 out
        )
        [ ("netB clause 1", goiNetB, 6, [TagConR, TagConR, TagConR], [TagConL, TagConR])
        , ("netB clause 2", goiNetB, 6, [TagConL, TagConR], [TagConR, TagConR, TagConR])
        , ("netB clause 3", goiNetB, 6, [TagConL, TagConL], [TagConR, TagConL, TagConR])
        , ("netB clause 4", goiNetB, 6, [TagConR, TagConL, TagConR], [TagConL, TagConL])
        , ("netB clause 5", goiNetB, 7, [TagConR, TagConL, TagConL], [TagConR, TagConR, TagConL])
        , ("netB clause 6", goiNetB, 7, [TagConR, TagConR, TagConL], [TagConR, TagConL, TagConL])
        , ("netC clause 1", goiNetC, 7, [TagConR, TagConR, TagConR], [TagConL, TagConR, TagConR])
        , ("netC clause 2", goiNetC, 7, [TagConL, TagConR, TagConR], [TagConR, TagConR, TagConR])
        , ("netC clause 3", goiNetC, 6, [TagConR, TagConL], [TagConL, TagConR, TagConL])
        , ("netC clause 4", goiNetC, 6, [TagConL, TagConR, TagConL], [TagConR, TagConL])
        , ("netC clause 5", goiNetC, 6, [TagConR, TagConR, TagConL], [TagConL, TagConL])
        , ("netC clause 6", goiNetC, 6, [TagConL, TagConL], [TagConR, TagConR, TagConL])
        ]
    checkDvmPure "netBIII (R, 67 ticks)" goiNetBIII 8 67 goiProbeIdentityR VMExit 0 [TagConL]
    checkDvmPure "netBIII (L, 67 ticks)" goiNetBIII 8 67 goiProbeIdentityL VMExit 0 [TagConR]
    checkDvmPure "netDupEra (DUP-L -> CON(I) -> Exit)" goiNetDupEra 4 5 [TagDupL, TagConR] VMExit 0 [TagDupL, TagConL]
    checkDvmPure "netDupEra (DUP-R -> ERA -> Stuck)" goiNetDupEra 4 2 [TagDupR, TagConR] VMStuck 7 [TagConR]

    -- Non-1D cyclic wiring negative control: period-4 oscillation (1 -> 4 -> 5 -> 2 -> 1).
    let cycDk = minDeltaAlphabet (goiGraphSize goiNetCycle) 3
        cycW = compileDeltaVMWeights (goiGraphSize goiNetCycle) 3 cycDk
        cyc0 = loadDeltaVMState cycDk goiNetCycle (MkGoIVMStateFlat VMRun 1 [TagConL])
        cycStates = [evalDeltaLoopedTPRef (natFromInt k) cycW cyc0 | k <- [0, 1, 2, 3, 4, 8]]
    assertTrue
        "Pure DeltaLoopedTP netCycle non-1D period-4 oscillation (1->4->5->2->1)"
        ( map deltaVMPort cycStates == [1, 4, 5, 2, 1, 1]
            && all (\s -> deltaVMStatus s == VMRun) cycStates
            && (cycStates !! 4) == cyc0
            && (cycStates !! 5) == cyc0
            && (cycStates !! 1) /= cyc0
        )

    -- Lossless FlatINet -> GoIGraphFlat bridge matches Stage-4 nets port-for-port and runs BCI Tower + .ohs!
    assertTrue
        "flatINetToGoIGraph matches goiNetI, goiNetII, goiNetB, goiNetC port-for-port"
        ( bciTermToGoIGraph TI == Right goiNetI
            && bciTermToGoIGraph (TApp TI TI) == Right goiNetII
            && bciTermToGoIGraph TB == Right goiNetB
            && bciTermToGoIGraph TC == Right goiNetC
        )
    case bciTermToGoIGraph bciTermBIII of
        Right gBIII -> checkDvmPure "FlatINet->GoI bciTermBIII" gBIII 8 67 goiProbeIdentityR VMExit 0 [TagConL]
        Left err -> putStrLn ("  FAIL: bciTermBIII: " ++ err) >> exitFailure
    case bciTermToGoIGraph bciTermTower of
        Right gTow -> checkDvmPure "FlatINet->GoI bciTermTower (94 ports, 187 ticks)" gTow 16 187 goiProbeIdentityR VMExit 0 [TagConL]
        Left err -> putStrLn ("  FAIL: bciTermTower: " ++ err) >> exitFailure

    case parseCombJson sampleTwoViaIdJson >>= combModuleToGoIGraph 3 of
        Right gTwo -> do
            let dk = minDeltaAlphabet (goiGraphSize gTwo) 16
                cw = prepareDeltaVMWeights (compileDeltaVMWeights (goiGraphSize gTwo) 16 dk)
                probe k =
                    let d = evalDeltaLoopedTPCompiled (natFromInt 20) cw (loadDeltaVMState dk gTwo (MkGoIVMStateFlat VMRun (ggEntryPort gTwo) (goiProbeScottNatAt k)))
                     in decodeGoIScottNatAt k (deltaVMStatus d) (deltaVMPort d) (readDeltaVMStack (goiGraphSize gTwo) d)
            assertTrue
                "Pure DeltaLoopedTP .ohs DepLinkTop.twoViaId == Scott Nat 2"
                (probe 0 == Just False && probe 1 == Just False && probe 2 == Just True)
        Left err -> putStrLn ("  FAIL: twoViaId GoI: " ++ err) >> exitFailure

    case parseCombV84 sampleTagSuccOneComb >>= combModuleToGoIGraph 2 of
        Right gTag -> checkDvmPure ".ohs DepPlus.tagSuccOne (234 ports, 372 ticks)" gTag 24 372 goiProbeScottBool VMExit 0 [TagConL]
        Left err -> putStrLn ("  FAIL: tagSuccOne GoI: " ++ err) >> exitFailure

    case parseCombJson sampleTopAppendHeadJson >>= combModuleToGoIGraph 2 of
        Right gAppH -> checkDvmPure ".ohs DepLinkTop.topAppendHead (310 ports, 333 ticks)" gAppH 24 333 goiProbeScottBool VMExit 0 [TagConR, TagConL]
        Left err -> putStrLn ("  FAIL: topAppendHead GoI: " ++ err) >> exitFailure

loadExampleFile :: String -> IO String
loadExampleFile name = do
    r1 <- tryIOError (readFile ("examples/" ++ name))
    case r1 of
        Right s -> pure s
        Left _ -> do
            r2 <- tryIOError (readFile ("dependent-gpu/examples/" ++ name))
            case r2 of
                Right s -> pure s
                Left err -> do
                    putStrLn ("  FAIL: could not read example artifact " ++ name ++ ": " ++ show err)
                    exitFailure

sampleTagSuccOneJson :: String
sampleTagSuccOneJson =
    "{\"status\":\"ok\",\"root\":\"DepPlus.tagSuccOne\",\"defs\":[{\"name\":\"DepPlus.tagSucc\",\"body\":{\"app\":[{\"prim\":\"K2\"},{\"app\":[{\"prim\":\"U\"},{\"prim\":\"I\"}]}]}},{\"name\":\"DepPlus.tag\",\"body\":{\"app\":[{\"app\":[{\"prim\":\"C\"},{\"app\":[{\"app\":[{\"prim\":\"P\"},{\"app\":[{\"prim\":\"K\"},{\"app\":[{\"prim\":\"U\"},{\"prim\":\"A\"}]}]}]},{\"app\":[{\"prim\":\"K2\"},{\"app\":[{\"prim\":\"U\"},{\"prim\":\"K\"}]}]}]}]},{\"prim\":\"I\"}]}},{\"name\":\"DepPlus.plus\",\"body\":{\"app\":[{\"prim\":\"Y\"},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"C\"},{\"prim\":\"S\"}]}]},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"B\"},{\"prim\":\"J\"}]}]}]},{\"prim\":\"C\"}]}]}]}},{\"name\":\"DepPlus.tagSuccOne\",\"body\":{\"app\":[{\"app\":[{\"app\":[{\"var\":\"DepPlus.tagSucc\"},{\"prim\":\"K\"}]},{\"app\":[{\"prim\":\"J\"},{\"prim\":\"K\"}]}]},{\"app\":[{\"var\":\"DepPlus.tag\"},{\"app\":[{\"app\":[{\"var\":\"DepPlus.plus\"},{\"app\":[{\"prim\":\"J\"},{\"prim\":\"K\"}]}]},{\"app\":[{\"prim\":\"J\"},{\"prim\":\"K\"}]}]}]}]}}]}"

sampleTagSuccOneComb :: String
sampleTagSuccOneComb =
    unlines
        [ "v8.4"
        , "4"
        , "A K2 U I @@:0 @"
        , "A C P K U A @@@K2 U K @@@@I @:1 @"
        , "A Y B C S @@B B B J @@@C @@@:2 @"
        , "A _0 K @J K @@_1 _2 J K @@J K @@@@:3 @"
        , "_3 @@@@ }"
        ]

sampleTwoViaIdJson :: String
sampleTwoViaIdJson =
    "{\"status\":\"ok\",\"root\":\"DepLinkTop.twoViaId\",\"defs\":[{\"name\":\"DepLinkTop.twoViaId1\",\"body\":{\"app\":[{\"prim\":\"J\"},{\"prim\":\"K\"}]}},{\"name\":\"DepLinkTop.twoViaId\",\"body\":{\"app\":[{\"prim\":\"J\"},{\"var\":\"DepLinkTop.twoViaId1\"}]}}]}"

sampleTopAppendHeadJson :: String
sampleTopAppendHeadJson =
    "{\"status\":\"ok\",\"root\":\"DepLinkTop.topAppendHead\",\"defs\":[{\"name\":\"DepLinkUp.appendV\",\"body\":{\"app\":[{\"prim\":\"Y\"},{\"app\":[{\"prim\":\"Z\"},{\"app\":[{\"prim\":\"Z\"},{\"app\":[{\"prim\":\"Z\"},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"C\"},{\"app\":[{\"app\":[{\"prim\":\"C\"},{\"prim\":\"S'\"}]},{\"prim\":\"K\"}]}]}]},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"prim\":\"Z\"}]},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"prim\":\"Z\"}]},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"B\"},{\"prim\":\"Z\"}]}]}]},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"C'B\"},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"prim\":\"C\"}]},{\"app\":[{\"prim\":\"C\"},{\"app\":[{\"app\":[{\"prim\":\"P\"},{\"prim\":\"I\"}]},{\"prim\":\"I\"}]}]}]}]}]}]},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"prim\":\"C\"}]},{\"app\":[{\"app\":[{\"prim\":\"C\"},{\"app\":[{\"app\":[{\"prim\":\"P\"},{\"prim\":\"I\"}]},{\"prim\":\"I\"}]}]},{\"prim\":\"I\"}]}]}]}]}]}]}]}]}]}]}]}},{\"name\":\"DepLinkTop.topAppendHead\",\"body\":{\"app\":[{\"app\":[{\"app\":[{\"app\":[{\"app\":[{\"app\":[{\"app\":[{\"var\":\"DepLinkUp.appendV\"},{\"prim\":\"I\"}]},{\"prim\":\"I\"}]},{\"prim\":\"I\"}]},{\"app\":[{\"prim\":\"K\"},{\"app\":[{\"app\":[{\"prim\":\"C\"},{\"app\":[{\"app\":[{\"prim\":\"C\"},{\"app\":[{\"app\":[{\"prim\":\"P\"},{\"prim\":\"I\"}]},{\"prim\":\"I\"}]}]},{\"prim\":\"A\"}]}]},{\"app\":[{\"prim\":\"Z\"},{\"app\":[{\"prim\":\"U\"},{\"prim\":\"I\"}]}]}]}]}]},{\"app\":[{\"prim\":\"Z\"},{\"app\":[{\"prim\":\"U\"},{\"prim\":\"I\"}]}]}]},{\"prim\":\"A\"}]},{\"app\":[{\"prim\":\"K2\"},{\"prim\":\"K\"}]}]}}]}"

sampleTopEvalJson :: String
sampleTopEvalJson =
    "{\"status\":\"ok\",\"root\":\"DepLinkTop.topEval\",\"defs\":[{\"name\":\"DepLinkUp.plusZeroR\",\"body\":{\"app\":[{\"prim\":\"Y\"},{\"app\":[{\"app\":[{\"app\":[{\"prim\":\"C'\"},{\"prim\":\"C\"}]},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"P\"},{\"app\":[{\"prim\":\"K\"},{\"app\":[{\"prim\":\"U\"},{\"prim\":\"I\"}]}]}]}]},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"prim\":\"Z\"}]},{\"app\":[{\"prim\":\"R\"},{\"app\":[{\"prim\":\"K\"},{\"app\":[{\"prim\":\"U\"},{\"prim\":\"I\"}]}]}]}]}]}]},{\"prim\":\"I\"}]}]}},{\"name\":\"DepLinkDown.transportPlusZero\",\"body\":{\"app\":[{\"app\":[{\"prim\":\"C'B\"},{\"var\":\"DepLinkUp.plusZeroR\"}]},{\"prim\":\"K\"}]}},{\"name\":\"DepLinkUp.tag\",\"body\":{\"app\":[{\"app\":[{\"prim\":\"C\"},{\"app\":[{\"app\":[{\"prim\":\"P\"},{\"app\":[{\"prim\":\"K\"},{\"app\":[{\"prim\":\"U\"},{\"prim\":\"A\"}]}]}]},{\"app\":[{\"prim\":\"K2\"},{\"app\":[{\"prim\":\"U\"},{\"prim\":\"K\"}]}]}]}]},{\"prim\":\"I\"}]}},{\"name\":\"DepLinkUp.plus\",\"body\":{\"app\":[{\"prim\":\"Y\"},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"C\"},{\"prim\":\"S\"}]}]},{\"app\":[{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"B\"},{\"app\":[{\"prim\":\"B\"},{\"prim\":\"J\"}]}]}]},{\"prim\":\"C\"}]}]}]}},{\"name\":\"DepLinkDown.evalCrossModule\",\"body\":{\"app\":[{\"app\":[{\"app\":[{\"var\":\"DepLinkDown.transportPlusZero\"},{\"app\":[{\"prim\":\"J\"},{\"app\":[{\"prim\":\"J\"},{\"prim\":\"K\"}]}]}]},{\"app\":[{\"var\":\"DepLinkUp.tag\"},{\"app\":[{\"app\":[{\"var\":\"DepLinkUp.plus\"},{\"app\":[{\"prim\":\"J\"},{\"app\":[{\"prim\":\"J\"},{\"prim\":\"K\"}]}]}]},{\"prim\":\"K\"}]}]}]},{\"prim\":\"I\"}]}},{\"name\":\"DepLinkTop.topEval\",\"body\":{\"var\":\"DepLinkDown.evalCrossModule\"}}]}"

sampleTopEvalComb :: String
sampleTopEvalComb =
    unlines
        [ "v8.4"
        , "6"
        , "A Y C' C @B P K U I @@@@B Z @R K U I @@@@@@I @@:0 @"
        , "A C'B _0 @K @:1 @"
        , "A C P K U A @@@K2 U K @@@@I @:2 @"
        , "A Y B C S @@B B B J @@@C @@@:3 @"
        , "A _1 J J K @@@_2 _3 J J K @@@K @@@I @:4 @"
        , "A _4 :5 @"
        , "_5 @@@@@@ }"
        ]

mkTreeSumProg :: Word32 -> Word32 -> FProg
mkTreeSumProg depth seed =
    FProg
        [
            ( "treeSum"
            , FLam "d"
                $ FLam "s"
                $ FSwitch
                    (FVar "d")
                    (FOp2 FXor (FOp2 FAdd (FOp2 FMul (FVar "s") (FNum 1664525)) (FNum 1013904223)) (FOp2 FShr (FVar "s") (FNum 16)))
                    "p"
                    ( FOp2
                        FAdd
                        (FApp (FApp (FRef "treeSum") (FVar "p")) (FOp2 FMul (FVar "s") (FNum 2)))
                        (FApp (FApp (FRef "treeSum") (FVar "p")) (FOp2 FAdd (FOp2 FMul (FVar "s") (FNum 2)) (FNum 1)))
                    )
            )
        ]
        (FApp (FApp (FRef "treeSum") (FNum depth)) (FNum seed))

mkFibProg :: Word32 -> FProg
mkFibProg n =
    FProg
        [
            ( "fib"
            , FLam "n" $
                FSwitch
                    (FVar "n")
                    (FNum 0)
                    "p"
                    ( FSwitch
                        (FVar "p")
                        (FNum 1)
                        "q"
                        ( FOp2
                            FAdd
                            (FApp (FRef "fib") (FOp2 FAdd (FVar "q") (FNum 1)))
                            (FApp (FRef "fib") (FVar "q"))
                        )
                    )
            )
        ]
        (FApp (FRef "fib") (FNum n))

-- | Functional tree Bitonic Sort + sortedness & checksum verifier.
mkBitonicCheckProg :: Word32 -> Word32 -> FProg
mkBitonicCheckProg depth seed =
    FProg
        [
            ( "gen"
            , FLam "d"
                $ FLam "s"
                $ FSwitch
                    (FVar "d")
                    (FOp2 FXor (FOp2 FAdd (FOp2 FMul (FVar "s") (FNum 1664525)) (FNum 1013904223)) (FOp2 FShr (FVar "s") (FNum 16)))
                    "p"
                    ( FPair
                        (FApp (FApp (FRef "gen") (FVar "p")) (FOp2 FMul (FVar "s") (FNum 2)))
                        (FApp (FApp (FRef "gen") (FVar "p")) (FOp2 FAdd (FOp2 FMul (FVar "s") (FNum 2)) (FNum 1)))
                    )
            )
        ,
            ( "swap"
            , FLam "dir"
                $ FLam "a"
                $ FLam "b"
                $ FIf
                    (FVar "dir")
                    (FPair (FOp2 FMax (FVar "a") (FVar "b")) (FOp2 FMin (FVar "a") (FVar "b")))
                    (FPair (FOp2 FMin (FVar "a") (FVar "b")) (FOp2 FMax (FVar "a") (FVar "b")))
            )
        ,
            ( "warp"
            , FLam "dir"
                $ FLam "d"
                $ FLam "a"
                $ FLam "b"
                $ FSwitch
                    (FVar "d")
                    (FApp (FApp (FApp (FRef "swap") (FVar "dir")) (FVar "a")) (FVar "b"))
                    "p"
                    ( FLetPair "a0" "a1" (FVar "a")
                        $ FLetPair "b0" "b1" (FVar "b")
                        $ FLetPair "l0" "r0" (FApp (FApp (FApp (FApp (FRef "warp") (FVar "dir")) (FVar "p")) (FVar "a0")) (FVar "b0"))
                        $ FLetPair "l1" "r1" (FApp (FApp (FApp (FApp (FRef "warp") (FVar "dir")) (FVar "p")) (FVar "a1")) (FVar "b1"))
                        $ FPair (FPair (FVar "l0") (FVar "l1")) (FPair (FVar "r0") (FVar "r1"))
                    )
            )
        ,
            ( "flow"
            , FLam "dir"
                $ FLam "d"
                $ FLam "t"
                $ FSwitch
                    (FVar "d")
                    (FVar "t")
                    "p"
                    ( FLetPair "a" "b" (FVar "t")
                        $ FLetPair "l" "r" (FApp (FApp (FApp (FApp (FRef "warp") (FVar "dir")) (FVar "p")) (FVar "a")) (FVar "b"))
                        $ FPair
                            (FApp (FApp (FApp (FRef "flow") (FVar "dir")) (FVar "p")) (FVar "l"))
                            (FApp (FApp (FApp (FRef "flow") (FVar "dir")) (FVar "p")) (FVar "r"))
                    )
            )
        ,
            ( "sort"
            , FLam "dir"
                $ FLam "d"
                $ FLam "t"
                $ FSwitch
                    (FVar "d")
                    (FVar "t")
                    "p"
                    ( FLetPair "a" "b" (FVar "t") $
                        FApp
                            (FApp (FApp (FRef "flow") (FVar "dir")) (FOp2 FAdd (FVar "p") (FNum 1)))
                            ( FPair
                                (FApp (FApp (FApp (FRef "sort") (FVar "dir")) (FVar "p")) (FVar "a"))
                                (FApp (FApp (FApp (FRef "sort") (FOp2 FSub (FNum 1) (FVar "dir"))) (FVar "p")) (FVar "b"))
                            )
                    )
            )
        , -- Verify tree is monotonically non-decreasing: returns ((minVal, maxVal), (okBit, sum))

            ( "verify"
            , FLam "d"
                $ FLam "t"
                $ FSwitch
                    (FVar "d")
                    (FPair (FPair (FVar "t") (FVar "t")) (FPair (FNum 1) (FVar "t")))
                    "p"
                    ( FLetPair "a" "b" (FVar "t")
                        $ FLetPair "mmL" "osL" (FApp (FApp (FRef "verify") (FVar "p")) (FVar "a"))
                        $ FLetPair "mmR" "osR" (FApp (FApp (FRef "verify") (FVar "p")) (FVar "b"))
                        $ FLetPair "minL" "maxL" (FVar "mmL")
                        $ FLetPair "minR" "maxR" (FVar "mmR")
                        $ FLetPair "okL" "sumL" (FVar "osL")
                        $ FLetPair "okR" "sumR" (FVar "osR")
                        $ let ordered = FOp2 FEq (FOp2 FLt (FVar "minR") (FVar "maxL")) (FNum 0)
                              okBoth = FOp2 FAnd (FOp2 FAnd (FVar "okL") (FVar "okR")) ordered
                           in FPair (FPair (FVar "minL") (FVar "maxR")) (FPair okBoth (FOp2 FAdd (FVar "sumL") (FVar "sumR")))
                    )
            )
        ]
        ( FLet "sorted" (FApp (FApp (FApp (FRef "sort") (FNum 0)) (FNum depth)) (FApp (FApp (FRef "gen") (FNum depth)) (FNum seed)))
            $ FLetPair "_mm" "os" (FApp (FApp (FRef "verify") (FNum depth)) (FVar "sorted"))
            $ FLetPair "ok" "sm" (FVar "os")
            $ FOp2 FAdd (FOp2 FMul (FVar "ok") (FNum 1)) (FOp2 FShl (FVar "sm") (FNum 1))
        )

testNativeBackend :: Backend -> IO ()
testNativeBackend backend = withGpuCtx backend $ \ctx adapterInfo -> do
    printf "=== Live Native GPU Checks (%s | %s) ===\n" (show backend) adapterInfo

    let n64K = 65536 :: Int
        xs = [fromIntegral (i `mod` 1024) * 0.25 :: Float | i <- [0 .. n64K - 1]]
        ys = [fromIntegral ((i * 3) `mod` 1024) * 0.5 :: Float | i <- [0 .. n64K - 1]]
        dx = dVecFromList xs :: DVec Len64K Float
        dy = dVecFromList ys :: DVec Len64K Float

    (dAdd, addMs) <- runVecAdd ctx dx dy
    let addErr = maxAbsErr (dVecToList dAdd) (zipWith (+) xs ys)
    assertTrue (printf "vecAddKernel (n=%d, warm=%.3f ms, maxErr=%.1e)" n64K addMs addErr) (addErr < 1.0e-5)

    (dSax, saxMs) <- runSaxpy ctx dx dy
    let saxErr = maxAbsErr (dVecToList dSax) (zipWith (\x y -> 2.5 * x + y) xs ys)
    assertTrue (printf "saxpyKernel (n=%d, warm=%.3f ms, maxErr=%.1e)" n64K saxMs saxErr) (saxErr < 1.0e-4)

    let rXs = [fromIntegral ((i `mod` 16) + 1) :: Float | i <- [0 .. n64K - 1]]
    (partials, redMs) <- runReduceSum ctx (dVecFromList rXs :: DVec Len64K Float)
    let gpuSum = sum partials
        expSum = sum rXs
    assertTrue (printf "reduceSumKernel (n=%d, warm=%.3f ms, sum=%.1f)" n64K redMs gpuSum) (abs (gpuSum - expSum) < 1.0e-3)

    let u32s = [fromIntegral ((i * 5 + 3) .&. 7) :: Word32 | i <- [0 .. n64K - 1]]
    (bins, atmMs) <- runAtomicCount ctx (dVecFromList u32s :: DVec Len64K Word32)
    assertTrue (printf "atomicCountKernel (n=%d, warm=%.3f ms)" n64K atmMs) (bins == replicate 8 (fromIntegral (n64K `div` 8)))

    -- Live multi-rule Lafont parity on a 4,096-net parallel batch (1,024 x 4 templates).
    let fuel = natFromInt 64
        roFuel = natFromInt 32
        templates =
            [ compileBCIToFlat (TApp (TApp (TApp TB TI) TI) TI)
            , compileBCIToFlat (TApp (TApp (TApp TC (TApp (TApp TB TI) TI)) TI) TI)
            , netDupOfI
            , netDupOfChurch2
            ]
        expPerTmpl =
            [ let c = reduceINetCPU fuel t
               in readoutAllRoots roFuel (cpuTags c) (cpuPorts c) (fiRootCells t)
            | t <- templates
            ]
        perKind = 1024 :: Int
        batchNet = packBatchNets (concat [replicate perKind t | t <- templates])
        expRoots = concat [concat (replicate perKind r) | r <- expPerTmpl]
    gpuRes <- runINetGPU ctx batchNet 262144 64
    let gotRoots = readoutAllRoots roFuel (irTags gpuRes) (irPorts gpuRes) (fiRootCells batchNet)
        mismatches = length [() | (a, b) <- zip gotRoots expRoots, a /= b]
        mips = (fromIntegral (irInteractions gpuRes) / 1.0e6) / (irReduceMs gpuRes / 1000.0)
    assertTrue
        ( printf
            "Lafont 4,096-net batch (steps=%d, inter=%d, gpu=%.3f ms, %.2f M inter/s, mismatches=%d/%d)"
            (irSupersteps gpuRes)
            (irInteractions gpuRes)
            (irReduceMs gpuRes)
            mips
            mismatches
            (length expRoots)
        )
        (mismatches == 0)

    -- Verify compiled functional programs live on GPU via reusable INetProg!
    withINetProg ctx $ \prog compileMs -> do
        printf "  Compiled reusable INetProg in %.2f ms\n" compileMs
        let checkGpuProg label progSpec maxCells maxSteps = do
                expV <- case evalFProg progSpec of
                    VNum v -> pure v
                    _ -> do
                        putStrLn ("  FAIL: evalFProg did not return VNum for " ++ label)
                        exitFailure
                let net = compileProgram progSpec
                r <- execINetRoots prog net maxCells maxCells maxSteps
                let ok = irrRootTags r == [tagNum] && irrRootVals r == [expV]
                assertTrue
                    ( printf
                        "GPU %s == %u (steps=%d, inter=%d, cells=%d, gpu=%.3f ms, e2e=%.3f ms)"
                        label
                        expV
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        (irrGpuMs r)
                        (irrE2EMs r)
                    )
                    ok
        checkGpuProg "treeSum(10, 42)" (mkTreeSumProg 10 42) 262144 256
        checkGpuProg "fib(10)" (mkFibProg 10) 65536 256
        checkGpuProg "bitonicSort(depth=6, N=64, seed=99)" (mkBitonicCheckProg 6 99) 524288 512
        checkGpuProg
            "SC1+SC_SEL+SC2 fused scalar parity"
            ( FProg
                [
                    ( "colStep"
                    , FLam "n" $
                        FIf
                            (FOp2 FAnd (FVar "n") (FNum 1))
                            (FOp2 FAdd (FOp2 FMul (FVar "n") (FNum 3)) (FNum 1))
                            (FOp2 FShr (FVar "n") (FNum 1))
                    )
                ,
                    ( "mix2"
                    , FLam "a"
                        $ FLam "b"
                        $ FOp2 FXor (FOp2 FAdd (FOp2 FMul (FVar "a") (FNum 3)) (FVar "b")) (FOp2 FShr (FVar "a") (FNum 2))
                    )
                ]
                (FApp (FApp (FRef "mix2") (FApp (FRef "colStep") (FNum 27))) (FApp (FRef "colStep") (FNum 40)))
            )
            16384
            64

        -- Execute real verified Combinate JSON and MicroHs .comb v8.4 closures live on GPU!
        let checkGpuLoaded label eMod obs expV = case eMod of
                Left err -> do
                    putStrLn ("  FAIL: parse " ++ label ++ ": " ++ err)
                    exitFailure
                Right m -> do
                    let net = compileProgram (obs (combModuleToFProg m))
                    r <- execINetRoots prog net 65536 65536 512
                    let ok = irrRootTags r == [tagNum] && irrRootVals r == [expV]
                    assertTrue
                        ( printf
                            "GPU CombLoader %s == %u (steps=%d, inter=%d, cells=%d, gpu=%.3f ms)"
                            label
                            expV
                            (irrSupersteps r)
                            (irrInteractions r)
                            (irrFinalCells r)
                            (irrGpuMs r)
                        )
                        ok
        checkGpuLoaded "JSON DepPlus.tagSuccOne" (parseCombJson sampleTagSuccOneJson) observeScottBool 0
        checkGpuLoaded ".comb v8.4 DepPlus.tagSuccOne" (parseCombV84 sampleTagSuccOneComb) observeScottBool 0
        checkGpuLoaded "JSON DepLinkTop.twoViaId" (parseCombJson sampleTwoViaIdJson) observeScottNat 2
        checkGpuLoaded "JSON DepLinkTop.topAppendHead" (parseCombJson sampleTopAppendHeadJson) observeScottBool 1
        checkGpuLoaded "JSON DepLinkTop.topEval" (parseCombJson sampleTopEvalJson) observeScottBool 0
        checkGpuLoaded ".comb v8.4 DepLinkTop.topEval" (parseCombV84 sampleTopEvalComb) observeScottBool 0

        -- Proof-carrying VerifiedTreeVec.hs artifacts (unmodified lowered outputs) live on GPU:
        v4Json <- loadExampleFile "verifiedDepth4.json"
        v4Comb <- loadExampleFile "verifiedDepth4.comb"
        v6Json <- loadExampleFile "verifiedTreeCount6.json"
        v6Comb <- loadExampleFile "verifiedTreeCount6.comb"
        v8Json <- loadExampleFile "verifiedTreeCount8.json"
        v8Comb <- loadExampleFile "verifiedTreeCount8.comb"
        v4Sup <- loadExampleFile "verifiedDepth4_superopt.comb"
        v6Sup <- loadExampleFile "verifiedTreeCount6_superopt.comb"
        v8Sup <- loadExampleFile "verifiedTreeCount8_superopt.comb"
        let checkGpuLoadedBig label eMod obs expV maxCells maxSteps = case eMod of
                Left err -> do
                    putStrLn ("  FAIL: parse " ++ label ++ ": " ++ err)
                    exitFailure
                Right m -> do
                    let net = compileProgram (obs (combModuleToFProg m))
                    r <- execINetRoots prog net maxCells maxCells maxSteps
                    let ok = irrRootTags r == [tagNum] && irrRootVals r == [expV]
                    assertTrue
                        ( printf
                            "GPU CombLoader %s == %u (steps=%d, inter=%d, cells=%d, gpu=%.3f ms)"
                            label
                            expV
                            (irrSupersteps r)
                            (irrInteractions r)
                            (irrFinalCells r)
                            (irrGpuMs r)
                        )
                        ok
        checkGpuLoadedBig "JSON VerifiedTreeVec.verifiedDepth4" (parseCombJson v4Json) observeScottNat 4 262144 4096
        checkGpuLoadedBig ".comb v8.4 VerifiedTreeVec.verifiedDepth4" (parseCombV84 v4Comb) observeScottNat 4 262144 4096
        checkGpuLoadedBig "JSON VerifiedTreeVec.verifiedTreeCount6" (parseCombJson v6Json) observeScottNat 28 262144 2048
        checkGpuLoadedBig ".comb v8.4 VerifiedTreeVec.verifiedTreeCount6" (parseCombV84 v6Comb) observeScottNat 28 262144 2048
        checkGpuLoadedBig "JSON VerifiedTreeVec.verifiedTreeCount8" (parseCombJson v8Json) observeScottNat 84 1048576 4096
        checkGpuLoadedBig ".comb v8.4 VerifiedTreeVec.verifiedTreeCount8" (parseCombV84 v8Comb) observeScottNat 84 1048576 4096
        checkGpuLoadedBig ".comb v8.4 --superopt VerifiedTreeVec.verifiedDepth4" (parseCombV84 v4Sup) observeScottNat 4 262144 4096
        checkGpuLoadedBig ".comb v8.4 --superopt VerifiedTreeVec.verifiedTreeCount6" (parseCombV84 v6Sup) observeScottNat 28 262144 2048
        checkGpuLoadedBig ".comb v8.4 --superopt VerifiedTreeVec.verifiedTreeCount8" (parseCombV84 v8Sup) observeScottNat 84 1048576 4096

        -- Parallel 16-copy GPU batch of verifiedTreeCount6 (1,024 leaves, 1.31M interactions in parallel!).
        case parseCombV84 v6Comb of
            Left err -> do
                putStrLn ("  FAIL: parse batch verifiedTreeCount6: " ++ err)
                exitFailure
            Right m6 -> do
                let FProg defs mainE = observeScottNat (combModuleToFProg m6)
                    batch16 = compileBatchPrograms defs (replicate 16 mainE)
                rb <- execINetRoots prog batch16 3145728 3145728 2048
                let okB =
                        length (irrRootVals rb) == 16
                            && all (== tagNum) (irrRootTags rb)
                            && all (== 28) (irrRootVals rb)
                    mipsB = (fromIntegral (irrInteractions rb) / 1.0e6) / max 1.0e-6 (irrGpuMs rb / 1000.0)
                assertTrue
                    ( printf
                        "GPU VerifiedTreeVec 16x verifiedTreeCount6 batch == 28 (steps=%d, inter=%d, cells=%d, gpu=%.3f ms, %.2f M inter/s)"
                        (irrSupersteps rb)
                        (irrInteractions rb)
                        (irrFinalCells rb)
                        (irrGpuMs rb)
                        mipsB
                    )
                    okB

    -- Live GPU DeltaLoopedTP (6-layer LoopedTProgram + orthogonal-key DeltaNet RAM) parity & halting stability:
    withDeltaVMProg ctx $ \dvmProg compileMs -> do
        printf "  Compiled reusable DeltaVMProg in %.2f ms\n" compileMs
        let checkGpuDvmBatch label graph cap ticks stks checkExtra = do
                let g = goiGraphSize graph
                    dk = minDeltaAlphabet g cap
                    w = compileDeltaVMWeights g cap dk
                    cw = prepareDeltaVMWeights w
                    inits = [loadDeltaVMState dk graph (MkGoIVMStateFlat VMRun (ggEntryPort graph) s) | s <- stks]
                    refs = [evalDeltaLoopedTPCompiled (natFromInt ticks) cw d0 | d0 <- inits]
                res <- execDeltaVMBatch dvmProg w (fromIntegral ticks) inits
                let exactParity = dvrStates res == refs
                stableOk <-
                    if checkExtra
                        then do
                            resEx <- execDeltaVMBatch dvmProg w (fromIntegral (ticks + 4)) inits
                            pure (dvrStates resEx == dvrStates res)
                        else pure True
                assertTrue
                    ( printf
                        "GPU DeltaLoopedTP %-34s (B=%3d, g=%3u, dk=%3u, T=%4d, gpu=%6.3f ms, e2e=%6.3f ms, exact=%s, +4stable=%s)"
                        label
                        (length stks)
                        g
                        dk
                        ticks
                        (dvrGpuMs res)
                        (dvrE2EMs res)
                        (show exactParity)
                        (show stableOk)
                    )
                    (exactParity && stableOk)

        checkGpuDvmBatch "netI (R+L)" goiNetI 3 3 [goiProbeIdentityR, goiProbeIdentityL] True
        checkGpuDvmBatch "netII (R+L)" goiNetII 4 11 [goiProbeIdentityR, goiProbeIdentityL] True
        checkGpuDvmBatch "netII (overflow cap=1)" goiNetII 1 2 [goiProbeIdentityR] True
        checkGpuDvmBatch
            "netB (all 6 clauses)"
            goiNetB
            6
            7
            [ [TagConR, TagConR, TagConR]
            , [TagConL, TagConR]
            , [TagConL, TagConL]
            , [TagConR, TagConL, TagConR]
            , [TagConR, TagConL, TagConL]
            , [TagConR, TagConR, TagConL]
            ]
            True
        checkGpuDvmBatch
            "netC (all 6 clauses)"
            goiNetC
            6
            7
            [ [TagConR, TagConR, TagConR]
            , [TagConL, TagConR, TagConR]
            , [TagConR, TagConL]
            , [TagConL, TagConR, TagConL]
            , [TagConR, TagConR, TagConL]
            , [TagConL, TagConL]
            ]
            True
        checkGpuDvmBatch
            "netBIII (128x R+L batch)"
            goiNetBIII
            8
            67
            (take 128 (cycle [goiProbeIdentityR, goiProbeIdentityL]))
            True
        checkGpuDvmBatch "netDupEra (L=Exit, R=Stuck)" goiNetDupEra 4 5 [[TagDupL, TagConR], [TagDupR, TagConR]] True
        -- Cyclic non-1D negative control: ticks 0,1,2,3,4,8 on GPU!
        let cycDk = minDeltaAlphabet (goiGraphSize goiNetCycle) 3
            cycW = compileDeltaVMWeights (goiGraphSize goiNetCycle) 3 cycDk
            cyc0 = loadDeltaVMState cycDk goiNetCycle (MkGoIVMStateFlat VMRun 1 [TagConL])
        cycGpu <-
            mapM
                ( \t -> do
                    r <- execDeltaVMBatch dvmProg cycW t [cyc0]
                    case dvrStates r of
                        (s : _) -> pure s
                        [] -> error "empty DeltaVM result for netCycle"
                )
                [0, 1, 2, 3, 4, 8]
        assertTrue
            "GPU DeltaLoopedTP netCycle non-1D period-4 oscillation (1->4->5->2->1)"
            ( map deltaVMPort cycGpu == [1, 4, 5, 2, 1, 1]
                && all (\s -> deltaVMStatus s == VMRun) cycGpu
                && (cycGpu !! 4) == cyc0
                && (cycGpu !! 5) == cyc0
            )
        case bciTermToGoIGraph bciTermTower of
            Right gTow ->
                checkGpuDvmBatch
                    "BCI Tower (64x, 94p, 187T)"
                    gTow
                    16
                    187
                    (take 64 (cycle [goiProbeIdentityR, goiProbeIdentityL]))
                    True
            Left err -> putStrLn ("  FAIL: GPU bciTermTower: " ++ err) >> exitFailure

        -- Real verified .ohs closures on GPU DeltaLoopedTP (verified against BOTH Haskell ref AND INet GPU!):
        case parseCombJson sampleTwoViaIdJson >>= combModuleToGoIGraph 3 of
            Right gTwo -> do
                let g = goiGraphSize gTwo
                    dk = minDeltaAlphabet g 16
                    w = compileDeltaVMWeights g 16 dk
                    inits = [loadDeltaVMState dk gTwo (MkGoIVMStateFlat VMRun (ggEntryPort gTwo) (goiProbeScottNatAt k)) | k <- [0, 1, 2]]
                rTwo <- execDeltaVMBatch dvmProg w 20 inits
                let decs = [decodeGoIScottNatAt k (deltaVMStatus s) (deltaVMPort s) (readDeltaVMStack g s) | (k, s) <- zip [0, 1, 2] (dvrStates rTwo)]
                assertTrue
                    (printf "GPU DeltaLoopedTP .ohs DepLinkTop.twoViaId == 2 (3-probe batch, gpu=%.3f ms)" (dvrGpuMs rTwo))
                    (decs == [Just False, Just False, Just True])
            Left err -> putStrLn ("  FAIL: GPU twoViaId: " ++ err) >> exitFailure

        let checkGpuOhsBool label eMod unroll cap ticks expBool = case eMod >>= combModuleToUnreducedFlatINet unroll of
                Left err -> putStrLn ("  FAIL: " ++ label ++ ": " ++ err) >> exitFailure
                Right pureNet -> case flatINetToGoIGraph pureNet of
                    Left err2 -> putStrLn ("  FAIL: " ++ label ++ " GoI: " ++ err2) >> exitFailure
                    Right gGraph -> do
                        let g = goiGraphSize gGraph
                            dk = minDeltaAlphabet g cap
                            w = compileDeltaVMWeights g cap dk
                            d0 = loadDeltaVMState dk gGraph (MkGoIVMStateFlat VMRun (ggEntryPort gGraph) goiProbeScottBool)
                        rGpu <- execDeltaVMBatch dvmProg w (fromIntegral ticks) [d0]
                        rEx <- execDeltaVMBatch dvmProg w (fromIntegral (ticks + 4)) [d0]
                        stEnd <- case dvrStates rGpu of
                            (s : _) -> pure s
                            [] -> error ("empty DeltaVM result for " ++ label)
                        let gotBool = decodeGoIScottBool (deltaVMStatus stEnd) (deltaVMPort stEnd) (readDeltaVMStack g stEnd)
                            refVM = runGoIVMRef (natFromInt ticks) cap gGraph (MkGoIVMStateFlat VMRun (ggEntryPort gGraph) goiProbeScottBool)
                            refBool = decodeGoIScottBool (gvsStatus refVM) (gvsPort refVM) (gvsStack refVM)
                            ok = gotBool == Just expBool && refBool == Just expBool && dvrStates rEx == dvrStates rGpu
                        assertTrue
                            ( printf
                                "GPU DeltaLoopedTP .ohs %-22s == %s (g=%3u, dk=%3u, T=%4d, gpu=%6.3f ms, +4stable)"
                                label
                                (show expBool)
                                g
                                dk
                                ticks
                                (dvrGpuMs rGpu)
                            )
                            ok

        checkGpuOhsBool "DepPlus.tagSuccOne" (parseCombV84 sampleTagSuccOneComb) 2 24 372 False
        checkGpuOhsBool "DepLinkTop.topAppendHead" (parseCombJson sampleTopAppendHeadJson) 2 24 333 True
        checkGpuOhsBool "DepLinkTop.topEval" (parseCombV84 sampleTopEvalComb) 3 48 4200 False

        -- Live GPU Hybrid neural-symbolic heterogeneous padded DeltaLoopedTP batch parity
        let hybCircsG =
                [ MkCircuit False [GateNot, GateXor True, GateOr False, GateAnd True, GateXor False]
                , MkCircuit True [GateXor True, GateNot, GateAnd True, GateId, GateXor True]
                , MkCircuit True [GateAnd False, GateOr True, GateXor True, GateNot]
                , MkCircuit False [GateId, GateOr False, GateXor True, GateXor True, GateNot]
                ]
            hybGG = 180 :: Word32
            hybCapG = 24 :: Word32
            hybDkG = minDeltaAlphabet hybGG hybCapG
            hybWG = compileDeltaVMWeights hybGG hybCapG hybDkG
            hybStatesG = map (\c -> case circuitToDeltaVMState (natFromInt (fromIntegral hybGG)) hybDkG c of Right s -> s; Left e -> error e) hybCircsG
        rHybGpu <- execDeltaVMBatch dvmProg hybWG 360 hybStatesG
        let hybDecGpu = map (decodeHybridDeltaVM hybGG) (dvrStates rHybGpu)
            hybExpGpu = map (Just . evalCircuitHs) hybCircsG
        assertTrue
            (printf "GPU DeltaLoopedTP Hybrid 4-circuit heterogeneous padded batch (g=%u, dk=%u, gpu=%.3f ms)" hybGG hybDkG (dvrGpuMs rHybGpu))
            (hybDecGpu == hybExpGpu)

    -- Live HOAS Data.GPU.GoI parity across INet (Primops & Pure) + DeltaVM on this backend:
    let goiB = case backend of
            BackendCUDA -> CUDA
            BackendAVX512 -> AVX512
            BackendWGSL -> WebGPU
    testGoIHOAS ("Live " ++ show goiB) goiB

testGoIHOAS :: String -> GoIBackend -> IO ()
testGoIHOAS label bk = do
    let cfgINet = defaultGoIConfig{goiBackend = bk, goiEngine = INet, goiMode = Primops, goiSuperopt = True}
        cfgPure = defaultGoIConfig{goiBackend = bk, goiEngine = INet, goiMode = Pure, goiSuperopt = True}
        cfgDvm = defaultGoIConfig{goiBackend = bk, goiEngine = DeltaVM, goiMode = Pure, goiSuperopt = True, goiDeltaCap = 24, goiDeltaTicks = 512}
        polyFn :: GoIExpr Word32 -> GoIExpr Word32
        polyFn x = letShare (gAdd (gMul x (gWord32 3)) (gWord32 5)) (\y -> gAdd (gMul y y) x)
        polyHs :: Word32 -> Word32
        polyHs x = let y = x * 3 + 5 in y * y + x
        intFn :: GoIExpr Int -> GoIExpr Int
        intFn x = gAddI (gMulI x (gInt (-3))) (gInt 10)
        rot5GoI ::
            GoIExpr
                ( (Word32, (Word32, (Word32, (Word32, Word32)))) ->
                  (Word32, (Word32, (Word32, (Word32, Word32))))
                )
        rot5GoI =
            gLam $ \t ->
                gLetPair t $ \a r1 ->
                    gLetPair r1 $ \b r2 ->
                        gLetPair r2 $ \c r3 ->
                            gLetPair r3 $ \d e ->
                                gPair b (gPair c (gPair d (gPair e a)))
        churchExp16 :: GoIExpr Word32 -> GoIExpr Word32
        churchExp16 s =
            let tup = gPair s (gPair (gAdd s (gWord32 1)) (gPair (gAdd s (gWord32 2)) (gPair (gAdd s (gWord32 3)) (gAdd s (gWord32 4)))))
             in gLetPair (gApp (gIterExp2 (natFromInt 16) rot5GoI) tup) (\x0 _ -> x0)
        fibGoI :: GoIExpr Word32 -> GoIExpr Word32
        fibGoI =
            gApp
                ( gRec
                    ( \rec n ->
                        gIf0
                            (gLt n (gWord32 2))
                            n
                            (gAdd (gApp rec (gSub n (gWord32 1))) (gApp rec (gSub n (gWord32 2))))
                    )
                )
        listSumGoI :: GoIExpr [Word32] -> GoIExpr Word32
        listSumGoI = gListFold (gLam (\a -> gLam (\b -> gAdd a b))) (gWord32 0)
        treeSumGoI :: GoIExpr (GoITree Word32) -> GoIExpr Word32
        treeSumGoI = gTreeFold (gLam (\x -> gMul x (gWord32 2))) (gLam (\l -> gLam (\r -> gAdd l r)))
        natAdd3GoI :: GoIExpr Nat -> GoIExpr Nat
        natAdd3GoI n = gAddNat n (gNat (natFromInt 3))
        natMul2GoI :: GoIExpr Nat -> GoIExpr Nat
        natMul2GoI n = gMulNat (gNat (natFromInt 2)) n
        boolFlipAnd :: GoIExpr Bool -> GoIExpr Bool
        boolFlipAnd b = gAndB (gNot b) (gBool True)

    -- 1. Primops INet session: Word32 batch, Int signed, optimal DUP sharing, recursion, list/tree fold, pair output
    withGoISession cfgINet $ \sess -> do
        ysW <- runGoISessionBatch sess polyFn [0, 1, 7, 42, 1000]
        assertTrue (label ++ " GoI HOAS Word32 batch + superopt matches Haskell") (ysW == map polyHs [0, 1, 7, 42, 1000])
        ysI <- runGoISessionBatch sess intFn [-5, 0, 4, 10]
        assertTrue (label ++ " GoI HOAS signed Int batch matches Haskell") (ysI == [25, 10, -2, -20])
        chRes <- runGoISessionBatch sess churchExp16 [100, 200, 300]
        -- 2^16 mod 5 == 1, so each tuple shifts left by 1 -> s + 1
        assertTrue (label ++ " GoI HOAS optimal DUP gIterExp2(16, rot5) == s + 1") (chRes == [101, 201, 301])
        fibRes <- runGoISessionBatch sess fibGoI [0, 1, 5, 7, 10]
        assertTrue (label ++ " GoI HOAS recursive gRec fib == [0,1,5,13,55]") (fibRes == [0, 1, 5, 13, 55])
        lsRes <- runGoISession sess listSumGoI [10, 20, 30, 40]
        assertTrue (label ++ " GoI HOAS Scott list gListFold sum == 100") (lsRes == 100)
        let sampleTree = GNode (GNode (GLeaf 3) (GLeaf 5)) (GLeaf 7)
        trRes <- runGoISession sess treeSumGoI sampleTree
        assertTrue (label ++ " GoI HOAS Scott tree gTreeFold == 30") (trRes == 30)
        pairRes <- runGoISession sess (\x -> gPair (gAdd x (gWord32 1)) (gBool True)) (41 :: Word32)
        assertTrue (label ++ " GoI HOAS structured Pair (Word32, Bool) == (42, True)") (pairRes == (42, True))
        bPrim <- runGoISessionBatch sess boolFlipAnd [True, False]
        assertTrue (label ++ " GoI HOAS Primops Bool batch == [False, True]") (bPrim == [False, True])
        nPrim <- runGoISessionBatch sess natAdd3GoI [natFromInt 0, natFromInt 2, natFromInt 4]
        assertTrue
            (label ++ " GoI HOAS Primops Nat gAddNat batch == [3, 5, 7]")
            (nPrim == [natFromInt 3, natFromInt 5, natFromInt 7])
        hetS <- runGoISessionPrograms sess [gAdd (gWord32 10) (gWord32 5), fibGoI (gWord32 6)]
        assertTrue (label ++ " GoI HOAS runGoISessionPrograms == [15, 8]") (hetS == [15, 8])
        let k16 = natFromInt 16
            tcQs =
                [ mkExpConvQuery k16 42
                , mkTamperedExpConvQuery k16 42 False
                , mkTamperedExpConvQuery k16 42 True
                ]
        tcConvRes <- runGoISessionPrograms sess (map convQueryToGoI tcQs)
        assertTrue (label ++ " GoI Typecheck optimal-sharing conv k=16 == [True, False, False]") (tcConvRes == [True, False, False])
        let tcObs = generateObligations (natFromInt 10)
        tcOblRes <- runGoISessionPrograms sess (map obligationToGoI tcObs)
        assertTrue (label ++ " GoI Typecheck bidirectional 10 obligation families exact parity") (tcOblRes == map checkObligationHs tcObs)

    -- 2. Pure INet (0 hardware ALU cells!): Bool, Nat, List roundtrip, Tree roundtrip
    bPure <- runViaGoIBatchWith cfgPure boolFlipAnd [True, False]
    assertTrue (label ++ " GoI HOAS Pure INet Bool (0 ALU cells) == [False, True]") (bPure == [False, True])
    nPure <- runViaGoIBatchWith cfgPure natMul2GoI [natFromInt 0, natFromInt 2, natFromInt 3]
    assertTrue
        (label ++ " GoI HOAS Pure INet Nat gMulNat (0 ALU cells) == [0, 4, 6]")
        (nPure == [natFromInt 0, natFromInt 4, natFromInt 6])
    trPure <- runViaGoIWith cfgPure (\t -> t) (GNode (GLeaf True) (GLeaf False))
    assertTrue (label ++ " GoI HOAS Pure INet GoITree Bool roundtrip") (trPure == GNode (GLeaf True) (GLeaf False))

    -- 3. Certified DeltaLoopedTP GoI-VM: Bool and Nat
    bDvm <- runViaGoIBatchWith cfgDvm boolFlipAnd [True, False]
    assertTrue (label ++ " GoI HOAS DeltaVM Bool == [False, True]") (bDvm == [False, True])
    nDvm <- runViaGoIWith cfgDvm natAdd3GoI (natFromInt 2)
    assertTrue (label ++ " GoI HOAS DeltaVM Nat (2 + 3 == 5)") (nDvm == natFromInt 5)
    let cfgDvmTc = cfgDvm{goiDeltaCap = 40, goiDeltaTicks = 1024}
    tcDvm <- runViaGoIProgramsWith cfgDvmTc [pureVecConvToGoI (natFromInt 1) (natFromInt 2) (natFromInt 3), pureVecConvToGoI (natFromInt 1) (natFromInt 2) (natFromInt 2)]
    assertTrue (label ++ " GoI Typecheck DeltaVM 0-ALU Vec (1+2) == [True, False]") (tcDvm == [True, False])
    -- Hybrid neural-symbolic circuit bridge: direct total lowering matches FExpr lowering and reference semantics
    let hybCircs =
            [ MkCircuit False [GateNot, GateXor True, GateOr False, GateAnd True]
            , MkCircuit True [GateXor True, GateNot, GateAnd True, GateId, GateXor False]
            , MkCircuit True [GateAnd False, GateOr True, GateXor True]
            , MkCircuit False [GateId, GateOr False, GateXor True, GateXor True]
            ]
        hybG = 160 :: Word32
        hybCap = 24 :: Word32
        hybDk = minDeltaAlphabet hybG hybCap
        hybW = compileDeltaVMWeights hybG hybCap hybDk
        hybCw = prepareDeltaVMWeights hybW
        hybDirectRes = map (evalHybridDeltaVMRef (natFromInt (fromIntegral hybG)) (natFromInt 320) hybCw hybDk) hybCircs
        hybExpRes = map (Right . evalCircuitHs) hybCircs
        hybFExprCheck c = do
            netF <- fexprToUnreducedFlatINet (circuitToFExpr c)
            gF <- flatINetToGoIGraph netF
            let gSz = goiGraphSize gF
                dkF = minDeltaAlphabet gSz hybCap
                wF = prepareDeltaVMWeights (compileDeltaVMWeights gSz hybCap dkF)
                stF = loadDeltaVMState dkF gF (MkGoIVMStateFlat VMRun (ggEntryPort gF) goiProbeScottBool)
                endF = evalDeltaLoopedTPCompiled (natFromInt 320) wF stF
            case decodeHybridDeltaVM gSz endF of
                Just b -> Right b
                Nothing -> Left "FExpr DeltaVM decode failed"
        hybFExprRes = map hybFExprCheck hybCircs
    assertTrue (label ++ " Hybrid DeltaLoopedTP direct total circuits match evalCircuitHs & FExpr bridge") (hybDirectRes == hybExpRes && hybFExprRes == hybExpRes)

    -- 4. Compact FProg serialization roundtrip (plugin bridge)
    let fpOrig = reifyGoIFun polyFn
        ser = serializeFProg fpOrig
    assertTrue (label ++ " serializeFProg/deserializeFProg exact roundtrip") (deserializeFProg ser == Right fpOrig)
    serRes <- runSerializedFProgBatchWith cfgINet ser [3, 9, 15 :: Word32]
    assertTrue (label ++ " runSerializedFProgBatchWith matches Haskell") (serRes == map polyHs [3, 9, 15])
    oneRes <- runFProgWith cfgINet fpOrig (11 :: Word32)
    assertTrue (label ++ " runFProgWith matches Haskell") (oneRes == polyHs 11)

    -- 5. Heterogeneous distinct-program batch (synthesis pattern)
    let hetProgs :: [GoIExpr Word32]
        hetProgs =
            [ gAdd (gMul (gWord32 3) (gWord32 7)) (gWord32 1)
            , gSub (gWord32 100) (gWord32 58)
            , letShare (gWord32 9) (\t -> gMul t t)
            , fibGoI (gWord32 8)
            ]
    hetRes <- runViaGoIProgramsWith cfgINet hetProgs
    assertTrue (label ++ " runViaGoIProgramsWith heterogeneous batch == [22, 42, 81, 21]") (hetRes == [22, 42, 81, 21])

main :: IO ()
main = do
    testPureCore
    testGoIHOAS "Pure CPU" CPU
    mSel <- lookupEnv "DEPENDENT_GPU_BACKEND"
    let backendsToRun = case mSel of
            Just "wgsl" -> filter (== BackendWGSL) supportedBackends
            Just "cuda" -> filter (== BackendCUDA) supportedBackends
            Just "avx512" -> filter (== BackendAVX512) supportedBackends
            Just "none" -> []
            _ -> supportedBackends
    mapM_ testNativeBackend backendsToRun
    putStrLn "ALL dependent-gpu checks PASSED."
