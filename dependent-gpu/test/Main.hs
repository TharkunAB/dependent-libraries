{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- | Law and verification suite for @dependent-gpu@.

Always verifies the pure functional core (WGSL and CUDA emitters, static
proofs, and total Lafont Interaction Combinator CPU reduction). When built
with @-f+wgpu@ and/or @-f+cuda@, also runs live GPU/Vulkan parity checks.
-}
module Main (main) where

import Data.Bits ((.&.))
import Data.GPU.Emit.CUDA (emitCUDA)
import Data.GPU.Emit.WGSL (emitWGSL)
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
    INetRootResult (..),
    INetRunResult (..),
    dVecFromList,
    dVecToList,
    execINetRoots,
    runAtomicCount,
    runINetGPU,
    runReduceSum,
    runSaxpy,
    runVecAdd,
    supportedBackends,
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
    assertTrue "emitWGSL/CUDA atomicCountKernel emit atomicAdd" $
        "array<atomic<u32>>" `isInfixOf` wAtm && "atomicAdd(&buf_1[bin], 1u);" `isInfixOf` wAtm && "atomicAdd(&buf_1[bin], 1u);" `isInfixOf` cAtm
    assertTrue "emitWGSL/CUDA inetRewriteKernel emit compact allocator + freeRing + FWD tombstone" $
        "0xFFFFFFFEu" `isInfixOf` wRw
            && "0xFFFFFFFEu" `isInfixOf` cRw
            && "atomicAdd(&buf_2[0u], 4u)" `isInfixOf` wRw
            && "atomicAdd(&buf_2[0u], 4u)" `isInfixOf` cRw
            && "atomicAdd(&buf_2[448u]" `isInfixOf` wRw
            && "atomicAdd(&buf_2[512u]" `isInfixOf` cRw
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

main :: IO ()
main = do
    testPureCore
    mSel <- lookupEnv "DEPENDENT_GPU_BACKEND"
    let backendsToRun = case mSel of
            Just "wgsl" -> filter (== BackendWGSL) supportedBackends
            Just "cuda" -> filter (== BackendCUDA) supportedBackends
            Just "none" -> []
            _ -> supportedBackends
    mapM_ testNativeBackend backendsToRun
    putStrLn "ALL dependent-gpu checks PASSED."
