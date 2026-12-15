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
    tagEra,
    tagFwd,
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
    INetRunResult (..),
    dVecFromList,
    dVecToList,
    runAtomicCount,
    runINetGPU,
    runReduceSum,
    runSaxpy,
    runVecAdd,
    supportedBackends,
    withGpuCtx,
 )
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..))
import Data.Nat.Dependent.Properties (plusAssoc)
import Data.Word (Word32)
import System.Environment (lookupEnv)
import System.Exit (exitFailure)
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
    assertTrue "emitWGSL/CUDA inetRewriteKernel emit atomicAdd allocator + FWD tombstone" $
        "0xFFFFFFFEu" `isInfixOf` wRw && "0xFFFFFFFEu" `isInfixOf` cRw && "atomicAdd(&buf_4[0u], 4u)" `isInfixOf` wRw && "atomicAdd(&buf_4[0u], 4u)" `isInfixOf` cRw
    assertTrue "emitWGSL/CUDA inetLinkDiscoverKernel emit atomicLoad/FWD chase" $
        "atomicLoad(&buf_4[0u])" `isInfixOf` wLk && "0xFFFFFFFEu" `isInfixOf` cLk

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
