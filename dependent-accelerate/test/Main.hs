{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FlexibleContexts #-}

module Main (main) where

import Control.Exception (evaluate)
import Control.Monad (forM_, unless, when)
import Data.Array.Accelerate qualified as A
import Data.Array.Accelerate.Dependent
import Data.Array.Accelerate.Dependent.Backend
import Data.Array.Accelerate.Dependent.Matrix
import Data.Type.Equality ((:~:) (Refl))
import GHC.Clock (getMonotonicTimeNSec)
import Text.Printf (printf)

-- | Custom associative Boolean equivalence (XNOR) proved constructively.
xnorBool :: Bool -> Bool -> Bool
xnorBool True True = True
xnorBool False False = True
xnorBool _ _ = False

-- | Constructive proof that 'xnorBool' is associative.
xnorBoolAssoc :: Associative @Bool xnorBool
xnorBoolAssoc True True True = Refl
xnorBoolAssoc True True False = Refl
xnorBoolAssoc True False True = Refl
xnorBoolAssoc True False False = Refl
xnorBoolAssoc False True True = Refl
xnorBoolAssoc False True False = Refl
xnorBoolAssoc False False True = Refl
xnorBoolAssoc False False False = Refl

-- | Certified Accelerate 'AssocOp' built from the erased 'xnorBoolAssoc' proof.
customXnorAssoc :: AssocOp Bool
customXnorAssoc = mkVerifiedAssocOp @Bool @xnorBool xnorBoolAssoc (A.==)

assertEq :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEq label expected actual =
    unless (expected == actual) $
        fail (label ++ ": expected " ++ show expected ++ ", got " ++ show actual)

assertNear :: String -> Float -> Float -> Float -> IO ()
assertNear label tol expected actual =
    unless (abs (expected - actual) <= tol) $
        fail (label ++ ": expected " ++ show expected ++ " +/- " ++ show tol ++ ", got " ++ show actual)

runCoreSuite :: Backend -> IO ()
runCoreSuite backend = do
    let tag = "[" ++ show backend ++ "] "
    putStrLn (tag ++ "running shape-indexed and law-checked test suite...")

    -- 1. Length validation on host construction
    assertEq (tag ++ "fromListDVec rejects short list") True (case fromListDVec 4 [1 :: Int, 2, 3] of Nothing -> True; Just _ -> False)
    assertEq (tag ++ "fromListDVec rejects long list") True (case fromListDVec 2 [1 :: Int, 2, 3] of Nothing -> True; Just _ -> False)

    -- 2. dGenerate, dMap, dZipWith, dSaxpy
    runVecChecks backend tag 6

    -- 3. Bounds-checked dBackpermute, dReverse, dRotate
    runGatherChecks backend tag 5

    -- 4. Erased associativity/monoid proofs on dFold, dFold1, dScanlExcl, dScanl1
    runFoldScanChecks backend tag 5

    -- 5. PeanoNat bridge nonEmptyPeano
    runPeanoCheck backend tag (PSucc (PSucc PZero))

    -- 6. 2D matrices: dTranspose, dMatMul, dMatMulFloat, dMatVecMul, dFoldRows, dIdentityMat
    runMatrixChecks backend tag 2 3 2

    putStrLn (tag ++ "ALL correctness checks PASSED.")

runPeanoCheck :: Backend -> String -> foreach (k :: PeanoNat) -> IO ()
runPeanoCheck backend tag k = do
    let ne = nonEmptyPeano k
        vPeano = dEnumFromN (peanoToInt (PSucc k)) (1 :: A.Exp Int)
        sumPeano = readHostScalar (runDScalarWith backend (dFold1 ne sumExactAssoc vPeano))
    assertEq (tag ++ "Peano nonEmptyPeano dFold1 sum [1,2,3]") (6 :: Int) sumPeano

runVecChecks :: Backend -> String -> foreach (n :: Int) -> IO ()
runVecChecks backend tag n = do
    let vGen = dGenerate n (\ix -> unFinExp ix * 2 + 1)
        vMapped = dMap (\x -> x * x) vGen
    assertEq
        (tag ++ "dGenerate + dMap")
        [1, 9, 25, 49, 81, 121]
        (toListDVec (runDVecWith backend vMapped))

    Just hA <- pure (fromListDVec n [1.0, 2.0, 3.0, 4.0, 5.0, 6.0 :: Float])
    Just hB <- pure (fromListDVec n [10.0, 20.0, 30.0, 40.0, 50.0, 60.0 :: Float])
    let vSum = dZipWith (+) (useDVec hA) (useDVec hB)
        vSax = dSaxpy 2.0 (useDVec hA) (useDVec hB)
    assertEq
        (tag ++ "dZipWith (+)")
        [11.0, 22.0, 33.0, 44.0, 55.0, 66.0]
        (toListDVec (runDVecWith backend vSum))
    assertEq
        (tag ++ "dSaxpy 2*x+y")
        [12.0, 24.0, 36.0, 48.0, 60.0, 72.0]
        (toListDVec (runDVecWith backend vSax))

    let dotRes = readHostScalar (runDScalarWith backend (dDotFloat (useDVec hA) (useDVec hB)))
    assertNear (tag ++ "dDotFloat") 1e-4 910.0 dotRes

runGatherChecks :: Backend -> String -> foreach (n :: Int) -> IO ()
runGatherChecks backend tag n = do
    Just ne <- pure (checkNonEmpty n)
    Just hSrc <- pure (fromListDVec n [10, 20, 30, 40, 50 :: Int])
    let src = useDVec hSrc
    assertEq
        (tag ++ "dReverse")
        [50, 40, 30, 20, 10]
        (toListDVec (runDVecWith backend (dReverse n src)))
    assertEq
        (tag ++ "dRotate left by 2")
        [30, 40, 50, 10, 20]
        (toListDVec (runDVecWith backend (dRotate n ne 2 src)))
    -- Bounds-checked gather of size 4 from size 5 using clampFinExp
    let gathered = dBackpermute 4 (\ix -> clampFinExp n ne (unFinExp ix * 2)) src
    assertEq
        (tag ++ "dBackpermute clampFinExp")
        [10, 30, 50, 50]
        (toListDVec (runDVecWith backend gathered))

runFoldScanChecks :: Backend -> String -> foreach (n :: Int) -> IO ()
runFoldScanChecks backend tag n = do
    Just ne <- pure (checkNonEmpty n)
    Just hInts <- pure (fromListDVec n [1, 2, 3, 4, 5 :: Int])
    let ints = useDVec hInts

    assertEq
        (tag ++ "dFold sumExactMonoid")
        15
        (readHostScalar (runDScalarWith backend (dFold sumExactMonoid ints)))
    assertEq
        (tag ++ "dFold prodExactMonoid")
        120
        (readHostScalar (runDScalarWith backend (dFold prodExactMonoid ints)))
    assertEq
        (tag ++ "dFold1 maxExactAssoc")
        5
        (readHostScalar (runDScalarWith backend (dFold1 ne maxExactAssoc ints)))

    case dScanlExcl sumExactMonoid ints of
        (exclPref, exclTot) -> do
            assertEq
                (tag ++ "dScanlExcl prefixes")
                ([0, 1, 3, 6, 10] :: [Int])
                (toListDVec (runDVecWith backend exclPref))
            assertEq
                (tag ++ "dScanlExcl total")
                (15 :: Int)
                (readHostScalar (runDScalarWith backend exclTot))
    assertEq
        (tag ++ "dScanl1 sumExactAssoc")
        [1, 3, 6, 10, 15]
        (toListDVec (runDVecWith backend (dScanl1 ne sumExactAssoc ints)))

    -- Constructive Bool proofs (erased witnesses)
    Just hBools <- pure (fromListDVec n [True, True, False, True, True])
    let bools = useDVec hBools
    assertEq
        (tag ++ "dFold boolAndMonoid")
        False
        (readHostScalar (runDScalarWith backend (dFold boolAndMonoid bools)))
    assertEq
        (tag ++ "dFold boolOrMonoid")
        True
        (readHostScalar (runDScalarWith backend (dFold boolOrMonoid bools)))
    assertEq
        (tag ++ "dFold boolXorMonoid")
        False
        (readHostScalar (runDScalarWith backend (dFold boolXorMonoid bools)))
    assertEq
        (tag ++ "dFold1 customXnorAssoc (erased proof)")
        False
        (readHostScalar (runDScalarWith backend (dFold1 ne customXnorAssoc bools)))

runMatrixChecks ::
    Backend ->
    String ->
    foreach (m :: Int) ->
    foreach (k :: Int) ->
    foreach (n :: Int) ->
    IO ()
runMatrixChecks backend tag m k n = do
    -- A (2x3) = [[1, 2, 3], [4, 5, 6]]
    -- B (3x2) = [[7, 8], [9, 10], [11, 12]]
    -- A * B (2x2) = [[58, 64], [139, 154]]
    Just hA <- pure (fromListDMat m k [1, 2, 3, 4, 5, 6 :: Float])
    Just hB <- pure (fromListDMat k n [7, 8, 9, 10, 11, 12 :: Float])
    let mA = useDMat hA
        mB = useDMat hB

    let hAT = runDMatWith backend (dTranspose mA)
    assertEq (tag ++ "dTranspose shape") (3, 2) (shapeHostMat hAT)
    assertEq (tag ++ "dTranspose entries") [1, 4, 2, 5, 3, 6] (toListDMat hAT)

    let hC = runDMatWith backend (dMatMulFloat mA mB)
    assertEq (tag ++ "dMatMulFloat shape") (2, 2) (shapeHostMat hC)
    assertEq (tag ++ "dMatMulFloat entries") [58, 64, 139, 154] (toListDMat hC)

    -- Identity matrix property: I_2 * (A * B) == A * B
    let hIdC = runDMatWith backend (dMatMulFloat (dIdentityMat m) (useDMat hC))
    assertEq (tag ++ "dIdentityMat left identity") [58, 64, 139, 154] (toListDMat hIdC)

    -- Matrix-vector multiply: A (2x3) * [1, 10, 100] = [321, 654]
    Just hV <- pure (fromListDVec k [1, 10, 100 :: Float])
    let hMV = runDVecWith backend (dMatVecMul fastFloatAddMonoid mA (useDVec hV))
    assertEq (tag ++ "dMatVecMul") [321, 654] (toListDVec hMV)

    -- Row fold: row sums of A = [6, 15]
    let hRowSums = runDVecWith backend (dFoldRows fastFloatAddMonoid mA)
    assertEq (tag ++ "dFoldRows") [6, 15] (toListDVec hRowSums)

runGpuThroughputCheck :: foreach (n :: Int) -> foreach (dim :: Int) -> IO ()
runGpuThroughputCheck n dim = do
    putStrLn "[PtxGPU] running live throughput sanity check..."
    Just hA <- pure (fromListDVec n [fromIntegral (i `mod` 1024) * 0.25 + 1.5 :: Float | i <- [0 .. n - 1]])
    Just hB <- pure (fromListDVec n [fromIntegral ((i * 7) `mod` 1024) * 0.125 - 3.0 :: Float | i <- [0 .. n - 1]])

    let compiledSaxpy = runDVecPtx2 (dSaxpy 2.0)
    warmOut <- evaluate (compiledSaxpy hA hB)
    assertEq "[PtxGPU] warm SAXPY length" n (lengthHostVec warmOut)

    -- Swap inputs (hB, hA) so GHC cannot CSE with warmOut.
    t0 <- getMonotonicTimeNSec
    out <- evaluate (compiledSaxpy hB hA)
    v0 <- evaluate (indexHostVec out 0)
    vLast <- evaluate (indexHostVec out (n - 1))
    t1 <- getMonotonicTimeNSec

    assertEq "[PtxGPU] 1M SAXPY index 0" (Just (-4.5)) v0
    let iLast = n - 1
        aLast = fromIntegral (iLast `mod` 1024) * 0.25 + 1.5 :: Float
        bLast = fromIntegral ((iLast * 7) `mod` 1024) * 0.125 - 3.0 :: Float
    assertEq "[PtxGPU] 1M SAXPY last index" (Just (2.0 * bLast + aLast)) vLast

    let saxpyMs = fromIntegral (t1 - t0) / 1e6 :: Double
        saxpyGBs = (fromIntegral n * 12.0 / (saxpyMs * 1e-3)) / 1e9
    printf "[PtxGPU] 1M SAXPY (cached runN, H2D+kern+D2H): %.3f ms (effective %.1f GB/s)\n" saxpyMs saxpyGBs

    -- 128 x 128 Float matrix multiplication (identity * M == M)
    let matVals = [fromIntegral ((i * 13) `mod` 97) * 0.5 :: Float | i <- [0 .. dim * dim - 1]]
    Just hM <- pure (fromListDMat dim dim matVals)
    let hId = runDMatPtx (dIdentityMat dim)
        compiledMM = runDMatPtx2 dMatMulFloat
    _ <- evaluate (compiledMM hM hId)
    tm0 <- getMonotonicTimeNSec
    hProd <- evaluate (compiledMM hId hM)
    firstEntry <- evaluate (indexHostMat hProd 0 0)
    lastEntry <- evaluate (indexHostMat hProd (dim - 1) (dim - 1))
    tm1 <- getMonotonicTimeNSec
    assertEq "[PtxGPU] 128x128 matmul (0,0)" (indexHostMat hM 0 0) firstEntry
    assertEq "[PtxGPU] 128x128 matmul (127,127)" (indexHostMat hM (dim - 1) (dim - 1)) lastEntry
    let mmMs = fromIntegral (tm1 - tm0) / 1e6 :: Double
    printf "[PtxGPU] %dx%d Float dMatMulFloat (cached runN): %.3f ms (VERIFIED)\n" dim dim mmMs

main :: IO ()
main = do
    hasGpu <- isPtxAvailable
    putStrLn ("CUDA PTX backend available: " ++ show hasGpu)
    let backends = NativeCPU : [PtxGPU | hasGpu]
    forM_ backends runCoreSuite
    when hasGpu (runGpuThroughputCheck 1000000 128)
    putStrLn "dependent-accelerate test suite PASSED."
