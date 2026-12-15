{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE PatternSynonyms #-}

{- |
Module      : Data.Array.Accelerate.Dependent.Matrix
Description : 2D shape-indexed matrices and linear algebra over Accelerate
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Zero-overhead @-XDependentTypes@ wrappers for 2D Accelerate matrices
('DMat m n a' and 'HostMat m n a'). Inner dimension mismatches in matrix
multiplication ('dMatMul') and matrix-vector products ('dMatVecMul') are
rejected at compile time.
-}
module Data.Array.Accelerate.Dependent.Matrix (
    -- * Host matrix construction and inspection
    fromListDMat,
    toListDMat,
    shapeHostMat,
    indexHostMat,
    useDMat,

    -- * Device matrix construction and elementwise operations
    dGenerateMat,
    dFillMat,
    dIdentityMat,
    dMapMat,
    dZipWithMat,

    -- * Shape-checked structural and linear-algebra operations
    dTranspose,
    dMatMul,
    dMatMulFloat,
    dMatVecMul,
    dFoldRows,
) where

import Data.Array.Accelerate (All (..), Z (..), (:.) (..), pattern I2)
import Data.Array.Accelerate qualified as A
import Data.Array.Accelerate.Dependent.Laws (MonoidOp, fastFloatAddMonoid, monoidCombine, monoidIdentity)
import Data.Array.Accelerate.Dependent.Types (
    DMat (..),
    DVec (..),
    FinExp,
    HostMat (..),
    unsafeMkFinExp,
 )
import Prelude (Float, Int, Maybe (..), Num (..), Ord (..), length, otherwise, take, (&&), (*), (+), (==), (||))

--------------------------------------------------------------------------------
-- Host matrix construction and inspection
--------------------------------------------------------------------------------

{- | Build a row-major @m x n@ host matrix from a flat list.
Returns 'Nothing' if @m < 0@, @n < 0@, or the list length does not equal @m * n@.
-}
fromListDMat ::
    (A.Elt a) =>
    foreach (m :: Int) ->
    foreach (n :: Int) ->
    [a] ->
    Maybe (HostMat m n a)
fromListDMat m n xs
    | m < 0 || n < 0 = Nothing
    | hasExactLength (m * n) xs = Just (UnsafeHostMat (A.fromList (Z :. m :. n) xs))
    | otherwise = Nothing
  where
    hasExactLength k ys = length (take (k + 1) ys) == k

-- | Flatten a host matrix in row-major order.
toListDMat :: (A.Elt a) => HostMat m n a -> [a]
toListDMat (UnsafeHostMat mat) = A.toList mat

-- | Query the runtime @(rows, cols)@ dimensions of a host matrix.
shapeHostMat :: (A.Elt a) => HostMat m n a -> (Int, Int)
shapeHostMat (UnsafeHostMat mat) =
    case A.arrayShape mat of
        Z :. m :. n -> (m, n)

-- | Read entry @(r, c)@ of a host matrix, returning 'Nothing' when out of bounds.
indexHostMat :: (A.Elt a) => HostMat m n a -> Int -> Int -> Maybe a
indexHostMat (UnsafeHostMat mat) r c =
    case A.arrayShape mat of
        Z :. m :. n
            | r >= 0 && r < m && c >= 0 && c < n -> Just (A.indexArray mat (Z :. r :. c))
            | otherwise -> Nothing

-- | Lift an evaluated 'HostMat' into an Accelerate device computation.
useDMat :: (A.Elt a) => HostMat m n a -> DMat m n a
useDMat (UnsafeHostMat mat) = UnsafeDMat (A.use mat)

--------------------------------------------------------------------------------
-- Device matrix construction and elementwise operations
--------------------------------------------------------------------------------

{- | Generate an @m x n@ device matrix from a function over bounds-checked row
and column indices.
-}
dGenerateMat ::
    (A.Elt a) =>
    foreach (m :: Int) ->
    foreach (n :: Int) ->
    (FinExp m -> FinExp n -> A.Exp a) ->
    DMat m n a
dGenerateMat m n f =
    UnsafeDMat
        ( A.generate
            (I2 (A.constant m) (A.constant n))
            (\(I2 r c) -> f (unsafeMkFinExp r) (unsafeMkFinExp c))
        )

-- | Create an @m x n@ device matrix filled with one constant value.
dFillMat :: (A.Elt a) => foreach (m :: Int) -> foreach (n :: Int) -> A.Exp a -> DMat m n a
dFillMat m n x = UnsafeDMat (A.fill (I2 (A.constant m) (A.constant n)) x)

-- | Create an @n x n@ identity matrix on the device.
dIdentityMat :: (A.Num a) => foreach (n :: Int) -> DMat n n a
dIdentityMat n =
    UnsafeDMat
        ( A.generate
            (I2 (A.constant n) (A.constant n))
            (\(I2 r c) -> A.cond (r A.== c) 1 0)
        )

-- | Map a scalar device function across every entry of a matrix.
dMapMat :: (A.Elt a, A.Elt b) => (A.Exp a -> A.Exp b) -> DMat m n a -> DMat m n b
dMapMat f (UnsafeDMat mat) = UnsafeDMat (A.map f mat)

-- | Combine two matrices of identical static shape @m x n@ entry by entry.
dZipWithMat ::
    (A.Elt a, A.Elt b, A.Elt c) =>
    (A.Exp a -> A.Exp b -> A.Exp c) ->
    DMat m n a ->
    DMat m n b ->
    DMat m n c
dZipWithMat f (UnsafeDMat a) (UnsafeDMat b) = UnsafeDMat (A.zipWith f a b)

--------------------------------------------------------------------------------
-- Shape-checked structural and linear-algebra operations
--------------------------------------------------------------------------------

-- | Transpose an @m x n@ matrix to an @n x m@ matrix.
dTranspose :: (A.Elt a) => DMat m n a -> DMat n m a
dTranspose (UnsafeDMat mat) = UnsafeDMat (A.transpose mat)

{- | Multiply an @m x k@ matrix by a @k x n@ matrix, producing an @m x n@
matrix. Uses an explicit additive 'MonoidOp' for the parallel inner reduction.
-}
dMatMul :: (A.Num a) => MonoidOp a -> DMat m k a -> DMat k n a -> DMat m n a
dMatMul addMon (UnsafeDMat matA) (UnsafeDMat matB) =
    let I2 rowsA _ = A.shape matA
        I2 _ colsB = A.shape matB
        aRep = A.replicate (A.lift (Z :. All :. colsB :. All)) matA
        bRep = A.replicate (A.lift (Z :. rowsA :. All :. All)) (A.transpose matB)
     in UnsafeDMat (A.fold (monoidCombine addMon) (monoidIdentity addMon) (A.zipWith (*) aRep bRep))

{- | Single-precision floating-point matrix multiplication using
'fastFloatAddMonoid'.
-}
dMatMulFloat :: DMat m k Float -> DMat k n Float -> DMat m n Float
dMatMulFloat = dMatMul fastFloatAddMonoid

{- | Multiply an @m x n@ matrix by a length-@n@ column vector, producing a
length-@m@ vector.
-}
dMatVecMul :: (A.Num a) => MonoidOp a -> DMat m n a -> DVec n a -> DVec m a
dMatVecMul addMon (UnsafeDMat mat) (UnsafeDVec vec) =
    let I2 rows _ = A.shape mat
        vRep = A.replicate (A.lift (Z :. rows :. All)) vec
     in UnsafeDVec (A.fold (monoidCombine addMon) (monoidIdentity addMon) (A.zipWith (*) mat vRep))

-- | Reduce each row of an @m x n@ matrix with a certified 'MonoidOp'.
dFoldRows :: (A.Elt a) => MonoidOp a -> DMat m n a -> DVec m a
dFoldRows mon (UnsafeDMat mat) =
    UnsafeDVec (A.fold (monoidCombine mon) (monoidIdentity mon) mat)
