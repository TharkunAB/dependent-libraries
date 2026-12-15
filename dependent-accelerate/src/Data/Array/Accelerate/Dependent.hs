{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE PatternSynonyms #-}

{- |
Module      : Data.Array.Accelerate.Dependent
Description : Shape-indexed 1D vectors and law-checked parallel operations over Accelerate
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Zero-overhead @-XDependentTypes@ wrappers over Accelerate 1D arrays.
Length mismatches are rejected at compile time ('dZipWith', 'dDot', 'dSaxpy'),
indexing is statically bounds-checked ('FinExp', 'dGenerate', 'dBackpermute'),
non-empty reductions require a 'NonEmpty' witness ('dFold1', 'dScanl1'), and
parallel reductions and scans require erased associativity or monoid witnesses
('AssocOp', 'MonoidOp').
-}
module Data.Array.Accelerate.Dependent (
    -- * Core shape-indexed types
    DScalar,
    DVec,
    DMat,
    HostScalar,
    HostVec,
    HostMat,
    unDScalar,
    unDVec,
    unDMat,
    unHostScalar,
    unHostVec,
    unHostMat,

    -- * Non-emptiness and bounds-checked indices
    NonEmpty,
    checkNonEmpty,
    nonEmptyPeano,
    PeanoNat (..),
    peanoToInt,
    FinExp,
    unFinExp,
    finExpZero,
    reverseFinExp,
    shiftModFinExp,
    clampFinExp,
    modFinExp,

    -- * Host construction and inspection
    fromListDVec,
    fromListDVecPad,
    toListDVec,
    lengthHostVec,
    readHostScalar,
    indexHostVec,
    useDVec,
    useDScalar,

    -- * Device construction
    dUnit,
    dFill,
    dGenerate,
    dEnumFromN,

    -- * Shape-preserving transformations and bounds-checked gathers
    dMap,
    dZipWith,
    dZip,
    dBackpermute,
    dReverse,
    dRotate,

    -- * Law-checked parallel reductions and scans
    dFold,
    dFold1,
    dScanlExcl,
    dScanl1,
    dDot,
    dDotFloat,
    dSaxpy,

    -- * Re-exported law witnesses
    module Data.Array.Accelerate.Dependent.Laws,
) where

import Data.Array.Accelerate (Z (..), (:.) (..), pattern I1, pattern T2)
import Data.Array.Accelerate qualified as A
import Data.Array.Accelerate.Dependent.Laws
import Data.Array.Accelerate.Dependent.Types
import Prelude (Float, Int, Maybe (..), Num (..), Ord (..), length, otherwise, replicate, take, ($), (&&), (++), (.), (==))

--------------------------------------------------------------------------------
-- Host construction and inspection
--------------------------------------------------------------------------------

{- | Build a length-indexed host vector from a list.
Returns 'Nothing' if @n < 0@ or the list does not have exact length @n@.
-}
fromListDVec :: (A.Elt a) => foreach (n :: Int) -> [a] -> Maybe (HostVec n a)
fromListDVec n xs
    | n < 0 = Nothing
    | hasExactLength n xs = Just (UnsafeHostVec (A.fromList (Z :. n) xs))
    | otherwise = Nothing
  where
    hasExactLength k ys = length (take (k + 1) ys) == k

{- | Build a length-indexed host vector of length @n@.
Truncates longer lists and pads shorter lists with the default value.
-}
fromListDVecPad :: (A.Elt a) => foreach (n :: Int) -> a -> [a] -> HostVec n a
fromListDVecPad n pad xs =
    let k = if n < 0 then 0 else n
        prefix = take k xs
        missing = k - length prefix
        padded = if missing > 0 then prefix ++ replicate missing pad else prefix
     in UnsafeHostVec (A.fromList (Z :. k) padded)

-- | Extract all elements of a host vector into a list.
toListDVec :: (A.Elt a) => HostVec n a -> [a]
toListDVec (UnsafeHostVec v) = A.toList v

-- | Query the runtime length of a host vector.
lengthHostVec :: (A.Elt a) => HostVec n a -> Int
lengthHostVec (UnsafeHostVec v) =
    case A.arrayShape v of
        Z :. n -> n

-- | Read the single value inside an evaluated 'HostScalar'.
readHostScalar :: (A.Elt a) => HostScalar a -> a
readHostScalar (UnsafeHostScalar s) = A.indexArray s Z

-- | Read element @i@ of a host vector, returning 'Nothing' when out of bounds.
indexHostVec :: (A.Elt a) => HostVec n a -> Int -> Maybe a
indexHostVec (UnsafeHostVec v) i =
    case A.arrayShape v of
        Z :. n
            | i >= 0 && i < n -> Just (A.indexArray v (Z :. i))
            | otherwise -> Nothing

-- | Lift an evaluated 'HostVec' into an Accelerate device computation.
useDVec :: (A.Elt a) => HostVec n a -> DVec n a
useDVec (UnsafeHostVec v) = UnsafeDVec (A.use v)

-- | Lift an evaluated 'HostScalar' into an Accelerate device computation.
useDScalar :: (A.Elt a) => HostScalar a -> DScalar a
useDScalar (UnsafeHostScalar s) = UnsafeDScalar (A.use s)

--------------------------------------------------------------------------------
-- Device construction
--------------------------------------------------------------------------------

-- | Lift a scalar Accelerate expression into a 'DScalar'.
dUnit :: (A.Elt a) => A.Exp a -> DScalar a
dUnit = UnsafeDScalar . A.unit

-- | Create a device vector of length @n@ filled with one constant value.
dFill :: (A.Elt a) => foreach (n :: Int) -> A.Exp a -> DVec n a
dFill n x = UnsafeDVec (A.fill (I1 (A.constant n)) x)

{- | Generate a device vector of length @n@ from a function over bounds-checked
indices 'FinExp n'.
-}
dGenerate :: (A.Elt a) => foreach (n :: Int) -> (FinExp n -> A.Exp a) -> DVec n a
dGenerate n f =
    UnsafeDVec (A.generate (I1 (A.constant n)) (\(I1 i) -> f (unsafeMkFinExp i)))

-- | Create a device vector @[start, start + 1, ..., start + n - 1]@.
dEnumFromN :: (A.Num a, A.FromIntegral Int a) => foreach (n :: Int) -> A.Exp a -> DVec n a
dEnumFromN n start = UnsafeDVec (A.enumFromN (I1 (A.constant n)) start)

--------------------------------------------------------------------------------
-- Shape-preserving transformations and bounds-checked gathers
--------------------------------------------------------------------------------

-- | Map a device scalar function across every element, preserving length @n@.
dMap :: (A.Elt a, A.Elt b) => (A.Exp a -> A.Exp b) -> DVec n a -> DVec n b
dMap f (UnsafeDVec xs) = UnsafeDVec (A.map f xs)

{- | Combine two vectors of identical static length @n@ element by element.
Unlike plain 'A.zipWith', length mismatches are rejected at compile time with
zero silent truncation.
-}
dZipWith ::
    (A.Elt a, A.Elt b, A.Elt c) =>
    (A.Exp a -> A.Exp b -> A.Exp c) ->
    DVec n a ->
    DVec n b ->
    DVec n c
dZipWith f (UnsafeDVec xs) (UnsafeDVec ys) = UnsafeDVec (A.zipWith f xs ys)

-- | Pair corresponding elements of two vectors of identical static length @n@.
dZip :: (A.Elt a, A.Elt b) => DVec n a -> DVec n b -> DVec n (a, b)
dZip (UnsafeDVec xs) (UnsafeDVec ys) = UnsafeDVec (A.zip xs ys)

{- | Bounds-checked parallel gather.
Every output index in @FinExp m@ maps to a statically valid source index in
@FinExp n@, preventing out-of-bounds device reads.
-}
dBackpermute ::
    (A.Elt a) =>
    foreach (m :: Int) ->
    (FinExp m -> FinExp n) ->
    DVec n a ->
    DVec m a
dBackpermute m idxMap (UnsafeDVec src) =
    UnsafeDVec
        ( A.backpermute
            (I1 (A.constant m))
            (\(I1 i) -> I1 (unFinExp (idxMap (unsafeMkFinExp i))))
            src
        )

-- | Reverse a device vector using bounds-checked index reflection.
dReverse :: (A.Elt a) => foreach (n :: Int) -> DVec n a -> DVec n a
dReverse n = dBackpermute n (reverseFinExp n)

-- | Cyclically rotate a non-empty device vector left by @k@ positions.
dRotate :: (A.Elt a) => foreach (n :: Int) -> NonEmpty n -> A.Exp Int -> DVec n a -> DVec n a
dRotate n ne k = dBackpermute n (shiftModFinExp n ne k)

--------------------------------------------------------------------------------
-- Law-checked parallel reductions and scans
--------------------------------------------------------------------------------

{- | Parallel reduction requiring a certified 'MonoidOp'.
See Note [Erased algebraic witnesses for parallel GPU reductions] in
"Data.Array.Accelerate.Dependent.Laws".
-}
dFold :: (A.Elt a) => MonoidOp a -> DVec n a -> DScalar a
dFold mon (UnsafeDVec xs) =
    UnsafeDScalar (A.fold (monoidCombine mon) (monoidIdentity mon) xs)

{- | Non-empty parallel reduction requiring both a 'NonEmpty' witness and a
certified 'AssocOp'.
-}
dFold1 :: (A.Elt a) => NonEmpty n -> AssocOp a -> DVec n a -> DScalar a
dFold1 _ op (UnsafeDVec xs) = UnsafeDScalar (A.fold1 (runAssocOp op) xs)

{- | Exclusive parallel prefix scan requiring a certified 'MonoidOp'.
Returns the length-@n@ prefix vector and the total reduction scalar.
-}
dScanlExcl :: (A.Elt a) => MonoidOp a -> DVec n a -> (DVec n a, DScalar a)
dScanlExcl mon (UnsafeDVec xs) =
    case A.scanl' (monoidCombine mon) (monoidIdentity mon) xs of
        T2 prefixes total -> (UnsafeDVec prefixes, UnsafeDScalar total)

{- | Non-empty inclusive parallel prefix scan requiring a 'NonEmpty' witness
and a certified 'AssocOp'.
-}
dScanl1 :: (A.Elt a) => NonEmpty n -> AssocOp a -> DVec n a -> DVec n a
dScanl1 _ op (UnsafeDVec xs) = UnsafeDVec (A.scanl1 (runAssocOp op) xs)

{- | Inner product of two equal-length vectors using an explicit additive
'MonoidOp' for the parallel reduction.
-}
dDot :: (A.Num a) => MonoidOp a -> DVec n a -> DVec n a -> DScalar a
dDot addMon xs ys = dFold addMon (dZipWith (*) xs ys)

{- | Single-precision floating-point dot product using 'fastFloatAddMonoid'.
See Note [Why IEEE-754 floating-point reduction requires explicit opt-in] in
"Data.Array.Accelerate.Dependent.Laws".
-}
dDotFloat :: DVec n Float -> DVec n Float -> DScalar Float
dDotFloat = dDot fastFloatAddMonoid

-- | Single-pass fused SAXPY: @alpha * x + y@ on equal-length vectors.
dSaxpy :: (A.Num a) => A.Exp a -> DVec n a -> DVec n a -> DVec n a
dSaxpy alpha = dZipWith (\x y -> alpha * x + y)
