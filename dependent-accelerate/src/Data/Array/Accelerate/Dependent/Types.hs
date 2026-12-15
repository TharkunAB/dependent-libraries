{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

{- |
Module      : Data.Array.Accelerate.Dependent.Types
Description : Zero-overhead shape-indexed Accelerate array types and device bounds
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Core shape-indexed array wrappers ('DScalar', 'DVec', 'DMat', 'HostVec',
'HostMat'), non-emptiness witnesses ('NonEmpty'), bounds-checked device
indices ('FinExp'), and Peano natural bridges ('PeanoNat').
-}
module Data.Array.Accelerate.Dependent.Types (
    -- * Device-side shape-indexed arrays
    DScalar (..),
    DVec (..),
    DMat (..),

    -- * Host-side evaluated shape-indexed arrays
    HostScalar (..),
    HostVec (..),
    HostMat (..),

    -- * Non-emptiness witnesses
    NonEmpty,
    checkNonEmpty,
    nonEmptyPeano,

    -- * Bounds-checked GPU indices
    FinExp,
    unsafeMkFinExp,
    unFinExp,
    finExpZero,
    reverseFinExp,
    shiftModFinExp,
    clampFinExp,
    modFinExp,

    -- * Peano natural bridge
    PeanoNat (..),
    peanoToInt,
) where

import Data.Array.Accelerate qualified as A
import Prelude (Eq, Int, Maybe (..), Ord (..), Show, otherwise, (+), (-))

{- Note [Int-indexed shapes vs Peano Nat for GPU arrays]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Dependent Haskell supports both Peano naturals ('PeanoNat') and machine 'Int'
values in @foreach@ quantifiers. This library indexes 'DVec', 'DMat', and
'FinExp' by @n :: Int@ rather than by unary Peano naturals.

Reason: GPU arrays routinely contain @10^6@ to @10^8@ elements. Passing a
runtime length with @foreach (n :: Int)@ costs one machine word and O(1) time.
Passing a unary Peano natural of value @10^6@ allocates a million constructors
just to launch a kernel.

To interoperate with Peano-indexed libraries and compile-time structural proofs,
'peanoToInt' and 'nonEmptyPeano' map any 'PeanoNat' directly into an 'Int'
index and construct a compile-time 'NonEmpty' witness for every 'PSucc' value.
-}

{- Note [Zero-overhead newtypes over Accelerate ASTs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'DScalar', 'DVec', 'DMat', 'HostScalar', 'HostVec', 'HostMat', and 'FinExp'
are all @newtype@ wrappers. At runtime they carry the exact representation of
the underlying Accelerate 'A.Acc', 'A.Array', or 'A.Exp' value. Static shape
matching, non-emptiness checks, and index bounds checks add zero bytes to GPU
buffers and zero instructions to generated PTX or native kernels.
-}

-- | Peano natural numbers for compile-time structural indexing and proofs.
data PeanoNat = PZero | PSucc PeanoNat
    deriving (Eq, Show)

-- | Convert a Peano natural number to its machine 'Int' value.
peanoToInt :: PeanoNat -> Int
peanoToInt PZero = 0
peanoToInt (PSucc k) = 1 + peanoToInt k

{- | Device-side scalar computation.
See Note [Zero-overhead newtypes over Accelerate ASTs].
-}
newtype DScalar a = UnsafeDScalar
    {unDScalar :: A.Acc (A.Scalar a)}

{- | Device-side 1D vector of static length @n@.
See Note [Int-indexed shapes vs Peano Nat for GPU arrays].
-}
newtype DVec (n :: Int) a = UnsafeDVec
    {unDVec :: A.Acc (A.Vector a)}

{- | Device-side 2D matrix of static shape @m@ rows by @n@ columns.
See Note [Int-indexed shapes vs Peano Nat for GPU arrays].
-}
newtype DMat (m :: Int) (n :: Int) a = UnsafeDMat
    {unDMat :: A.Acc (A.Matrix a)}

-- | Host-side evaluated scalar array.
newtype HostScalar a = UnsafeHostScalar
    {unHostScalar :: A.Scalar a}

-- | Host-side evaluated 1D vector of static length @n@.
newtype HostVec (n :: Int) a = UnsafeHostVec
    {unHostVec :: A.Vector a}

-- | Host-side evaluated 2D matrix of static shape @m@ rows by @n@ columns.
newtype HostMat (m :: Int) (n :: Int) a = UnsafeHostMat
    {unHostMat :: A.Matrix a}

{- | Witness that an 'Int' shape index @n@ is strictly positive (@n > 0@).
The constructor is private so callers must establish non-emptiness via
'checkNonEmpty' or 'nonEmptyPeano'.
-}
data NonEmpty (n :: Int) where
    UnsafeNonEmpty :: NonEmpty n

-- | Check at runtime whether @n > 0@ and produce a static 'NonEmpty' witness.
checkNonEmpty :: foreach (n :: Int) -> Maybe (NonEmpty n)
checkNonEmpty n
    | n > 0 = Just UnsafeNonEmpty
    | otherwise = Nothing

-- | Every Peano successor has a strictly positive 'Int' representation.
nonEmptyPeano :: foreach (k :: PeanoNat) -> NonEmpty (peanoToInt (PSucc k))
nonEmptyPeano _ = UnsafeNonEmpty

{- | Bounds-checked Accelerate index guaranteed to satisfy @0 <= i < n@.
Constructed inside trusted array combinators ('dGenerate', 'dBackpermute') or
via bounds-preserving operations ('finExpZero', 'reverseFinExp',
'shiftModFinExp', 'clampFinExp', 'modFinExp').
-}
newtype FinExp (n :: Int) = UnsafeFinExp
    {unFinExp :: A.Exp Int}

{- | Internal trusted constructor for 'FinExp'. Only call when @0 <= i < n@ is
guaranteed by the enclosing Accelerate shape invariant.
-}
unsafeMkFinExp :: A.Exp Int -> FinExp n
unsafeMkFinExp = UnsafeFinExp

-- | Zero index @0@ for any non-empty dimension @n@.
finExpZero :: NonEmpty n -> FinExp n
finExpZero UnsafeNonEmpty = UnsafeFinExp 0

-- | Reverse a valid index @i@ in @[0, n)@ to @n - 1 - i@ in @[0, n)@.
reverseFinExp :: foreach (n :: Int) -> FinExp n -> FinExp n
reverseFinExp n (UnsafeFinExp i) = UnsafeFinExp (A.constant (n - 1) - i)

{- | Cyclically shift a valid index @i@ by offset @k@ modulo @n@.
Uses non-negative remainder so negative shifts wrap cleanly into @[0, n)@.
-}
shiftModFinExp :: foreach (n :: Int) -> NonEmpty n -> A.Exp Int -> FinExp n -> FinExp n
shiftModFinExp n UnsafeNonEmpty k (UnsafeFinExp i) =
    UnsafeFinExp ((i + k) `A.mod` A.constant n)

-- | Clamp an arbitrary device 'Int' expression into @[0, n - 1]@.
clampFinExp :: foreach (n :: Int) -> NonEmpty n -> A.Exp Int -> FinExp n
clampFinExp n UnsafeNonEmpty i =
    UnsafeFinExp (A.max 0 (A.min (A.constant (n - 1)) i))

-- | Wrap an arbitrary device 'Int' expression into @[0, n - 1]@ via modulo.
modFinExp :: foreach (n :: Int) -> NonEmpty n -> A.Exp Int -> FinExp n
modFinExp n UnsafeNonEmpty i =
    UnsafeFinExp (i `A.mod` A.constant n)
