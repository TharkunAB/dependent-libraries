{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
-- Keep -fno-cse at -O1 and -O2 so CSE does not merge 'compareNat' with
-- derived 'Ord' 'compare' and drop its source-equation table.
{-# OPTIONS_GHC -fno-cse #-}

-- | Peano natural numbers ('Nat'), total arithmetic, and order relations.
module Data.Nat.Dependent (
    Nat (..),
    Size,
    plus (..),
    type (+),
    mul (..),
    minus (..),
    minNat (..),
    maxNat (..),
    eqNat (..),
    compareNat (..),
    natToInt,
    natToInteger,
    LE (..),
    LTNat,
) where

import Control.Exception (ArithException (Underflow), throw)
import GHC.TypeNats qualified as TN
import GHC.TypeNats.Experimental (FromNatural)
import Prelude (Bool (..), Eq (..), Int, Integer, Num (..), Ord (..), Ordering (..), Show, otherwise)

-- | A Peano natural number.
data Nat
    = Zero
    | Succ Nat
    deriving (Eq, Ord, Show)

-- | Alias for a Peano count.
type Size = Nat

-- | Add two Peano naturals by structural recursion on the first operand.
plus :: Nat -> Nat -> Nat
plus Zero n = n
plus (Succ m) n = Succ (plus m n)

{- | Convert a type-level 'TN.Nat' literal into a Peano 'Nat'.
See Note [Peano numeral literals].
-}
type family ToPeano (n :: TN.Nat) :: Nat where
    ToPeano 0 = Zero
    ToPeano n = Succ (ToPeano (n TN.- 1))

type instance FromNatural Nat n = ToPeano n

{- Note [Peano numeral literals]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The 'FromNatural' instance converts type-level natural literals whose expected
kind is 'Nat'. The 'Num' instance converts runtime numeral literals. Method
'fromInteger' uses the three-guard recursive definition certified by
'checkedSourceLiteral' in "GHC.Tc.TyCl.Instance", so retained calls such as
@zeros . plus 1@ and @plusZero 3@ lower numeral literals identically in the
runtime term and in the type index.
-}

instance Num Nat where
    (+) = plus
    (*) = mul
    n - Zero = n
    Zero - Succ _ = throw Underflow
    Succ n - Succ m = n - m
    abs n = n
    signum Zero = Zero
    signum (Succ _) = Succ Zero
    fromInteger n
        | n < 0 = throw Underflow
        | n == 0 = Zero
        | otherwise = Succ (fromInteger (n - 1))

-- | Multiply two Peano naturals by structural recursion on the first operand.
mul :: Nat -> Nat -> Nat
mul Zero _ = Zero
mul (Succ m) n = plus n (mul m n)

-- | Truncated subtraction (monus) on Peano naturals.
minus :: Nat -> Nat -> Nat
minus Zero _ = Zero
minus (Succ m) Zero = Succ m
minus (Succ m) (Succ n) = minus m n

-- | Return the smaller of two Peano naturals.
minNat :: Nat -> Nat -> Nat
minNat Zero _ = Zero
minNat (Succ _) Zero = Zero
minNat (Succ m) (Succ n) = Succ (minNat m n)

-- | Return the larger of two Peano naturals.
maxNat :: Nat -> Nat -> Nat
maxNat Zero n = n
maxNat (Succ m) Zero = Succ m
maxNat (Succ m) (Succ n) = Succ (maxNat m n)

-- | Test whether two Peano naturals are equal by structural recursion.
eqNat :: Nat -> Nat -> Bool
eqNat Zero Zero = True
eqNat Zero (Succ _) = False
eqNat (Succ _) Zero = False
eqNat (Succ m) (Succ n) = eqNat m n

-- | Compare two Peano naturals by structural recursion.
compareNat :: Nat -> Nat -> Ordering
compareNat Zero Zero = EQ
compareNat Zero (Succ _) = LT
compareNat (Succ _) Zero = GT
compareNat (Succ m) (Succ n) = compareNat m n

-- | Add two Peano naturals in a type using the checked equations of 'plus'.
type (m :: Nat) + (n :: Nat) = plus m n

infixl 6 type +

-- | Convert a finite Peano natural to a machine 'Int'.
natToInt :: Nat -> Int
natToInt Zero = 0
natToInt (Succ n) = 1 + natToInt n

-- | Convert a finite Peano natural to an arbitrary-precision 'Integer'.
natToInteger :: Nat -> Integer
natToInteger Zero = 0
natToInteger (Succ n) = 1 + natToInteger n

-- | Inductive less-than-or-equal evidence for Peano naturals.
data LE (m :: Nat) (n :: Nat) where
    LEZero :: forall {n :: Nat}. LE Zero n
    LESucc :: forall {m :: Nat} {n :: Nat}. LE m n -> LE (Succ m) (Succ n)

deriving instance Show (LE m n)
deriving instance Eq (LE m n)

{- | Strict less-than relation on Peano naturals: @LTNat m n@ holds when
@Succ m@ is at most @n@.
-}
type LTNat (m :: Nat) (n :: Nat) = LE (Succ m) n
