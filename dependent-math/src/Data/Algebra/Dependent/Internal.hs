{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

-- | Certified algebraic operations used in "Data.Algebra.Dependent".
module Data.Algebra.Dependent.Internal (
    appendOrdering (..),
    foldrOp (..),
) where

import Data.List.Dependent (foldr (..))
import Prelude (Ordering (..))

-- | Lexicographic monoid multiplication on 'Ordering'.
appendOrdering :: Ordering -> Ordering -> Ordering
appendOrdering LT _ = LT
appendOrdering EQ y = y
appendOrdering GT _ = GT

{- | 'foldr' for a binary operation with an explicit unit. Use 'foldr'.

The equation names all arguments. A type does not unfold the point-free
form @foldrOp = foldr@ to 'foldr'.
-}
foldrOp :: forall a. (a -> a -> a) -> a -> [a] -> a
foldrOp op e xs = foldr op e xs
