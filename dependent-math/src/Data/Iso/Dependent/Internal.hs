{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}

-- | Certified helper maps for type-semiring isomorphisms and embeddings.
module Data.Iso.Dependent.Internal (
    prodZeroLFrom (..),
    prodZeroRFrom (..),
    sumZeroLTo (..),
    sumZeroRTo (..),
    sumDistribProdTo (..),
    sumDistribProdFrom (..),
) where

import Data.Void (Void)
import Prelude (Either (..))

-- | Construct a left-annihilated product from 'Void' by empty case analysis.
prodZeroLFrom :: forall a. Void -> (Void, a)
prodZeroLFrom v = case v of {}

-- | Construct a right-annihilated product from 'Void' by empty case analysis.
prodZeroRFrom :: forall a. Void -> (a, Void)
prodZeroRFrom v = case v of {}

-- | Eliminate a left 'Void' summand from an 'Either'.
sumZeroLTo :: forall a. Either Void a -> a
sumZeroLTo (Left v) = case v of {}
sumZeroLTo (Right x) = x

-- | Eliminate a right 'Void' summand from an 'Either'.
sumZeroRTo :: forall a. Either a Void -> a
sumZeroRTo (Left x) = x
sumZeroRTo (Right v) = case v of {}

-- | Distribute a sum over a product: @Either (a, b) c -> (Either a c, Either b c)@.
sumDistribProdTo :: forall a b c. Either (a, b) c -> (Either a c, Either b c)
sumDistribProdTo (Left (x, y)) = (Left x, Left y)
sumDistribProdTo (Right z) = (Right z, Right z)

-- | Left inverse of 'sumDistribProdTo'.
sumDistribProdFrom :: forall a b c. (Either a c, Either b c) -> Either (a, b) c
sumDistribProdFrom (Left x, Left y) = Left (x, y)
sumDistribProdFrom (Left _, Right z) = Right z
sumDistribProdFrom (Right z, _) = Right z
