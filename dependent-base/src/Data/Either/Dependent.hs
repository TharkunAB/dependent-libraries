{-# LANGUAGE DependentTypes #-}

-- | Certified 'Either' operations, involution proofs, and sum associativity.
module Data.Either.Dependent (
    Either (..),
    either (..),
    isLeft (..),
    isRight (..),
    bimapEither (..),
    mapLeft (..),
    mapRight (..),
    swapEither (..),
    assocEitherTo (..),
    assocEitherFrom (..),
    swapEitherInvolutive,
    isLeftLeft,
    isRightRight,
    mapLeftId,
    mapRightId,
    sumCommIso,
    sumAssocIso,
) where

import Data.Either (either (..), isLeft (..), isRight (..))
import Data.Tuple.Dependent (Iso (MkIso))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Prelude (Bool (True), Either (..), id (..))

-- | Map independent functions over both branches of an 'Either' value.
bimapEither :: forall a b c d. (a -> c) -> (b -> d) -> Either a b -> Either c d
bimapEither f _ (Left x) = Left (f x)
bimapEither _ g (Right y) = Right (g y)

-- | Map a function over the 'Left' branch and preserve 'Right'.
mapLeft :: forall a b c. (a -> c) -> Either a b -> Either c b
mapLeft f (Left x) = Left (f x)
mapLeft _ (Right y) = Right y

-- | Map a function over the 'Right' branch and preserve 'Left'.
mapRight :: forall a b d. (b -> d) -> Either a b -> Either a d
mapRight _ (Left x) = Left x
mapRight g (Right y) = Right (g y)

-- | Exchange the 'Left' and 'Right' branches of an 'Either' sum.
swapEither :: forall a b. Either a b -> Either b a
swapEither (Left x) = Right x
swapEither (Right y) = Left y

-- | Reassociate a left-nested 'Either' sum to the right.
assocEitherTo :: forall a b c. Either (Either a b) c -> Either a (Either b c)
assocEitherTo (Left (Left x)) = Left x
assocEitherTo (Left (Right y)) = Right (Left y)
assocEitherTo (Right z) = Right (Right z)

-- | Reassociate a right-nested 'Either' sum to the left.
assocEitherFrom :: forall a b c. Either a (Either b c) -> Either (Either a b) c
assocEitherFrom (Left x) = Left (Left x)
assocEitherFrom (Right (Left y)) = Left (Right y)
assocEitherFrom (Right (Right z)) = Right z

-- | Swapping an 'Either' sum twice returns the original value.
swapEitherInvolutive ::
    forall a b.
    foreach (e :: Either a b) ->
    swapEither (swapEither e) :~: e
swapEitherInvolutive (Left _) = Refl
swapEitherInvolutive (Right _) = Refl

-- | Every 'Left' value satisfies 'isLeft'.
isLeftLeft :: forall a b. foreach (x :: a) -> isLeft (Left @a @b x) :~: True
isLeftLeft _ = Refl

-- | Every 'Right' value satisfies 'isRight'.
isRightRight :: forall a b. foreach (y :: b) -> isRight (Right @a @b y) :~: True
isRightRight _ = Refl

-- | Mapping 'id' over the 'Left' branch of 'Either' preserves the input.
mapLeftId ::
    forall a b.
    foreach (e :: Either a b) ->
    mapLeft id e :~: e
mapLeftId (Left _) = Refl
mapLeftId (Right _) = Refl

-- | Mapping 'id' over the 'Right' branch of 'Either' preserves the input.
mapRightId ::
    forall a b.
    foreach (e :: Either a b) ->
    mapRight id e :~: e
mapRightId (Left _) = Refl
mapRightId (Right _) = Refl

-- | Certified commutativity isomorphism for 'Either'.
sumCommIso :: forall a b. Iso (Either a b) (Either b a)
sumCommIso = MkIso swapEither swapEither swapEitherInvolutive swapEitherInvolutive

-- | Left-to-right-to-left round-trip law for 'Either' associativity.
assocEitherFromTo ::
    forall a b c.
    foreach (e :: Either (Either a b) c) ->
    assocEitherFrom (assocEitherTo e) :~: e
assocEitherFromTo (Left (Left _)) = Refl
assocEitherFromTo (Left (Right _)) = Refl
assocEitherFromTo (Right _) = Refl

-- | Right-to-left-to-right round-trip law for 'Either' associativity.
assocEitherToFrom ::
    forall a b c.
    foreach (e :: Either a (Either b c)) ->
    assocEitherTo (assocEitherFrom e) :~: e
assocEitherToFrom (Left _) = Refl
assocEitherToFrom (Right (Left _)) = Refl
assocEitherToFrom (Right (Right _)) = Refl

-- | Certified associativity isomorphism for 'Either'.
sumAssocIso :: forall a b c. Iso (Either (Either a b) c) (Either a (Either b c))
sumAssocIso = MkIso assocEitherTo assocEitherFrom assocEitherFromTo assocEitherToFrom
