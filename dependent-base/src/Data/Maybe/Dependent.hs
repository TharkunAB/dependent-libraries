{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

-- | Certified 'Maybe' operations and their functor and round-trip laws.
module Data.Maybe.Dependent (
    Maybe (..),
    maybe (..),
    fromMaybe (..),
    isJust (..),
    isNothing (..),
    fmapMaybe (..),
    maybeToList (..),
    listToMaybe (..),
    mapMaybe,
    catMaybes (..),
    fmapMaybeId,
    fmapMaybeCompose,
    isJustJust,
    listToMaybeSingleton,
    listToMaybeMaybeToList,
) where

import Data.Function.Dependent ((.))
import Data.Maybe (fromMaybe (..), isJust (..), isNothing (..), mapMaybe, maybe (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Prelude (Bool (True), Maybe (..), id (..))

-- | Apply a function to the payload of 'Just' and preserve 'Nothing'.
fmapMaybe :: forall a b. (a -> b) -> Maybe a -> Maybe b
fmapMaybe _ Nothing = Nothing
fmapMaybe f (Just x) = Just (f x)

-- | Convert 'Nothing' to the empty list and 'Just' to a singleton list.
maybeToList :: forall a. Maybe a -> [a]
maybeToList Nothing = []
maybeToList (Just x) = [x]

-- | Return 'Nothing' on the empty list and 'Just' of the head otherwise.
listToMaybe :: forall a. [a] -> Maybe a
listToMaybe [] = Nothing
listToMaybe (x : _) = Just x

-- | Collect all 'Just' payloads from a list of 'Maybe' values.
catMaybes :: forall a. [Maybe a] -> [a]
catMaybes [] = []
catMaybes (Nothing : xs) = catMaybes xs
catMaybes (Just x : xs) = x : catMaybes xs

-- | Mapping 'id' over a 'Maybe' value returns the input unchanged.
fmapMaybeId :: forall a. foreach (mx :: Maybe a) -> fmapMaybe id mx :~: mx
fmapMaybeId Nothing = Refl
fmapMaybeId (Just _) = Refl

-- | Mapping a composed function over 'Maybe' agrees with mapping sequentially.
fmapMaybeCompose ::
    forall a b c.
    foreach (g :: b -> c) ->
    foreach (f :: a -> b) ->
    foreach (mx :: Maybe a) ->
    fmapMaybe (g . f) mx :~: fmapMaybe g (fmapMaybe f mx)
fmapMaybeCompose _ _ Nothing = Refl
fmapMaybeCompose _ _ (Just _) = Refl

-- | Every 'Just' value satisfies 'isJust'.
isJustJust :: forall a. foreach (x :: a) -> isJust (Just x) :~: True
isJustJust _ = Refl

-- | Converting a singleton list with 'listToMaybe' recovers its element.
listToMaybeSingleton :: forall a. foreach (x :: a) -> listToMaybe '[x] :~: Just x
listToMaybeSingleton _ = Refl

-- | Round-tripping a 'Maybe' value through 'maybeToList' and 'listToMaybe' is the identity.
listToMaybeMaybeToList ::
    forall a.
    foreach (mx :: Maybe a) ->
    listToMaybe (maybeToList mx) :~: mx
listToMaybeMaybeToList Nothing = Refl
listToMaybeMaybeToList (Just _) = Refl
