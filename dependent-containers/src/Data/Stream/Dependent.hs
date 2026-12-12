{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GAcoDTs #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Lazy streams and finite observations. A producer may fail to supply a
cell or an element. The compiler's ordinary totality verdicts apply to finite
inputs. They do not certify an infinite stream or bisimulation.

Use 'hd' to observe the first element. Use 'tl' to drop the first cell
without forcing its element.
-}
module Data.Stream.Dependent (
    Stream,
    hd (..),
    tl (..),
    headS (..),
    tailS (..),
    takeS (..),
    nthS (..),
    unfoldS,
    repeatS,
    iterateS,
    mapS,
    zipWithS,

    -- * Finite observation laws
    takeSZero,
    takeSSucc,
    nthSZero,
    nthSSucc,

    -- * Bisimulation
    Bisim (..),
    bisimRefl,
    bisimTake,
    bisimNth,
) where

import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent (cong2, (:~:) (Refl))
import Prelude ()

-- | A stream with a lazy element and a lazy tail.
data Stream a where
    Stream :: a -> Stream a -> Stream a
    hd :: Stream a -> a
    tl :: Stream a -> Stream a

-- | Take a finite prefix. The list spine depends only on the length.
takeS :: Nat -> Stream a -> [a]
takeS Zero _ = []
takeS (Succ n) xs = hd xs : takeS n (tl xs)

-- | Observe the element at a zero-based position.
nthS :: Nat -> Stream a -> a
nthS Zero xs = hd xs
nthS (Succ n) xs = nthS n (tl xs)

-- | Use each step to supply an element and the next state.
unfoldS :: (s -> (a, s)) -> s -> Stream a
unfoldS step s = case step s of
    (x, next) -> Stream x (unfoldS step next)

-- | Repeat an element.
repeatS :: a -> Stream a
repeatS x = Stream x (repeatS x)

-- | Start at an element and apply the step between cells.
iterateS :: (a -> a) -> a -> Stream a
iterateS step x = Stream x (iterateS step (step x))

-- | Apply a function to each element.
mapS :: (a -> b) -> Stream a -> Stream b
mapS f (Stream x xs) = Stream (f x) (mapS f xs)

-- | Combine corresponding elements from two streams.
zipWithS :: (a -> b -> c) -> Stream a -> Stream b -> Stream c
zipWithS f (Stream x xs) (Stream y ys) = Stream (f x y) (zipWithS f xs ys)

-- | Compatibility name for 'hd'.
headS :: Stream a -> a
headS xs = hd xs

-- | Compatibility name for 'tl'.
tailS :: Stream a -> Stream a
tailS xs = tl xs

-- | The zero-length prefix is empty.
takeSZero :: forall {a}. forall (xs :: Stream a) -> takeS Zero xs :~: '[]
takeSZero _ = Refl

-- | A successor-length prefix starts with the head, then takes a tail prefix.
takeSSucc ::
    forall {a}.
    forall (n :: Nat) (xs :: Stream a) ->
    takeS (Succ n) xs :~: (hd xs ': takeS n (tl xs))
takeSSucc _ _ = Refl

-- | The element at zero is the head.
nthSZero :: forall {a}. forall (xs :: Stream a) -> nthS Zero xs :~: hd xs
nthSZero _ = Refl

-- | A successor position is the preceding position in the tail.
nthSSucc :: forall {a}. forall (n :: Nat) (xs :: Stream a) -> nthS (Succ n) xs :~: nthS n (tl xs)
nthSSucc _ _ = Refl

-- | Evidence that two streams have equal heads and related tails.
data Bisim (xs :: Stream a) (ys :: Stream a) where
    Bisim ::
        hd xs :~: hd ys -> Bisim (tl xs) (tl ys) -> Bisim xs ys

-- | Relate a stream to itself. Each step supplies one reflexive equality.
bisimRefl :: forall {a}. forall (xs :: Stream a) -> Bisim xs xs
bisimRefl xs = Bisim Refl (bisimRefl (tl xs))

-- | A bisimulation supplies equality of prefixes of any finite length.
bisimTake ::
    forall {a} {xs :: Stream a} {ys :: Stream a}.
    foreach (n :: Nat) -> Bisim xs ys -> takeS n xs :~: takeS n ys
bisimTake Zero _ = Refl
bisimTake (Succ n) (Bisim heads tails) = cong2 (:) heads (bisimTake n tails)

-- | A bisimulation supplies equality at any finite position.
bisimNth ::
    forall {a} {xs :: Stream a} {ys :: Stream a}.
    foreach (n :: Nat) -> Bisim xs ys -> nthS n xs :~: nthS n ys
bisimNth Zero (Bisim heads _) = heads
bisimNth (Succ n) (Bisim _ tails) = bisimNth n tails
