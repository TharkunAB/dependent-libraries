{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

-- | Certified pair projections, 'Iso' combinators, and semiring product bijections.
module Data.Tuple.Dependent (
    fst,
    snd,
    swap,
    curry,
    uncurry,
    bimapPair (..),
    firstPair (..),
    secondPair (..),
    swapInvolutive,
    pairEta,
    Iso (..),
    isoRefl,
    isoSym,
    isoTrans,
    composeLeft,
    prodCommIso,
    prodAssocIso,
    prodUnitLIso,
    prodUnitRIso,
    elimProdZeroL,
    elimProdZeroR,
    prodDistribEitherIso,
    prodDistribEitherLIso,
) where

import Data.Decision (Void, absurd)
import Data.Function.Dependent ((.))
import Data.Tuple (curry, fst (..), snd (..), swap (..), uncurry)
import Data.Type.Equality.Dependent (cong, trans, (:~:) (Refl))
import Prelude (Either (..), id)

-- | Apply two functions independently to the components of a pair.
bimapPair :: forall a b c d. (a -> c) -> (b -> d) -> (a, b) -> (c, d)
bimapPair f g (x, y) = (f x, g y)

-- | Transform the first component of a pair and preserve the second.
firstPair :: forall a b c. (a -> c) -> (a, b) -> (c, b)
firstPair f (x, y) = (f x, y)

-- | Transform the second component of a pair and preserve the first.
secondPair :: forall a b d. (b -> d) -> (a, b) -> (a, d)
secondPair g (x, y) = (x, g y)

-- | Reassociate a left-nested pair to the right.
assocPairTo :: forall a b c. ((a, b), c) -> (a, (b, c))
assocPairTo ((x, y), z) = (x, (y, z))

-- | Reassociate a right-nested pair to the left.
assocPairFrom :: forall a b c. (a, (b, c)) -> ((a, b), c)
assocPairFrom (x, (y, z)) = ((x, y), z)

-- | Drop a leading unit component from a pair.
unitPairLTo :: forall a. ((), a) -> a
unitPairLTo ((), x) = x

-- | Pair a value with a leading unit component.
unitPairLFrom :: forall a. a -> ((), a)
unitPairLFrom x = ((), x)

-- | Drop a trailing unit component from a pair.
unitPairRTo :: forall a. (a, ()) -> a
unitPairRTo (x, ()) = x

-- | Pair a value with a trailing unit component.
unitPairRFrom :: forall a. a -> (a, ())
unitPairRFrom x = (x, ())

-- | Distribute a left factor over an 'Either' sum.
distribPairEitherTo :: forall a b c. (a, Either b c) -> Either (a, b) (a, c)
distribPairEitherTo (x, Left y) = Left (x, y)
distribPairEitherTo (x, Right z) = Right (x, z)

-- | Factor a shared left component out of an 'Either' sum of pairs.
distribPairEitherFrom :: forall a b c. Either (a, b) (a, c) -> (a, Either b c)
distribPairEitherFrom (Left (x, y)) = (x, Left y)
distribPairEitherFrom (Right (x, z)) = (x, Right z)

-- | Distribute a right factor over an 'Either' sum.
distribEitherPairTo :: forall a b c. (Either a b, c) -> Either (a, c) (b, c)
distribEitherPairTo (Left x, z) = Left (x, z)
distribEitherPairTo (Right y, z) = Right (y, z)

-- | Factor a shared right component out of an 'Either' sum of pairs.
distribEitherPairFrom :: forall a b c. Either (a, c) (b, c) -> (Either a b, c)
distribEitherPairFrom (Left (x, z)) = (Left x, z)
distribEitherPairFrom (Right (y, z)) = (Right y, z)

{- | A map in each direction between @a@ and @b@, with pointwise round-trip
equality proofs. The proof fields are ordinary Haskell functions and can
be partial.

The product proofs demand the constructors in their input patterns.
For example, the pair-side proof of 'prodUnitLIso' matches the pair and
unit constructors and can return 'Refl' without evaluating the payload.
-}
data Iso a b where
    MkIso ::
        foreach (to :: a -> b) ->
        foreach (from :: b -> a) ->
        (foreach (x :: a) -> from (to x) :~: x) ->
        (foreach (y :: b) -> to (from y) :~: y) ->
        Iso a b

-- | Swapping a pair twice returns the original pair.
swapInvolutive :: forall a b. foreach (p :: (a, b)) -> swap (swap p) :~: p
swapInvolutive (_, _) = Refl

-- | Rebuilding a pair from its 'fst' and 'snd' projections returns the pair.
pairEta :: forall a b. foreach (p :: (a, b)) -> '(fst p, snd p) :~: p
pairEta (_, _) = Refl

-- | Reflexivity of type isomorphism.
isoRefl :: forall a. Iso a a
isoRefl = MkIso id id (\_ -> Refl) (\_ -> Refl)

-- | Symmetry of type isomorphism.
isoSym :: forall a b. Iso a b -> Iso b a
isoSym (MkIso to from fromTo toFrom) = MkIso from to toFrom fromTo

-- | Compose two round-trip laws using dependent function composition '(.)'.
composeLeft ::
    forall {a} {b} {c}.
    foreach (f :: a -> b) ->
    foreach (g :: b -> a) ->
    foreach (h :: b -> c) ->
    foreach (k :: c -> b) ->
    (foreach (x :: a) -> g (f x) :~: x) ->
    (foreach (y :: b) -> k (h y) :~: y) ->
    foreach (x :: a) ->
    g (k (h (f x))) :~: x
composeLeft f g _ _ gf kh x = trans (cong g ((kh . f) x)) (gf x)

-- | Transitivity of type isomorphism via dependent '(.)'.
isoTrans :: forall a b c. Iso a b -> Iso b c -> Iso a c
isoTrans (MkIso f g gf fg) (MkIso h k kh hk) =
    MkIso
        (h . f)
        (g . k)
        (composeLeft f g h k gf kh)
        (composeLeft k h g f hk fg)

-- | Commutativity of product types: @(a, b)@ is isomorphic to @(b, a)@.
prodCommIso :: forall a b. Iso (a, b) (b, a)
prodCommIso = MkIso swap swap swapInvolutive swapInvolutive

assocPairFromTo ::
    forall a b c.
    foreach (p :: ((a, b), c)) ->
    assocPairFrom (assocPairTo p) :~: p
assocPairFromTo ((_, _), _) = Refl

assocPairToFrom ::
    forall a b c.
    foreach (p :: (a, (b, c))) ->
    assocPairTo (assocPairFrom p) :~: p
assocPairToFrom (_, (_, _)) = Refl

-- | Associativity of product types: @((a, b), c)@ is isomorphic to @(a, (b, c))@.
prodAssocIso :: forall a b c. Iso ((a, b), c) (a, (b, c))
prodAssocIso = MkIso assocPairTo assocPairFrom assocPairFromTo assocPairToFrom

unitPairLFromTo :: forall a. foreach (p :: ((), a)) -> unitPairLFrom (unitPairLTo p) :~: p
unitPairLFromTo ((), _) = Refl

unitPairLToFrom :: forall a. foreach (x :: a) -> unitPairLTo (unitPairLFrom x) :~: x
unitPairLToFrom _ = Refl

-- | Left unit of product types @((), a)@ and @a@.
-- The forward map matches the unit constructor. The pair-side round trip
-- returns an outer pair constructor without evaluating the input. Reading
-- the rebuilt second field demands the original unit field.
prodUnitLIso :: forall a. Iso ((), a) a
prodUnitLIso = MkIso unitPairLTo unitPairLFrom unitPairLFromTo unitPairLToFrom

unitPairRFromTo :: forall a. foreach (p :: (a, ())) -> unitPairRFrom (unitPairRTo p) :~: p
unitPairRFromTo (_, ()) = Refl

unitPairRToFrom :: forall a. foreach (x :: a) -> unitPairRTo (unitPairRFrom x) :~: x
unitPairRToFrom _ = Refl

-- | Right unit of product types: @(a, ())@ is isomorphic to @a@.
prodUnitRIso :: forall a. Iso (a, ()) a
prodUnitRIso = MkIso unitPairRTo unitPairRFrom unitPairRFromTo unitPairRToFrom

-- | Left annihilation of product types by 'Void'.
elimProdZeroL :: forall a b. (Void, a) -> b
elimProdZeroL (v, _) = absurd v

-- | Right annihilation of product types by 'Void'.
elimProdZeroR :: forall a b. (a, Void) -> b
elimProdZeroR (_, v) = absurd v

distribPairEitherFromTo ::
    forall a b c.
    foreach (p :: (a, Either b c)) ->
    distribPairEitherFrom (distribPairEitherTo p) :~: p
distribPairEitherFromTo (_, Left _) = Refl
distribPairEitherFromTo (_, Right _) = Refl

distribPairEitherToFrom ::
    forall a b c.
    foreach (s :: Either (a, b) (a, c)) ->
    distribPairEitherTo (distribPairEitherFrom s) :~: s
distribPairEitherToFrom (Left (_, _)) = Refl
distribPairEitherToFrom (Right (_, _)) = Refl

-- | Left distributivity of products over 'Either' sums.
prodDistribEitherIso :: forall a b c. Iso (a, Either b c) (Either (a, b) (a, c))
prodDistribEitherIso =
    MkIso
        distribPairEitherTo
        distribPairEitherFrom
        distribPairEitherFromTo
        distribPairEitherToFrom

distribEitherPairFromTo ::
    forall a b c.
    foreach (p :: (Either a b, c)) ->
    distribEitherPairFrom (distribEitherPairTo p) :~: p
distribEitherPairFromTo (Left _, _) = Refl
distribEitherPairFromTo (Right _, _) = Refl

distribEitherPairToFrom ::
    forall a b c.
    foreach (s :: Either (a, c) (b, c)) ->
    distribEitherPairTo (distribEitherPairFrom s) :~: s
distribEitherPairToFrom (Left (_, _)) = Refl
distribEitherPairToFrom (Right (_, _)) = Refl

-- | Right distributivity of products over 'Either' sums.
prodDistribEitherLIso :: forall a b c. Iso (Either a b, c) (Either (a, c) (b, c))
prodDistribEitherLIso =
    MkIso
        distribEitherPairTo
        distribEitherPairFrom
        distribEitherPairFromTo
        distribEitherPairToFrom
