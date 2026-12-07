{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Indexed universal ('All'), binary pointwise ('All2'), and existential
('Any') list predicates, typed context membership ('Elem'), positional list
lookup ('Lookup'), and prefix/drop witnesses ('Prefix', 'Drop').
-}
module Data.List.Dependent.All (
    -- * Unary universal and existential predicates
    All (..),
    Any (..),
    Elem,
    lookupAll (..),
    tabulateAll,
    mapAll (..),
    mapAny (..),
    allAppend,
    splitAllAppend,
    decAll,
    decAny,
    decElem,

    -- * Positional list lookup
    Lookup (..),
    Found (..),
    lookupAt,
    ShiftNat (..),
    NatTable (..),
    lookupNTWith,
    lookupNT,
    mapNT,
    buildFoundTable,
    lookupUnique,
    lookupMap,
    lookupAppendL,
    lookupAppendR,
    lookupToElem,

    -- * Binary pointwise list relation
    All2 (..),
    all2Refl,
    all2Sym,
    all2Trans,
    all2Map,
    all2Append,
    all2Lookup,
    decAll2,

    -- * Prefix and drop witnesses
    Prefix (..),
    prefixRefl,
    prefixTrans,
    prefixAppend,
    prefixLookup,
    Drop (..),
    dropUnique,
    dropAppend,
    dropLookup,
) where

import Data.Decision (Dec (No, Yes), DecEq (decEq))
import Data.Kind (Type)
import Data.List.Dependent (map (..), size (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import GHC.Matchability (Matchability)
import Prelude (Maybe (..), (++) (..))

-- | Evidence that predicate @p@ holds for every element of a list.
type All :: forall {a} {m :: Matchability}. (a %m -> Type) -> [a] -> Type
data All p xs where
    AllNil :: forall {a} {m :: Matchability} {p :: a %m -> Type}. All p '[]
    AllCons ::
        forall {a} {m :: Matchability} {p :: a %m -> Type} {x :: a} {xs :: [a]}.
        p x -> All p xs -> All p (x : xs)

-- | Evidence that predicate @p@ holds for at least one element of a list.
type Any :: forall {a} {m :: Matchability}. (a %m -> Type) -> [a] -> Type
data Any p xs where
    Here ::
        forall {a} {m :: Matchability} {p :: a %m -> Type} {x :: a} {xs :: [a]}.
        p x -> Any p (x : xs)
    There ::
        forall {a} {m :: Matchability} {p :: a %m -> Type} {x :: a} {xs :: [a]}.
        Any p xs -> Any p (x : xs)

-- | Typed list membership: @Elem x xs@ witnesses an occurrence of @x@ in @xs@.
type Elem :: forall {a}. a -> [a] -> Type
type Elem x xs = Any ((:~:) x) xs

-- | Extract the predicate evidence at a membership position 'Elem'.
lookupAll ::
    forall {a} {m :: Matchability} {p :: a %m -> Type} {x :: a} {xs :: [a]}.
    All p xs -> Elem x xs -> p x
lookupAll AllNil ix = case ix of {}
lookupAll (AllCons px _) (Here Refl) = px
lookupAll (AllCons _ pxs) (There i) = lookupAll pxs i

-- | Witness that @ys@ is a suffix of @xs@, used to lift 'Elem' without wrapping closures.
data Suffix (ys :: [a]) (xs :: [a]) where
    SuffixRefl :: forall {a} {xs :: [a]}. Suffix xs xs
    SuffixStep ::
        forall {a} {y :: a} {ys :: [a]} {xs :: [a]}.
        !(Suffix (y : ys) xs) ->
        Suffix ys xs

liftElem :: forall {a} {x :: a} {ys :: [a]} {xs :: [a]}. Suffix ys xs -> Elem x ys -> Elem x xs
liftElem SuffixRefl e = e
liftElem (SuffixStep s) e = liftElem s (There e)

-- | Build @All p xs@ when @p@ holds at every membership position of @xs@.
tabulateAll ::
    forall {a} {m :: Matchability} {p :: a %m -> Type}.
    foreach (xs :: [a]) ->
    (forall (x :: a). Elem x xs -> p x) ->
    All p xs
tabulateAll xs0 f = go xs0 SuffixRefl
  where
    go :: foreach (ys :: [a]) -> Suffix ys xs0 -> All p ys
    go [] _ = AllNil
    go (_ : ys) suf = AllCons (f (liftElem suf (Here Refl))) (go ys (SuffixStep suf))

-- | Transform universal list evidence pointwise across the list.
mapAll ::
    forall
        {a}
        {m1 :: Matchability}
        {m2 :: Matchability}
        {p :: a %m1 -> Type}
        {q :: a %m2 -> Type}
        {xs :: [a]}.
    (forall {x :: a}. p x -> q x) ->
    All p xs ->
    All q xs
mapAll _ AllNil = AllNil
mapAll f (AllCons px pxs) = AllCons (f px) (mapAll f pxs)

-- | Transform existential list evidence at the selected element.
mapAny ::
    forall
        {a}
        {m1 :: Matchability}
        {m2 :: Matchability}
        {p :: a %m1 -> Type}
        {q :: a %m2 -> Type}
        {xs :: [a]}.
    (forall {x :: a}. p x -> q x) ->
    Any p xs ->
    Any q xs
mapAny f (Here px) = Here (f px)
mapAny f (There ix) = There (mapAny f ix)

-- | Combine universal evidence across two concatenated lists.
allAppend ::
    forall {a} {m :: Matchability} {p :: a %m -> Type} {xs :: [a]} {ys :: [a]}.
    All p xs -> All p ys -> All p (xs ++ ys)
allAppend AllNil pys = pys
allAppend (AllCons px pxs) pys = AllCons px (allAppend pxs pys)

-- | Split universal evidence for @xs ++ ys@ into evidence for @xs@ and @ys@.
splitAllAppend ::
    forall {a} {m :: Matchability} {p :: a %m -> Type} (ys :: [a]).
    foreach (xs :: [a]) ->
    All p (xs ++ ys) -> (All p xs, All p ys)
splitAllAppend [] pys = (AllNil, pys)
splitAllAppend (_ : xs) (AllCons px rest) =
    case splitAllAppend xs rest of
        (pxs, pys) -> (AllCons px pxs, pys)

-- | Decide whether @All p xs@ holds given a decision procedure for @p@.
decAll ::
    forall {a} {m :: Matchability} {p :: a %m -> Type}.
    (foreach (x :: a) -> Dec (p x)) ->
    foreach (xs :: [a]) ->
    Dec (All p xs)
decAll _ [] = Yes AllNil
decAll decP (x : xs) = case decP x of
    No notPx -> No (\case AllCons px _ -> notPx px)
    Yes px -> case decAll decP xs of
        Yes pxs -> Yes (AllCons px pxs)
        No notPxs -> No (\case AllCons _ pxs -> notPxs pxs)

-- | Decide whether @Any p xs@ holds given a decision procedure for @p@.
decAny ::
    forall {a} {m :: Matchability} {p :: a %m -> Type}.
    (foreach (x :: a) -> Dec (p x)) ->
    foreach (xs :: [a]) ->
    Dec (Any p xs)
decAny _ [] = No (\case {})
decAny decP (x : xs) = case decP x of
    Yes px -> Yes (Here px)
    No notPx -> case decAny decP xs of
        Yes ix -> Yes (There ix)
        No notAny ->
            No
                ( \case
                    Here px -> notPx px
                    There ix -> notAny ix
                )

-- | Decide whether @x@ occurs in @xs@ when @a@ has decidable equality.
decElem ::
    forall {a}.
    (DecEq a) =>
    foreach (x :: a) ->
    foreach (xs :: [a]) ->
    Dec (Elem x xs)
decElem _ [] = No (\case {})
decElem x (y : ys) = case decEq x y of
    Yes eq -> Yes (Here eq)
    No notEq -> case decElem x ys of
        Yes ix -> Yes (There ix)
        No notAny ->
            No
                ( \case
                    Here eq -> notEq eq
                    There ix -> notAny ix
                )

-- | Positional list lookup: @Lookup xs i x@ witnesses that @x@ is at index @i@ in @xs@.
data Lookup (xs :: [a]) (i :: Nat) (x :: a) where
    LHere :: forall {a} {x :: a} {xs :: [a]}. Lookup (x : xs) Zero x
    LThere ::
        forall {a} {y :: a} {xs :: [a]} {i :: Nat} {x :: a}.
        Lookup xs i x ->
        Lookup (y : xs) (Succ i) x

-- | Existential witness that pairs the retained element at index @i@ with its 'Lookup' proof.
data Found (xs :: [a]) (i :: Nat) where
    Found ::
        forall {a} {xs :: [a]} {i :: Nat}.
        foreach (x :: a) ->
        Lookup xs i x ->
        Found xs i

-- | Look up the retained element and positional proof at index @i@.
lookupAt :: forall {a}. foreach (xs :: [a]) -> foreach (i :: Nat) -> Maybe (Found xs i)
lookupAt [] _ = Nothing
lookupAt (x : _) Zero = Just (Found x LHere)
lookupAt (_ : xs) (Succ i) = case lookupAt xs i of
    Nothing -> Nothing
    Just (Found x p) -> Just (Found x (LThere p))

-- | Shift a 'Nat'-indexed family by one position for 'NatTable'.
type ShiftNat :: (Nat -> Type) -> Nat -> Type
newtype ShiftNat p n = MkShiftNat (p (Succ n))

-- | Pure algebraic table of shared 'Nat'-indexed values with zero-allocation CPS lookup.
type NatTable :: (Nat -> Type) -> Type
data NatTable p where
    NTNil :: forall {p :: Nat -> Type}. NatTable p
    NTCons :: forall {p :: Nat -> Type}. p Zero -> NatTable (ShiftNat p) -> NatTable p

-- | Look up index @i@ in a 'NatTable' with continuation passing and zero intermediate allocation.
lookupNTWith ::
    forall {p :: Nat -> Type} {r :: Type}.
    NatTable p ->
    foreach (i :: Nat) ->
    r ->
    (p i -> r) ->
    r
lookupNTWith NTNil _ z _ = z
lookupNTWith (NTCons x _) Zero _ k = k x
lookupNTWith (NTCons _ rest) (Succ i) z k = lookupNTWith rest i z (\(MkShiftNat y) -> k y)

-- | Look up index @i@ in a 'NatTable'.
lookupNT :: forall {p :: Nat -> Type}. NatTable p -> foreach (i :: Nat) -> Maybe (p i)
lookupNT tbl i = lookupNTWith tbl i Nothing Just

-- | Apply a natural transformation to every entry of a 'NatTable'.
mapNT ::
    forall {p :: Nat -> Type} {q :: Nat -> Type}.
    (forall (n :: Nat). p n -> q n) ->
    NatTable p ->
    NatTable q
mapNT _ NTNil = NTNil
mapNT f (NTCons x rest) = NTCons (f x) (mapNT (\(MkShiftNat y) -> MkShiftNat (f y)) rest)

-- | Precompute a shared table of 'Found' proofs for every position of @xs@.
buildFoundTable :: forall {a}. foreach (xs :: [a]) -> NatTable (Found xs)
buildFoundTable [] = NTNil
buildFoundTable (x : xs) =
    NTCons
        (Found x LHere)
        (mapNT (\(Found y p) -> MkShiftNat (Found y (LThere p))) (buildFoundTable xs))

-- | Positional lookup at a given index determines the element uniquely.
lookupUnique ::
    forall {a} {xs :: [a]} {i :: Nat} {x :: a} {y :: a}.
    Lookup xs i x ->
    Lookup xs i y ->
    x :~: y
lookupUnique LHere LHere = Refl
lookupUnique (LThere p) (LThere q) = lookupUnique p q

-- | Map a function over a positional lookup witness.
lookupMap ::
    forall {a} {b} (f :: a -> b) {xs :: [a]} {i :: Nat} {x :: a}.
    Lookup xs i x ->
    Lookup (map f xs) i (f x)
lookupMap LHere = LHere
lookupMap (LThere p) = LThere (lookupMap p)

-- | Weaken a positional lookup into the left operand of list append.
lookupAppendL ::
    forall {a} {xs :: [a]} {ys :: [a]} {i :: Nat} {x :: a}.
    Lookup xs i x ->
    Lookup (xs ++ ys) i x
lookupAppendL LHere = LHere
lookupAppendL (LThere p) = LThere (lookupAppendL p)

-- | Shift a positional lookup into the right operand of list append.
lookupAppendR ::
    forall {a} {ys :: [a]} {i :: Nat} {x :: a}.
    foreach (xs :: [a]) ->
    Lookup ys i x ->
    Lookup (xs ++ ys) (plus (size xs) i) x
lookupAppendR [] p = p
lookupAppendR (_ : xs) p = LThere (lookupAppendR xs p)

-- | Forget the position index of 'Lookup' to obtain membership 'Elem'.
lookupToElem ::
    forall {a} {xs :: [a]} {i :: Nat} {x :: a}.
    Lookup xs i x ->
    Elem x xs
lookupToElem LHere = Here Refl
lookupToElem (LThere p) = There (lookupToElem p)

-- | Pointwise binary relation lifting across two equal-length lists.
data All2 (r :: a -> b -> Type) (xs :: [a]) (ys :: [b]) where
    ANil2 :: forall {a} {b} {r :: a -> b -> Type}. All2 r '[] '[]
    ACons2 ::
        forall {a} {b} {r :: a -> b -> Type} {x :: a} {y :: b} {xs :: [a]} {ys :: [b]}.
        r x y ->
        All2 r xs ys ->
        All2 r (x : xs) (y : ys)

-- | Reflexivity of 'All2' given elementwise reflexivity.
all2Refl ::
    forall {a} {r :: a -> a -> Type}.
    (foreach (x :: a) -> r x x) ->
    foreach (xs :: [a]) ->
    All2 r xs xs
all2Refl _ [] = ANil2
all2Refl refl (x : xs) = ACons2 (refl x) (all2Refl refl xs)

-- | Symmetry of 'All2' given elementwise symmetry.
all2Sym ::
    forall {a} {b} {r :: a -> b -> Type} {s :: b -> a -> Type} {xs :: [a]} {ys :: [b]}.
    (forall {x :: a} {y :: b}. r x y -> s y x) ->
    All2 r xs ys ->
    All2 s ys xs
all2Sym _ ANil2 = ANil2
all2Sym symR (ACons2 rxy rest) = ACons2 (symR rxy) (all2Sym symR rest)

-- | Transitivity of 'All2' given elementwise transitivity.
all2Trans ::
    forall
        {a}
        {b}
        {c}
        {r :: a -> b -> Type}
        {s :: b -> c -> Type}
        {t :: a -> c -> Type}
        {xs :: [a]}
        {ys :: [b]}
        {zs :: [c]}.
    (forall {x :: a} {y :: b} {z :: c}. r x y -> s y z -> t x z) ->
    All2 r xs ys ->
    All2 s ys zs ->
    All2 t xs zs
all2Trans _ ANil2 ANil2 = ANil2
all2Trans tr (ACons2 rxy rRest) (ACons2 syz sRest) =
    ACons2 (tr rxy syz) (all2Trans tr rRest sRest)

-- | Transform a pointwise binary relation over two lists.
all2Map ::
    forall {a} {b} {r :: a -> b -> Type} {s :: a -> b -> Type} {xs :: [a]} {ys :: [b]}.
    (forall {x :: a} {y :: b}. r x y -> s x y) ->
    All2 r xs ys ->
    All2 s xs ys
all2Map _ ANil2 = ANil2
all2Map f (ACons2 rxy rest) = ACons2 (f rxy) (all2Map f rest)

-- | Concatenate two pointwise binary list witnesses.
all2Append ::
    forall {a} {b} {r :: a -> b -> Type} {xs1 :: [a]} {ys1 :: [b]} {xs2 :: [a]} {ys2 :: [b]}.
    All2 r xs1 ys1 ->
    All2 r xs2 ys2 ->
    All2 r (xs1 ++ xs2) (ys1 ++ ys2)
all2Append ANil2 rhs = rhs
all2Append (ACons2 rxy rest) rhs = ACons2 rxy (all2Append rest rhs)

-- | Project the elementwise relation @r x y@ at a shared index @i@.
all2Lookup ::
    forall {a} {b} {r :: a -> b -> Type} {xs :: [a]} {ys :: [b]} {i :: Nat} {x :: a} {y :: b}.
    All2 r xs ys ->
    Lookup xs i x ->
    Lookup ys i y ->
    r x y
all2Lookup ANil2 p _ = case p of {}
all2Lookup (ACons2 rxy _) LHere LHere = rxy
all2Lookup (ACons2 _ rest) (LThere px) (LThere py) = all2Lookup rest px py

-- | Decide whether @All2 r xs ys@ holds given a decision procedure for @r@.
decAll2 ::
    forall {a} {b} {r :: a -> b -> Type}.
    (foreach (x :: a) -> foreach (y :: b) -> Dec (r x y)) ->
    foreach (xs :: [a]) ->
    foreach (ys :: [b]) ->
    Dec (All2 r xs ys)
decAll2 _ [] [] = Yes ANil2
decAll2 _ [] (_ : _) = No (\case {})
decAll2 _ (_ : _) [] = No (\case {})
decAll2 decR (x : xs') (y : ys') = case decR x y of
    No notRxy -> No (\case ACons2 rxy _ -> notRxy rxy)
    Yes rxy -> case decAll2 decR xs' ys' of
        Yes rest -> Yes (ACons2 rxy rest)
        No notRest -> No (\case ACons2 _ rest -> notRest rest)

-- | Evidence that @xs@ is a prefix of @ys@.
data Prefix (xs :: [a]) (ys :: [a]) where
    PrefixNil :: forall {a} {ys :: [a]}. Prefix '[] ys
    PrefixCons ::
        forall {a} {x :: a} {xs :: [a]} {ys :: [a]}.
        Prefix xs ys ->
        Prefix (x : xs) (x : ys)

-- | Every list is a prefix of itself.
prefixRefl :: forall {a}. foreach (xs :: [a]) -> Prefix xs xs
prefixRefl [] = PrefixNil
prefixRefl (_ : xs) = PrefixCons (prefixRefl xs)

-- | Transitivity of list prefix evidence.
prefixTrans ::
    forall {a} {xs :: [a]} {ys :: [a]} {zs :: [a]}.
    Prefix xs ys ->
    Prefix ys zs ->
    Prefix xs zs
prefixTrans PrefixNil _ = PrefixNil
prefixTrans (PrefixCons p) (PrefixCons q) = PrefixCons (prefixTrans p q)

-- | Any list @xs@ is a prefix of @xs ++ ys@.
prefixAppend :: forall {a} {ys :: [a]}. foreach (xs :: [a]) -> Prefix xs (xs ++ ys)
prefixAppend [] = PrefixNil
prefixAppend (_ : xs) = PrefixCons (prefixAppend xs)

-- | Transport a positional lookup from a prefix @xs@ into @ys@.
prefixLookup ::
    forall {a} {xs :: [a]} {ys :: [a]} {i :: Nat} {x :: a}.
    Prefix xs ys ->
    Lookup xs i x ->
    Lookup ys i x
prefixLookup PrefixNil p = case p of {}
prefixLookup (PrefixCons _) LHere = LHere
prefixLookup (PrefixCons p) (LThere l) = LThere (prefixLookup p l)

-- | Evidence that dropping @n@ elements from @xs@ yields suffix @ys@.
data Drop (n :: Nat) (xs :: [a]) (ys :: [a]) where
    DropZero :: forall {a} {xs :: [a]}. Drop Zero xs xs
    DropSucc ::
        forall {a} {n :: Nat} {x :: a} {xs :: [a]} {ys :: [a]}.
        Drop n xs ys ->
        Drop (Succ n) (x : xs) ys

-- | Dropping @n@ elements from @xs@ determines the suffix uniquely.
dropUnique ::
    forall {a} {n :: Nat} {xs :: [a]} {ys :: [a]} {zs :: [a]}.
    Drop n xs ys ->
    Drop n xs zs ->
    ys :~: zs
dropUnique DropZero DropZero = Refl
dropUnique (DropSucc p) (DropSucc q) = dropUnique p q

-- | Dropping @size xs@ elements from @xs ++ ys@ yields @ys@.
dropAppend :: forall {a} {ys :: [a]}. foreach (xs :: [a]) -> Drop (size xs) (xs ++ ys) ys
dropAppend [] = DropZero
dropAppend (_ : xs) = DropSucc (dropAppend xs)

-- | Shift a positional lookup in a suffix @ys@ back into the full list @xs@.
dropLookup ::
    forall {a} {n :: Nat} {xs :: [a]} {ys :: [a]} {i :: Nat} {x :: a}.
    Drop n xs ys ->
    Lookup ys i x ->
    Lookup xs (plus n i) x
dropLookup DropZero p = p
dropLookup (DropSucc d) p = LThere (dropLookup d p)
