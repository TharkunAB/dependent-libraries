{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}

{- | Indexed list membership ('Lookup'), structural length ('Len'), indexed
insertion ('Insert'), de Bruijn / simplicial coface shifting ('shiftVar') and
thickening ('thick'), bounded 'Fin' shifting ('shiftFinAt') and constructive
McBride thickening ('ThickFinView', 'thickFinView', 'thickFin'), and
order-preserving injections ('Thin').
-}
module Data.List.Thinning.Dependent (
    -- * Indexed list membership, length, and insertion
    Lookup (..),
    LookupAt (..),
    lookupUnique,
    lookupDec,
    Len (..),
    lenUnique,
    lengthToLen,
    lenEqLength,
    lookupLtLen,
    Insert (..),
    insertLen,
    insertLookupHere,
    insertLookupShift,
    insertLookupThick,

    -- * Natural-number shifting and thickening algebra
    maybeSucc (..),
    shiftVar (..),
    thick (..),
    shiftVarLt,
    shiftVarLtE,
    shiftVarGe,
    shiftVarGeE,
    leShiftVar,
    shiftVarNotEq,
    shiftVarInj,
    shiftVarMonoLe,
    shiftVarMonoLeE,
    shiftVarMonoLt,
    shiftVarMonoLtE,
    shiftVarShiftVar,
    shiftVarShiftVarE,
    thickEq,
    thickLt,
    thickLtE,
    thickGt,
    thickGtE,
    thickShiftVar,
    shiftVarThick,
    Thicked (..),
    ThickNeq (..),
    neqShift,
    neqShifted,
    neqThick,
    thickNeqZero,
    thickNeqSucc,
    thickNeq,
    adjacentShiftVar,
    neqThickShiftSucc,
    neqShiftBelow,
    neqThickBelow,
    shiftVarBound,
    thickBound,

    -- * Bounded Fin shifting and constructive thickening
    maybeFS (..),
    shiftFinAt (..),
    thickFin (..),
    finToNatShift,
    thickFinEq,
    thickFinShift,
    shiftFinThick,
    ThickFinView (..),
    thickFinView,

    -- * Order-preserving injections (thinnings)
    Thin (..),
    IdThin,
    CofaceThin,
    idThin,
    cofaceThin,
    compThin (..),
    thinFin (..),
    idThinL,
    idThinR,
    compThinAssoc,
    thinFinId,
    thinFinComp,
    thinFinCoface,
) where

import Data.Decision (Dec (..), Not, absurd)
import Data.Fin.Dependent (Fin (..), absurdFinZero, finToNat (..))
import Data.List.Dependent (size (..))
import Data.List.Dependent.All (Lookup (..), lookupUnique)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Dependent.Properties (congSucc, succInjective)
import Data.Nat.Order.Dependent (Neq (..), invNeqSucc, leRefl, leSuccR, ltZeroSucc, neqIrrefl, neqSucc)
import Data.Type.Equality.Dependent (Inspect (..), cong, inspect, (:~:) (Refl))
import Prelude (Maybe (..))

-- | Existential witness that some element exists at index @i@ in list @xs@.
data LookupAt (xs :: [a]) (i :: Nat) where
    MkLookupAt :: forall {a} {xs :: [a]} {i :: Nat} {x :: a}. Lookup xs i x -> LookupAt xs i

-- | Decide whether list @xs@ has an element at index @i@.
lookupDec :: forall {a}. foreach (xs :: [a]) -> foreach (i :: Nat) -> Dec (LookupAt xs i)
lookupDec [] _ = No (\case MkLookupAt p -> case p of {})
lookupDec (_ : _) Zero = Yes (MkLookupAt LHere)
lookupDec (_ : xs) (Succ i) = case lookupDec xs i of
    Yes (MkLookupAt p) -> Yes (MkLookupAt (LThere p))
    No contra -> No (\case MkLookupAt (LThere p) -> contra (MkLookupAt p))

-- | Structural proof that list @xs@ has length @k@.
data Len (xs :: [a]) (k :: Nat) where
    LenNil :: forall {a}. Len ('[] :: [a]) Zero
    LenCons :: forall {a} {x :: a} {xs :: [a]} {k :: Nat}. Len xs k -> Len (x : xs) (Succ k)

-- | A list has a unique structural length.
lenUnique :: forall {a} {xs :: [a]} {m :: Nat} {n :: Nat}. Len xs m -> Len xs n -> m :~: n
lenUnique LenNil LenNil = Refl
lenUnique (LenCons p) (LenCons q) = congSucc (lenUnique p q)

-- | Construct a structural length proof matching 'size'.
lengthToLen :: forall {a}. foreach (xs :: [a]) -> Len xs (size xs)
lengthToLen [] = LenNil
lengthToLen (_ : xs) = LenCons (lengthToLen xs)

-- | Structural length agrees with the certified 'size' function.
lenEqLength :: forall {a} {xs :: [a]} {k :: Nat}. Len xs k -> size xs :~: k
lenEqLength LenNil = Refl
lenEqLength (LenCons p) = congSucc (lenEqLength p)

-- | Any valid lookup index is strictly below the list's length.
lookupLtLen :: forall {a} {xs :: [a]} {i :: Nat} {x :: a} {k :: Nat}. Lookup xs i x -> Len xs k -> LTNat i k
lookupLtLen LHere (LenCons _) = ltZeroSucc
lookupLtLen (LThere p) (LenCons l) = LESucc (lookupLtLen p l)

-- | Proof that inserting element @x@ into @xs@ at index @i@ yields @ys@.
data Insert (xs :: [a]) (i :: Nat) (x :: a) (ys :: [a]) where
    InsertHere :: forall {a} {xs :: [a]} {x :: a}. Insert xs Zero x (x : xs)
    InsertThere ::
        forall {a} {y :: a} {xs :: [a]} {i :: Nat} {x :: a} {ys :: [a]}.
        Insert xs i x ys ->
        Insert (y : xs) (Succ i) x (y : ys)

-- | Inserting an element increments the list's length by one.
insertLen ::
    forall {a} {xs :: [a]} {i :: Nat} {x :: a} {ys :: [a]} {k :: Nat}.
    Insert xs i x ys ->
    Len xs k ->
    Len ys (Succ k)
insertLen InsertHere l = LenCons l
insertLen (InsertThere ins) (LenCons l) = LenCons (insertLen ins l)

-- | Looking up the insertion position recovers the inserted element.
insertLookupHere ::
    forall {a} {xs :: [a]} {i :: Nat} {x :: a} {ys :: [a]}.
    Insert xs i x ys ->
    Lookup ys i x
insertLookupHere InsertHere = LHere
insertLookupHere (InsertThere ins) = LThere (insertLookupHere ins)

-- | Shifting an existing index past an insertion preserves the looked-up element.
insertLookupShift ::
    forall {a} {xs :: [a]} {c :: Nat} {y :: a} {ys :: [a]} {i :: Nat} {x :: a}.
    Insert xs c y ys ->
    Lookup xs i x ->
    Lookup ys (shiftVar c i) x
insertLookupShift InsertHere p = LThere p
insertLookupShift (InsertThere _) LHere = LHere
insertLookupShift (InsertThere ins) (LThere p) = LThere (insertLookupShift ins p)

-- | Thickening an index after an insertion recovers its pre-insertion lookup.
insertLookupThick ::
    forall {a} {xs :: [a]} {y :: a} {ys :: [a]} {x :: a}.
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    Insert xs c y ys ->
    Lookup ys i x ->
    thick c i :~: Just j ->
    Lookup xs j x
insertLookupThick Zero Zero _ InsertHere LHere eq = case eq of {}
insertLookupThick Zero (Succ _) _ InsertHere (LThere p) Refl = p
insertLookupThick (Succ _) Zero _ (InsertThere _) LHere Refl = LHere
insertLookupThick (Succ c) (Succ i) _ (InsertThere ins) (LThere p) eq =
    case thick c i of
        Nothing -> case eq of {}
        Just j' -> case eq of
            Refl -> LThere (insertLookupThick c i j' ins p Refl)

-- | Map 'Succ' over @Maybe Nat@ using first-order pattern matching.
maybeSucc :: Maybe Nat -> Maybe Nat
maybeSucc Nothing = Nothing
maybeSucc (Just n) = Just (Succ n)

-- | Map 'FS' over @Maybe (Fin n)@ using first-order pattern matching.
maybeFS :: forall {n :: Nat}. Maybe (Fin n) -> Maybe (Fin (Succ n))
maybeFS Nothing = Nothing
maybeFS (Just i) = Just (FS i)

{- | Coface map on Peano naturals: increment every index @i >= c@ by one and
leave every index @i < c@ unchanged.
-}
shiftVar :: Nat -> Nat -> Nat
shiftVar Zero n = Succ n
shiftVar (Succ _) Zero = Zero
shiftVar (Succ c) (Succ n) = Succ (shiftVar c n)

{- | Partial inverse (thickening) to 'shiftVar' at cutoff @c@: returns 'Nothing'
when @i == c@, @Just i@ when @i < c@, and @Just (i - 1)@ when @i > c@.
-}
thick :: Nat -> Nat -> Maybe Nat
thick Zero Zero = Nothing
thick Zero (Succ n) = Just n
thick (Succ _) Zero = Just Zero
thick (Succ c) (Succ n) = maybeSucc (thick c n)

{- | Elementary coface injection on bounded positions: inserts a gap at cutoff
@c :: Fin (Succ n)@, mapping @Fin n@ monotonically into @Fin (Succ n)@.
-}
shiftFinAt :: forall {n :: Nat}. Fin (Succ n) -> Fin n -> Fin (Succ n)
shiftFinAt FZ i = FS i
shiftFinAt (FS _) FZ = FZ
shiftFinAt (FS c) (FS i) = FS (shiftFinAt c i)

{- | Partial inverse (McBride thickening) to 'shiftFinAt' on bounded positions:
returns 'Nothing' when @i == c@, otherwise lowers @i@ into @Fin n@.
-}
thickFin :: forall {n :: Nat}. Fin (Succ n) -> Fin (Succ n) -> Maybe (Fin n)
thickFin FZ FZ = Nothing
thickFin FZ (FS i) = Just i
thickFin (FS c) FZ = case c of
    FZ -> Just FZ
    FS _ -> Just FZ
thickFin (FS c) (FS i) = case c of
    FZ -> maybeFS (thickFin FZ i)
    FS c' -> maybeFS (thickFin (FS c') i)

-- | Order-preserving injection from @Fin m@ into @Fin n@ (a morphism in Delta_+).
data Thin (m :: Nat) (n :: Nat) where
    TNil :: Thin Zero Zero
    TKeep :: forall {m :: Nat} {n :: Nat}. Thin m n -> Thin (Succ m) (Succ n)
    TDrop :: forall {m :: Nat} {n :: Nat}. Thin m n -> Thin m (Succ n)

-- | Compose two order-preserving injections.
compThin :: forall {k :: Nat} {m :: Nat} {n :: Nat}. Thin m n -> Thin k m -> Thin k n
compThin TNil TNil = TNil
compThin (TDrop th1) th2 = TDrop (compThin th1 th2)
compThin (TKeep th1) (TDrop th2) = TDrop (compThin th1 th2)
compThin (TKeep th1) (TKeep th2) = TKeep (compThin th1 th2)

-- | Apply an order-preserving injection to a bounded position.
thinFin :: forall {m :: Nat} {n :: Nat}. Thin m n -> Fin m -> Fin n
thinFin TNil i = case i of {}
thinFin (TDrop th) i = FS (thinFin th i)
thinFin (TKeep _) FZ = FZ
thinFin (TKeep th) (FS i) = FS (thinFin th i)

-- | Below cutoff @c@, 'shiftVar' is the identity.
shiftVarLt :: foreach (c :: Nat) -> foreach (i :: Nat) -> LTNat i c -> shiftVar c i :~: i
shiftVarLt Zero _ lt = case lt of {}
shiftVarLt (Succ _) Zero _ = Refl
shiftVarLt (Succ c) (Succ i) (LESucc lt) = congSucc (shiftVarLt c i lt)

-- | Erased-index variant of 'shiftVarLt' recursing directly on @LTNat i c@.
shiftVarLtE :: forall {c :: Nat} {i :: Nat}. LTNat i c -> shiftVar c i :~: i
shiftVarLtE (LESucc LEZero) = Refl
shiftVarLtE (LESucc lt@(LESucc _)) = congSucc (shiftVarLtE lt)

-- | At or above cutoff @c@, 'shiftVar' adds one.
shiftVarGe :: foreach (c :: Nat) -> foreach (i :: Nat) -> LE c i -> shiftVar c i :~: Succ i
shiftVarGe Zero _ _ = Refl
shiftVarGe (Succ _) Zero le = case le of {}
shiftVarGe (Succ c) (Succ i) (LESucc le) = congSucc (shiftVarGe c i le)

-- | Erased-index variant of 'shiftVarGe' recursing directly on @LE c i@.
shiftVarGeE :: forall {c :: Nat} {i :: Nat}. LE c i -> shiftVar c i :~: Succ i
shiftVarGeE LEZero = Refl
shiftVarGeE (LESucc le) = congSucc (shiftVarGeE le)

-- | Shifting never decreases an index.
leShiftVar :: foreach (c :: Nat) -> foreach (i :: Nat) -> LE i (shiftVar c i)
leShiftVar Zero i = leSuccR (leRefl i)
leShiftVar (Succ _) Zero = LEZero
leShiftVar (Succ c) (Succ i) = LESucc (leShiftVar c i)

-- | The cutoff @c@ never lies in the image of @shiftVar c@.
shiftVarNotEq :: foreach (c :: Nat) -> foreach (i :: Nat) -> Not (shiftVar c i :~: c)
shiftVarNotEq Zero _ eq = case eq of {}
shiftVarNotEq (Succ _) Zero eq = case eq of {}
shiftVarNotEq (Succ c) (Succ i) eq = shiftVarNotEq c i (succInjective eq)

-- | 'shiftVar' is injective at every cutoff.
shiftVarInj ::
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    shiftVar c i :~: shiftVar c j ->
    i :~: j
shiftVarInj Zero _ _ eq = succInjective eq
shiftVarInj (Succ _) Zero Zero _ = Refl
shiftVarInj (Succ _) Zero (Succ _) eq = case eq of {}
shiftVarInj (Succ _) (Succ _) Zero eq = case eq of {}
shiftVarInj (Succ c) (Succ i) (Succ j) eq = congSucc (shiftVarInj c i j (succInjective eq))

-- | 'shiftVar' is monotone with respect to 'LE'.
shiftVarMonoLe ::
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    LE i j ->
    LE (shiftVar c i) (shiftVar c j)
shiftVarMonoLe Zero _ _ le = LESucc le
shiftVarMonoLe (Succ _) Zero Zero LEZero = LEZero
shiftVarMonoLe (Succ _) Zero (Succ _) LEZero = LEZero
shiftVarMonoLe (Succ c) (Succ i) (Succ j) (LESucc le) = LESucc (shiftVarMonoLe c i j le)

-- | Erased-endpoint variant of 'shiftVarMonoLe' requiring only the cutoff @c@.
shiftVarMonoLeE ::
    forall {i :: Nat} {j :: Nat}.
    foreach (c :: Nat) ->
    LE i j ->
    LE (shiftVar c i) (shiftVar c j)
shiftVarMonoLeE Zero le = LESucc le
shiftVarMonoLeE (Succ _) LEZero = LEZero
shiftVarMonoLeE (Succ c) (LESucc le) = LESucc (shiftVarMonoLeE c le)

-- | 'shiftVar' is strictly monotone with respect to 'LTNat'.
shiftVarMonoLt ::
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    LTNat i j ->
    LTNat (shiftVar c i) (shiftVar c j)
shiftVarMonoLt Zero _ _ lt = LESucc lt
shiftVarMonoLt (Succ _) Zero Zero lt = case lt of {}
shiftVarMonoLt (Succ _) Zero (Succ _) _ = ltZeroSucc
shiftVarMonoLt (Succ c) (Succ i) (Succ j) (LESucc lt) = LESucc (shiftVarMonoLt c i j lt)

-- | Erased-endpoint variant of 'shiftVarMonoLt' requiring only the cutoff @c@.
shiftVarMonoLtE ::
    forall {i :: Nat} {j :: Nat}.
    foreach (c :: Nat) ->
    LTNat i j ->
    LTNat (shiftVar c i) (shiftVar c j)
shiftVarMonoLtE Zero lt = LESucc lt
shiftVarMonoLtE (Succ _) (LESucc LEZero) = ltZeroSucc
shiftVarMonoLtE (Succ c) (LESucc lt@(LESucc _)) = LESucc (shiftVarMonoLtE c lt)

{- | Simplicial coface identity: for @c1 <= c2@, shifting at @c1@ and then at
@Succ c2@ equals shifting at @c2@ and then at @c1@.
-}
shiftVarShiftVar ::
    foreach (c1 :: Nat) ->
    foreach (c2 :: Nat) ->
    foreach (i :: Nat) ->
    LE c1 c2 ->
    shiftVar (Succ c2) (shiftVar c1 i) :~: shiftVar c1 (shiftVar c2 i)
shiftVarShiftVar Zero _ _ LEZero = Refl
shiftVarShiftVar (Succ _) Zero _ le = case le of {}
shiftVarShiftVar (Succ _) (Succ _) Zero (LESucc _) = Refl
shiftVarShiftVar (Succ c1) (Succ c2) (Succ i) (LESucc le) =
    congSucc (shiftVarShiftVar c1 c2 i le)

-- | Erased-cutoff variant of 'shiftVarShiftVar' recursing directly on @LE c1 c2@.
shiftVarShiftVarE ::
    forall {c1 :: Nat} {c2 :: Nat}.
    LE c1 c2 ->
    foreach (i :: Nat) ->
    shiftVar (Succ c2) (shiftVar c1 i) :~: shiftVar c1 (shiftVar c2 i)
shiftVarShiftVarE LEZero _ = Refl
shiftVarShiftVarE (LESucc _) Zero = Refl
shiftVarShiftVarE (LESucc le) (Succ i) = congSucc (shiftVarShiftVarE le i)

-- | Thickening a cutoff against itself returns 'Nothing'.
thickEq :: foreach (c :: Nat) -> thick c c :~: Nothing
thickEq Zero = Refl
thickEq (Succ c) = case thickEq c of
    Refl -> Refl

-- | Thickening an index strictly below @c@ leaves it unchanged.
thickLt :: foreach (c :: Nat) -> foreach (i :: Nat) -> LTNat i c -> thick c i :~: Just i
thickLt Zero _ lt = case lt of {}
thickLt (Succ _) Zero _ = Refl
thickLt (Succ c) (Succ i) (LESucc lt) = case thickLt c i lt of
    Refl -> Refl

-- | Erased-index variant of 'thickLt' recursing directly on @LTNat i c@.
thickLtE :: forall {c :: Nat} {i :: Nat}. LTNat i c -> thick c i :~: Just i
thickLtE (LESucc LEZero) = Refl
thickLtE (LESucc lt@(LESucc _)) = case thickLtE lt of
    Refl -> Refl

-- | Thickening @Succ i@ when @c <= i@ lowers it to @Just i@.
thickGt :: foreach (c :: Nat) -> foreach (i :: Nat) -> LE c i -> thick c (Succ i) :~: Just i
thickGt Zero _ LEZero = Refl
thickGt (Succ _) Zero le = case le of {}
thickGt (Succ c) (Succ i) (LESucc le) = case thickGt c i le of
    Refl -> Refl

-- | Erased-index variant of 'thickGt' recursing directly on @LE c i@.
thickGtE :: forall {c :: Nat} {i :: Nat}. LE c i -> thick c (Succ i) :~: Just i
thickGtE LEZero = Refl
thickGtE (LESucc le) = case thickGtE le of
    Refl -> Refl

-- | Thickening after shifting at the same cutoff cancels identically.
thickShiftVar :: foreach (c :: Nat) -> foreach (i :: Nat) -> thick c (shiftVar c i) :~: Just i
thickShiftVar Zero _ = Refl
thickShiftVar (Succ _) Zero = Refl
thickShiftVar (Succ c) (Succ i) = case thickShiftVar c i of
    Refl -> Refl

-- | Shifting after a successful thickening recovers the original index.
shiftVarThick ::
    foreach (c :: Nat) ->
    foreach (i :: Nat) ->
    foreach (j :: Nat) ->
    thick c i :~: Just j ->
    shiftVar c j :~: i
shiftVarThick Zero Zero _ eq = case eq of {}
shiftVarThick Zero (Succ _) _ Refl = Refl
shiftVarThick (Succ _) Zero _ Refl = Refl
shiftVarThick (Succ c) (Succ i) _ eq =
    case thick c i of
        Nothing -> case eq of {}
        Just j' -> case eq of
            Refl -> congSucc (shiftVarThick c i j' Refl)

-- | Witness that @thick c y@ succeeds with some index @z@.
data Thicked (c :: Nat) (y :: Nat) where
    Thicked :: forall {c :: Nat} {y :: Nat} {z :: Nat}. thick c y :~: Just z -> Thicked c y

-- | Outcome of 'thick' relative to a distinct variable @x@.
data ThickNeq (x :: Nat) (r :: Maybe Nat) where
    TNNothing :: forall {x :: Nat}. ThickNeq x Nothing
    TNJust :: forall {x :: Nat} {z :: Nat}. Neq x z -> ThickNeq x (Just z)

-- | Shifting preserves constructive apartness.
neqShift :: forall {x :: Nat} {y :: Nat}. foreach (c :: Nat) -> Neq x y -> Neq (shiftVar c x) (shiftVar c y)
neqShift c (NeqLt p) = NeqLt (shiftVarMonoLtE c p)
neqShift c (NeqGt p) = NeqGt (shiftVarMonoLtE c p)

-- | Shifting at cutoff @c@ keeps every index apart from @c@.
neqShifted :: foreach (c :: Nat) -> foreach (y :: Nat) -> Neq c (shiftVar c y)
neqShifted Zero _ = NeqLt ltZeroSucc
neqShifted (Succ _) Zero = NeqGt ltZeroSucc
neqShifted (Succ c) (Succ y) = neqSucc (neqShifted c y)

-- | Thickening at @c@ succeeds for any index apart from @c@.
neqThick :: forall {c :: Nat} {y :: Nat}. Neq c y -> Thicked c y
neqThick (NeqLt (LESucc LEZero)) = Thicked Refl
neqThick (NeqLt (LESucc (LESucc p))) = case neqThick (NeqLt (LESucc p)) of
    Thicked Refl -> Thicked Refl
neqThick (NeqGt (LESucc LEZero)) = Thicked Refl
neqThick (NeqGt (LESucc (LESucc p))) = case neqThick (NeqGt (LESucc p)) of
    Thicked Refl -> Thicked Refl

-- | Function 'maybeSucc' never produces 'Zero'.
thickNeqZero :: foreach (r :: Maybe Nat) -> ThickNeq Zero (maybeSucc r)
thickNeqZero Nothing = TNNothing
thickNeqZero (Just _) = TNJust (NeqLt ltZeroSucc)

-- | Lift 'ThickNeq' across one 'Succ' level.
thickNeqSucc :: forall {x :: Nat} {r :: Maybe Nat}. ThickNeq x r -> ThickNeq (Succ x) (maybeSucc r)
thickNeqSucc TNNothing = TNNothing
thickNeqSucc (TNJust n) = TNJust (neqSucc n)

-- | Thickening at cutoff @c@ above @x@ preserves apartness from @x@.
thickNeq ::
    forall {x :: Nat}.
    foreach (c :: Nat) ->
    foreach (y :: Nat) ->
    LTNat x c ->
    Neq x y ->
    ThickNeq x (thick c y)
thickNeq Zero _ lt _ = case lt of {}
thickNeq (Succ _) Zero _ n = TNJust n
thickNeq (Succ c) (Succ y) (LESucc LEZero) _ = thickNeqZero (thick c y)
thickNeq (Succ c) (Succ y) (LESucc (LESucc lt)) n =
    thickNeqSucc (thickNeq c y (LESucc lt) (invNeqSucc n))

-- | Shifting at adjacent cutoffs @Succ c@ and @c@ agrees on any index apart from @c@.
adjacentShiftVar :: forall {c :: Nat} {y :: Nat}. Neq c y -> shiftVar (Succ c) y :~: shiftVar c y
adjacentShiftVar (NeqLt (LESucc LEZero)) = Refl
adjacentShiftVar (NeqLt (LESucc (LESucc p))) = case adjacentShiftVar (NeqLt (LESucc p)) of Refl -> Refl
adjacentShiftVar (NeqGt (LESucc LEZero)) = Refl
adjacentShiftVar (NeqGt (LESucc (LESucc p))) = case adjacentShiftVar (NeqGt (LESucc p)) of Refl -> Refl

-- | If @c@ is apart from @x@, shifting at @Succ c@ and thickening at @c@ recovers @Just x@.
neqThickShiftSucc :: foreach (c :: Nat) -> foreach (x :: Nat) -> Neq c x -> thick c (shiftVar (Succ c) x) :~: Just x
neqThickShiftSucc Zero Zero p = absurd (neqIrrefl p)
neqThickShiftSucc Zero (Succ _) _ = Refl
neqThickShiftSucc (Succ _) Zero _ = Refl
neqThickShiftSucc (Succ c) (Succ x) p = case neqThickShiftSucc c x (invNeqSucc p) of Refl -> Refl

-- | Shifting at @i <= c@ preserves apartness with respect to @Succ c@.
neqShiftBelow ::
    foreach (i :: Nat) ->
    foreach (c :: Nat) ->
    foreach (x :: Nat) ->
    LE i c ->
    Neq c x ->
    Neq (Succ c) (shiftVar i x)
neqShiftBelow Zero _ _ LEZero p = neqSucc p
neqShiftBelow (Succ _) (Succ _) Zero (LESucc _) _ = NeqGt ltZeroSucc
neqShiftBelow (Succ i) (Succ c) (Succ x) (LESucc le) p =
    neqSucc (neqShiftBelow i c x le (invNeqSucc p))

-- | Thickening at @i <= c@ lowers apartness from @Succ c@ to @c@.
neqThickBelow ::
    foreach (i :: Nat) ->
    foreach (c :: Nat) ->
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    LE i c ->
    Neq (Succ c) x ->
    thick i x :~: Just y ->
    Neq c y
neqThickBelow Zero _ Zero _ LEZero _ eq = case eq of {}
neqThickBelow Zero _ (Succ _) _ LEZero p Refl = invNeqSucc p
neqThickBelow (Succ _) (Succ _) Zero _ (LESucc _) _ Refl = NeqGt ltZeroSucc
neqThickBelow (Succ i) (Succ c) (Succ x) _ (LESucc le) p eq =
    case inspect (thick i) x of
        Reveal Nothing eq1 -> case eq1 of
            Refl -> case eq of {}
        Reveal (Just y') eq1 -> case eq1 of
            Refl -> case eq of
                Refl -> neqSucc (neqThickBelow i c x y' le (invNeqSucc p) eq1)

-- | Shifting weakens a strict upper bound @x < n@ to @shiftVar c x < Succ n@.
shiftVarBound ::
    foreach (c :: Nat) ->
    foreach (n :: Nat) ->
    foreach (x :: Nat) ->
    LTNat x n ->
    LTNat (shiftVar c x) (Succ n)
shiftVarBound Zero _ _ lt = LESucc lt
shiftVarBound (Succ _) Zero _ lt = case lt of {}
shiftVarBound (Succ _) (Succ _) Zero _ = ltZeroSucc
shiftVarBound (Succ c) (Succ n) (Succ x) (LESucc lt) = LESucc (shiftVarBound c n x lt)

-- | Thickening at @c <= n@ lowers a strict upper bound @x < Succ n@ to @y < n@.
thickBound ::
    forall {y :: Nat}.
    foreach (c :: Nat) ->
    foreach (n :: Nat) ->
    foreach (x :: Nat) ->
    LE c n ->
    LTNat x (Succ n) ->
    thick c x :~: Just y ->
    LTNat y n
thickBound Zero _ Zero _ _ eq = case eq of {}
thickBound Zero _ (Succ _) _ (LESucc lt) Refl = lt
thickBound (Succ _) Zero _ le _ _ = case le of {}
thickBound (Succ _) (Succ _) Zero _ _ Refl = ltZeroSucc
thickBound (Succ c) (Succ n) (Succ x) (LESucc le) (LESucc lt) eq =
    case thick c x of
        Nothing -> case eq of {}
        Just _ -> case eq of
            Refl -> LESucc (thickBound c n x le lt Refl)

-- | Bounded coface shifting agrees with 'shiftVar' after forgetting bounds via 'finToNat'.
finToNatShift ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin n) ->
    finToNat (shiftFinAt c i) :~: shiftVar (finToNat c) (finToNat i)
finToNatShift FZ _ = Refl
finToNatShift (FS _) FZ = Refl
finToNatShift (FS c) (FS i) = congSucc (finToNatShift c i)

-- | Thickening a bounded cutoff against itself returns 'Nothing'.
thickFinEq ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    thickFin c c :~: Nothing
thickFinEq FZ = Refl
thickFinEq (FS FZ) = Refl
thickFinEq (FS (FS c)) = case thickFinEq (FS c) of
    Refl -> Refl

-- | Thickening after shifting at the same bounded cutoff cancels identically.
thickFinShift ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin n) ->
    thickFin c (shiftFinAt c i) :~: Just i
thickFinShift FZ _ = Refl
thickFinShift (FS FZ) FZ = Refl
thickFinShift (FS (FS _)) FZ = Refl
thickFinShift (FS FZ) (FS i) = case thickFinShift FZ i of
    Refl -> Refl
thickFinShift (FS (FS c)) (FS i) = case thickFinShift (FS c) i of
    Refl -> Refl

-- | Shifting after a successful bounded thickening recovers the original position.
shiftFinThick ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin (Succ n)) ->
    foreach (j :: Fin n) ->
    thickFin c i :~: Just j ->
    shiftFinAt c j :~: i
shiftFinThick c i _ eq = case thickFinView c i of
    ThickEq -> case thickFinEq c of
        Refl -> case eq of {}
    ThickNeq j' eqShift -> case eqShift of
        Refl -> case thickFinShift c j' of
            Refl -> case eq of
                Refl -> Refl

{- | Constructive McBride thickening view: comparing two positions in
@Fin (Succ n)@ either identifies them ('ThickEq') or exhibits a lower position
@j :: Fin n@ whose image under @shiftFinAt c@ equals @i@.
-}
data ThickFinView (c :: Fin (Succ n)) (i :: Fin (Succ n)) where
    ThickEq :: forall {n :: Nat} {c :: Fin (Succ n)}. ThickFinView c c
    ThickNeq ::
        forall {n :: Nat} {c :: Fin (Succ n)} {i :: Fin (Succ n)}.
        foreach (j :: Fin n) ->
        shiftFinAt c j :~: i ->
        ThickFinView c i

-- | Constructively thicken position @i@ away from cutoff @c@ in @Fin (Succ n)@.
thickFinView ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin (Succ n)) ->
    ThickFinView c i
thickFinView FZ FZ = ThickEq
thickFinView FZ (FS i) = ThickNeq i Refl
thickFinView (FS FZ) FZ = ThickNeq FZ Refl
thickFinView (FS (FS _)) FZ = ThickNeq FZ Refl
thickFinView (FS FZ) (FS i) = case thickFinView FZ i of
    ThickEq -> ThickEq
    ThickNeq j eq -> ThickNeq (FS j) (cong FS eq)
thickFinView (FS (FS c)) (FS i) = case thickFinView (FS c) i of
    ThickEq -> ThickEq
    ThickNeq j eq -> ThickNeq (FS j) (cong FS eq)

-- | Type-level identity thinning on @Fin n@.
type IdThin :: forall (n :: Nat) -> Thin n n
type family IdThin n where
    IdThin Zero = TNil
    IdThin (Succ n) = TKeep (IdThin n)

-- | Type-level elementary coface thinning omitting position @c@ from @Fin (Succ n)@.
type CofaceThin :: forall (n :: Nat) -> Fin (Succ n) -> Thin n (Succ n)
type family CofaceThin n c where
    CofaceThin Zero FZ = TDrop TNil
    CofaceThin (Succ m) FZ = TDrop (TKeep (IdThin m))
    CofaceThin (Succ m) (FS c) = TKeep (CofaceThin m c)

-- | Runtime identity order-preserving injection on @Fin n@.
idThin :: foreach (n :: Nat) -> Thin n n
idThin Zero = TNil
idThin (Succ n) = TKeep (idThin n)

-- | Runtime elementary coface thinning omitting position @c@ from @Fin (Succ n)@.
cofaceThin :: foreach (n :: Nat) -> Fin (Succ n) -> Thin n (Succ n)
cofaceThin Zero FZ = TDrop TNil
cofaceThin (Succ m) FZ = TDrop (TKeep (idThin m))
cofaceThin Zero (FS c') = case c' of {}
cofaceThin (Succ m) (FS c') = TKeep (cofaceThin m c')

-- | Left identity law for thinning composition: @compThin (IdThin n) th == th@.
idThinL ::
    forall {m :: Nat} {n :: Nat}.
    foreach (th :: Thin m n) ->
    compThin (IdThin n) th :~: th
idThinL TNil = Refl
idThinL (TKeep th) = cong TKeep (idThinL th)
idThinL (TDrop th) = cong TDrop (idThinL th)

-- | Right identity law for thinning composition: @compThin th (IdThin m) == th@.
idThinR ::
    forall {m :: Nat} {n :: Nat}.
    foreach (th :: Thin m n) ->
    compThin th (IdThin m) :~: th
idThinR TNil = Refl
idThinR (TKeep th) = cong TKeep (idThinR th)
idThinR (TDrop th) = cong TDrop (idThinR th)

-- | Associativity law for thinning composition in Delta_+.
compThinAssoc ::
    forall {j :: Nat} {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (th1 :: Thin m n) ->
    foreach (th2 :: Thin k m) ->
    foreach (th3 :: Thin j k) ->
    compThin (compThin th1 th2) th3 :~: compThin th1 (compThin th2 th3)
compThinAssoc TNil TNil TNil = Refl
compThinAssoc (TDrop th1) th2 th3 = cong TDrop (compThinAssoc th1 th2 th3)
compThinAssoc (TKeep th1) (TDrop th2) th3 = cong TDrop (compThinAssoc th1 th2 th3)
compThinAssoc (TKeep th1) (TKeep th2) (TDrop th3) = cong TDrop (compThinAssoc th1 th2 th3)
compThinAssoc (TKeep th1) (TKeep th2) (TKeep th3) = cong TKeep (compThinAssoc th1 th2 th3)

-- | Applying the identity thinning leaves every bounded position unchanged.
thinFinId ::
    forall {n :: Nat}.
    foreach (i :: Fin n) ->
    thinFin (IdThin n) i :~: i
thinFinId FZ = Refl
thinFinId (FS i) = cong FS (thinFinId i)

-- | Functoriality of 'thinFin': applying a composite thinning equals composing applications.
thinFinComp ::
    forall {k :: Nat} {m :: Nat} {n :: Nat}.
    foreach (th1 :: Thin m n) ->
    foreach (th2 :: Thin k m) ->
    foreach (i :: Fin k) ->
    thinFin (compThin th1 th2) i :~: thinFin th1 (thinFin th2 i)
thinFinComp TNil TNil i = absurdFinZero i
thinFinComp (TDrop th1) th2 i = cong FS (thinFinComp th1 th2 i)
thinFinComp (TKeep th1) (TDrop th2) i = cong FS (thinFinComp th1 th2 i)
thinFinComp (TKeep _) (TKeep _) FZ = Refl
thinFinComp (TKeep th1) (TKeep th2) (FS i) = cong FS (thinFinComp th1 th2 i)

-- | Applying 'CofaceThin' to a bounded position agrees with 'shiftFinAt'.
thinFinCoface ::
    forall {n :: Nat}.
    foreach (c :: Fin (Succ n)) ->
    foreach (i :: Fin n) ->
    thinFin (CofaceThin n c) i :~: shiftFinAt c i
thinFinCoface FZ FZ = Refl
thinFinCoface FZ (FS i) = cong FS (cong FS (thinFinId i))
thinFinCoface (FS _) FZ = Refl
thinFinCoface (FS c) (FS i) = cong FS (thinFinCoface c i)
