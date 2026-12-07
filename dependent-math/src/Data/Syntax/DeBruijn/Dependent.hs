{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Generic @k@-sorted loose-de-Bruijn syntax ('Tm', 'Arg', 'Repl'), certified
shifting and substitution operations, the five de Bruijn commutation laws,
single-sort simultaneous parameter substitution, generic syntactic equality, and
structural freshness with Boolean reflection.
-}
module Data.Syntax.DeBruijn.Dependent (
    -- * Generic k-sorted term spine
    Tm (..),
    Arg (..),
    Repl,
    Tm1,
    singleRepl (..),

    -- * Certified shifting and substitution
    shiftTm (..),
    shiftTms (..),
    shiftArg (..),
    shiftArgs (..),
    shiftVecTm (..),
    shiftRepl (..),
    substVar (..),
    substTm (..),
    substTms (..),
    substArg (..),
    substArgs (..),
    substVecTm (..),
    substRepl (..),

    -- * Single-sort simultaneous parameter substitution
    nthTm1 (..),
    substParams1 (..),
    substParamsList1 (..),
    substParamsArg1 (..),
    substParamsArgs1 (..),
    substParams1With (..),
    substParamsList1With (..),
    substParamsArg1With (..),
    substParamsArgs1With (..),

    -- * Vector-lookup commutation lemmas
    lookupShiftVecTm,
    lookupSubstVecTm,

    -- * Five core commutation laws
    substShiftTm,
    substShiftTms,
    substShiftVecTm,
    substShiftRepl,
    shiftShiftTm,
    shiftShiftTms,
    shiftShiftVecTm,
    shiftShiftRepl,
    shiftSubstTm,
    shiftSubstTms,
    shiftSubstVecTm,
    shiftSubstRepl,
    shiftInstTm,
    shiftInstTms,
    shiftInstVecTm,
    shiftInstRepl,
    substSubstTm,
    substSubstTms,
    substSubstVecTm,
    substSubstRepl,

    -- * Parameter substitution laws
    shiftNthTm1,
    substNthTm1,
    shiftParams1With,
    shiftParamsList1With,
    substSubstParams1With,
    substSubstParamsList1With,

    -- * Generic syntactic equality
    eqFinMaybe,
    eqTm,
    eqTms,
    eqArg,
    eqArgs,

    -- * Freshness judgment, Boolean reflection, and lemmas
    FreshTm (..),
    FreshArgs (..),
    FreshArg (..),
    FreshTms (..),
    FreshRepl (..),
    FreshDecision (..),
    freshIndex (..),
    freshBoth (..),
    freshFlagTm (..),
    freshFlagTms (..),
    freshFlagArg (..),
    freshFlagArgs (..),
    indexDecision,
    freshDecisionTm,
    freshDecisionTms,
    freshDecisionArg,
    freshDecisionArgs,
    adjacentShiftTm,
    adjacentShiftTms,
    freshShiftTm,
    freshShiftTms,
    freshShiftRepl,
    freshIndepTm,
    freshIndepTms,
    freshShiftedTm,
    freshShiftedTms,
    freshShiftedRepl,
    freshLookupRepl,
    freshSubstTm,
    freshSubstTms,
    unsubstFreshTm,
    unsubstFreshTms,
) where

import Data.Decision (Not, absurd)
import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.List.Thinning.Dependent (
    ThickNeq (..),
    Thicked (..),
    adjacentShiftVar,
    leShiftVar,
    neqShift,
    neqShifted,
    neqThick,
    shiftVar (..),
    shiftVarGe,
    shiftVarLt,
    shiftVarShiftVar,
    thick (..),
    thickEq,
    thickGt,
    thickLt,
    thickLtE,
    thickNeq,
    thickShiftVar,
 )
import Data.Nat.Dependent (LE (..), LTNat, Nat (..))
import Data.Nat.Dependent.Properties (eqNatMaybe, leSuccR, leTrans)
import Data.Nat.Order.Dependent (
    Dich (..),
    Neq (..),
    Tri (..),
    dich,
    invNeqSucc,
    leToLtSucc,
    ltLeTrans,
    ltSuccR,
    ltZeroSucc,
    neqIrrefl,
    neqSucc,
    tri,
 )
import Data.Type.Equality.Dependent (sym, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..), lookupVec (..))
import Prelude (Bool (..), Maybe (..))

{- Note [First-order Fin-sorted loose de Bruijn syntax]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Type 'Tm' encodes arbitrary @k@-sorted loose-de-Bruijn term syntaxes with
constructor tags @tag@ in one first-order algebraic datatype. Variable sorts
are indexed by @Fin k@ and simultaneous replacements use @Vec (Tm k tag) k@
indexed via 'lookupVec'. This avoids arrow-kinded type parameters, keeps every
shifting and substitution helper certifiable in the GHC source-equation table,
and lets single-sorted syntaxes specialize directly via @Tm1 tag = Tm (Succ Zero) tag@.

Function 'shiftVecTm' and 'substVecTm' vary vector length @n@ independently of
the sort count @k@, so both export @(..)@ alongside 'shiftRepl' and 'substRepl'
for downstream type-level reduction.
-}

-- | Generic @k@-sorted loose-de-Bruijn term with constructor tags @tag@.
data Tm (k :: Nat) (tag :: Type)
    = DVar (Fin k) Nat
    | DCon tag [Arg k tag]

-- | One constructor field: direct term, term list, or field under one binder.
data Arg (k :: Nat) (tag :: Type)
    = AOne (Tm k tag)
    | AMany [Tm k tag]
    | AUnder (Arg k tag)

-- | Simultaneous @k@-sort replacement vector indexed by @Fin k@.
type Repl (k :: Nat) (tag :: Type) = Vec (Tm k tag) k

-- | Single-sorted specialization (@k = 1@).
type Tm1 tag = Tm (Succ Zero) tag

-- | Build a single-sorted replacement vector from one term.
singleRepl :: forall {tag :: Type}. Tm1 tag -> Repl (Succ Zero) tag
singleRepl t = VCons t VNil

-- ---------------------------------------------------------------------------
-- 1. Certified shifting and single-variable substitution
-- ---------------------------------------------------------------------------

-- | Shift every variable at or above cutoff @c@ up by one.
shiftTm :: forall {k :: Nat} {tag :: Type}. Nat -> Tm k tag -> Tm k tag
shiftTm c (DVar s x) = DVar s (shiftVar c x)
shiftTm c (DCon tg args) = DCon tg (shiftArgs c args)

-- | Apply 'shiftTm' to every term of a list.
shiftTms :: forall {k :: Nat} {tag :: Type}. Nat -> [Tm k tag] -> [Tm k tag]
shiftTms _ [] = []
shiftTms c (t : ts) = shiftTm c t : shiftTms c ts

-- | Apply 'shiftTm' to one constructor field, incrementing the cutoff under binders.
shiftArg :: forall {k :: Nat} {tag :: Type}. Nat -> Arg k tag -> Arg k tag
shiftArg c (AOne t) = AOne (shiftTm c t)
shiftArg c (AMany ts) = AMany (shiftTms c ts)
shiftArg c (AUnder a) = AUnder (shiftArg (Succ c) a)

-- | Apply 'shiftArg' to every constructor field of a list.
shiftArgs :: forall {k :: Nat} {tag :: Type}. Nat -> [Arg k tag] -> [Arg k tag]
shiftArgs _ [] = []
shiftArgs c (a : as) = shiftArg c a : shiftArgs c as

-- | Apply 'shiftTm' to every term of a length-indexed vector.
shiftVecTm :: forall {k :: Nat} {n :: Nat} {tag :: Type}. Nat -> Vec (Tm k tag) n -> Vec (Tm k tag) n
shiftVecTm _ VNil = VNil
shiftVecTm c (VCons t ts) = VCons (shiftTm c t) (shiftVecTm c ts)

-- | Apply 'shiftTm' to every slot of a replacement vector.
shiftRepl :: forall {k :: Nat} {tag :: Type}. Nat -> Repl k tag -> Repl k tag
shiftRepl c r = shiftVecTm c r

{- | Substitute at one variable occurrence from a thickened index.
Matches the thickened index before inspecting the replacement vector so
substitution at a distinct variable reduces even when the replacement is open.
-}
substVar :: forall {k :: Nat} {tag :: Type}. Fin k -> Repl k tag -> Maybe Nat -> Tm k tag
substVar s _ (Just y) = DVar s y
substVar s r Nothing = lookupVec s r

-- | Substitute replacement @r@ at cutoff @c@ and lower variables above @c@.
substTm :: forall {k :: Nat} {tag :: Type}. Nat -> Repl k tag -> Tm k tag -> Tm k tag
substTm c r (DVar s x) = substVar s r (thick c x)
substTm c r (DCon tg args) = DCon tg (substArgs c r args)

-- | Apply 'substTm' to every term of a list.
substTms :: forall {k :: Nat} {tag :: Type}. Nat -> Repl k tag -> [Tm k tag] -> [Tm k tag]
substTms _ _ [] = []
substTms c r (t : ts) = substTm c r t : substTms c r ts

-- | Apply 'substTm' to one constructor field, shifting the replacement under binders.
substArg :: forall {k :: Nat} {tag :: Type}. Nat -> Repl k tag -> Arg k tag -> Arg k tag
substArg c r (AOne t) = AOne (substTm c r t)
substArg c r (AMany ts) = AMany (substTms c r ts)
substArg c r (AUnder a) = AUnder (substArg (Succ c) (shiftRepl Zero r) a)

-- | Apply 'substArg' to every constructor field of a list.
substArgs :: forall {k :: Nat} {tag :: Type}. Nat -> Repl k tag -> [Arg k tag] -> [Arg k tag]
substArgs _ _ [] = []
substArgs c r (a : as) = substArg c r a : substArgs c r as

-- | Apply 'substTm' to every term of a length-indexed vector.
substVecTm ::
    forall {k :: Nat} {n :: Nat} {tag :: Type}.
    Nat ->
    Repl k tag ->
    Vec (Tm k tag) n ->
    Vec (Tm k tag) n
substVecTm _ _ VNil = VNil
substVecTm c r (VCons t ts) = VCons (substTm c r t) (substVecTm c r ts)

-- | Apply 'substTm' to every slot of a replacement vector.
substRepl :: forall {k :: Nat} {tag :: Type}. Nat -> Repl k tag -> Repl k tag -> Repl k tag
substRepl c r1 r2 = substVecTm c r1 r2

-- ---------------------------------------------------------------------------
-- 2. Single-sort simultaneous parameter substitution
-- ---------------------------------------------------------------------------

-- | Return the element at index @i@ in a term list, or fallback @def@ when out of range.
nthTm1 :: forall {tag :: Type}. Tm1 tag -> [Tm1 tag] -> Nat -> Tm1 tag
nthTm1 def [] _ = def
nthTm1 _ (a : _) Zero = a
nthTm1 def (_ : as) (Succ i) = nthTm1 def as i

-- | Simultaneous parameter substitution on a single-sorted term leaving out-of-range variables unchanged.
substParams1 :: forall {tag :: Type}. [Tm1 tag] -> Tm1 tag -> Tm1 tag
substParams1 us (DVar s x) = nthTm1 (DVar s x) us x
substParams1 us (DCon tg args) = DCon tg (substParamsArgs1 us args)

-- | Apply 'substParams1' to every term of a list.
substParamsList1 :: forall {tag :: Type}. [Tm1 tag] -> [Tm1 tag] -> [Tm1 tag]
substParamsList1 _ [] = []
substParamsList1 us (t : ts) = substParams1 us t : substParamsList1 us ts

-- | Apply 'substParams1' to one constructor field, lifting the parameter list under binders.
substParamsArg1 :: forall {tag :: Type}. [Tm1 tag] -> Arg (Succ Zero) tag -> Arg (Succ Zero) tag
substParamsArg1 us (AOne t) = AOne (substParams1 us t)
substParamsArg1 us (AMany ts) = AMany (substParamsList1 us ts)
substParamsArg1 us (AUnder a) = AUnder (substParamsArg1 (DVar FZ Zero : shiftTms Zero us) a)

-- | Apply 'substParamsArg1' to every constructor field of a list.
substParamsArgs1 :: forall {tag :: Type}. [Tm1 tag] -> [Arg (Succ Zero) tag] -> [Arg (Succ Zero) tag]
substParamsArgs1 _ [] = []
substParamsArgs1 us (a : as) = substParamsArg1 us a : substParamsArgs1 us as

-- | Simultaneous parameter substitution on a single-sorted term with explicit fallback @def@.
substParams1With :: forall {tag :: Type}. Tm1 tag -> [Tm1 tag] -> Tm1 tag -> Tm1 tag
substParams1With def us (DVar _ x) = nthTm1 def us x
substParams1With def us (DCon tg args) = DCon tg (substParamsArgs1With def us args)

-- | Apply 'substParams1With' to every term of a list.
substParamsList1With :: forall {tag :: Type}. Tm1 tag -> [Tm1 tag] -> [Tm1 tag] -> [Tm1 tag]
substParamsList1With _ _ [] = []
substParamsList1With def us (t : ts) = substParams1With def us t : substParamsList1With def us ts

-- | Apply 'substParams1With' to one constructor field.
substParamsArg1With ::
    forall {tag :: Type}.
    Tm1 tag ->
    [Tm1 tag] ->
    Arg (Succ Zero) tag ->
    Arg (Succ Zero) tag
substParamsArg1With def us (AOne t) = AOne (substParams1With def us t)
substParamsArg1With def us (AMany ts) = AMany (substParamsList1With def us ts)
substParamsArg1With def us (AUnder a) =
    AUnder (substParamsArg1With def (DVar FZ Zero : shiftTms Zero us) a)

-- | Apply 'substParamsArg1With' to every constructor field of a list.
substParamsArgs1With ::
    forall {tag :: Type}.
    Tm1 tag ->
    [Tm1 tag] ->
    [Arg (Succ Zero) tag] ->
    [Arg (Succ Zero) tag]
substParamsArgs1With _ _ [] = []
substParamsArgs1With def us (a : as) =
    substParamsArg1With def us a : substParamsArgs1With def us as

-- ---------------------------------------------------------------------------
-- 3. Vector-lookup commutation lemmas
-- ---------------------------------------------------------------------------

-- | Looking up a slot in a shifted term vector returns the shifted slot.
lookupShiftVecTm ::
    forall {k :: Nat} {n :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (s :: Fin n) ->
    foreach (r :: Vec (Tm k tag) n) ->
    lookupVec s (shiftVecTm c r) :~: shiftTm c (lookupVec s r)
lookupShiftVecTm _ FZ (VCons _ _) = Refl
lookupShiftVecTm c (FS s) (VCons _ rs) = lookupShiftVecTm c s rs

-- | Looking up a slot in a substituted term vector returns the substituted slot.
lookupSubstVecTm ::
    forall {k :: Nat} {n :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (r1 :: Repl k tag) ->
    foreach (s :: Fin n) ->
    foreach (r2 :: Vec (Tm k tag) n) ->
    lookupVec s (substVecTm c r1 r2) :~: substTm c r1 (lookupVec s r2)
lookupSubstVecTm _ _ FZ (VCons _ _) = Refl
lookupSubstVecTm c r1 (FS s) (VCons _ rs) = lookupSubstVecTm c r1 s rs

-- ---------------------------------------------------------------------------
-- 4. Five core commutation laws
-- ---------------------------------------------------------------------------

-- | Law 1: substituting at a fresh variable cancels a shift at the same cutoff.
substShiftTm ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (t :: Tm k tag) ->
    substTm c r (shiftTm c t) :~: t
substShiftTm c _ (DVar _ x) = case thickShiftVar c x of Refl -> Refl
substShiftTm c r (DCon _ args) = case substShiftArgs c r args of Refl -> Refl

-- | Law 1 on a list of terms.
substShiftTms ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (ts :: [Tm k tag]) ->
    substTms c r (shiftTms c ts) :~: ts
substShiftTms _ _ [] = Refl
substShiftTms c r (t : ts) = case substShiftTm c r t of
    Refl -> case substShiftTms c r ts of Refl -> Refl

substShiftArg ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (a :: Arg k tag) ->
    substArg c r (shiftArg c a) :~: a
substShiftArg c r (AOne t) = case substShiftTm c r t of Refl -> Refl
substShiftArg c r (AMany ts) = case substShiftTms c r ts of Refl -> Refl
substShiftArg c r (AUnder a) = case substShiftArg (Succ c) (shiftRepl Zero r) a of Refl -> Refl

substShiftArgs ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (as :: [Arg k tag]) ->
    substArgs c r (shiftArgs c as) :~: as
substShiftArgs _ _ [] = Refl
substShiftArgs c r (a : as) = case substShiftArg c r a of
    Refl -> case substShiftArgs c r as of Refl -> Refl

-- | Law 1 on a length-indexed vector of terms.
substShiftVecTm ::
    forall {k :: Nat} {n :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (v :: Vec (Tm k tag) n) ->
    substVecTm c r (shiftVecTm c v) :~: v
substShiftVecTm _ _ VNil = Refl
substShiftVecTm c r (VCons t ts) = case substShiftTm c r t of
    Refl -> case substShiftVecTm c r ts of Refl -> Refl

-- | Law 1 on a replacement vector.
substShiftRepl ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    substRepl c r1 (shiftRepl c r2) :~: r2
substShiftRepl c r1 r2 = substShiftVecTm c r1 r2

-- | Law 2: two shifts commute when @c <= d@.
shiftShiftTm ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (t :: Tm k tag) ->
    shiftTm c (shiftTm d t) :~: shiftTm (Succ d) (shiftTm c t)
shiftShiftTm c d le (DVar _ x) = case sym (shiftVarShiftVar c d x le) of Refl -> Refl
shiftShiftTm c d le (DCon _ args) = case shiftShiftArgs c d le args of Refl -> Refl

-- | Law 2 on a list of terms.
shiftShiftTms ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (ts :: [Tm k tag]) ->
    shiftTms c (shiftTms d ts) :~: shiftTms (Succ d) (shiftTms c ts)
shiftShiftTms _ _ _ [] = Refl
shiftShiftTms c d le (t : ts) = case shiftShiftTm c d le t of
    Refl -> case shiftShiftTms c d le ts of Refl -> Refl

shiftShiftArg ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (a :: Arg k tag) ->
    shiftArg c (shiftArg d a) :~: shiftArg (Succ d) (shiftArg c a)
shiftShiftArg c d le (AOne t) = case shiftShiftTm c d le t of Refl -> Refl
shiftShiftArg c d le (AMany ts) = case shiftShiftTms c d le ts of Refl -> Refl
shiftShiftArg c d le (AUnder a) = case shiftShiftArg (Succ c) (Succ d) (LESucc le) a of Refl -> Refl

shiftShiftArgs ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (as :: [Arg k tag]) ->
    shiftArgs c (shiftArgs d as) :~: shiftArgs (Succ d) (shiftArgs c as)
shiftShiftArgs _ _ _ [] = Refl
shiftShiftArgs c d le (a : as) = case shiftShiftArg c d le a of
    Refl -> case shiftShiftArgs c d le as of Refl -> Refl

-- | Law 2 on a length-indexed vector of terms.
shiftShiftVecTm ::
    forall {k :: Nat} {n :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (v :: Vec (Tm k tag) n) ->
    shiftVecTm c (shiftVecTm d v) :~: shiftVecTm (Succ d) (shiftVecTm c v)
shiftShiftVecTm _ _ _ VNil = Refl
shiftShiftVecTm c d le (VCons t ts) = case shiftShiftTm c d le t of
    Refl -> case shiftShiftVecTm c d le ts of Refl -> Refl

-- | Law 2 on a replacement vector.
shiftShiftRepl ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    shiftRepl c (shiftRepl d r) :~: shiftRepl (Succ d) (shiftRepl c r)
shiftShiftRepl c d le r = shiftShiftVecTm c d le r

shiftSubstVar ::
    forall {k :: Nat} {tag :: Type}.
    foreach (s :: Fin k) ->
    foreach (x :: Nat) ->
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    Tri x d ->
    Dich c x ->
    shiftTm c (substVar s r (thick d x)) :~: substVar s (shiftRepl c r) (thick (Succ d) (shiftVar c x))
shiftSubstVar _ x c d _ _ (TriLt xd) (DichGt xc) = case thickLt d x xd of
    Refl -> case shiftVarLt c x xc of
        Refl -> case thickLt (Succ d) x (ltSuccR xd) of Refl -> Refl
shiftSubstVar _ x c d _ _ (TriLt xd) (DichLe cx) = case thickLt d x xd of
    Refl -> case shiftVarGe c x cx of
        Refl -> case thickLt (Succ d) (Succ x) (LESucc xd) of Refl -> Refl
shiftSubstVar s _ c d le r (TriEq Refl) _ = case thickEq d of
    Refl -> case shiftVarGe c d le of
        Refl -> case thickEq (Succ d) of
            Refl -> sym (lookupShiftVecTm c s r)
shiftSubstVar _ _ c d le _ (TriGt y Refl dy) _ = case thickGt d y dy of
    Refl -> case shiftVarGe c y (leTrans le dy) of
        Refl -> case shiftVarGe c (Succ y) (leSuccR (leTrans le dy)) of
            Refl -> case thickGt (Succ d) (Succ y) (LESucc dy) of Refl -> Refl

-- | Law 3: shifting at @c@ commutes with substitution at @d >= c@.
shiftSubstTm ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (t :: Tm k tag) ->
    shiftTm c (substTm d r t) :~: substTm (Succ d) (shiftRepl c r) (shiftTm c t)
shiftSubstTm c d le r (DVar s x) = shiftSubstVar s x c d le r (tri x d) (dich c x)
shiftSubstTm c d le r (DCon _ args) = case shiftSubstArgs c d le r args of Refl -> Refl

-- | Law 3 on a list of terms.
shiftSubstTms ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (ts :: [Tm k tag]) ->
    shiftTms c (substTms d r ts) :~: substTms (Succ d) (shiftRepl c r) (shiftTms c ts)
shiftSubstTms _ _ _ _ [] = Refl
shiftSubstTms c d le r (t : ts) = case shiftSubstTm c d le r t of
    Refl -> case shiftSubstTms c d le r ts of Refl -> Refl

shiftSubstArg ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (a :: Arg k tag) ->
    shiftArg c (substArg d r a) :~: substArg (Succ d) (shiftRepl c r) (shiftArg c a)
shiftSubstArg c d le r (AOne t) = case shiftSubstTm c d le r t of Refl -> Refl
shiftSubstArg c d le r (AMany ts) = case shiftSubstTms c d le r ts of Refl -> Refl
shiftSubstArg c d le r (AUnder a) = case shiftShiftRepl Zero c LEZero r of
    Refl -> case shiftSubstArg (Succ c) (Succ d) (LESucc le) (shiftRepl Zero r) a of Refl -> Refl

shiftSubstArgs ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (as :: [Arg k tag]) ->
    shiftArgs c (substArgs d r as) :~: substArgs (Succ d) (shiftRepl c r) (shiftArgs c as)
shiftSubstArgs _ _ _ _ [] = Refl
shiftSubstArgs c d le r (a : as) = case shiftSubstArg c d le r a of
    Refl -> case shiftSubstArgs c d le r as of Refl -> Refl

-- | Law 3 on a length-indexed vector of terms.
shiftSubstVecTm ::
    forall {k :: Nat} {n :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (v :: Vec (Tm k tag) n) ->
    shiftVecTm c (substVecTm d r v) :~: substVecTm (Succ d) (shiftRepl c r) (shiftVecTm c v)
shiftSubstVecTm _ _ _ _ VNil = Refl
shiftSubstVecTm c d le r (VCons t ts) = case shiftSubstTm c d le r t of
    Refl -> case shiftSubstVecTm c d le r ts of Refl -> Refl

-- | Law 3 on a replacement vector.
shiftSubstRepl ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    shiftRepl c (substRepl d r1 r2) :~: substRepl (Succ d) (shiftRepl c r1) (shiftRepl c r2)
shiftSubstRepl c d le r1 r2 = shiftSubstVecTm c d le r1 r2

shiftInstVar ::
    forall {k :: Nat} {tag :: Type}.
    foreach (s :: Fin k) ->
    foreach (x :: Nat) ->
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    Tri x c ->
    shiftTm d (substVar s r (thick c x)) :~: substVar s (shiftRepl d r) (thick c (shiftVar (Succ d) x))
shiftInstVar _ x c d le _ (TriLt xc) = case thickLt c x xc of
    Refl -> case shiftVarLt d x (ltLeTrans xc le) of
        Refl -> case shiftVarLt (Succ d) x (ltSuccR (ltLeTrans xc le)) of Refl -> Refl
shiftInstVar s _ c d le r (TriEq Refl) = case thickEq c of
    Refl -> case shiftVarLt (Succ d) c (leToLtSucc le) of
        Refl -> sym (lookupShiftVecTm d s r)
shiftInstVar _ _ c d _ _ (TriGt y Refl cy) = case thickGt c y cy of
    Refl -> case thickGt c (shiftVar d y) (leTrans cy (leShiftVar d y)) of Refl -> Refl

-- | Law 4: shifting at @d@ moves inside a substitution at @c <= d@.
shiftInstTm ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (t :: Tm k tag) ->
    shiftTm d (substTm c r t) :~: substTm c (shiftRepl d r) (shiftTm (Succ d) t)
shiftInstTm c d le r (DVar s x) = shiftInstVar s x c d le r (tri x c)
shiftInstTm c d le r (DCon _ args) = case shiftInstArgs c d le r args of Refl -> Refl

-- | Law 4 on a list of terms.
shiftInstTms ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (ts :: [Tm k tag]) ->
    shiftTms d (substTms c r ts) :~: substTms c (shiftRepl d r) (shiftTms (Succ d) ts)
shiftInstTms _ _ _ _ [] = Refl
shiftInstTms c d le r (t : ts) = case shiftInstTm c d le r t of
    Refl -> case shiftInstTms c d le r ts of Refl -> Refl

shiftInstArg ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (a :: Arg k tag) ->
    shiftArg d (substArg c r a) :~: substArg c (shiftRepl d r) (shiftArg (Succ d) a)
shiftInstArg c d le r (AOne t) = case shiftInstTm c d le r t of Refl -> Refl
shiftInstArg c d le r (AMany ts) = case shiftInstTms c d le r ts of Refl -> Refl
shiftInstArg c d le r (AUnder a) = case shiftShiftRepl Zero d LEZero r of
    Refl -> case shiftInstArg (Succ c) (Succ d) (LESucc le) (shiftRepl Zero r) a of Refl -> Refl

shiftInstArgs ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (as :: [Arg k tag]) ->
    shiftArgs d (substArgs c r as) :~: substArgs c (shiftRepl d r) (shiftArgs (Succ d) as)
shiftInstArgs _ _ _ _ [] = Refl
shiftInstArgs c d le r (a : as) = case shiftInstArg c d le r a of
    Refl -> case shiftInstArgs c d le r as of Refl -> Refl

-- | Law 4 on a length-indexed vector of terms.
shiftInstVecTm ::
    forall {k :: Nat} {n :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r :: Repl k tag) ->
    foreach (v :: Vec (Tm k tag) n) ->
    shiftVecTm d (substVecTm c r v) :~: substVecTm c (shiftRepl d r) (shiftVecTm (Succ d) v)
shiftInstVecTm _ _ _ _ VNil = Refl
shiftInstVecTm c d le r (VCons t ts) = case shiftInstTm c d le r t of
    Refl -> case shiftInstVecTm c d le r ts of Refl -> Refl

-- | Law 4 on a replacement vector.
shiftInstRepl ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    shiftRepl d (substRepl c r1 r2) :~: substRepl c (shiftRepl d r1) (shiftRepl (Succ d) r2)
shiftInstRepl c d le r1 r2 = shiftInstVecTm c d le r1 r2

substSubstAbove ::
    forall {k :: Nat} {tag :: Type}.
    foreach (s :: Fin k) ->
    foreach (y :: Nat) ->
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    LE c y ->
    Tri y d ->
    substTm d r2 (DVar s y)
        :~: substTm c (substRepl d r2 r1) (substVar s (shiftRepl c r2) (thick (Succ d) (Succ y)))
substSubstAbove _ y c d _ _ _ cy (TriLt yd) = case thickLt d y yd of
    Refl -> case thickLt (Succ d) (Succ y) (LESucc yd) of
        Refl -> case thickGt c y cy of Refl -> Refl
substSubstAbove s _ c d _ r1 r2 _ (TriEq Refl) = case thickEq d of
    Refl -> case thickEq (Succ d) of
        Refl -> case lookupShiftVecTm c s r2 of
            Refl -> sym (substShiftTm c (substRepl d r2 r1) (lookupVec s r2))
substSubstAbove _ _ c d le _ _ _ (TriGt z Refl dz) = case thickGt d z dz of
    Refl -> case thickGt (Succ d) (Succ z) (LESucc dz) of
        Refl -> case thickGt c z (leTrans le dz) of Refl -> Refl

substSubstVar ::
    forall {k :: Nat} {tag :: Type}.
    foreach (s :: Fin k) ->
    foreach (x :: Nat) ->
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    Tri x c ->
    substTm d r2 (substVar s r1 (thick c x))
        :~: substTm c (substRepl d r2 r1) (substVar s (shiftRepl c r2) (thick (Succ d) x))
substSubstVar _ x c d le _ _ (TriLt xc) = case thickLt c x xc of
    Refl -> case thickLt d x (ltLeTrans xc le) of
        Refl -> case thickLt (Succ d) x (ltSuccR (ltLeTrans xc le)) of Refl -> Refl
substSubstVar s _ c d le r1 r2 (TriEq Refl) = case thickEq c of
    Refl -> case thickLt (Succ d) c (leToLtSucc le) of
        Refl -> sym (lookupSubstVecTm d r2 s r1)
substSubstVar s _ c d le r1 r2 (TriGt y Refl cy) = case thickGt c y cy of
    Refl -> substSubstAbove s y c d le r1 r2 cy (tri y d)

-- | Law 5: two substitutions commute when @c <= d@.
substSubstTm ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    foreach (t :: Tm k tag) ->
    substTm d r2 (substTm c r1 t)
        :~: substTm c (substRepl d r2 r1) (substTm (Succ d) (shiftRepl c r2) t)
substSubstTm c d le r1 r2 (DVar s x) = substSubstVar s x c d le r1 r2 (tri x c)
substSubstTm c d le r1 r2 (DCon _ args) = case substSubstArgs c d le r1 r2 args of Refl -> Refl

-- | Law 5 on a list of terms.
substSubstTms ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    foreach (ts :: [Tm k tag]) ->
    substTms d r2 (substTms c r1 ts)
        :~: substTms c (substRepl d r2 r1) (substTms (Succ d) (shiftRepl c r2) ts)
substSubstTms _ _ _ _ _ [] = Refl
substSubstTms c d le r1 r2 (t : ts) = case substSubstTm c d le r1 r2 t of
    Refl -> case substSubstTms c d le r1 r2 ts of Refl -> Refl

substSubstArg ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    foreach (a :: Arg k tag) ->
    substArg d r2 (substArg c r1 a)
        :~: substArg c (substRepl d r2 r1) (substArg (Succ d) (shiftRepl c r2) a)
substSubstArg c d le r1 r2 (AOne t) = case substSubstTm c d le r1 r2 t of Refl -> Refl
substSubstArg c d le r1 r2 (AMany ts) = case substSubstTms c d le r1 r2 ts of Refl -> Refl
substSubstArg c d le r1 r2 (AUnder a) = case shiftSubstRepl Zero d LEZero r2 r1 of
    Refl -> case shiftShiftRepl Zero c LEZero r2 of
        Refl ->
            case substSubstArg (Succ c) (Succ d) (LESucc le) (shiftRepl Zero r1) (shiftRepl Zero r2) a of
                Refl -> Refl

substSubstArgs ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    foreach (as :: [Arg k tag]) ->
    substArgs d r2 (substArgs c r1 as)
        :~: substArgs c (substRepl d r2 r1) (substArgs (Succ d) (shiftRepl c r2) as)
substSubstArgs _ _ _ _ _ [] = Refl
substSubstArgs c d le r1 r2 (a : as) = case substSubstArg c d le r1 r2 a of
    Refl -> case substSubstArgs c d le r1 r2 as of Refl -> Refl

-- | Law 5 on a length-indexed vector of terms.
substSubstVecTm ::
    forall {k :: Nat} {n :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    foreach (v :: Vec (Tm k tag) n) ->
    substVecTm d r2 (substVecTm c r1 v)
        :~: substVecTm c (substRepl d r2 r1) (substVecTm (Succ d) (shiftRepl c r2) v)
substSubstVecTm _ _ _ _ _ VNil = Refl
substSubstVecTm c d le r1 r2 (VCons t ts) = case substSubstTm c d le r1 r2 t of
    Refl -> case substSubstVecTm c d le r1 r2 ts of Refl -> Refl

-- | Law 5 on a replacement vector.
substSubstRepl ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    LE c d ->
    foreach (r1 :: Repl k tag) ->
    foreach (r2 :: Repl k tag) ->
    foreach (r3 :: Repl k tag) ->
    substRepl d r2 (substRepl c r1 r3)
        :~: substRepl c (substRepl d r2 r1) (substRepl (Succ d) (shiftRepl c r2) r3)
substSubstRepl c d le r1 r2 r3 = substSubstVecTm c d le r1 r2 r3

-- ---------------------------------------------------------------------------
-- 5. Parameter substitution laws (for closed fallback @def@)
-- ---------------------------------------------------------------------------

-- | Shifting moves inside 'nthTm1' when fallback @def@ is closed under shifting.
shiftNthTm1 ::
    forall {tag :: Type} (def :: Tm1 tag).
    foreach (c :: Nat) ->
    shiftTm c def :~: def ->
    foreach (as :: [Tm1 tag]) ->
    foreach (i :: Nat) ->
    shiftTm c (nthTm1 def as i) :~: nthTm1 def (shiftTms c as) i
shiftNthTm1 _ shDef [] _ = shDef
shiftNthTm1 _ _ (_ : _) Zero = Refl
shiftNthTm1 c shDef (_ : as) (Succ i) = shiftNthTm1 @def c shDef as i

-- | Substitution moves inside 'nthTm1' when fallback @def@ is closed under substitution.
substNthTm1 ::
    forall {tag :: Type} (def :: Tm1 tag).
    foreach (c :: Nat) ->
    foreach (r :: Repl (Succ Zero) tag) ->
    substTm c r def :~: def ->
    foreach (as :: [Tm1 tag]) ->
    foreach (i :: Nat) ->
    substTm c r (nthTm1 def as i) :~: nthTm1 def (substTms c r as) i
substNthTm1 _ _ suDef [] _ = suDef
substNthTm1 _ _ _ (_ : _) Zero = Refl
substNthTm1 c r suDef (_ : as) (Succ i) = substNthTm1 @def c r suDef as i

-- | Shifting commutes with 'substParams1With' for any shift-invariant fallback @def@.
shiftParams1With ::
    forall {tag :: Type} (def :: Tm1 tag).
    (foreach (k :: Nat) -> shiftTm k def :~: def) ->
    foreach (c :: Nat) ->
    foreach (us :: [Tm1 tag]) ->
    foreach (t :: Tm1 tag) ->
    shiftTm c (substParams1With def us t) :~: substParams1With def (shiftTms c us) t
shiftParams1With shDef c us (DVar _ x) = shiftNthTm1 @def c (shDef c) us x
shiftParams1With shDef c us (DCon _ args) = case shiftParamsArgs1With @def shDef c us args of Refl -> Refl

-- | 'shiftParams1With' on a list of terms.
shiftParamsList1With ::
    forall {tag :: Type} (def :: Tm1 tag).
    (foreach (k :: Nat) -> shiftTm k def :~: def) ->
    foreach (c :: Nat) ->
    foreach (us :: [Tm1 tag]) ->
    foreach (ts :: [Tm1 tag]) ->
    shiftTms c (substParamsList1With def us ts) :~: substParamsList1With def (shiftTms c us) ts
shiftParamsList1With _ _ _ [] = Refl
shiftParamsList1With shDef c us (t : ts) = case shiftParams1With @def shDef c us t of
    Refl -> case shiftParamsList1With @def shDef c us ts of Refl -> Refl

shiftParamsArg1With ::
    forall {tag :: Type} (def :: Tm1 tag).
    (foreach (k :: Nat) -> shiftTm k def :~: def) ->
    foreach (c :: Nat) ->
    foreach (us :: [Tm1 tag]) ->
    foreach (a :: Arg (Succ Zero) tag) ->
    shiftArg c (substParamsArg1With def us a) :~: substParamsArg1With def (shiftTms c us) a
shiftParamsArg1With shDef c us (AOne t) = case shiftParams1With @def shDef c us t of Refl -> Refl
shiftParamsArg1With shDef c us (AMany ts) = case shiftParamsList1With @def shDef c us ts of Refl -> Refl
shiftParamsArg1With shDef c us (AUnder a) = case shiftShiftTms Zero c LEZero us of
    Refl -> case shiftParamsArg1With @def shDef (Succ c) (DVar FZ Zero : shiftTms Zero us) a of Refl -> Refl

shiftParamsArgs1With ::
    forall {tag :: Type} (def :: Tm1 tag).
    (foreach (k :: Nat) -> shiftTm k def :~: def) ->
    foreach (c :: Nat) ->
    foreach (us :: [Tm1 tag]) ->
    foreach (as :: [Arg (Succ Zero) tag]) ->
    shiftArgs c (substParamsArgs1With def us as) :~: substParamsArgs1With def (shiftTms c us) as
shiftParamsArgs1With _ _ _ [] = Refl
shiftParamsArgs1With shDef c us (a : as) = case shiftParamsArg1With @def shDef c us a of
    Refl -> case shiftParamsArgs1With @def shDef c us as of Refl -> Refl

-- | Single-variable substitution commutes with 'substParams1With' for any closed fallback @def@.
substSubstParams1With ::
    forall {tag :: Type} (def :: Tm1 tag).
    (foreach (k :: Nat) -> foreach (r :: Repl (Succ Zero) tag) -> substTm k r def :~: def) ->
    foreach (c :: Nat) ->
    foreach (r :: Repl (Succ Zero) tag) ->
    foreach (us :: [Tm1 tag]) ->
    foreach (t :: Tm1 tag) ->
    substTm c r (substParams1With def us t) :~: substParams1With def (substTms c r us) t
substSubstParams1With suDef c r us (DVar _ x) = substNthTm1 @def c r (suDef c r) us x
substSubstParams1With suDef c r us (DCon _ args) =
    case substSubstParamsArgs1With @def suDef c r us args of Refl -> Refl

-- | 'substSubstParams1With' on a list of terms.
substSubstParamsList1With ::
    forall {tag :: Type} (def :: Tm1 tag).
    (foreach (k :: Nat) -> foreach (r :: Repl (Succ Zero) tag) -> substTm k r def :~: def) ->
    foreach (c :: Nat) ->
    foreach (r :: Repl (Succ Zero) tag) ->
    foreach (us :: [Tm1 tag]) ->
    foreach (ts :: [Tm1 tag]) ->
    substTms c r (substParamsList1With def us ts) :~: substParamsList1With def (substTms c r us) ts
substSubstParamsList1With _ _ _ _ [] = Refl
substSubstParamsList1With suDef c r us (t : ts) = case substSubstParams1With @def suDef c r us t of
    Refl -> case substSubstParamsList1With @def suDef c r us ts of Refl -> Refl

substSubstParamsArg1With ::
    forall {tag :: Type} (def :: Tm1 tag).
    (foreach (k :: Nat) -> foreach (r :: Repl (Succ Zero) tag) -> substTm k r def :~: def) ->
    foreach (c :: Nat) ->
    foreach (r :: Repl (Succ Zero) tag) ->
    foreach (us :: [Tm1 tag]) ->
    foreach (a :: Arg (Succ Zero) tag) ->
    substArg c r (substParamsArg1With def us a) :~: substParamsArg1With def (substTms c r us) a
substSubstParamsArg1With suDef c r us (AOne t) = case substSubstParams1With @def suDef c r us t of Refl -> Refl
substSubstParamsArg1With suDef c r us (AMany ts) = case substSubstParamsList1With @def suDef c r us ts of Refl -> Refl
substSubstParamsArg1With suDef c r us (AUnder a) = case shiftSubstTms Zero c LEZero r us of
    Refl ->
        case substSubstParamsArg1With @def suDef (Succ c) (shiftRepl Zero r) (DVar FZ Zero : shiftTms Zero us) a of
            Refl -> Refl

substSubstParamsArgs1With ::
    forall {tag :: Type} (def :: Tm1 tag).
    (foreach (k :: Nat) -> foreach (r :: Repl (Succ Zero) tag) -> substTm k r def :~: def) ->
    foreach (c :: Nat) ->
    foreach (r :: Repl (Succ Zero) tag) ->
    foreach (us :: [Tm1 tag]) ->
    foreach (as :: [Arg (Succ Zero) tag]) ->
    substArgs c r (substParamsArgs1With def us as) :~: substParamsArgs1With def (substTms c r us) as
substSubstParamsArgs1With _ _ _ _ [] = Refl
substSubstParamsArgs1With suDef c r us (a : as) = case substSubstParamsArg1With @def suDef c r us a of
    Refl -> case substSubstParamsArgs1With @def suDef c r us as of Refl -> Refl

-- ---------------------------------------------------------------------------
-- 6. Generic syntactic equality
-- ---------------------------------------------------------------------------

-- | Decide propositional equality on bounded sort positions 'Fin'.
eqFinMaybe :: forall {k :: Nat}. foreach (s1 :: Fin k) -> foreach (s2 :: Fin k) -> Maybe (s1 :~: s2)
eqFinMaybe FZ FZ = Just Refl
eqFinMaybe FZ (FS _) = Nothing
eqFinMaybe (FS _) FZ = Nothing
eqFinMaybe (FS i) (FS j) = case eqFinMaybe i j of
    Just Refl -> Just Refl
    Nothing -> Nothing

-- | Decide syntactic equality of generic terms given a tag equality decision.
eqTm ::
    forall {k :: Nat} {tag :: Type}.
    (foreach (a :: tag) -> foreach (b :: tag) -> Maybe (a :~: b)) ->
    foreach (t1 :: Tm k tag) ->
    foreach (t2 :: Tm k tag) ->
    Maybe (t1 :~: t2)
eqTm eqTag t1 t2 = case t1 of
    DVar s1 x -> case t2 of
        DVar s2 y -> case eqFinMaybe s1 s2 of
            Just Refl -> case eqNatMaybe x y of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing
        DCon _ _ -> Nothing
    DCon tg1 as -> case t2 of
        DVar _ _ -> Nothing
        DCon tg2 bs -> case eqTag tg1 tg2 of
            Just Refl -> case eqArgs eqTag as bs of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing

-- | Decide syntactic equality on lists of generic terms.
eqTms ::
    forall {k :: Nat} {tag :: Type}.
    (foreach (a :: tag) -> foreach (b :: tag) -> Maybe (a :~: b)) ->
    foreach (ts1 :: [Tm k tag]) ->
    foreach (ts2 :: [Tm k tag]) ->
    Maybe (ts1 :~: ts2)
eqTms eqTag ts1 ts2 = case ts1 of
    [] -> case ts2 of
        [] -> Just Refl
        _ : _ -> Nothing
    a : as -> case ts2 of
        [] -> Nothing
        b : bs -> case eqTm eqTag a b of
            Just Refl -> case eqTms eqTag as bs of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing

-- | Decide syntactic equality on one constructor field.
eqArg ::
    forall {k :: Nat} {tag :: Type}.
    (foreach (a :: tag) -> foreach (b :: tag) -> Maybe (a :~: b)) ->
    foreach (a1 :: Arg k tag) ->
    foreach (a2 :: Arg k tag) ->
    Maybe (a1 :~: a2)
eqArg eqTag a1 a2 = case a1 of
    AOne t1 -> case a2 of
        AOne t2 -> case eqTm eqTag t1 t2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        AMany _ -> Nothing
        AUnder _ -> Nothing
    AMany ts1 -> case a2 of
        AOne _ -> Nothing
        AMany ts2 -> case eqTms eqTag ts1 ts2 of
            Just Refl -> Just Refl
            Nothing -> Nothing
        AUnder _ -> Nothing
    AUnder u1 -> case a2 of
        AOne _ -> Nothing
        AMany _ -> Nothing
        AUnder u2 -> case eqArg eqTag u1 u2 of
            Just Refl -> Just Refl
            Nothing -> Nothing

-- | Decide syntactic equality on lists of constructor fields.
eqArgs ::
    forall {k :: Nat} {tag :: Type}.
    (foreach (a :: tag) -> foreach (b :: tag) -> Maybe (a :~: b)) ->
    foreach (as1 :: [Arg k tag]) ->
    foreach (as2 :: [Arg k tag]) ->
    Maybe (as1 :~: as2)
eqArgs eqTag as1 as2 = case as1 of
    [] -> case as2 of
        [] -> Just Refl
        _ : _ -> Nothing
    a : as -> case as2 of
        [] -> Nothing
        b : bs -> case eqArg eqTag a b of
            Just Refl -> case eqArgs eqTag as bs of
                Just Refl -> Just Refl
                Nothing -> Nothing
            Nothing -> Nothing

-- ---------------------------------------------------------------------------
-- 7. Freshness judgment, Boolean reflection, and lemmas
-- ---------------------------------------------------------------------------

-- | Proof that de Bruijn index @x@ does not occur free in a generic term.
data FreshTm (k :: Nat) (tag :: Type) (x :: Nat) (t :: Tm k tag) where
    FrVar :: forall {k} {tag} {x} {s :: Fin k} {y :: Nat}. Neq x y -> FreshTm k tag x (DVar s y)
    FrCon ::
        forall {k} {tag} {x} {tg :: tag} {as :: [Arg k tag]}.
        FreshArgs k tag x as ->
        FreshTm k tag x (DCon tg as)

-- | Proof that index @x@ does not occur free in a list of constructor fields.
data FreshArgs (k :: Nat) (tag :: Type) (x :: Nat) (as :: [Arg k tag]) where
    FrArgsNil :: forall {k} {tag} {x}. FreshArgs k tag x '[]
    FrArgsCons ::
        forall {k} {tag} {x} {a :: Arg k tag} {as :: [Arg k tag]}.
        FreshArg k tag x a ->
        FreshArgs k tag x as ->
        FreshArgs k tag x (a : as)

-- | Proof that index @x@ does not occur free in one constructor field.
data FreshArg (k :: Nat) (tag :: Type) (x :: Nat) (a :: Arg k tag) where
    FrOne :: forall {k} {tag} {x} {t :: Tm k tag}. FreshTm k tag x t -> FreshArg k tag x (AOne t)
    FrMany :: forall {k} {tag} {x} {ts :: [Tm k tag]}. FreshTms k tag x ts -> FreshArg k tag x (AMany ts)
    FrUnder :: forall {k} {tag} {x} {a :: Arg k tag}. FreshArg k tag (Succ x) a -> FreshArg k tag x (AUnder a)

-- | Proof that index @x@ does not occur free in a list of generic terms.
data FreshTms (k :: Nat) (tag :: Type) (x :: Nat) (ts :: [Tm k tag]) where
    FrTmsNil :: forall {k} {tag} {x}. FreshTms k tag x '[]
    FrTmsCons ::
        forall {k} {tag} {x} {t :: Tm k tag} {ts :: [Tm k tag]}.
        FreshTm k tag x t ->
        FreshTms k tag x ts ->
        FreshTms k tag x (t : ts)

-- | Proof that index @x@ does not occur free in any slot of a replacement vector.
data FreshRepl (k :: Nat) (tag :: Type) (x :: Nat) (r :: Repl k tag) where
    MkFreshRepl ::
        forall {k :: Nat} {tag :: Type} {x :: Nat} {r :: Repl k tag}.
        (foreach (s :: Fin k) -> FreshTm k tag x (lookupVec s r)) ->
        FreshRepl k tag x r

-- | Boolean reflection witness pairing a freshness flag with its proof or refutation.
data FreshDecision (b :: Bool) (p :: Type) where
    FreshYes :: forall {p}. p -> FreshDecision True p
    FreshNo :: forall {p}. Not p -> FreshDecision False p

-- | Boolean index-apartness test for freshness checks.
freshIndex :: Nat -> Nat -> Bool
freshIndex Zero Zero = False
freshIndex Zero (Succ _) = True
freshIndex (Succ _) Zero = True
freshIndex (Succ x) (Succ y) = freshIndex x y

-- | First-order Boolean conjunction for certified freshness checks.
freshBoth :: Bool -> Bool -> Bool
freshBoth True b = b
freshBoth False _ = False

-- | Boolean freshness check on a generic term.
freshFlagTm :: forall {k :: Nat} {tag :: Type}. Nat -> Tm k tag -> Bool
freshFlagTm x (DVar _ y) = freshIndex x y
freshFlagTm x (DCon _ as) = freshFlagArgs x as

-- | Boolean freshness check on a list of generic terms.
freshFlagTms :: forall {k :: Nat} {tag :: Type}. Nat -> [Tm k tag] -> Bool
freshFlagTms _ [] = True
freshFlagTms x (t : ts) = freshBoth (freshFlagTm x t) (freshFlagTms x ts)

-- | Boolean freshness check on one constructor field.
freshFlagArg :: forall {k :: Nat} {tag :: Type}. Nat -> Arg k tag -> Bool
freshFlagArg x (AOne t) = freshFlagTm x t
freshFlagArg x (AMany ts) = freshFlagTms x ts
freshFlagArg x (AUnder a) = freshFlagArg (Succ x) a

-- | Boolean freshness check on a list of constructor fields.
freshFlagArgs :: forall {k :: Nat} {tag :: Type}. Nat -> [Arg k tag] -> Bool
freshFlagArgs _ [] = True
freshFlagArgs x (a : as) = freshBoth (freshFlagArg x a) (freshFlagArgs x as)

-- | Decide index apartness with Boolean reflection against 'freshIndex'.
indexDecision :: foreach (x :: Nat) -> foreach (y :: Nat) -> FreshDecision (freshIndex x y) (Neq x y)
indexDecision Zero Zero = FreshNo neqIrrefl
indexDecision Zero (Succ _) = FreshYes (NeqLt ltZeroSucc)
indexDecision (Succ _) Zero = FreshYes (NeqGt ltZeroSucc)
indexDecision (Succ x) (Succ y) = case indexDecision x y of
    FreshYes n -> FreshYes (neqSucc n)
    FreshNo f -> FreshNo (\n -> f (invNeqSucc n))

-- | Decide freshness on a generic term with Boolean reflection against 'freshFlagTm'.
freshDecisionTm ::
    forall {k :: Nat} {tag :: Type}.
    foreach (x :: Nat) ->
    foreach (t :: Tm k tag) ->
    FreshDecision (freshFlagTm x t) (FreshTm k tag x t)
freshDecisionTm x (DVar _ y) = case indexDecision x y of
    FreshYes n -> FreshYes (FrVar n)
    FreshNo f -> FreshNo (\(FrVar n) -> f n)
freshDecisionTm x (DCon _ as) = case freshDecisionArgs x as of
    FreshYes p -> FreshYes (FrCon p)
    FreshNo f -> FreshNo (\(FrCon p) -> f p)

-- | Decide freshness on a list of generic terms.
freshDecisionTms ::
    forall {k :: Nat} {tag :: Type}.
    foreach (x :: Nat) ->
    foreach (ts :: [Tm k tag]) ->
    FreshDecision (freshFlagTms x ts) (FreshTms k tag x ts)
freshDecisionTms _ [] = FreshYes FrTmsNil
freshDecisionTms x (t : ts) = case freshDecisionTm x t of
    FreshYes p -> case freshDecisionTms x ts of
        FreshYes q -> FreshYes (FrTmsCons p q)
        FreshNo f -> FreshNo (\(FrTmsCons _ q) -> f q)
    FreshNo f -> FreshNo (\(FrTmsCons p _) -> f p)

-- | Decide freshness on one constructor field.
freshDecisionArg ::
    forall {k :: Nat} {tag :: Type}.
    foreach (x :: Nat) ->
    foreach (a :: Arg k tag) ->
    FreshDecision (freshFlagArg x a) (FreshArg k tag x a)
freshDecisionArg x (AOne t) = case freshDecisionTm x t of
    FreshYes p -> FreshYes (FrOne p)
    FreshNo f -> FreshNo (\(FrOne p) -> f p)
freshDecisionArg x (AMany ts) = case freshDecisionTms x ts of
    FreshYes p -> FreshYes (FrMany p)
    FreshNo f -> FreshNo (\(FrMany p) -> f p)
freshDecisionArg x (AUnder a) = case freshDecisionArg (Succ x) a of
    FreshYes p -> FreshYes (FrUnder p)
    FreshNo f -> FreshNo (\(FrUnder p) -> f p)

-- | Decide freshness on a list of constructor fields.
freshDecisionArgs ::
    forall {k :: Nat} {tag :: Type}.
    foreach (x :: Nat) ->
    foreach (as :: [Arg k tag]) ->
    FreshDecision (freshFlagArgs x as) (FreshArgs k tag x as)
freshDecisionArgs _ [] = FreshYes FrArgsNil
freshDecisionArgs x (a : as) = case freshDecisionArg x a of
    FreshYes p -> case freshDecisionArgs x as of
        FreshYes q -> FreshYes (FrArgsCons p q)
        FreshNo f -> FreshNo (\(FrArgsCons _ q) -> f q)
    FreshNo f -> FreshNo (\(FrArgsCons p _) -> f p)

-- | Adjacent shifts agree on a term when @c@ does not occur free.
adjacentShiftTm ::
    forall {k :: Nat} {tag :: Type} {c :: Nat} {t :: Tm k tag}.
    FreshTm k tag c t ->
    shiftTm (Succ c) t :~: shiftTm c t
adjacentShiftTm (FrVar n) = case adjacentShiftVar n of Refl -> Refl
adjacentShiftTm (FrCon as) = case adjacentShiftArgs as of Refl -> Refl

-- | 'adjacentShiftTm' on a list of terms.
adjacentShiftTms ::
    forall {k :: Nat} {tag :: Type} {c :: Nat} {ts :: [Tm k tag]}.
    FreshTms k tag c ts ->
    shiftTms (Succ c) ts :~: shiftTms c ts
adjacentShiftTms FrTmsNil = Refl
adjacentShiftTms (FrTmsCons p q) = case adjacentShiftTm p of
    Refl -> case adjacentShiftTms q of Refl -> Refl

adjacentShiftArg ::
    forall {k :: Nat} {tag :: Type} {c :: Nat} {a :: Arg k tag}.
    FreshArg k tag c a ->
    shiftArg (Succ c) a :~: shiftArg c a
adjacentShiftArg (FrOne p) = case adjacentShiftTm p of Refl -> Refl
adjacentShiftArg (FrMany p) = case adjacentShiftTms p of Refl -> Refl
adjacentShiftArg (FrUnder p) = case adjacentShiftArg p of Refl -> Refl

adjacentShiftArgs ::
    forall {k :: Nat} {tag :: Type} {c :: Nat} {as :: [Arg k tag]}.
    FreshArgs k tag c as ->
    shiftArgs (Succ c) as :~: shiftArgs c as
adjacentShiftArgs FrArgsNil = Refl
adjacentShiftArgs (FrArgsCons p q) = case adjacentShiftArg p of
    Refl -> case adjacentShiftArgs q of Refl -> Refl

-- | Shifting preserves freshness.
freshShiftTm ::
    forall {k :: Nat} {tag :: Type} {x :: Nat} {t :: Tm k tag}.
    foreach (c :: Nat) ->
    FreshTm k tag x t ->
    FreshTm k tag (shiftVar c x) (shiftTm c t)
freshShiftTm c (FrVar n) = FrVar (neqShift c n)
freshShiftTm c (FrCon as) = FrCon (freshShiftArgs c as)

-- | 'freshShiftTm' on a list of terms.
freshShiftTms ::
    forall {k :: Nat} {tag :: Type} {x :: Nat} {ts :: [Tm k tag]}.
    foreach (c :: Nat) ->
    FreshTms k tag x ts ->
    FreshTms k tag (shiftVar c x) (shiftTms c ts)
freshShiftTms _ FrTmsNil = FrTmsNil
freshShiftTms c (FrTmsCons p q) = FrTmsCons (freshShiftTm c p) (freshShiftTms c q)

freshShiftArg ::
    forall {k :: Nat} {tag :: Type} {x :: Nat} {a :: Arg k tag}.
    foreach (c :: Nat) ->
    FreshArg k tag x a ->
    FreshArg k tag (shiftVar c x) (shiftArg c a)
freshShiftArg c (FrOne p) = FrOne (freshShiftTm c p)
freshShiftArg c (FrMany p) = FrMany (freshShiftTms c p)
freshShiftArg c (FrUnder p) = FrUnder (freshShiftArg (Succ c) p)

freshShiftArgs ::
    forall {k :: Nat} {tag :: Type} {x :: Nat} {as :: [Arg k tag]}.
    foreach (c :: Nat) ->
    FreshArgs k tag x as ->
    FreshArgs k tag (shiftVar c x) (shiftArgs c as)
freshShiftArgs _ FrArgsNil = FrArgsNil
freshShiftArgs c (FrArgsCons p q) = FrArgsCons (freshShiftArg c p) (freshShiftArgs c q)

-- | Shifting preserves freshness across every slot of a replacement vector.
freshShiftRepl ::
    forall {k :: Nat} {tag :: Type} {x :: Nat}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    FreshRepl k tag x r ->
    FreshRepl k tag (shiftVar c x) (shiftRepl c r)
freshShiftRepl c r (MkFreshRepl f) =
    MkFreshRepl (\s -> case lookupShiftVecTm c s r of Refl -> freshShiftTm c (f s))

-- | Substituting at a fresh variable produces the same result for any two replacements.
freshIndepTm ::
    forall {k :: Nat} {tag :: Type} (r1 :: Repl k tag) (r2 :: Repl k tag) {c :: Nat} {t :: Tm k tag}.
    FreshTm k tag c t ->
    substTm c r1 t :~: substTm c r2 t
freshIndepTm (FrVar n) = case neqThick n of Thicked Refl -> Refl
freshIndepTm (FrCon as) = case freshIndepArgs @r1 @r2 as of Refl -> Refl

-- | 'freshIndepTm' on a list of terms.
freshIndepTms ::
    forall {k :: Nat} {tag :: Type} (r1 :: Repl k tag) (r2 :: Repl k tag) {c :: Nat} {ts :: [Tm k tag]}.
    FreshTms k tag c ts ->
    substTms c r1 ts :~: substTms c r2 ts
freshIndepTms FrTmsNil = Refl
freshIndepTms (FrTmsCons p q) = case freshIndepTm @r1 @r2 p of
    Refl -> case freshIndepTms @r1 @r2 q of Refl -> Refl

freshIndepArg ::
    forall {k :: Nat} {tag :: Type} (r1 :: Repl k tag) (r2 :: Repl k tag) {c :: Nat} {a :: Arg k tag}.
    FreshArg k tag c a ->
    substArg c r1 a :~: substArg c r2 a
freshIndepArg (FrOne p) = case freshIndepTm @r1 @r2 p of Refl -> Refl
freshIndepArg (FrMany p) = case freshIndepTms @r1 @r2 p of Refl -> Refl
freshIndepArg (FrUnder p) = case freshIndepArg @(shiftRepl Zero r1) @(shiftRepl Zero r2) p of Refl -> Refl

freshIndepArgs ::
    forall {k :: Nat} {tag :: Type} (r1 :: Repl k tag) (r2 :: Repl k tag) {c :: Nat} {as :: [Arg k tag]}.
    FreshArgs k tag c as ->
    substArgs c r1 as :~: substArgs c r2 as
freshIndepArgs FrArgsNil = Refl
freshIndepArgs (FrArgsCons p q) = case freshIndepArg @r1 @r2 p of
    Refl -> case freshIndepArgs @r1 @r2 q of Refl -> Refl

-- | A shifted term is fresh at its shift cutoff.
freshShiftedTm ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (t :: Tm k tag) ->
    FreshTm k tag c (shiftTm c t)
freshShiftedTm c (DVar _ y) = FrVar (neqShifted c y)
freshShiftedTm c (DCon _ as) = FrCon (freshShiftedArgs c as)

-- | 'freshShiftedTm' on a list of terms.
freshShiftedTms ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (ts :: [Tm k tag]) ->
    FreshTms k tag c (shiftTms c ts)
freshShiftedTms _ [] = FrTmsNil
freshShiftedTms c (t : ts) = FrTmsCons (freshShiftedTm c t) (freshShiftedTms c ts)

freshShiftedArg ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (a :: Arg k tag) ->
    FreshArg k tag c (shiftArg c a)
freshShiftedArg c (AOne t) = FrOne (freshShiftedTm c t)
freshShiftedArg c (AMany ts) = FrMany (freshShiftedTms c ts)
freshShiftedArg c (AUnder a) = FrUnder (freshShiftedArg (Succ c) a)

freshShiftedArgs ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (as :: [Arg k tag]) ->
    FreshArgs k tag c (shiftArgs c as)
freshShiftedArgs _ [] = FrArgsNil
freshShiftedArgs c (a : as) = FrArgsCons (freshShiftedArg c a) (freshShiftedArgs c as)

-- | A shifted replacement vector is fresh at its shift cutoff.
freshShiftedRepl ::
    forall {k :: Nat} {tag :: Type}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    FreshRepl k tag c (shiftRepl c r)
freshShiftedRepl c r =
    MkFreshRepl (\s -> case lookupShiftVecTm c s r of Refl -> freshShiftedTm c (lookupVec s r))

-- | Project freshness of one slot from a 'FreshRepl' proof.
freshLookupRepl ::
    forall {k :: Nat} {tag :: Type} {x :: Nat} {r :: Repl k tag}.
    foreach (s :: Fin k) ->
    FreshRepl k tag x r ->
    FreshTm k tag x (lookupVec s r)
freshLookupRepl s (MkFreshRepl f) = f s

freshSubstVar ::
    forall {k :: Nat} {tag :: Type} {x :: Nat} {r :: Repl k tag} {m :: Maybe Nat}.
    foreach (s :: Fin k) ->
    FreshRepl k tag x r ->
    ThickNeq x m ->
    FreshTm k tag x (substVar s r m)
freshSubstVar s fr TNNothing = freshLookupRepl s fr
freshSubstVar _ _ (TNJust n) = FrVar n

-- | Substitution above @x@ preserves freshness of @x@.
freshSubstTm ::
    forall {k :: Nat} {tag :: Type} {x :: Nat}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (t :: Tm k tag) ->
    LTNat x c ->
    FreshRepl k tag x r ->
    FreshTm k tag x t ->
    FreshTm k tag x (substTm c r t)
freshSubstTm c _ (DVar s y) lt fr (FrVar n) = freshSubstVar s fr (thickNeq c y lt n)
freshSubstTm c r (DCon _ as) lt fr (FrCon p) = FrCon (freshSubstArgs c r as lt fr p)

-- | 'freshSubstTm' on a list of terms.
freshSubstTms ::
    forall {k :: Nat} {tag :: Type} {x :: Nat}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (ts :: [Tm k tag]) ->
    LTNat x c ->
    FreshRepl k tag x r ->
    FreshTms k tag x ts ->
    FreshTms k tag x (substTms c r ts)
freshSubstTms _ _ [] _ _ FrTmsNil = FrTmsNil
freshSubstTms c r (t : ts) lt fr (FrTmsCons p q) =
    FrTmsCons (freshSubstTm c r t lt fr p) (freshSubstTms c r ts lt fr q)

freshSubstArg ::
    forall {k :: Nat} {tag :: Type} {x :: Nat}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (a :: Arg k tag) ->
    LTNat x c ->
    FreshRepl k tag x r ->
    FreshArg k tag x a ->
    FreshArg k tag x (substArg c r a)
freshSubstArg c r (AOne t) lt fr (FrOne p) = FrOne (freshSubstTm c r t lt fr p)
freshSubstArg c r (AMany ts) lt fr (FrMany p) = FrMany (freshSubstTms c r ts lt fr p)
freshSubstArg c r (AUnder a) lt fr (FrUnder p) =
    FrUnder (freshSubstArg (Succ c) (shiftRepl Zero r) a (LESucc lt) (freshShiftRepl Zero r fr) p)

freshSubstArgs ::
    forall {k :: Nat} {tag :: Type} {x :: Nat}.
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (as :: [Arg k tag]) ->
    LTNat x c ->
    FreshRepl k tag x r ->
    FreshArgs k tag x as ->
    FreshArgs k tag x (substArgs c r as)
freshSubstArgs _ _ [] _ _ FrArgsNil = FrArgsNil
freshSubstArgs c r (a : as) lt fr (FrArgsCons p q) =
    FrArgsCons (freshSubstArg c r a lt fr p) (freshSubstArgs c r as lt fr q)

unsubstVar ::
    forall {k :: Nat} {tag :: Type} {r :: Repl k tag}.
    foreach (s :: Fin k) ->
    foreach (x :: Nat) ->
    foreach (c :: Nat) ->
    foreach (y :: Nat) ->
    LTNat x c ->
    FreshTm k tag x (substVar s r (thick c y)) ->
    Neq x y
unsubstVar _ x _ y lt p = case tri x y of
    TriLt xy -> NeqLt xy
    TriGt _ Refl yz -> NeqGt (LESucc yz)
    TriEq Refl -> case thickLtE lt of
        Refl -> case p of
            FrVar n -> absurd (neqIrrefl n)

-- | Recover freshness of @x < c@ before substitution at @c@.
unsubstFreshTm ::
    forall {k :: Nat} {tag :: Type}.
    foreach (x :: Nat) ->
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (t :: Tm k tag) ->
    LTNat x c ->
    FreshTm k tag x (substTm c r t) ->
    FreshTm k tag x t
unsubstFreshTm x c _ (DVar s y) lt p = FrVar (unsubstVar s x c y lt p)
unsubstFreshTm x c r (DCon _ as) lt (FrCon p) = FrCon (unsubstFreshArgs x c r as lt p)

-- | 'unsubstFreshTm' on a list of terms.
unsubstFreshTms ::
    forall {k :: Nat} {tag :: Type}.
    foreach (x :: Nat) ->
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (ts :: [Tm k tag]) ->
    LTNat x c ->
    FreshTms k tag x (substTms c r ts) ->
    FreshTms k tag x ts
unsubstFreshTms _ _ _ [] _ FrTmsNil = FrTmsNil
unsubstFreshTms x c r (t : ts) lt (FrTmsCons p q) =
    FrTmsCons (unsubstFreshTm x c r t lt p) (unsubstFreshTms x c r ts lt q)

unsubstFreshArg ::
    forall {k :: Nat} {tag :: Type}.
    foreach (x :: Nat) ->
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (a :: Arg k tag) ->
    LTNat x c ->
    FreshArg k tag x (substArg c r a) ->
    FreshArg k tag x a
unsubstFreshArg x c r (AOne t) lt (FrOne p) = FrOne (unsubstFreshTm x c r t lt p)
unsubstFreshArg x c r (AMany ts) lt (FrMany p) = FrMany (unsubstFreshTms x c r ts lt p)
unsubstFreshArg x c r (AUnder a) lt (FrUnder p) =
    FrUnder (unsubstFreshArg (Succ x) (Succ c) (shiftRepl Zero r) a (LESucc lt) p)

unsubstFreshArgs ::
    forall {k :: Nat} {tag :: Type}.
    foreach (x :: Nat) ->
    foreach (c :: Nat) ->
    foreach (r :: Repl k tag) ->
    foreach (as :: [Arg k tag]) ->
    LTNat x c ->
    FreshArgs k tag x (substArgs c r as) ->
    FreshArgs k tag x as
unsubstFreshArgs _ _ _ [] _ FrArgsNil = FrArgsNil
unsubstFreshArgs x c r (a : as) lt (FrArgsCons p q) =
    FrArgsCons (unsubstFreshArg x c r a lt p) (unsubstFreshArgs x c r as lt q)
