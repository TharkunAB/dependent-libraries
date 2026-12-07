{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}

{- | Well-founded relations via the accessibility predicate t'Acc', strong
(course-of-values) induction and recursion on 'Nat' and arbitrary well-founded
relations, lexicographic products, and single, lexicographic, and sum measure
pullbacks.
-}
module Data.Relation.WellFounded.Dependent (
    -- * Accessibility and well-foundedness
    Acc (..),
    WellFounded,
    accStep,
    accInd,
    strongInd,
    accRec,
    strongRec,

    -- * Natural number well-foundedness
    wfNat,
    strongIndNat,

    -- * Inverse image and single-measure pullbacks
    InvImage (..),
    invImageAcc,
    invImageWf,
    measureWf,
    measureInd,
    measureRec,

    -- * Lexicographic products and two-measure recursion
    LexPair (..),
    lexAcc,
    lexWf,
    LexMeasure2 (..),
    measureLex2Wf,
    measureLex2Ind,
    measureLex2Rec,

    -- * Composite sum-measure pullbacks
    SumMeasure,
    measureSumWf,
    measureSumInd,
    measureSumRec,
) where

import Data.Decision (absurd)
import Data.Kind (Type)
import Data.Nat.Dependent (LE (..), LTNat, Nat (..), plus (..))
import Data.Nat.Order.Dependent (leRefl, ltLeTrans, ltSuccToLe, notLtZero)
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent (Inspect (..), Matchability, U, (:~:) (Refl))
import Prelude ()

{- Note [Well-founded recursion via accessibility]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An element @x@ is accessible under a relation @r@ (witnessed by @Acc r x@) when
every @r@-predecessor @y@ of @x@ is itself accessible. Because every inductive
inhabitant of t'Acc' is a finite well-founded tree, structural recursion on
@Acc r x@ terminates on every well-founded relation without extra fuel
parameters.

t'Acc', 'InvImage', and 'LexPair' are matchability-polymorphic in their
relations so they work uniformly for inductive relations (such as 'LE',
'InvImage', and 'LexPair') and type-synonym relations (such as 'LTNat').

For 'Nat', 'wfNat' builds @Acc LTNat n@ by structural recursion on an upper
bound @n@ maintaining @LE m n@. Pullbacks along a single measure @f :: a %m -> Nat@
reuse 'wfNat' through 'InvImage' and 'invImageAcc'.

For lexicographic products, 'LexLeft' retains the new second component @y1@ so
'lexAcc' can evaluate @wf2 y1@ at runtime. 'lexAcc' factors the inner recursion
on @Acc r2 y@ into 'lexAccGo', which takes the left-step continuation as a
parameter. That keeps 'lexAccGo' and 'lexAcc' independently self-recursive on
one t'Acc' argument each, so GHC proves both total without mutual recursion.

'LexMeasure2' omits the retained second measure from 'LexMeasureL' because
'measureLex2Ind' and 'measureLex2Rec' already have the retained recursive
argument @y@ and evaluate @evalG y@ internally before constructing 'LexLeft'.
-}

-- | Accessibility predicate: @x@ is accessible under @r@ if every @r@-predecessor @y@ is accessible.
type Acc ::
    forall {a} {m :: Matchability}.
    (a %m -> a %m -> Type) ->
    a ->
    Type
data Acc r x where
    Acc ::
        forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} {x :: a}.
        (forall {y :: a}. r y x -> Acc r y) ->
        Acc r x

-- | Well-foundedness of @r@: every retained element @x@ is accessible under @r@.
type WellFounded ::
    forall a {m :: Matchability}.
    (a %m -> a %m -> Type) ->
    Type
type WellFounded @a r =
    foreach (x :: a) -> Acc r x

-- | Project accessibility of an @r@-predecessor @y@ from @Acc r x@.
{-# TOTAL accStep #-}
accStep ::
    forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} {x :: a} {y :: a}.
    Acc r x ->
    r y x ->
    Acc r y
accStep (Acc prev) yx = prev yx

{- | Well-founded induction driven by an explicit accessibility witness @Acc r x@.
See Note [Well-founded recursion via accessibility].
-}
{-# TOTAL accInd #-}
accInd ::
    forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} (p :: a %U -> Type).
    (foreach (x :: a) -> (foreach (y :: a) -> r y x -> p y) -> p x) ->
    foreach (x :: a) ->
    Acc r x ->
    p x
accInd step x (Acc prev) = step x (\y yx -> accInd @p step y (prev yx))

-- | Well-founded (strong) induction over any well-founded relation @r@.
{-# TOTAL strongInd #-}
strongInd ::
    forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} (p :: a %U -> Type).
    WellFounded r ->
    (foreach (x :: a) -> (foreach (y :: a) -> r y x -> p y) -> p x) ->
    foreach (x :: a) ->
    p x
strongInd wf step x = accInd @p step x (wf x)

-- | Non-dependent well-founded recursion driven by an accessibility witness @Acc r x@.
{-# TOTAL accRec #-}
accRec ::
    forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} {res :: Type}.
    (foreach (x :: a) -> (foreach (y :: a) -> r y x -> res) -> res) ->
    foreach (x :: a) ->
    Acc r x ->
    res
accRec step x (Acc prev) = step x (\y yx -> accRec step y (prev yx))

-- | Non-dependent well-founded recursion over any well-founded relation @r@.
{-# TOTAL strongRec #-}
strongRec ::
    forall {a} {m :: Matchability} {r :: a %m -> a %m -> Type} {res :: Type}.
    WellFounded r ->
    (foreach (x :: a) -> (foreach (y :: a) -> r y x -> res) -> res) ->
    foreach (x :: a) ->
    res
strongRec wf step x = accRec step x (wf x)

{-# TOTAL wfNatGo #-}
wfNatGo :: foreach (n :: Nat) -> forall {m :: Nat}. LE m n -> Acc LTNat m
wfNatGo Zero LEZero = Acc (\lt -> absurd (notLtZero lt))
wfNatGo (Succ n) le = Acc (\lt -> wfNatGo n (ltSuccToLe (ltLeTrans lt le)))

-- | The strict order 'LTNat' on 'Nat' is well-founded.
{-# TOTAL wfNat #-}
wfNat :: WellFounded LTNat
wfNat n = wfNatGo n (leRefl n)

-- | Strong (course-of-values) induction on 'Nat'.
{-# TOTAL strongIndNat #-}
strongIndNat ::
    forall (p :: Nat %U -> Type).
    (foreach (n :: Nat) -> (foreach (m :: Nat) -> LTNat m n -> p m) -> p n) ->
    foreach (n :: Nat) ->
    p n
strongIndNat step n = strongInd @p wfNat step n

-- | Inverse image of relation @r@ along @f@: @InvImage r f x y@ holds when @r (f x) (f y)@.
type InvImage ::
    forall {a} {b} {mr :: Matchability} {mf :: Matchability}.
    (b %mr -> b %mr -> Type) ->
    (a %mf -> b) ->
    a ->
    a ->
    Type
newtype InvImage r f x y
    = MkInvImage (r (f x) (f y))

-- | Pull back accessibility of @f x@ under @r@ to accessibility of @x@ under @InvImage r f@.
{-# TOTAL invImageAcc #-}
invImageAcc ::
    forall {a} {b} {mr :: Matchability} {mf :: Matchability} {r :: b %mr -> b %mr -> Type} (f :: a %mf -> b) {x :: a}.
    Acc r (f x) ->
    Acc (InvImage r f) x
invImageAcc (Acc prev) = Acc (\(MkInvImage yx) -> invImageAcc @f (prev yx))

-- | Pull back well-foundedness of @r@ along @f@ using an indexed runtime evaluator for @f@.
{-# TOTAL invImageWf #-}
invImageWf ::
    forall {a} {b} {mr :: Matchability} {mf :: Matchability} {r :: b %mr -> b %mr -> Type} (f :: a %mf -> b).
    (foreach (x :: a) -> Inspect (f x)) ->
    WellFounded r ->
    WellFounded (InvImage r f)
invImageWf evalF wfR x = case evalF x of
    Reveal fx Refl -> invImageAcc @f (wfR fx)

-- | Every 'Nat'-valued measure @f@ with an indexed evaluator induces a well-founded relation.
{-# TOTAL measureWf #-}
measureWf ::
    forall {a} {mf :: Matchability} (f :: a %mf -> Nat).
    (foreach (x :: a) -> Inspect (f x)) ->
    WellFounded (InvImage LTNat f)
measureWf evalF = invImageWf @f evalF wfNat

-- | Well-founded induction over a 'Nat'-valued measure @f@.
{-# TOTAL measureInd #-}
measureInd ::
    forall {a} {mf :: Matchability} (f :: a %mf -> Nat) (p :: a %U -> Type).
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> (foreach (y :: a) -> LTNat (f y) (f x) -> p y) -> p x) ->
    foreach (x :: a) ->
    p x
measureInd evalF step =
    strongInd @p (measureWf @f evalF) (\x ih -> step x (\y lt -> ih y (MkInvImage lt)))

-- | Non-dependent well-founded recursion over a 'Nat'-valued measure @f@.
{-# TOTAL measureRec #-}
measureRec ::
    forall {a} {mf :: Matchability} (f :: a %mf -> Nat) {res :: Type}.
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> (foreach (y :: a) -> LTNat (f y) (f x) -> res) -> res) ->
    foreach (x :: a) ->
    res
measureRec evalF step =
    strongRec (measureWf @f evalF) (\x ih -> step x (\y lt -> ih y (MkInvImage lt)))

{- | Lexicographic product of relations @r1@ on @a@ and @r2@ on @b@.
'LexLeft' retains the new second component @y1@ so 'lexAcc' can rebuild
accessibility on @r2@. See Note [Well-founded recursion via accessibility].
-}
type LexPair ::
    forall {a} {b} (m1 :: Matchability) (m2 :: Matchability).
    (a %m1 -> a %m1 -> Type) ->
    (b %m2 -> b %m2 -> Type) ->
    (a, b) ->
    (a, b) ->
    Type
data LexPair r1 r2 p q where
    LexLeft ::
        forall
            {a}
            {b}
            {m1 :: Matchability}
            {m2 :: Matchability}
            {r1 :: a %m1 -> a %m1 -> Type}
            {r2 :: b %m2 -> b %m2 -> Type}
            {x1 :: a}
            {x2 :: a}
            {y2 :: b}
            {p :: (a, b)}.
        foreach (y1 :: b) ->
        (p ~ '(x1, y1)) =>
        r1 x1 x2 ->
        LexPair @m1 @m2 r1 r2 p '(x2, y2)
    LexRight ::
        forall
            {a}
            {b}
            {m1 :: Matchability}
            {m2 :: Matchability}
            {r1 :: a %m1 -> a %m1 -> Type}
            {r2 :: b %m2 -> b %m2 -> Type}
            {x :: a}
            {y1 :: b}
            {y2 :: b}.
        r2 y1 y2 ->
        LexPair @m1 @m2 r1 r2 '(x, y1) '(x, y2)

{-# TOTAL lexAccGo #-}
lexAccGo ::
    forall
        {a}
        {b}
        {m1 :: Matchability}
        {m2 :: Matchability}
        {r1 :: a %m1 -> a %m1 -> Type}
        {r2 :: b %m2 -> b %m2 -> Type}
        {x :: a}
        {y :: b}.
    (forall {x1 :: a}. r1 x1 x -> forall {y1 :: b}. Acc r2 y1 -> Acc (LexPair r1 r2) '(x1, y1)) ->
    WellFounded r2 ->
    Acc r2 y ->
    Acc (LexPair r1 r2) '(x, y)
lexAccGo onLeft wf2 (Acc prevY) =
    Acc
        ( \step -> case step of
            LexLeft y1 x1x -> onLeft x1x (wf2 y1)
            LexRight y1y -> lexAccGo onLeft wf2 (prevY y1y)
        )

{- | Build lexicographic accessibility of @(x, y)@ from accessibility of @x@
under @r1@, accessibility of @y@ under @r2@, and well-foundedness of @r2@.
See Note [Well-founded recursion via accessibility].
-}
{-# TOTAL lexAcc #-}
lexAcc ::
    forall
        {a}
        {b}
        {m1 :: Matchability}
        {m2 :: Matchability}
        {r1 :: a %m1 -> a %m1 -> Type}
        {r2 :: b %m2 -> b %m2 -> Type}
        {x :: a}
        {y :: b}.
    WellFounded r2 ->
    Acc r1 x ->
    Acc r2 y ->
    Acc (LexPair r1 r2) '(x, y)
lexAcc wf2 (Acc prevX) accY =
    lexAccGo (\x1x accY1 -> lexAcc wf2 (prevX x1x) accY1) wf2 accY

-- | The lexicographic product of two well-founded relations is well-founded.
{-# TOTAL lexWf #-}
lexWf ::
    forall
        {a}
        {b}
        {m1 :: Matchability}
        {m2 :: Matchability}
        {r1 :: a %m1 -> a %m1 -> Type}
        {r2 :: b %m2 -> b %m2 -> Type}.
    WellFounded r1 ->
    WellFounded r2 ->
    WellFounded (LexPair r1 r2)
lexWf wf1 wf2 (x, y) = lexAcc wf2 (wf1 x) (wf2 y)

{- | Lexicographic order on @a@ induced by two 'Nat' measures @f@ and @g@.
Either @f y < f x@ ('LexMeasureL'), or @f y :~: f x@ and @g y < g x@
('LexMeasureR').
-}
type LexMeasure2 ::
    forall {a} {mf :: Matchability} {mg :: Matchability}.
    (a %mf -> Nat) ->
    (a %mg -> Nat) ->
    a ->
    a ->
    Type
data LexMeasure2 f g y x where
    LexMeasureL ::
        forall
            {a}
            {mf :: Matchability}
            {mg :: Matchability}
            {f :: a %mf -> Nat}
            {g :: a %mg -> Nat}
            {y :: a}
            {x :: a}.
        LTNat (f y) (f x) ->
        LexMeasure2 f g y x
    LexMeasureR ::
        forall
            {a}
            {mf :: Matchability}
            {mg :: Matchability}
            {f :: a %mf -> Nat}
            {g :: a %mg -> Nat}
            {y :: a}
            {x :: a}.
        f y :~: f x ->
        LTNat (g y) (g x) ->
        LexMeasure2 f g y x

-- | Every pair-valued 'Nat' measure induces a well-founded lexicographic relation.
{-# TOTAL measureLex2Wf #-}
measureLex2Wf ::
    forall {a} {mf :: Matchability} (fg :: a %mf -> (Nat, Nat)).
    (foreach (x :: a) -> Inspect (fg x)) ->
    WellFounded (InvImage (LexPair LTNat LTNat) fg)
measureLex2Wf evalFG = invImageWf @fg evalFG (lexWf wfNat wfNat)

{-# TOTAL lexRightEq #-}
lexRightEq ::
    forall
        {a}
        {b}
        {m1 :: Matchability}
        {m2 :: Matchability}
        {r1 :: a %m1 -> a %m1 -> Type}
        {r2 :: b %m2 -> b %m2 -> Type}
        {x1 :: a}
        {x2 :: a}
        {y1 :: b}
        {y2 :: b}.
    x1 :~: x2 ->
    r2 y1 y2 ->
    LexPair @m1 @m2 r1 r2 '(x1, y1) '(x2, y2)
lexRightEq Refl = LexRight

{-# TOTAL measureLex2IndGo #-}
measureLex2IndGo ::
    forall
        {a}
        {mf :: Matchability}
        {mg :: Matchability}
        (f :: a %mf -> Nat)
        (g :: a %mg -> Nat)
        (p :: a %U -> Type).
    (foreach (x :: a) -> Inspect (g x)) ->
    ( foreach (x :: a) ->
      (foreach (y :: a) -> LexMeasure2 f g y x -> p y) ->
      p x
    ) ->
    foreach (x :: a) ->
    Acc (LexPair LTNat LTNat) '(f x, g x) ->
    p x
measureLex2IndGo evalG step x (Acc prev) =
    step
        x
        ( \y ord -> case ord of
            LexMeasureL ltF ->
                case evalG y of
                    Reveal gy Refl ->
                        measureLex2IndGo @f @g @p evalG step y (prev (LexLeft gy ltF))
            LexMeasureR eq ltG ->
                measureLex2IndGo @f @g @p evalG step y (prev (lexRightEq eq ltG))
        )

-- | Well-founded induction over two 'Nat' measures ordered lexicographically.
{-# TOTAL measureLex2Ind #-}
measureLex2Ind ::
    forall
        {a}
        {mf :: Matchability}
        {mg :: Matchability}
        (f :: a %mf -> Nat)
        (g :: a %mg -> Nat)
        (p :: a %U -> Type).
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> Inspect (g x)) ->
    ( foreach (x :: a) ->
      (foreach (y :: a) -> LexMeasure2 f g y x -> p y) ->
      p x
    ) ->
    foreach (x :: a) ->
    p x
measureLex2Ind evalF evalG step x =
    case evalF x of
        Reveal fx Refl ->
            case evalG x of
                Reveal gx Refl ->
                    measureLex2IndGo @f @g @p evalG step x (lexAcc wfNat (wfNat fx) (wfNat gx))

{-# TOTAL measureLex2RecGo #-}
measureLex2RecGo ::
    forall
        {a}
        {mf :: Matchability}
        {mg :: Matchability}
        (f :: a %mf -> Nat)
        (g :: a %mg -> Nat)
        {res :: Type}.
    (foreach (x :: a) -> Inspect (g x)) ->
    ( foreach (x :: a) ->
      (foreach (y :: a) -> LexMeasure2 f g y x -> res) ->
      res
    ) ->
    foreach (x :: a) ->
    Acc (LexPair LTNat LTNat) '(f x, g x) ->
    res
measureLex2RecGo evalG step x (Acc prev) =
    step
        x
        ( \y ord -> case ord of
            LexMeasureL ltF ->
                case evalG y of
                    Reveal gy Refl ->
                        measureLex2RecGo @f @g evalG step y (prev (LexLeft gy ltF))
            LexMeasureR eq ltG ->
                measureLex2RecGo @f @g evalG step y (prev (lexRightEq eq ltG))
        )

-- | Non-dependent well-founded recursion over two 'Nat' measures ordered lexicographically.
{-# TOTAL measureLex2Rec #-}
measureLex2Rec ::
    forall
        {a}
        {mf :: Matchability}
        {mg :: Matchability}
        (f :: a %mf -> Nat)
        (g :: a %mg -> Nat)
        {res :: Type}.
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> Inspect (g x)) ->
    ( foreach (x :: a) ->
      (foreach (y :: a) -> LexMeasure2 f g y x -> res) ->
      res
    ) ->
    foreach (x :: a) ->
    res
measureLex2Rec evalF evalG step x =
    case evalF x of
        Reveal fx Refl ->
            case evalG x of
                Reveal gx Refl ->
                    measureLex2RecGo @f @g evalG step x (lexAcc wfNat (wfNat fx) (wfNat gx))

-- | Composite 'Nat' measure summing two measures @f@ and @g@.
type SumMeasure ::
    forall {a} (mf :: Matchability) (mg :: Matchability).
    (a %mf -> Nat) ->
    (a %mg -> Nat) ->
    a %U ->
    Nat
type SumMeasure @mf @mg f g = \x -> plus (f x) (g x)

-- | Every pair of 'Nat' measures induces a well-founded sum-measure relation.
{-# TOTAL measureSumWf #-}
measureSumWf ::
    forall
        {a}
        {mf :: Matchability}
        {mg :: Matchability}
        (f :: a %mf -> Nat)
        (g :: a %mg -> Nat).
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> Inspect (g x)) ->
    WellFounded (InvImage LTNat (SumMeasure @mf @mg f g))
measureSumWf evalF evalG =
    measureWf @(SumMeasure @mf @mg f g)
        ( \x -> case evalF x of
            Reveal fx Refl -> case evalG x of
                Reveal gx Refl -> Reveal (plus fx gx) Refl
        )

-- | Well-founded induction over the sum @plus (f x) (g x)@ of two 'Nat' measures.
{-# TOTAL measureSumInd #-}
measureSumInd ::
    forall
        {a}
        {mf :: Matchability}
        {mg :: Matchability}
        (f :: a %mf -> Nat)
        (g :: a %mg -> Nat)
        (p :: a %U -> Type).
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> Inspect (g x)) ->
    ( foreach (x :: a) ->
      (foreach (y :: a) -> LTNat (plus (f y) (g y)) (plus (f x) (g x)) -> p y) ->
      p x
    ) ->
    foreach (x :: a) ->
    p x
measureSumInd evalF evalG step =
    strongInd @p
        (measureSumWf @f @g evalF evalG)
        (\x ih -> step x (\y lt -> ih y (MkInvImage lt)))

-- | Non-dependent well-founded recursion over the sum @plus (f x) (g x)@ of two 'Nat' measures.
{-# TOTAL measureSumRec #-}
measureSumRec ::
    forall
        {a}
        {mf :: Matchability}
        {mg :: Matchability}
        (f :: a %mf -> Nat)
        (g :: a %mg -> Nat)
        {res :: Type}.
    (foreach (x :: a) -> Inspect (f x)) ->
    (foreach (x :: a) -> Inspect (g x)) ->
    ( foreach (x :: a) ->
      (foreach (y :: a) -> LTNat (plus (f y) (g y)) (plus (f x) (g x)) -> res) ->
      res
    ) ->
    foreach (x :: a) ->
    res
measureSumRec evalF evalG step =
    strongRec
        (measureSumWf @f @g evalF evalG)
        (\x ih -> step x (\y lt -> ih y (MkInvImage lt)))
