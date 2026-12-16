{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Sub-PER factoring and pullback predicate proofs for @Set[P]@.
-}
module Data.Category.Tripos.LCCC.Subobject.Dependent (
    triSubFactorMor,
    triSubLiftCod,
    AwBToAbRel (..),
    awBToAbSetFun,
    AwBToWbRel (..),
    awBToWbSetFun,
    triPbDiagEquiv,
    triPbP1Char,
) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.Topos.Dependent
import Data.Kind (Type)
import Data.Type.Equality.Dependent ((:~:) (Refl))

-- ---------------------------------------------------------------------------
-- 1. Sub-PER factoring and pullback diagonal helpers
-- ---------------------------------------------------------------------------

-- | Factor a morphism @g : W -> X@ through a sub-PER @Sub(X, dom)@ whenever @g(w, x) |- dom(x)@.
triSubFactorMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {dom :: TPred prop x}
        {dom1 :: TPred prop (TriPair x x)}
        {eqSub :: TPred prop (TriPair x x)}
        {relG :: TPred prop (TriPair w x)}
        {domG :: TPred prop (TriPair w x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriSubObjSpec prop meetR reidxR x okX eqX dom dom1 eqSub ->
    TriObj prop ent meetR reidxR x okX eqSub ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relG ->
    reidxR (TriPair w x) x (PairOk w x okW okX) okX (SndRel w x) dom domG ->
    ent (TriPair w x) (PairOk w x okW okX) relG domG ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqSub relG
triSubFactorMor tp (MkTriSubObjSpec rDom1 mrSub) objSub morG rDomG entDom =
    let hpWX = trFiber tp @(TriPair w x) @(PairOk w x okW okX)
        hpWXX = trFiber tp @(TriTriple w x x) @(TripleOk w x x okW okX okX)
        dsWX = diagSndSetFun @w @x @okW @okX
        fstXX = fstSetFun @x @x @okX @okX
        sndWX = sndSetFun @w @x @okW @okX
        p12 = proj12SetFun @w @x @x @okW @okX @okX
        p23 = proj23SetFun @w @x @x @okW @okX @okX
     in MkTriMor
            { tmDom = tmDom morG
            , tmCod = objSub
            , tmStrictL = tmStrictL morG
            , tmStrictR = \rDsSub ->
                case (trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @eqX dsWX, trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @dom1 dsWX) of
                    (MkSomeTriposPred @dsX rDsX, MkSomeTriposPred @dsD rDsD) ->
                        case hpMeet hpWX (allOk @dsX) (allOk @dsD) of
                            MkSomeMeet _ mrDs _ ->
                                let toDsX = tmStrictR morG rDsX
                                    toDsD = hpTrans hpWX entDom (preFwd (triReidxCompExt tp dsWX fstXX sndWX (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkFstRel) (\_ (MkTriCompRel MkDiagSndRel MkFstRel) -> MkSndRel)) rDom1 rDsD rDomG))
                                 in hpTrans hpWX (triMeetIntro tp mrDs toDsX toDsD) (preBwd (triReidxMeetEq tp dsWX mrSub rDsX rDsD rDsSub mrDs))
            , tmExtL = tmExtL morG
            , tmExtR = \rG12 rSub23 rG13 mr1 ->
                case trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23 of
                    MkSomeTriposPred @x23 rX23 ->
                        case hpMeet hpWXX (allOk @_) (allOk @x23) of
                            MkSomeMeet _ mr2 _ ->
                                hpTrans hpWXX (triMeetIntro tp mr2 (triMeetL tp mr1) (hpTrans hpWXX (triMeetR tp mr1) (trReidxMono tp p23 rSub23 rX23 (triMeetL tp mrSub)))) (tmExtR morG rG12 rX23 rG13 mr2)
            , tmSingleVal = \rG12 rG13 rSub23 mr1 ->
                case (trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqX p23, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @dom1 p23, trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @domG p12) of
                    (MkSomeTriposPred @x23 rX23, MkSomeTriposPred @d23 rD23, MkSomeTriposPred rG12D) ->
                        case hpMeet hpWXX (allOk @x23) (allOk @d23) of
                            MkSomeMeet _ mr23 _ ->
                                let toX23 = tmSingleVal morG rG12 rG13 rX23 mr1
                                    toD23 = hpTrans hpWXX (triMeetL tp mr1) (hpTrans hpWXX (trReidxMono tp p12 rG12 rG12D entDom) (preFwd (triReidxSquare tp p12 sndWX p23 fstXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rDomG rG12D rDom1 rD23)))
                                 in hpTrans hpWXX (triMeetIntro tp mr23 toX23 toD23) (preBwd (triReidxMeetEq tp p23 mrSub rX23 rD23 rSub23 mr23))
            , tmTotal = tmTotal morG
            }

-- | View any morphism @k : W -> Sub(X, dom)@ directly as a morphism @W -> X@ with the same relation.
triSubLiftCod ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {dom :: TPred prop x}
        {dom1 :: TPred prop (TriPair x x)}
        {eqSub :: TPred prop (TriPair x x)}
        {relK :: TPred prop (TriPair w x)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriSubObjSpec prop meetR reidxR x okX eqX dom dom1 eqSub ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqSub relK ->
    TriMor prop ent meetR reidxR exR w okW eqW x okX eqX relK
triSubLiftCod tp objX (MkTriSubObjSpec rDom1 mrSub) morK =
    let hpWX = trFiber tp @(TriPair w x) @(PairOk w x okW okX)
        hpWXX = trFiber tp @(TriTriple w x x) @(TripleOk w x x okW okX okX)
        dsWX = diagSndSetFun @w @x @okW @okX
        fstXX = fstSetFun @x @x @okX @okX
        sndWX = sndSetFun @w @x @okW @okX
        p12 = proj12SetFun @w @x @x @okW @okX @okX
        p23 = proj23SetFun @w @x @x @okW @okX @okX
     in MkTriMor
            { tmDom = tmDom morK
            , tmCod = objX
            , tmStrictL = tmStrictL morK
            , tmStrictR = \rDsX ->
                case trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @eqSub dsWX of
                    MkSomeTriposPred rDsSub ->
                        hpTrans hpWX (tmStrictR morK rDsSub) (trReidxMono tp dsWX rDsSub rDsX (triMeetL tp mrSub))
            , tmExtL = tmExtL morK
            , tmExtR = \rK12 rX23 rK13 mr1 ->
                case (trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @eqSub dsWX, trReidxTot tp @(TriPair w x) @(TriPair x x) @(PairOk w x okW okX) @(PairOk x x okX okX) @(DiagSndRel w x) @dom1 dsWX, trReidxTot tp @(TriPair w x) @x @(PairOk w x okW okX) @okX @(SndRel w x) @dom sndWX, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @dom1 p23, trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqSub p23) of
                    (MkSomeTriposPred rDsSub, MkSomeTriposPred rDsD, MkSomeTriposPred @sndD rSndD, MkSomeTriposPred @d23 rD23, MkSomeTriposPred @sub23 rSub23) ->
                        case (trReidxTot tp @(TriTriple w x x) @(TriPair w x) @(TripleOk w x x okW okX okX) @(PairOk w x okW okX) @(Proj12Rel w x x) @sndD p12, hpMeet hpWXX (allOk @_) (allOk @d23), hpMeet hpWXX (allOk @_) (allOk @sub23)) of
                            (MkSomeTriposPred rP12SndD, MkSomeMeet _ mrXD _, MkSomeMeet _ mrKSub _) ->
                                let kToSndD = hpTrans hpWX (tmStrictR morK rDsSub) (hpTrans hpWX (trReidxMono tp dsWX rDsSub rDsD (triMeetR tp mrSub)) (preBwd (triReidxCompExt tp dsWX fstXX sndWX (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkFstRel) (\_ (MkTriCompRel MkDiagSndRel MkFstRel) -> MkSndRel)) rDom1 rDsD rSndD)))
                                    toD23 = hpTrans hpWXX (triMeetL tp mr1) (hpTrans hpWXX (trReidxMono tp p12 rK12 rP12SndD kToSndD) (preFwd (triReidxSquare tp p12 sndWX p23 fstXX (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkFstRel) (\_ (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rSndD rP12SndD rDom1 rD23)))
                                    toSub23 = hpTrans hpWXX (triMeetIntro tp mrXD (triMeetR tp mr1) toD23) (preBwd (triReidxMeetEq tp p23 mrSub rX23 rD23 rSub23 mrXD))
                                 in hpTrans hpWXX (triMeetIntro tp mrKSub (triMeetL tp mr1) toSub23) (tmExtR morK rK12 rSub23 rK13 mrKSub)
            , tmSingleVal = \rK12 rK13 rX23 mr1 ->
                case trReidxTot tp @(TriTriple w x x) @(TriPair x x) @(TripleOk w x x okW okX okX) @(PairOk x x okX okX) @(Proj23Rel w x x) @eqSub p23 of
                    MkSomeTriposPred rSub23 ->
                        hpTrans hpWXX (tmSingleVal morK rK12 rK13 rSub23 mr1) (trReidxMono tp p23 rSub23 rX23 (triMeetL tp mrSub))
            , tmTotal = tmTotal morK
            }

-- | Auxiliary relation @((a, w), b) |-> (a, b)@.
data AwBToAbRel (a :: Type) (w :: Type) (b :: Type) (t :: TriPair (TriPair a w) b) (p :: TriPair a b) where
    MkAwBToAbRel :: forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {z :: b}. AwBToAbRel a w b (MkTriPair (MkTriPair u v) z) (MkTriPair u z)

-- | 'SetFun' for 'AwBToAbRel'.
awBToAbSetFun ::
    forall (a :: Type) (w :: Type) (b :: Type) (okA :: a -> Type) (okW :: w -> Type) (okB :: b -> Type).
    SetFun (TriPair (TriPair a w) b) (TriPair a b) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (PairOk a b okA okB) (AwBToAbRel a w b)
awBToAbSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk (MkPairOk oa _) ob) -> MkSomeRelOut (MkPairOk oa ob) MkAwBToAbRel
        , sfFun = \_ MkAwBToAbRel MkAwBToAbRel -> Refl
        , sfCodOk = \(MkPairOk (MkPairOk oa _) ob) MkAwBToAbRel -> MkPairOk oa ob
        }

-- | Auxiliary relation @((a, w), b) |-> (w, b)@.
data AwBToWbRel (a :: Type) (w :: Type) (b :: Type) (t :: TriPair (TriPair a w) b) (p :: TriPair w b) where
    MkAwBToWbRel :: forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {z :: b}. AwBToWbRel a w b (MkTriPair (MkTriPair u v) z) (MkTriPair v z)

-- | 'SetFun' for 'AwBToWbRel'.
awBToWbSetFun ::
    forall (a :: Type) (w :: Type) (b :: Type) (okA :: a -> Type) (okW :: w -> Type) (okB :: b -> Type).
    SetFun (TriPair (TriPair a w) b) (TriPair w b) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (PairOk w b okW okB) (AwBToWbRel a w b)
awBToWbSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk (MkPairOk _ ow) ob) -> MkSomeRelOut (MkPairOk ow ob) MkAwBToWbRel
        , sfFun = \_ MkAwBToWbRel MkAwBToWbRel -> Refl
        , sfCodOk = \(MkPairOk (MkPairOk _ ow) ob) MkAwBToWbRel -> MkPairOk ow ob
        }

-- | Auxiliary relation @((a, w), b) |-> ((a, w), a)@.
data AwBToAwaRel (a :: Type) (w :: Type) (b :: Type) (t :: TriPair (TriPair a w) b) (p :: TriPair (TriPair a w) a) where
    MkAwBToAwaRel :: forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {z :: b}. AwBToAwaRel a w b (MkTriPair (MkTriPair u v) z) (MkTriPair (MkTriPair u v) u)

-- | 'SetFun' for 'AwBToAwaRel'.
awBToAwaSetFun ::
    forall (a :: Type) (w :: Type) (b :: Type) (okA :: a -> Type) (okW :: w -> Type) (okB :: b -> Type).
    SetFun (TriPair (TriPair a w) b) (TriPair (TriPair a w) a) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (PairOk (TriPair a w) a (PairOk a w okA okW) okA) (AwBToAwaRel a w b)
awBToAwaSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk (MkPairOk oa ow) _) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) oa) MkAwBToAwaRel
        , sfFun = \_ MkAwBToAwaRel MkAwBToAwaRel -> Refl
        , sfCodOk = \(MkPairOk (MkPairOk oa ow) _) MkAwBToAwaRel -> MkPairOk (MkPairOk oa ow) oa
        }

-- | Auxiliary relation @((a, w), b) |-> ((a, w), w)@.
data AwBToAwwRel (a :: Type) (w :: Type) (b :: Type) (t :: TriPair (TriPair a w) b) (p :: TriPair (TriPair a w) w) where
    MkAwBToAwwRel :: forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {z :: b}. AwBToAwwRel a w b (MkTriPair (MkTriPair u v) z) (MkTriPair (MkTriPair u v) v)

-- | 'SetFun' for 'AwBToAwwRel'.
awBToAwwSetFun ::
    forall (a :: Type) (w :: Type) (b :: Type) (okA :: a -> Type) (okW :: w -> Type) (okB :: b -> Type).
    SetFun (TriPair (TriPair a w) b) (TriPair (TriPair a w) w) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (PairOk (TriPair a w) w (PairOk a w okA okW) okW) (AwBToAwwRel a w b)
awBToAwwSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk (MkPairOk oa ow) _) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) ow) MkAwBToAwwRel
        , sfFun = \_ MkAwBToAwwRel MkAwBToAwwRel -> Refl
        , sfCodOk = \(MkPairOk (MkPairOk oa ow) _) MkAwBToAwwRel -> MkPairOk (MkPairOk oa ow) ow
        }

-- | Auxiliary relation @((a, w), b) |-> ((a, w), a, b)@.
data AwBToFstTripRel (a :: Type) (w :: Type) (b :: Type) (t :: TriPair (TriPair a w) b) (q :: TriTriple (TriPair a w) a b) where
    MkAwBToFstTripRel ::
        forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {z :: b}.
        AwBToFstTripRel a w b (MkTriPair (MkTriPair u v) z) (MkTriTriple (MkTriPair u v) u z)

-- | 'SetFun' for 'AwBToFstTripRel'.
awBToFstTripSetFun ::
    forall (a :: Type) (w :: Type) (b :: Type) (okA :: a -> Type) (okW :: w -> Type) (okB :: b -> Type).
    SetFun (TriPair (TriPair a w) b) (TriTriple (TriPair a w) a b) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) (AwBToFstTripRel a w b)
awBToFstTripSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk (MkPairOk oa ow) ob) -> MkSomeRelOut (MkTripleOk (MkPairOk oa ow) oa ob) MkAwBToFstTripRel
        , sfFun = \_ MkAwBToFstTripRel MkAwBToFstTripRel -> Refl
        , sfCodOk = \(MkPairOk (MkPairOk oa ow) ob) MkAwBToFstTripRel -> MkTripleOk (MkPairOk oa ow) oa ob
        }

-- | Auxiliary relation @((a, w), b) |-> ((a, w), w, b)@.
data AwBToSndTripRel (a :: Type) (w :: Type) (b :: Type) (t :: TriPair (TriPair a w) b) (q :: TriTriple (TriPair a w) w b) where
    MkAwBToSndTripRel ::
        forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {z :: b}.
        AwBToSndTripRel a w b (MkTriPair (MkTriPair u v) z) (MkTriTriple (MkTriPair u v) v z)

-- | 'SetFun' for 'AwBToSndTripRel'.
awBToSndTripSetFun ::
    forall (a :: Type) (w :: Type) (b :: Type) (okA :: a -> Type) (okW :: w -> Type) (okB :: b -> Type).
    SetFun (TriPair (TriPair a w) b) (TriTriple (TriPair a w) w b) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) (AwBToSndTripRel a w b)
awBToSndTripSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk (MkPairOk oa ow) ob) -> MkSomeRelOut (MkTripleOk (MkPairOk oa ow) ow ob) MkAwBToSndTripRel
        , sfFun = \_ MkAwBToSndTripRel MkAwBToSndTripRel -> Refl
        , sfCodOk = \(MkPairOk (MkPairOk oa ow) ob) MkAwBToSndTripRel -> MkTripleOk (MkPairOk oa ow) ow ob
        }

-- | Auxiliary relation @((a, w), a', b) |-> (a, a', b)@.
data PbFstTripToAABRel (a :: Type) (w :: Type) (b :: Type) (t :: TriTriple (TriPair a w) a b) (q :: TriTriple a a b) where
    MkPbFstTripToAABRel ::
        forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {u' :: a} {z :: b}.
        PbFstTripToAABRel a w b (MkTriTriple (MkTriPair u v) u' z) (MkTriTriple u u' z)

-- | 'SetFun' for 'PbFstTripToAABRel'.
pbFstTripToAABSetFun ::
    forall (a :: Type) (w :: Type) (b :: Type) (okA :: a -> Type) (okW :: w -> Type) (okB :: b -> Type).
    SetFun (TriTriple (TriPair a w) a b) (TriTriple a a b) (TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) (TripleOk a a b okA okA okB) (PbFstTripToAABRel a w b)
pbFstTripToAABSetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk (MkPairOk oa _) oa' ob) -> MkSomeRelOut (MkTripleOk oa oa' ob) MkPbFstTripToAABRel
        , sfFun = \_ MkPbFstTripToAABRel MkPbFstTripToAABRel -> Refl
        , sfCodOk = \(MkTripleOk (MkPairOk oa _) oa' ob) MkPbFstTripToAABRel -> MkTripleOk oa oa' ob
        }

-- | Auxiliary relation @((a, w), w', b) |-> (w, w', b)@.
data PbSndTripToWWBRel (a :: Type) (w :: Type) (b :: Type) (t :: TriTriple (TriPair a w) w b) (q :: TriTriple w w b) where
    MkPbSndTripToWWBRel ::
        forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {v' :: w} {z :: b}.
        PbSndTripToWWBRel a w b (MkTriTriple (MkTriPair u v) v' z) (MkTriTriple v v' z)

-- | 'SetFun' for 'PbSndTripToWWBRel'.
pbSndTripToWWBSetFun ::
    forall (a :: Type) (w :: Type) (b :: Type) (okA :: a -> Type) (okW :: w -> Type) (okB :: b -> Type).
    SetFun (TriTriple (TriPair a w) w b) (TriTriple w w b) (TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) (TripleOk w w b okW okW okB) (PbSndTripToWWBRel a w b)
pbSndTripToWWBSetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk (MkPairOk _ ow) ow' ob) -> MkSomeRelOut (MkTripleOk ow ow' ob) MkPbSndTripToWWBRel
        , sfFun = \_ MkPbSndTripToWWBRel MkPbSndTripToWWBRel -> Refl
        , sfCodOk = \(MkTripleOk (MkPairOk _ ow) ow' ob) MkPbSndTripToWWBRel -> MkTripleOk ow ow' ob
        }

-- | Auxiliary relation @((a, w), (a1, w1), a') |-> (a, a1, a')@.
data PbP1TripToAAARel (a :: Type) (w :: Type) (t :: TriTriple (TriPair a w) (TriPair a w) a) (q :: TriTriple a a a) where
    MkPbP1TripToAAARel ::
        forall {a :: Type} {w :: Type} {u :: a} {v :: w} {u1 :: a} {v1 :: w} {u' :: a}.
        PbP1TripToAAARel a w (MkTriTriple (MkTriPair u v) (MkTriPair u1 v1) u') (MkTriTriple u u1 u')

-- | 'SetFun' for 'PbP1TripToAAARel'.
pbP1TripToAAASetFun ::
    forall (a :: Type) (w :: Type) (okA :: a -> Type) (okW :: w -> Type).
    SetFun (TriTriple (TriPair a w) (TriPair a w) a) (TriTriple a a a) (TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) (TripleOk a a a okA okA okA) (PbP1TripToAAARel a w)
pbP1TripToAAASetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk (MkPairOk oa _) (MkPairOk oa1 _) oa') -> MkSomeRelOut (MkTripleOk oa oa1 oa') MkPbP1TripToAAARel
        , sfFun = \_ MkPbP1TripToAAARel MkPbP1TripToAAARel -> Refl
        , sfCodOk = \(MkTripleOk (MkPairOk oa _) (MkPairOk oa1 _) oa') MkPbP1TripToAAARel -> MkTripleOk oa oa1 oa'
        }

-- | Pullback diagonal characterization: @eqPb((a, w), (a, w)) <=> exists b. f(a, b) /\ q(w, b)@.
triPbDiagEquiv ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {relF :: TPred prop (TriPair a b)}
        {relQ :: TPred prop (TriPair w b)}
        {eA :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fx :: TPred prop (TriPair (TriPair a w) a)}
        {fy :: TPred prop (TriPair (TriPair a w) a)}
        {relFst :: TPred prop (TriPair (TriPair a w) a)}
        {sx :: TPred prop (TriPair (TriPair a w) w)}
        {sy :: TPred prop (TriPair (TriPair a w) w)}
        {relSnd :: TPred prop (TriPair (TriPair a w) w)}
        {ff12 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffm :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qs12 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsm :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {dPb :: TPred prop (TriPair a w)}
        {fAb :: TPred prop (TriPair (TriPair a w) b)}
        {qWb :: TPred prop (TriPair (TriPair a w) b)}
        {fqM :: TPred prop (TriPair (TriPair a w) b)}
        {exFQ :: TPred prop (TriPair a w)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB relSnd relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    reidxR (TriPair a w) (TriPair (TriPair a w) (TriPair a w)) (PairOk a w okA okW) (PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) (DiagRel (TriPair a w)) eqPb dPb ->
    reidxR (TriPair (TriPair a w) b) (TriPair a b) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (PairOk a b okA okB) (AwBToAbRel a w b) relF fAb ->
    reidxR (TriPair (TriPair a w) b) (TriPair w b) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (PairOk w b okW okB) (AwBToWbRel a w b) relQ qWb ->
    meetR (TriPair (TriPair a w) b) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) fAb qWb fqM ->
    exR (TriPair (TriPair a w) b) (TriPair a w) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (PairOk a w okA okW) (FstRel (TriPair a w) b) fqM exFQ ->
    PreEquiv (ent (TriPair a w) (PairOk a w okA okW)) dPb exFQ
triPbDiagEquiv tp morF morQ (MkTriProdEqSpec rEA rEW mrAW) (MkTriFstSpec rFx rFy mrFst) (MkTriSndSpec rSx rSy mrSnd) (MkTriCompSpec rFF12 rFF23 mrFF eFF) (MkTriCompSpec rQS12 rQS23 mrQS eQS) (MkTriEqObjSpec mrFG eExEq rEqDom mrPb) rDPb rFAb rQWb mrFQ eFQ =
    let objA = tmDom morF
        objW = tmDom morQ
        hpAW = trFiber tp @(TriPair a w) @(PairOk a w okA okW)
        hpAWB = trFiber tp @(TriPair (TriPair a w) b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB)
        hpAAB = trFiber tp @(TriTriple a a b) @(TripleOk a a b okA okA okB)
        hpWWB = trFiber tp @(TriTriple w w b) @(TripleOk w w b okW okW okB)
        hpTF = trFiber tp @(TriTriple (TriPair a w) a b) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB)
        hpTS = trFiber tp @(TriTriple (TriPair a w) w b) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB)
        diagAW = diagSetFun @(TriPair a w) @(PairOk a w okA okW)
        fstAWB = fstSetFun @(TriPair a w) @b @(PairOk a w okA okW) @okB
        fstAW2 = fstSetFun @(TriPair a w) @(TriPair a w) @(PairOk a w okA okW) @(PairOk a w okA okW)
        idAW = idSetFun @(TriPair a w) @(PairOk a w okA okW)
        idAWB = idSetFun @(TriPair (TriPair a w) b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB)
        dfAWB = diagFstSetFun @(TriPair a w) @b @(PairOk a w okA okW) @okB
        ppFst = ppFstSetFun @a @w @okA @okW
        ppSnd = ppSndSetFun @a @w @okA @okW
        pFx = pFstXSetFun @a @w @okA @okW
        pFy = pFstYSetFun @a @w @okA @okW
        pSx = pSndXSetFun @a @w @okA @okW
        pSy = pSndYSetFun @a @w @okA @okW
        awAb = awBToAbSetFun @a @w @b @okA @okW @okB
        awWb = awBToWbSetFun @a @w @b @okA @okW @okB
        awAwa = awBToAwaSetFun @a @w @b @okA @okW @okB
        awAww = awBToAwwSetFun @a @w @b @okA @okW @okB
        awFT = awBToFstTripSetFun @a @w @b @okA @okW @okB
        awST = awBToSndTripSetFun @a @w @b @okA @okW @okB
        tfAAB = pbFstTripToAABSetFun @a @w @b @okA @okW @okB
        tsWWB = pbSndTripToWWBSetFun @a @w @b @okA @okW @okB
        p12TF = proj12SetFun @(TriPair a w) @a @b @(PairOk a w okA okW) @okA @okB
        p23TF = proj23SetFun @(TriPair a w) @a @b @(PairOk a w okA okW) @okA @okB
        p13TF = proj13SetFun @(TriPair a w) @a @b @(PairOk a w okA okW) @okA @okB
        p12TS = proj12SetFun @(TriPair a w) @w @b @(PairOk a w okA okW) @okW @okB
        p23TS = proj23SetFun @(TriPair a w) @w @b @(PairOk a w okA okW) @okW @okB
        p13TS = proj13SetFun @(TriPair a w) @w @b @(PairOk a w okA okW) @okW @okB
        p12AAB = proj12SetFun @a @a @b @okA @okA @okB
        p23AAB = proj23SetFun @a @a @b @okA @okA @okB
        p13AAB = proj13SetFun @a @a @b @okA @okA @okB
        sw12AAB = swap12SetFun @a @a @b @okA @okA @okB
        swAA = swapSetFun @a @a @okA @okA
        p12WWB = proj12SetFun @w @w @b @okW @okW @okB
        p23WWB = proj23SetFun @w @w @b @okW @okW @okB
        p13WWB = proj13SetFun @w @w @b @okW @okW @okB
        sw12WWB = swap12SetFun @w @w @b @okW @okW @okB
        swWW = swapSetFun @w @w @okW @okW
        dfAB = diagFstSetFun @a @b @okA @okB
        dfWB = diagFstSetFun @w @b @okW @okB
        fwd =
            case (trReidxTot tp @(TriPair a w) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk a w okA okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagRel (TriPair a w)) @eqDom diagAW, trReidxTot tp @(TriPair a w) @(TriPair a w) @(PairOk a w okA okW) @(PairOk a w okA okW) @(IdRel (TriPair a w)) @exEq idAW) of
                (MkSomeTriposPred rDDom, MkSomeTriposPred rIdEx) ->
                    let dPbToExEq = hpTrans hpAW (trReidxMono tp diagAW rDPb rDDom (triMeetR tp mrPb)) (hpTrans hpAW (preBwd (triReidxCompExt tp diagAW fstAW2 idAW (MkSetFunExtEq (\(MkPairOk _ _) MkIdRel -> MkTriCompRel MkDiagRel MkFstRel) (\_ (MkTriCompRel MkDiagRel MkFstRel) -> MkIdRel)) rEqDom rDDom rIdEx)) (preFwd (trReidxId tp rIdEx)))
                        fFstToFAb =
                            case (trReidxTot tp @(TriTriple (TriPair a w) a b) @(TriPair (TriPair a w) b) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(Proj13Rel (TriPair a w) a b) @fAb p13TF, trReidxTot tp @(TriTriple a a b) @(TriPair a a) @(TripleOk a a b okA okA okB) @(PairOk a a okA okA) @(Proj12Rel a a b) @eqA p12AAB, trReidxTot tp @(TriTriple a a b) @(TriPair a b) @(TripleOk a a b okA okA okB) @(PairOk a b okA okB) @(Proj13Rel a a b) @relF p13AAB, trReidxTot tp @(TriTriple a a b) @(TriPair a b) @(TripleOk a a b okA okA okB) @(PairOk a b okA okB) @(Proj23Rel a a b) @relF p23AAB, trReidxTot tp @(TriPair a a) @(TriPair a a) @(PairOk a a okA okA) @(PairOk a a okA okA) @(SwapRel a a) @eqA swAA) of
                                (MkSomeTriposPred rP13FAb, MkSomeTriposPred @a12 rA12, MkSomeTriposPred @f13 rF13, MkSomeTriposPred @f23 rF23, MkSomeTriposPred @swA rSwA) ->
                                    case (hpMeet hpAAB (allOk @a12) (allOk @f13), hpMeet hpAAB (allOk @a12) (allOk @f23), trReidxTot tp @(TriTriple a a b) @(TriTriple a a b) @(TripleOk a a b okA okA okB) @(TripleOk a a b okA okA okB) @(Swap12Rel a a b) @a12 sw12AAB, trReidxTot tp @(TriTriple a a b) @(TriTriple a a b) @(TripleOk a a b okA okA okB) @(TripleOk a a b okA okA okB) @(Swap12Rel a a b) @f13 sw12AAB, trReidxTot tp @(TriTriple a a b) @(TriTriple a a b) @(TripleOk a a b okA okA okB) @(TripleOk a a b okA okA okB) @(Swap12Rel a a b) @f23 sw12AAB, trReidxTot tp @(TriTriple a a b) @(TriPair a a) @(TripleOk a a b okA okA okB) @(PairOk a a okA okA) @(Proj12Rel a a b) @swA p12AAB) of
                                        (MkSomeMeet @mExt _ mrExt _, MkSomeMeet @mSymF _ mrSymF _, MkSomeTriposPred @sa12 rSA12, MkSomeTriposPred @sf13 rSF13, MkSomeTriposPred rSF23, MkSomeTriposPred rP12SwA) ->
                                            case (trReidxTot tp @(TriTriple a a b) @(TriTriple a a b) @(TripleOk a a b okA okA okB) @(TripleOk a a b okA okA okB) @(Swap12Rel a a b) @mExt sw12AAB, hpMeet hpAAB (allOk @sa12) (allOk @sf13), trReidxTot tp @(TriTriple (TriPair a w) a b) @(TriTriple a a b) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(TripleOk a a b okA okA okB) @(PbFstTripToAABRel a w b) @a12 tfAAB, trReidxTot tp @(TriTriple (TriPair a w) a b) @(TriTriple a a b) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(TripleOk a a b okA okA okB) @(PbFstTripToAABRel a w b) @f23 tfAAB, trReidxTot tp @(TriTriple (TriPair a w) a b) @(TriTriple a a b) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(TripleOk a a b okA okA okB) @(PbFstTripToAABRel a w b) @f13 tfAAB, trReidxTot tp @(TriTriple (TriPair a w) a b) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj12Rel (TriPair a w) a b) @fx p12TF, trReidxTot tp @(TriTriple (TriPair a w) a b) @(TriTriple a a b) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(TripleOk a a b okA okA okB) @(PbFstTripToAABRel a w b) @mSymF tfAAB) of
                                                (MkSomeTriposPred rSwM, MkSomeMeet _ mrSw _, MkSomeTriposPred @tA12 rTA12, MkSomeTriposPred @tF23 rTF23, MkSomeTriposPred rTF13, MkSomeTriposPred rTFx, MkSomeTriposPred rTM) ->
                                                    case hpMeet hpTF (allOk @tA12) (allOk @tF23) of
                                                        MkSomeMeet _ mrTM _ ->
                                                            let extSymF =
                                                                    let toSA = hpTrans hpAAB (triMeetL tp mrSymF) (hpTrans hpAAB (trReidxMono tp p12AAB rA12 rP12SwA (toSym objA rSwA)) (preFwd (triReidxSquare tp p12AAB swAA sw12AAB p12AAB (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSwapRel) -> MkTriCompRel MkSwap12Rel MkProj12Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkSwapRel)) rSwA rP12SwA rA12 rSA12)))
                                                                        toSF = hpTrans hpAAB (triMeetR tp mrSymF) (preFwd (triReidxCompExt tp sw12AAB p13AAB p23AAB (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj23Rel -> MkTriCompRel MkSwap12Rel MkProj13Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj13Rel) -> MkProj23Rel)) rF13 rSF13 rF23))
                                                                     in hpTrans hpAAB (hpTrans hpAAB (triMeetIntro tp mrSw toSA toSF) (preBwd (triReidxMeetEq tp sw12AAB mrExt rSA12 rSF13 rSwM mrSw))) (hpTrans hpAAB (trReidxMono tp sw12AAB rSwM rSF23 (tmExtL morF rA12 rF13 rF23 mrExt)) (preBwd (triReidxCompExt tp sw12AAB p23AAB p13AAB (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkSwap12Rel MkProj23Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj23Rel) -> MkProj13Rel)) rF23 rSF23 rF13)))
                                                                toTA = hpTrans hpTF (triMeetL tp mrFF) (hpTrans hpTF (trReidxMono tp p12TF rFF12 rTFx (triMeetL tp mrFst)) (preFwd (triReidxSquare tp p12TF pFx tfAAB p12AAB (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPFstXRel) -> MkTriCompRel MkPbFstTripToAABRel MkProj12Rel) (\_ (MkTriCompRel MkPbFstTripToAABRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPFstXRel)) rFx rTFx rA12 rTA12)))
                                                                toTF23 = hpTrans hpTF (triMeetR tp mrFF) (preFwd (triReidxCompExt tp tfAAB p23AAB p23TF (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkPbFstTripToAABRel MkProj23Rel) (\_ (MkTriCompRel MkPbFstTripToAABRel MkProj23Rel) -> MkProj23Rel)) rF23 rTF23 rFF23))
                                                                step = hpTrans hpTF (hpTrans hpTF (triMeetIntro tp mrTM toTA toTF23) (preBwd (triReidxMeetEq tp tfAAB mrSymF rTA12 rTF23 rTM mrTM))) (hpTrans hpTF (trReidxMono tp tfAAB rTM rTF13 extSymF) (preFwd (triReidxSquare tp tfAAB p13AAB p13TF awAb (MkSetFunExtEq (\_ (MkTriCompRel MkPbFstTripToAABRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkAwBToAbRel) (\_ (MkTriCompRel MkProj13Rel MkAwBToAbRel) -> MkTriCompRel MkPbFstTripToAABRel MkProj13Rel)) rF13 rTF13 rFAb rP13FAb)))
                                                             in trExistsAdjBwd tp p13TF eFF rP13FAb step
                        qSndToQWb =
                            case (trReidxTot tp @(TriTriple (TriPair a w) w b) @(TriPair (TriPair a w) b) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(Proj13Rel (TriPair a w) w b) @qWb p13TS, trReidxTot tp @(TriTriple w w b) @(TriPair w w) @(TripleOk w w b okW okW okB) @(PairOk w w okW okW) @(Proj12Rel w w b) @eqW p12WWB, trReidxTot tp @(TriTriple w w b) @(TriPair w b) @(TripleOk w w b okW okW okB) @(PairOk w b okW okB) @(Proj13Rel w w b) @relQ p13WWB, trReidxTot tp @(TriTriple w w b) @(TriPair w b) @(TripleOk w w b okW okW okB) @(PairOk w b okW okB) @(Proj23Rel w w b) @relQ p23WWB, trReidxTot tp @(TriPair w w) @(TriPair w w) @(PairOk w w okW okW) @(PairOk w w okW okW) @(SwapRel w w) @eqW swWW) of
                                (MkSomeTriposPred rP13QWb, MkSomeTriposPred @w12 rW12, MkSomeTriposPred @q13 rQ13, MkSomeTriposPred @q23 rQ23, MkSomeTriposPred @swW rSwW) ->
                                    case (hpMeet hpWWB (allOk @w12) (allOk @q13), hpMeet hpWWB (allOk @w12) (allOk @q23), trReidxTot tp @(TriTriple w w b) @(TriTriple w w b) @(TripleOk w w b okW okW okB) @(TripleOk w w b okW okW okB) @(Swap12Rel w w b) @w12 sw12WWB, trReidxTot tp @(TriTriple w w b) @(TriTriple w w b) @(TripleOk w w b okW okW okB) @(TripleOk w w b okW okW okB) @(Swap12Rel w w b) @q13 sw12WWB, trReidxTot tp @(TriTriple w w b) @(TriTriple w w b) @(TripleOk w w b okW okW okB) @(TripleOk w w b okW okW okB) @(Swap12Rel w w b) @q23 sw12WWB, trReidxTot tp @(TriTriple w w b) @(TriPair w w) @(TripleOk w w b okW okW okB) @(PairOk w w okW okW) @(Proj12Rel w w b) @swW p12WWB) of
                                        (MkSomeMeet @mExt _ mrExt _, MkSomeMeet @mSymQ _ mrSymQ _, MkSomeTriposPred @sw12' rSW12, MkSomeTriposPred @sq13 rSQ13, MkSomeTriposPred rSQ23, MkSomeTriposPred rP12SwW) ->
                                            case (trReidxTot tp @(TriTriple w w b) @(TriTriple w w b) @(TripleOk w w b okW okW okB) @(TripleOk w w b okW okW okB) @(Swap12Rel w w b) @mExt sw12WWB, hpMeet hpWWB (allOk @sw12') (allOk @sq13), trReidxTot tp @(TriTriple (TriPair a w) w b) @(TriTriple w w b) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(TripleOk w w b okW okW okB) @(PbSndTripToWWBRel a w b) @w12 tsWWB, trReidxTot tp @(TriTriple (TriPair a w) w b) @(TriTriple w w b) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(TripleOk w w b okW okW okB) @(PbSndTripToWWBRel a w b) @q23 tsWWB, trReidxTot tp @(TriTriple (TriPair a w) w b) @(TriTriple w w b) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(TripleOk w w b okW okW okB) @(PbSndTripToWWBRel a w b) @q13 tsWWB, trReidxTot tp @(TriTriple (TriPair a w) w b) @(TriPair (TriPair a w) w) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(PairOk (TriPair a w) w (PairOk a w okA okW) okW) @(Proj12Rel (TriPair a w) w b) @sy p12TS, trReidxTot tp @(TriTriple (TriPair a w) w b) @(TriTriple w w b) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(TripleOk w w b okW okW okB) @(PbSndTripToWWBRel a w b) @mSymQ tsWWB) of
                                                (MkSomeTriposPred rSwM, MkSomeMeet _ mrSw _, MkSomeTriposPred @tW12 rTW12, MkSomeTriposPred @tQ23 rTQ23, MkSomeTriposPred rTQ13, MkSomeTriposPred rTSy, MkSomeTriposPred rTM) ->
                                                    case hpMeet hpTS (allOk @tW12) (allOk @tQ23) of
                                                        MkSomeMeet _ mrTM _ ->
                                                            let extSymQ =
                                                                    let toSW = hpTrans hpWWB (triMeetL tp mrSymQ) (hpTrans hpWWB (trReidxMono tp p12WWB rW12 rP12SwW (toSym objW rSwW)) (preFwd (triReidxSquare tp p12WWB swWW sw12WWB p12WWB (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkSwapRel) -> MkTriCompRel MkSwap12Rel MkProj12Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkSwapRel)) rSwW rP12SwW rW12 rSW12)))
                                                                        toSQ = hpTrans hpWWB (triMeetR tp mrSymQ) (preFwd (triReidxCompExt tp sw12WWB p13WWB p23WWB (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj23Rel -> MkTriCompRel MkSwap12Rel MkProj13Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj13Rel) -> MkProj23Rel)) rQ13 rSQ13 rQ23))
                                                                     in hpTrans hpWWB (hpTrans hpWWB (triMeetIntro tp mrSw toSW toSQ) (preBwd (triReidxMeetEq tp sw12WWB mrExt rSW12 rSQ13 rSwM mrSw))) (hpTrans hpWWB (trReidxMono tp sw12WWB rSwM rSQ23 (tmExtL morQ rW12 rQ13 rQ23 mrExt)) (preBwd (triReidxCompExt tp sw12WWB p23WWB p13WWB (MkSetFunExtEq (\(MkTripleOk _ _ _) MkProj13Rel -> MkTriCompRel MkSwap12Rel MkProj23Rel) (\_ (MkTriCompRel MkSwap12Rel MkProj23Rel) -> MkProj13Rel)) rQ23 rSQ23 rQ13)))
                                                                toTW = hpTrans hpTS (triMeetL tp mrQS) (hpTrans hpTS (trReidxMono tp p12TS rQS12 rTSy (triMeetR tp mrSnd)) (preFwd (triReidxSquare tp p12TS pSy tsWWB p12WWB (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPSndYRel) -> MkTriCompRel MkPbSndTripToWWBRel MkProj12Rel) (\_ (MkTriCompRel MkPbSndTripToWWBRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPSndYRel)) rSy rTSy rW12 rTW12)))
                                                                toTQ23 = hpTrans hpTS (triMeetR tp mrQS) (preFwd (triReidxCompExt tp tsWWB p23WWB p23TS (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkPbSndTripToWWBRel MkProj23Rel) (\_ (MkTriCompRel MkPbSndTripToWWBRel MkProj23Rel) -> MkProj23Rel)) rQ23 rTQ23 rQS23))
                                                                step = hpTrans hpTS (hpTrans hpTS (triMeetIntro tp mrTM toTW toTQ23) (preBwd (triReidxMeetEq tp tsWWB mrSymQ rTW12 rTQ23 rTM mrTM))) (hpTrans hpTS (trReidxMono tp tsWWB rTM rTQ13 extSymQ) (preFwd (triReidxSquare tp tsWWB p13WWB p13TS awWb (MkSetFunExtEq (\_ (MkTriCompRel MkPbSndTripToWWBRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkAwBToWbRel) (\_ (MkTriCompRel MkProj13Rel MkAwBToWbRel) -> MkTriCompRel MkPbSndTripToWWBRel MkProj13Rel)) rQ13 rTQ13 rQWb rP13QWb)))
                                                             in trExistsAdjBwd tp p13TS eQS rP13QWb step
                     in hpTrans hpAW dPbToExEq (triposExistsMono tp fstAWB eExEq eFQ (triMeetIntro tp mrFQ (hpTrans hpAWB (triMeetL tp mrFG) fFstToFAb) (hpTrans hpAWB (triMeetR tp mrFG) qSndToQWb)))
        bwd =
            case (trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair a w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a w okA okW) @(FstRel (TriPair a w) b) @dPb fstAWB, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) b) @eqPb dfAWB, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) b) @eqAW dfAWB, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) b) @eqDom dfAWB, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair a w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a w okA okW) @(FstRel (TriPair a w) b) @exEq fstAWB) of
                (MkSomeTriposPred rFstDPb, MkSomeTriposPred rDfPb, MkSomeTriposPred @dfAW rDfAW, MkSomeTriposPred @dfDom rDfDom, MkSomeTriposPred rFstExEq) ->
                    case (hpMeet hpAWB (allOk @dfAW) (allOk @dfDom), trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) b) @eA dfAWB, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) b) @eW dfAWB, trReidxTot tp @(TriPair a b) @(TriPair a a) @(PairOk a b okA okB) @(PairOk a a okA okA) @(DiagFstRel a b) @eqA dfAB, trReidxTot tp @(TriPair w b) @(TriPair w w) @(PairOk w b okW okB) @(PairOk w w okW okW) @(DiagFstRel w b) @eqW dfWB) of
                        (MkSomeMeet _ mrDfPb _, MkSomeTriposPred @dfEA rDfEA, MkSomeTriposPred @dfEW rDfEW, MkSomeTriposPred @dA rDA, MkSomeTriposPred @dW rDW) ->
                            case (hpMeet hpAWB (allOk @dfEA) (allOk @dfEW), trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair a b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a b okA okB) @(AwBToAbRel a w b) @dA awAb, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair w b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk w b okW okB) @(AwBToWbRel a w b) @dW awWb, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) a) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(AwBToAwaRel a w b) @fx awAwa, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) a) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(AwBToAwaRel a w b) @fy awAwa, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) a) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(AwBToAwaRel a w b) @relFst awAwa, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) w (PairOk a w okA okW) okW) @(AwBToAwwRel a w b) @sx awAww, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) w (PairOk a w okA okW) okW) @(AwBToAwwRel a w b) @sy awAww, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) w (PairOk a w okA okW) okW) @(AwBToAwwRel a w b) @relSnd awAww) of
                                (MkSomeMeet _ mrDfAW _, MkSomeTriposPred rAwDA, MkSomeTriposPred rAwDW, MkSomeTriposPred @afx rAFx, MkSomeTriposPred @afy rAFy, MkSomeTriposPred rAFst, MkSomeTriposPred @asx rASx, MkSomeTriposPred @asy rASy, MkSomeTriposPred rASnd) ->
                                    case (hpMeet hpAWB (allOk @afx) (allOk @afy), hpMeet hpAWB (allOk @asx) (allOk @asy), trReidxTot tp @(TriPair (TriPair a w) b) @(TriTriple (TriPair a w) a b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(AwBToFstTripRel a w b) @ff12 awFT, trReidxTot tp @(TriPair (TriPair a w) b) @(TriTriple (TriPair a w) a b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(AwBToFstTripRel a w b) @ff23 awFT, trReidxTot tp @(TriPair (TriPair a w) b) @(TriTriple (TriPair a w) a b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(AwBToFstTripRel a w b) @ffm awFT, trReidxTot tp @(TriPair (TriPair a w) b) @(TriTriple (TriPair a w) w b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(AwBToSndTripRel a w b) @qs12 awST, trReidxTot tp @(TriPair (TriPair a w) b) @(TriTriple (TriPair a w) w b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(AwBToSndTripRel a w b) @qs23 awST, trReidxTot tp @(TriPair (TriPair a w) b) @(TriTriple (TriPair a w) w b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(AwBToSndTripRel a w b) @qsm awST) of
                                        (MkSomeMeet _ mrAF _, MkSomeMeet _ mrAS _, MkSomeTriposPred @ft12 rFT12, MkSomeTriposPred @ft23 rFT23, MkSomeTriposPred rFTM, MkSomeTriposPred @st12 rST12, MkSomeTriposPred @st23 rST23, MkSomeTriposPred rSTM) ->
                                            case (hpMeet hpAWB (allOk @ft12) (allOk @ft23), hpMeet hpAWB (allOk @st12) (allOk @st23), trReidxTot tp @(TriTriple (TriPair a w) a b) @(TriPair (TriPair a w) b) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(Proj13Rel (TriPair a w) a b) @fFst p13TF, trReidxTot tp @(TriTriple (TriPair a w) w b) @(TriPair (TriPair a w) b) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(Proj13Rel (TriPair a w) w b) @qSnd p13TS, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(IdRel (TriPair (TriPair a w) b)) @fFst idAWB, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair (TriPair a w) b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(IdRel (TriPair (TriPair a w) b)) @qSnd idAWB) of
                                                (MkSomeMeet _ mrFT _, MkSomeMeet _ mrST _, MkSomeTriposPred @p13FF rP13FF, MkSomeTriposPred @p13QS rP13QS, MkSomeTriposPred rIdFF, MkSomeTriposPred rIdQS) ->
                                                    case (trReidxTot tp @(TriPair (TriPair a w) b) @(TriTriple (TriPair a w) a b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(TripleOk (TriPair a w) a b (PairOk a w okA okW) okA okB) @(AwBToFstTripRel a w b) @p13FF awFT, trReidxTot tp @(TriPair (TriPair a w) b) @(TriTriple (TriPair a w) w b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(TripleOk (TriPair a w) w b (PairOk a w okA okW) okW okB) @(AwBToSndTripRel a w b) @p13QS awST) of
                                                        (MkSomeTriposPred rAwFF, MkSomeTriposPred rAwQS) ->
                                                            let toDfEA = hpTrans hpAWB (triMeetL tp mrFQ) (hpTrans hpAWB (trReidxMono tp awAb rFAb rAwDA (tmStrictL morF rDA)) (preFwd (triReidxSquare tp awAb dfAB dfAWB ppFst (MkSetFunExtEq (\_ (MkTriCompRel MkAwBToAbRel MkDiagFstRel) -> MkTriCompRel MkDiagFstRel MkPPFstRel) (\_ (MkTriCompRel MkDiagFstRel MkPPFstRel) -> MkTriCompRel MkAwBToAbRel MkDiagFstRel)) rDA rAwDA rEA rDfEA)))
                                                                toDfEW = hpTrans hpAWB (triMeetR tp mrFQ) (hpTrans hpAWB (trReidxMono tp awWb rQWb rAwDW (tmStrictL morQ rDW)) (preFwd (triReidxSquare tp awWb dfWB dfAWB ppSnd (MkSetFunExtEq (\_ (MkTriCompRel MkAwBToWbRel MkDiagFstRel) -> MkTriCompRel MkDiagFstRel MkPPSndRel) (\_ (MkTriCompRel MkDiagFstRel MkPPSndRel) -> MkTriCompRel MkAwBToWbRel MkDiagFstRel)) rDW rAwDW rEW rDfEW)))
                                                                toDfAW = hpTrans hpAWB (triMeetIntro tp mrDfAW toDfEA toDfEW) (preBwd (triReidxMeetEq tp dfAWB mrAW rDfEA rDfEW rDfAW mrDfAW))
                                                                toAFst = hpTrans hpAWB (triMeetIntro tp mrAF (hpTrans hpAWB toDfEA (preFwd (triReidxSquare tp dfAWB ppFst awAwa pFx (MkSetFunExtEq (\_ (MkTriCompRel MkDiagFstRel MkPPFstRel) -> MkTriCompRel MkAwBToAwaRel MkPFstXRel) (\_ (MkTriCompRel MkAwBToAwaRel MkPFstXRel) -> MkTriCompRel MkDiagFstRel MkPPFstRel)) rEA rDfEA rFx rAFx))) (hpTrans hpAWB toDfEW (preFwd (triReidxSquare tp dfAWB ppSnd awAwa pFy (MkSetFunExtEq (\_ (MkTriCompRel MkDiagFstRel MkPPSndRel) -> MkTriCompRel MkAwBToAwaRel MkPFstYRel) (\_ (MkTriCompRel MkAwBToAwaRel MkPFstYRel) -> MkTriCompRel MkDiagFstRel MkPPSndRel)) rEW rDfEW rFy rAFy)))) (preBwd (triReidxMeetEq tp awAwa mrFst rAFx rAFy rAFst mrAF))
                                                                toFFst =
                                                                    let to12 = hpTrans hpAWB toAFst (preFwd (triReidxCompExt tp awFT p12TF awAwa (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkAwBToAwaRel -> MkTriCompRel MkAwBToFstTripRel MkProj12Rel) (\_ (MkTriCompRel MkAwBToFstTripRel MkProj12Rel) -> MkAwBToAwaRel)) rFF12 rFT12 rAFst))
                                                                        to23 = hpTrans hpAWB (triMeetL tp mrFQ) (preFwd (triReidxCompExt tp awFT p23TF awAb (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkAwBToAbRel -> MkTriCompRel MkAwBToFstTripRel MkProj23Rel) (\_ (MkTriCompRel MkAwBToFstTripRel MkProj23Rel) -> MkAwBToAbRel)) rFF23 rFT23 rFAb))
                                                                     in hpTrans hpAWB (hpTrans hpAWB (triMeetIntro tp mrFT to12 to23) (preBwd (triReidxMeetEq tp awFT mrFF rFT12 rFT23 rFTM mrFT))) (hpTrans hpAWB (trReidxMono tp awFT rFTM rAwFF (trExistsAdjFwd tp p13TF eFF rP13FF (hpRefl hpAWB (allOk @fFst)))) (hpTrans hpAWB (preBwd (triReidxCompExt tp awFT p13TF idAWB (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkIdRel -> MkTriCompRel MkAwBToFstTripRel MkProj13Rel) (\_ (MkTriCompRel MkAwBToFstTripRel MkProj13Rel) -> MkIdRel)) rP13FF rAwFF rIdFF)) (preFwd (trReidxId tp rIdFF))))
                                                                toASnd = hpTrans hpAWB (triMeetIntro tp mrAS (hpTrans hpAWB toDfEA (preFwd (triReidxSquare tp dfAWB ppFst awAww pSx (MkSetFunExtEq (\_ (MkTriCompRel MkDiagFstRel MkPPFstRel) -> MkTriCompRel MkAwBToAwwRel MkPSndXRel) (\_ (MkTriCompRel MkAwBToAwwRel MkPSndXRel) -> MkTriCompRel MkDiagFstRel MkPPFstRel)) rEA rDfEA rSx rASx))) (hpTrans hpAWB toDfEW (preFwd (triReidxSquare tp dfAWB ppSnd awAww pSy (MkSetFunExtEq (\_ (MkTriCompRel MkDiagFstRel MkPPSndRel) -> MkTriCompRel MkAwBToAwwRel MkPSndYRel) (\_ (MkTriCompRel MkAwBToAwwRel MkPSndYRel) -> MkTriCompRel MkDiagFstRel MkPPSndRel)) rEW rDfEW rSy rASy)))) (preBwd (triReidxMeetEq tp awAww mrSnd rASx rASy rASnd mrAS))
                                                                toQSnd =
                                                                    let to12 = hpTrans hpAWB toASnd (preFwd (triReidxCompExt tp awST p12TS awAww (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkAwBToAwwRel -> MkTriCompRel MkAwBToSndTripRel MkProj12Rel) (\_ (MkTriCompRel MkAwBToSndTripRel MkProj12Rel) -> MkAwBToAwwRel)) rQS12 rST12 rASnd))
                                                                        to23 = hpTrans hpAWB (triMeetR tp mrFQ) (preFwd (triReidxCompExt tp awST p23TS awWb (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkAwBToWbRel -> MkTriCompRel MkAwBToSndTripRel MkProj23Rel) (\_ (MkTriCompRel MkAwBToSndTripRel MkProj23Rel) -> MkAwBToWbRel)) rQS23 rST23 rQWb))
                                                                     in hpTrans hpAWB (hpTrans hpAWB (triMeetIntro tp mrST to12 to23) (preBwd (triReidxMeetEq tp awST mrQS rST12 rST23 rSTM mrST))) (hpTrans hpAWB (trReidxMono tp awST rSTM rAwQS (trExistsAdjFwd tp p13TS eQS rP13QS (hpRefl hpAWB (allOk @qSnd)))) (hpTrans hpAWB (preBwd (triReidxCompExt tp awST p13TS idAWB (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkIdRel -> MkTriCompRel MkAwBToSndTripRel MkProj13Rel) (\_ (MkTriCompRel MkAwBToSndTripRel MkProj13Rel) -> MkIdRel)) rP13QS rAwQS rIdQS)) (preFwd (trReidxId tp rIdQS))))
                                                                toDfDom = hpTrans hpAWB (triMeetIntro tp mrFG toFFst toQSnd) (hpTrans hpAWB (trExistsAdjFwd tp fstAWB eExEq rFstExEq (hpRefl hpAW (allOk @exEq))) (preFwd (triReidxCompExt tp dfAWB fstAW2 fstAWB (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkFstRel -> MkTriCompRel MkDiagFstRel MkFstRel) (\_ (MkTriCompRel MkDiagFstRel MkFstRel) -> MkFstRel)) rEqDom rDfDom rFstExEq)))
                                                                toFstDPb = hpTrans hpAWB (hpTrans hpAWB (triMeetIntro tp mrDfPb toDfAW toDfDom) (preBwd (triReidxMeetEq tp dfAWB mrPb rDfAW rDfDom rDfPb mrDfPb))) (preFwd (triReidxCompExt tp fstAWB diagAW dfAWB (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagFstRel -> MkTriCompRel MkFstRel MkDiagRel) (\_ (MkTriCompRel MkFstRel MkDiagRel) -> MkDiagFstRel)) rDPb rFstDPb rDfPb))
                                                             in trExistsAdjBwd tp fstAWB eFQ rFstDPb toFstDPb
     in MkPreEquiv fwd bwd

-- | First pullback projection characterization: @p1((a, w), a') |- eqA(a, a')@.
triPbP1Char ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {b :: Type}
        {okB :: b -> Type}
        {eA :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fx :: TPred prop (TriPair (TriPair a w) a)}
        {fy :: TPred prop (TriPair (TriPair a w) a)}
        {relFst :: TPred prop (TriPair (TriPair a w) a)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1 :: TPred prop (TriPair (TriPair a w) a)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriObj prop ent meetR reidxR a okA eqA ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb relFst p1a p1b p1m p1 ->
    ent (TriPair (TriPair a w) a) (PairOk (TriPair a w) a (PairOk a w okA okW) okA) p1 fx
triPbP1Char tp objA (MkTriProdEqSpec rEA _ mrAW) (MkTriFstSpec rFx _ mrFst) (MkTriEqObjSpec _ _ _ mrPb) (MkTriCompSpec r12 r23 mr1223 eP1) =
    let hpT = trFiber tp @(TriTriple (TriPair a w) (TriPair a w) a) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA)
        hpAAA = trFiber tp @(TriTriple a a a) @(TripleOk a a a okA okA okA)
        p12T = proj12SetFun @(TriPair a w) @(TriPair a w) @a @(PairOk a w okA okW) @(PairOk a w okA okW) @okA
        p23T = proj23SetFun @(TriPair a w) @(TriPair a w) @a @(PairOk a w okA okW) @(PairOk a w okA okW) @okA
        p13T = proj13SetFun @(TriPair a w) @(TriPair a w) @a @(PairOk a w okA okW) @(PairOk a w okA okW) @okA
        ppFst = ppFstSetFun @a @w @okA @okW
        pFx = pFstXSetFun @a @w @okA @okW
        toAAA = pbP1TripToAAASetFun @a @w @okA @okW
        p12A = proj12SetFun @a @a @a @okA @okA @okA
        p23A = proj23SetFun @a @a @a @okA @okA @okA
        p13A = proj13SetFun @a @a @a @okA @okA @okA
     in case (trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) (TriPair a w) a) @fx p13T, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) a) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(Proj12Rel (TriPair a w) (TriPair a w) a) @eA p12T, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj23Rel (TriPair a w) (TriPair a w) a) @fx p23T, trReidxTot tp @(TriTriple a a a) @(TriPair a a) @(TripleOk a a a okA okA okA) @(PairOk a a okA okA) @(Proj12Rel a a a) @eqA p12A, trReidxTot tp @(TriTriple a a a) @(TriPair a a) @(TripleOk a a a okA okA okA) @(PairOk a a okA okA) @(Proj23Rel a a a) @eqA p23A, trReidxTot tp @(TriTriple a a a) @(TriPair a a) @(TripleOk a a a okA okA okA) @(PairOk a a okA okA) @(Proj13Rel a a a) @eqA p13A) of
            (MkSomeTriposPred rP13Fx, MkSomeTriposPred rP12EA, MkSomeTriposPred rP23Fx, MkSomeTriposPred @a12 rA12, MkSomeTriposPred @a23 rA23, MkSomeTriposPred @a13 rA13) ->
                case hpMeet hpAAA (allOk @a12) (allOk @a23) of
                    MkSomeMeet @mA _ mrA _ ->
                        case (trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) a) @(TriTriple a a a) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(TripleOk a a a okA okA okA) @(PbP1TripToAAARel a w) @a12 toAAA, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) a) @(TriTriple a a a) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(TripleOk a a a okA okA okA) @(PbP1TripToAAARel a w) @a23 toAAA, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) a) @(TriTriple a a a) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(TripleOk a a a okA okA okA) @(PbP1TripToAAARel a w) @a13 toAAA, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) a) @(TriTriple a a a) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(TripleOk a a a okA okA okA) @(PbP1TripToAAARel a w) @mA toAAA) of
                            (MkSomeTriposPred @ta12 rTA12, MkSomeTriposPred @ta23 rTA23, MkSomeTriposPred rTA13, MkSomeTriposPred rTM) ->
                                case hpMeet hpT (allOk @ta12) (allOk @ta23) of
                                    MkSomeMeet _ mrTA _ ->
                                        let toTA12 = hpTrans hpT (triMeetL tp mr1223) (hpTrans hpT (trReidxMono tp p12T r12 rP12EA (hpTrans (trFiber tp @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW))) (triMeetL tp mrPb) (triMeetL tp mrAW))) (preFwd (triReidxSquare tp p12T ppFst toAAA p12A (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPPFstRel) -> MkTriCompRel MkPbP1TripToAAARel MkProj12Rel) (\_ (MkTriCompRel MkPbP1TripToAAARel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPPFstRel)) rEA rP12EA rA12 rTA12)))
                                            toTA23 = hpTrans hpT (triMeetR tp mr1223) (hpTrans hpT (trReidxMono tp p23T r23 rP23Fx (triMeetL tp mrFst)) (preFwd (triReidxSquare tp p23T pFx toAAA p23A (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) (MkTriCompRel MkProj23Rel MkPFstXRel) -> MkTriCompRel MkPbP1TripToAAARel MkProj23Rel) (\_ (MkTriCompRel MkPbP1TripToAAARel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPFstXRel)) rFx rP23Fx rA23 rTA23)))
                                            step = hpTrans hpT (hpTrans hpT (triMeetIntro tp mrTA toTA12 toTA23) (preBwd (triReidxMeetEq tp toAAA mrA rTA12 rTA23 rTM mrTA))) (hpTrans hpT (trReidxMono tp toAAA rTM rTA13 (toTrans objA rA12 rA23 rA13 mrA)) (preFwd (triReidxSquare tp toAAA p13A p13T pFx (MkSetFunExtEq (\_ (MkTriCompRel MkPbP1TripToAAARel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkPFstXRel) (\(MkTripleOk _ (MkPairOk _ _) _) (MkTriCompRel MkProj13Rel MkPFstXRel) -> MkTriCompRel MkPbP1TripToAAARel MkProj13Rel)) rA13 rTA13 rFx rP13Fx)))
                                         in trExistsAdjBwd tp p13T eP1 rP13Fx step
