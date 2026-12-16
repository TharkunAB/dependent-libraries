{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoImplicitPrelude #-}
{-# LANGUAGE StandaloneKindSignatures #-}

module SigmaNaturalityLaws (
    checkSigmaNaturality,
    BoolPoint (..),
    Same (..),
    Ent,
    Morphism,
    boolObj,
    boolSwap,
    locComp,
    locPair,
    pointValue,
) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.LCCC.Dependent
import Data.Category.Tripos.Topos.Dependent
import Data.Kind (Type)
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Prelude

-- | A retained witness for each Boolean point.
data BoolPoint (b :: Bool) where
    PointFalse :: BoolPoint False
    PointTrue :: BoolPoint True

-- | Read the retained point.
pointValue :: BoolPoint b -> Bool
pointValue PointFalse = False
pointValue PointTrue = True

-- | The discrete PER on Bool.
data Same (xy :: TriPair Bool Bool) (at :: Bool) where
    Same :: Same (MkTriPair b b) at

-- | The graph of the transposition.
data Swap (xy :: TriPair Bool Bool) (at :: Bool) where
    ToTrue :: Swap (MkTriPair False True) at
    ToFalse :: Swap (MkTriPair True False) at

-- | Predicates of the discrete localic Bool tripos.
type Prop = LocProp Bool
-- | Entailment in a fiber.
type Ent :: forall (i :: Type) -> (i -> Type) -> TPred Prop i -> TPred Prop i -> Type
type Ent = LocEnt Bool (:~:)
-- | A chosen meet in a fiber.
type Meet :: forall (i :: Type) -> (i -> Type) -> TPred Prop i -> TPred Prop i -> TPred Prop i -> Type
type Meet = LocMeetGraph Bool (:~:)
-- | A chosen reindexing witness.
type Reidx :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred Prop j -> TPred Prop i -> Type
type Reidx = LocReidxGraph Bool (:~:)
-- | A chosen existential witness.
type Ex :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred Prop i -> TPred Prop j -> Type
type Ex = LocExistsGraph Bool (:~:)
-- | A functional relation over the discrete localic Bool tripos.
type Morphism ::
    forall (x :: Type) -> (x -> Type) -> TPred Prop (TriPair x x) ->
    forall (y :: Type) -> (y -> Type) -> TPred Prop (TriPair y y) ->
    TPred Prop (TriPair x y) -> Type
type Morphism = TriMor Prop Ent Meet Reidx Ex

-- | The discrete Bool object in the localic tripos.
boolObj :: TriObj Prop Ent Meet Reidx Bool BoolPoint Same
boolObj =
    MkTriObj
        (\MkLocReidxGraph -> MkLocEnt (\_ (MkSatDown Refl Same) -> MkSatDown Refl (MkLocReidx MkSwapRel (MkSatDown Refl Same))))
        ( \MkLocReidxGraph MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph ->
            MkLocEnt
                ( \_ (MkSatDown Refl (MkLocMeet (MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl Same))) (MkSatDown Refl (MkLocReidx MkProj23Rel (MkSatDown Refl Same))))) ->
                    MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl Same))
                )
        )

-- | The transposition is a total functional relation on the discrete Bool object.
boolSwap :: Morphism Bool BoolPoint Same Bool BoolPoint Same Swap
boolSwap =
    MkTriMor
        { tmDom = boolObj
        , tmCod = boolObj
        , tmStrictL = \MkLocReidxGraph ->
            MkLocEnt
                ( \_ (MkSatDown Refl edge) -> case edge of
                    ToTrue -> MkSatDown Refl (MkLocReidx MkDiagFstRel (MkSatDown Refl Same))
                    ToFalse -> MkSatDown Refl (MkLocReidx MkDiagFstRel (MkSatDown Refl Same))
                )
        , tmStrictR = \MkLocReidxGraph ->
            MkLocEnt
                ( \_ (MkSatDown Refl edge) -> case edge of
                    ToTrue -> MkSatDown Refl (MkLocReidx MkDiagSndRel (MkSatDown Refl Same))
                    ToFalse -> MkSatDown Refl (MkLocReidx MkDiagSndRel (MkSatDown Refl Same))
                )
        , tmExtL = \MkLocReidxGraph MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph ->
            MkLocEnt
                ( \_ (MkSatDown Refl (MkLocMeet (MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl Same))) (MkSatDown Refl (MkLocReidx MkProj13Rel edge)))) ->
                    MkSatDown Refl (MkLocReidx MkProj23Rel edge)
                )
        , tmExtR = \MkLocReidxGraph MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph ->
            MkLocEnt
                ( \_ (MkSatDown Refl (MkLocMeet (MkSatDown Refl (MkLocReidx MkProj12Rel edge)) (MkSatDown Refl (MkLocReidx MkProj23Rel (MkSatDown Refl Same))))) ->
                    MkSatDown Refl (MkLocReidx MkProj13Rel edge)
                )
        , tmSingleVal = \MkLocReidxGraph MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph ->
            MkLocEnt
                ( \_ (MkSatDown Refl (MkLocMeet (MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl first))) (MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl second))))) ->
                    case (first, second) of
                        (ToTrue, ToTrue) -> MkSatDown Refl (MkLocReidx MkProj23Rel (MkSatDown Refl Same))
                        (ToFalse, ToFalse) -> MkSatDown Refl (MkLocReidx MkProj23Rel (MkSatDown Refl Same))
                )
        , tmTotal = \MkLocReidxGraph MkLocExistsGraph ->
            MkLocEnt
                ( \point (MkSatDown Refl (MkLocReidx MkDiagRel (MkSatDown Refl Same))) -> case point of
                    PointFalse -> MkSatDown Refl (MkLocExists (MkPairOk PointFalse PointTrue) MkFstRel (MkSatDown Refl ToTrue))
                    PointTrue -> MkSatDown Refl (MkLocExists (MkPairOk PointTrue PointFalse) MkFstRel (MkSatDown Refl ToFalse))
                )
        }

-- | Use the localic presentation of relational composition.
locComp ::
    TriCompSpec
        Prop
        Meet
        Reidx
        Ex
        x
        y
        z
        okX
        okY
        okZ
        f
        g
        (LocReidx Bool (:~:) (TriTriple x y z) (TriPair x y) (Proj12Rel x y z) f)
        (LocReidx Bool (:~:) (TriTriple x y z) (TriPair y z) (Proj23Rel x y z) g)
        ( LocMeet
            Bool
            (:~:)
            (TriTriple x y z)
            (LocReidx Bool (:~:) (TriTriple x y z) (TriPair x y) (Proj12Rel x y z) f)
            (LocReidx Bool (:~:) (TriTriple x y z) (TriPair y z) (Proj23Rel x y z) g)
        )
        ( LocExists
            Bool
            (:~:)
            (TriTriple x y z)
            (TriPair x z)
            (TripleOk x y z okX okY okZ)
            (Proj13Rel x y z)
            ( LocMeet
                Bool
                (:~:)
                (TriTriple x y z)
                (LocReidx Bool (:~:) (TriTriple x y z) (TriPair x y) (Proj12Rel x y z) f)
                (LocReidx Bool (:~:) (TriTriple x y z) (TriPair y z) (Proj23Rel x y z) g)
            )
        )
locComp = MkTriCompSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph

-- | Use the localic presentation of graph pairing.
locPair ::
    TriPairMorSpec
        Prop
        Meet
        Reidx
        w
        x
        y
        okW
        okX
        okY
        f
        g
        (LocReidx Bool (:~:) (TriPair w (TriPair x y)) (TriPair w x) (PairFRel w x y) f)
        (LocReidx Bool (:~:) (TriPair w (TriPair x y)) (TriPair w y) (PairGRel w x y) g)
        ( LocMeet
            Bool
            (:~:)
            (TriPair w (TriPair x y))
            (LocReidx Bool (:~:) (TriPair w (TriPair x y)) (TriPair w x) (PairFRel w x y) f)
            (LocReidx Bool (:~:) (TriPair w (TriPair x y)) (TriPair w y) (PairGRel w x y) g)
        )
locPair = MkTriPairMorSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph

-- | The retained points of the chosen pullback carrier.
type PairPoint = PairOk Bool Bool BoolPoint BoolPoint

-- | Produce an edge by totality and force the transported predicate proof.
readTransport ::
    Morphism Bool BoolPoint Same (TriPair Bool Bool) PairPoint eq f ->
    Ent (TriPair Bool (TriPair Bool Bool)) (PairOk Bool (TriPair Bool Bool) BoolPoint PairPoint) f g ->
    BoolPoint x ->
    (Bool, Bool)
readTransport mor (MkLocEnt transport) point =
    case tmTotal mor MkLocReidxGraph MkLocExistsGraph of
        MkLocEnt obtain ->
            case obtain point (MkSatDown Refl (MkLocReidx MkDiagRel (MkSatDown Refl Same))) of
                MkSatDown Refl (MkLocExists sourceTarget@(MkPairOk _ (MkPairOk first second)) MkFstRel input) ->
                    case transport sourceTarget input of
                        MkSatDown Refl output -> output `seq` (pointValue first, pointValue second)

-- | Exercise both equality directions on separate witnesses from the two paths.
checkSquare ::
    Morphism Bool BoolPoint Same (TriPair Bool Bool) PairPoint eq f ->
    Morphism Bool BoolPoint Same (TriPair Bool Bool) PairPoint eq g ->
    TriMorEq Prop Ent Bool BoolPoint (TriPair Bool Bool) PairPoint f g ->
    ((Bool, Bool), (Bool, Bool))
checkSquare morL morR eq =
    (readTransport morL (preFwd eq) PointFalse, readTransport morR (preBwd eq) PointTrue)

-- | Exercise the actual transpose with one nonidentity map in each naturality square.
checkSigmaNaturality :: Bool
checkSigmaNaturality =
    case hpTop (trFiber boolTripos @(TriPair TriUnit TriUnit) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) of
        MkSomeTop _ isTop ->
            let bang = triBangMor boolTripos boolObj isTop MkLocReidxGraph
                p = idTriMor boolTripos boolObj
                p' = compTriMor boolTripos p boolSwap locComp
                fp = compTriMor boolTripos bang p locComp
                u = mkTriSliceMor boolTripos boolSwap locComp (triMorEqRefl boolTripos)
                g =
                    mkTriSliceMor
                        boolTripos
                        boolSwap
                        locComp
                        ( triMorEqTrans
                            boolTripos
                            (triBangUnique boolTripos isTop MkLocReidxGraph (compTriMor boolTripos bang boolSwap locComp))
                            (triMorEqSym (triBangUnique boolTripos isTop MkLocReidxGraph fp))
                        )
                k =
                    mkTriSliceMor
                        boolTripos
                        boolSwap
                        locComp
                        (triBangUnique boolTripos isTop MkLocReidxGraph (compTriMor boolTripos bang boolSwap locComp))
                same = mkTriSliceMor boolTripos p locComp (triMorEqRefl boolTripos)
             in withTriPb boolTripos bang bang $ \prod fstSp sndSp spFF spQS eqSp spP1 spP2 ->
                    let pullP1 = triPbP1Mor boolTripos bang bang prod fstSp sndSp spFF spQS eqSp spP1
                        transG = triSigmaPullFwd boolTripos bang p bang locComp prod fstSp sndSp spFF spQS eqSp spP1 g locPair
                        transSame = triSigmaPullFwd boolTripos bang p bang locComp prod fstSp sndSp spFF spQS eqSp spP1 same locPair
                        sumU = triSigmaMor boolTripos bang p locComp locComp u
                        gu = triSliceComp boolTripos bang g sumU locComp
                        kg = triSliceComp boolTripos bang k same locComp
                        pullK =
                            triPullMor
                                boolTripos
                                bang
                                bang
                                bang
                                prod
                                fstSp
                                sndSp
                                spFF
                                spQS
                                eqSp
                                spP1
                                spP2
                                prod
                                fstSp
                                sndSp
                                spFF
                                spQS
                                eqSp
                                spP1
                                k
                                locComp
                                locPair
                        preLeft = triSigmaPullFwd boolTripos bang p' bang locComp prod fstSp sndSp spFF spQS eqSp spP1 gu locPair
                        preRight = triSliceComp boolTripos pullP1 transG u locComp
                        postLeft = triSigmaPullFwd boolTripos bang p bang locComp prod fstSp sndSp spFF spQS eqSp spP1 kg locPair
                        postRight = triSliceComp boolTripos pullP1 pullK transSame locComp
                        preEq =
                            triSigmaPullFwdPrecompose
                                boolTripos
                                bang
                                p
                                bang
                                locComp
                                prod
                                fstSp
                                sndSp
                                spFF
                                spQS
                                eqSp
                                spP1
                                spP2
                                p'
                                locComp
                                u
                                g
                                locPair
                                locComp
                                locPair
                                locComp
                        postEq =
                            triSigmaPullFwdPostcompose
                                boolTripos
                                bang
                                bang
                                bang
                                prod
                                fstSp
                                sndSp
                                spFF
                                spQS
                                eqSp
                                spP1
                                spP2
                                prod
                                fstSp
                                sndSp
                                spFF
                                spQS
                                eqSp
                                spP1
                                spP2
                                k
                                locComp
                                locPair
                                p
                                locComp
                                same
                                locPair
                                locComp
                                locPair
                                locComp
                     in checkSquare (tsmMor preLeft) (tsmMor preRight) preEq == ((True, False), (False, True))
                            && checkSquare (tsmMor postLeft) (tsmMor postRight) postEq == ((False, True), (True, False))
