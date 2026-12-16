{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

module PiTransposeLaws (checkPiTransposeRepresentative) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.LCCC.Dependent (AWCRel (..), triPullPiBwdCong)
import Data.Category.Tripos.Topos.Dependent
import Data.Type.Equality.Dependent ((:~:) (Refl))

data Value (v :: Bool) where
    FalseValue :: Value False
    TrueValue :: Value True

-- A section of Bool -> 1 over the unique point of 1.
data SectionAt (v :: Bool) (p :: TriPair TriUnit Bool) (u :: Bool) where
    SectionMember :: Value v -> SectionAt v (MkTriPair MkTriUnit v) u

data Direct = Direct
data Routed = Routed

data Choice tag (f :: Bool) (t :: Bool) (p :: TriPair Bool (TriPair TriUnit (TPred (LocProp Bool) (TriPair TriUnit Bool)))) (u :: Bool) where
    FromFalse :: tag -> Choice tag f t (MkTriPair False (MkTriPair MkTriUnit (SectionAt f))) u
    FromTrue :: tag -> Choice tag f t (MkTriPair True (MkTriPair MkTriUnit (SectionAt t))) u

type Fiber = TriPair TriUnit Bool
type Section = TPred (LocProp Bool) Fiber
type Product = TriPair TriUnit Section
type WSection = TriPair Bool Section
type Compose = TriTriple Bool Product Section
type Evaluate = TriTriple Fiber Bool Section
type SectionAtPoint = TriPair Fiber Section
type FiberInput = TriPair Fiber Bool
type Output = TriPair (TriPair TriUnit Bool) Bool

type PairSupport x y = PairOk x y (AllOk x) (AllOk y)
type Evaluating = TripleOk Fiber Bool Section (PairSupport TriUnit Bool) (AllOk Bool) (AllOk Section)
type Composing = TripleOk Bool Product Section (AllOk Bool) (PairSupport TriUnit Section) (AllOk Section)

type R i j rel phi = LocReidx Bool (:~:) i j rel phi
type M i phi psi = LocMeet Bool (:~:) i phi psi
type E i j ok rel phi = LocExists Bool (:~:) i j ok rel phi
type Holds phi = SatDown Bool (:~:) phi True

-- The equality graphs for the second projection in this fixture.
data Same (p :: TriPair a a) (u :: Bool) where
    Same :: Same (MkTriPair x x) u

type SndSide = TriPair Product Section
type BaseTest = R SndSide (TriPair TriUnit TriUnit) (PSndXRel TriUnit Section) Same
type SectionTest = R SndSide (TriPair Section Section) (PSndYRel TriUnit Section) Same
type SndGraph = M SndSide BaseTest SectionTest
type KLeft rel = R Compose (TriPair Bool Product) (Proj12Rel Bool Product Section) rel
type KRight = R Compose SndSide (Proj23Rel Bool Product Section) SndGraph
type K2 rel = E Compose WSection Composing (Proj13Rel Bool Product Section) (M Compose (KLeft rel) KRight)
type Select rel = R Evaluate WSection (Proj23Rel Fiber Bool Section) (K2 rel)
type EvalAt = R SectionAtPoint (LocProp Bool) (EvalPredRel (LocProp Bool) Fiber) (LocTr Bool)
type EvaluateAt = R Evaluate SectionAtPoint (Proj13Rel Fiber Bool Section) EvalAt
type ExistsSection rel = E Evaluate FiberInput Evaluating (Proj12Rel Fiber Bool Section) (M Evaluate (Select rel) EvaluateAt)
type Transpose rel = R Output FiberInput (AWCRel TriUnit Bool Bool) (ExistsSection rel)

projection :: Holds (SndGraph (MkTriPair (MkTriPair MkTriUnit s) s))
projection = MkSatDown Refl (MkLocMeet (MkSatDown Refl (MkLocReidx MkPSndXRel (MkSatDown Refl Same))) (MkSatDown Refl (MkLocReidx MkPSndYRel (MkSatDown Refl Same))))

composeSpec ::
    TriCompSpec
        (LocProp Bool)
        (LocMeetGraph Bool (:~:))
        (LocReidxGraph Bool (:~:))
        (LocExistsGraph Bool (:~:))
        Bool
        Product
        Section
        (AllOk Bool)
        (PairSupport TriUnit Section)
        (AllOk Section)
        rel
        SndGraph
        (KLeft rel)
        KRight
        (M Compose (KLeft rel) KRight)
        (K2 rel)
composeSpec = MkTriCompSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph

representatives :: TriMorEq (LocProp Bool) (LocEnt Bool (:~:)) Bool (AllOk Bool) Product (PairSupport TriUnit Section) (Choice Direct f t) (Choice Routed f t)
representatives =
    MkPreEquiv
        ( MkLocEnt
            ( \_ (MkSatDown Refl edge) -> case edge of
                FromFalse Direct -> MkSatDown Refl (FromFalse Routed)
                FromTrue Direct -> MkSatDown Refl (FromTrue Routed)
            )
        )
        ( MkLocEnt
            ( \_ (MkSatDown Refl edge) -> case edge of
                FromFalse Routed -> MkSatDown Refl (FromFalse Direct)
                FromTrue Routed -> MkSatDown Refl (FromTrue Direct)
            )
        )

observe ::
    forall tag f t w c.
    Choice tag f t (MkTriPair w (MkTriPair MkTriUnit (SectionAt c))) True ->
    Value c ->
    Holds (Transpose (Choice tag f t) (MkTriPair (MkTriPair MkTriUnit w) c))
observe edge member =
    let selected = MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl edge))
        projected = MkSatDown Refl (MkLocReidx MkProj23Rel projection)
        section = MkLocExists (MkTripleOk MkAllOk (MkPairOk MkAllOk MkAllOk) MkAllOk) MkProj13Rel (MkSatDown Refl (MkLocMeet selected projected))
        select = MkSatDown Refl (MkLocReidx MkProj23Rel (MkSatDown Refl section))
        eval = MkSatDown Refl (MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr (SectionMember member))))
        at :: Holds (EvaluateAt (MkTriTriple (MkTriPair MkTriUnit c) w (SectionAt c)))
        at = MkSatDown Refl (MkLocReidx MkProj13Rel eval)
        point = MkTripleOk (MkPairOk MkAllOk MkAllOk) MkAllOk MkAllOk
     in MkSatDown Refl (MkLocReidx MkAWCRel (MkSatDown Refl (MkLocExists point MkProj12Rel (MkSatDown Refl (MkLocMeet select at)))))

-- Read the selected section through the second projection and actual evaluation graph.
readValue :: Holds (Transpose (Choice tag f t) output) -> Bool
readValue (MkSatDown Refl (MkLocReidx MkAWCRel (MkSatDown Refl (MkLocExists _ MkProj12Rel (MkSatDown Refl (MkLocMeet k ev)))))) =
    case k of
        MkSatDown Refl (MkLocReidx MkProj23Rel (MkSatDown Refl (MkLocExists _ MkProj13Rel (MkSatDown Refl (MkLocMeet left right))))) ->
            case (left, right) of
                ( MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl edge))
                    , MkSatDown Refl (MkLocReidx MkProj23Rel (MkSatDown Refl (MkLocMeet _ (MkSatDown Refl (MkLocReidx MkPSndYRel (MkSatDown Refl Same))))))
                    ) ->
                        case edge of
                            FromFalse _ -> readEval ev
                            FromTrue _ -> readEval ev
  where
    readEval :: Holds (EvaluateAt (MkTriTriple x w (SectionAt v))) -> Bool
    readEval (MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl (MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr (SectionMember member))))))) =
        case member of
            FalseValue -> False
            TrueValue -> True

-- Build each graph witness directly before applying either entailment.
readBoth :: Value f -> Value t -> (Bool, Bool)
readBoth onFalse onTrue =
    let proof =
            triPullPiBwdCong
                boolTripos
                composeSpec
                MkLocReidxGraph
                MkLocMeetGraph
                MkLocExistsGraph
                MkLocReidxGraph
                composeSpec
                MkLocReidxGraph
                MkLocMeetGraph
                MkLocExistsGraph
                MkLocReidxGraph
                representatives
        point = MkPairOk (MkPairOk MkAllOk MkAllOk) MkAllOk
     in case proof of
            MkPreEquiv (MkLocEnt fwd) (MkLocEnt bwd) ->
                ( readValue (fwd point (observe (FromFalse Direct) onFalse))
                , readValue (bwd point (observe (FromTrue Routed) onTrue))
                )

{- | The changed arrow remains equivalent across its two presentations.
Its backward transpose makes different observations at the same two inputs.
-}
checkPiTransposeRepresentative :: Bool
checkPiTransposeRepresentative =
    readBoth TrueValue FalseValue == (True, False)
        && readBoth FalseValue TrueValue == (False, True)
