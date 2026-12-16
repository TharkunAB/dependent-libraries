{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

module PiTransposeLaws (checkPiAction, checkPiForwardRepresentative, checkPiTransposeRepresentative) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.LCCC.Dependent
import Data.Category.Tripos.Topos.Dependent
import Data.Kind (Type)
import Data.Type.Equality.Dependent ((:~:) (Refl))
import qualified SigmaNaturalityLaws as Sigma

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

-- Two presentations of a graph on the pullback of Bool -> 1.
data Forward tag (f :: Bool) (t :: Bool) (p :: Output) (u :: Bool) where
    OnFalse :: tag -> Forward tag f t (MkTriPair (MkTriPair MkTriUnit False) f) u
    OnTrue :: tag -> Forward tag f t (MkTriPair (MkTriPair MkTriUnit True) t) u

data Terminal (p :: TriPair Bool TriUnit) (u :: Bool) where
    Terminal :: Terminal (MkTriPair w MkTriUnit) u

data Selected (s :: Section) (u :: Bool) where
    Selected :: Selected (SectionAt v) u

type Imp i phi psi = LocImp Bool (:~:) i phi psi
type Pairing = TriPair Bool Product
type Swapped rel = R FiberInput Output (ACWRel TriUnit Bool Bool) rel
type AtInput rel = R Evaluate FiberInput (Proj12Rel Fiber Bool Section) (Swapped rel)
type BothWays rel = M Evaluate (Imp Evaluate (AtInput rel) EvaluateAt) (Imp Evaluate EvaluateAt (AtInput rel))
type AtAll rel = LocForall Bool (:~:) Evaluate WSection Evaluating (Proj23Rel Fiber Bool Section) (BothWays rel)
type Diagonal = R WSection (TriPair Bool Bool) (DiagFstRel Bool Section) Same
type Admissible = R WSection Section (SndRel Bool Section) Selected
type Supported = M WSection Diagonal Admissible
type SectionGraph rel = M WSection Supported (AtAll rel)
type BaseLeg = R Pairing (TriPair Bool TriUnit) (PairFRel Bool TriUnit Section) Terminal
type SectionLeg rel = R Pairing WSection (PairGRel Bool TriUnit Section) (SectionGraph rel)
type ForwardGraph rel = M Pairing BaseLeg (SectionLeg rel)

forwardLamSpec ::
    forall rel.
    TriLamSpec
        (LocProp Bool)
        (LocMeetGraph Bool (:~:))
        (LocImpGraph Bool (:~:))
        (LocReidxGraph Bool (:~:))
        (LocForallGraph Bool (:~:))
        Fiber
        Bool
        (PairSupport TriUnit Bool)
        (AllOk Bool)
        Same
        Selected
        EvalAt
        (Swapped rel)
        Diagonal
        Admissible
        Supported
        (AtInput rel)
        EvaluateAt
        (Imp Evaluate (AtInput rel) EvaluateAt)
        (Imp Evaluate EvaluateAt (AtInput rel))
        (BothWays rel)
        (AtAll rel)
        (SectionGraph rel)
forwardLamSpec =
    MkTriLamSpec
        MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph MkLocReidxGraph MkLocReidxGraph
        (MkTriIffSpec MkLocImpGraph MkLocImpGraph MkLocMeetGraph)
        MkLocForallGraph MkLocMeetGraph

forwardPairSpec ::
    TriPairMorSpec
        (LocProp Bool)
        (LocMeetGraph Bool (:~:))
        (LocReidxGraph Bool (:~:))
        Bool TriUnit Section
        (AllOk Bool) (AllOk TriUnit) (AllOk Section)
        Terminal (SectionGraph rel) BaseLeg (SectionLeg rel) (ForwardGraph rel)
forwardPairSpec = MkTriPairMorSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph

forwardRepresentatives ::
    TriMorEq
        (LocProp Bool) (LocEnt Bool (:~:))
        (TriPair TriUnit Bool) (PairSupport TriUnit Bool) Bool (AllOk Bool)
        (Forward Direct f t) (Forward Routed f t)
forwardRepresentatives =
    MkPreEquiv
        (MkLocEnt (\_ (MkSatDown Refl edge) -> case edge of
            OnFalse Direct -> MkSatDown Refl (OnFalse Routed)
            OnTrue Direct -> MkSatDown Refl (OnTrue Routed)))
        (MkLocEnt (\_ (MkSatDown Refl edge) -> case edge of
            OnFalse Routed -> MkSatDown Refl (OnFalse Direct)
            OnTrue Routed -> MkSatDown Refl (OnTrue Direct)))

-- Construct the section graph independently of the congruence proof.
makeForward ::
    forall rel w v.
    (forall a y. rel (MkTriPair (MkTriPair a w) y) True -> (a :~: MkTriUnit, y :~: v)) ->
    rel (MkTriPair (MkTriPair MkTriUnit w) v) True ->
    Value v ->
    Holds (ForwardGraph rel (MkTriPair w (MkTriPair MkTriUnit (SectionAt v))))
makeForward picks edge value =
    let base = MkSatDown Refl (MkLocReidx MkPairFRel (MkSatDown Refl Terminal))
        diag = MkSatDown Refl (MkLocReidx MkDiagFstRel (MkSatDown Refl Same))
        available = MkSatDown Refl (MkLocReidx MkSndRel (MkSatDown Refl Selected))
        supported = MkSatDown Refl (MkLocMeet diag available)
        sections :: Holds (AtAll rel (MkTriPair w (SectionAt v)))
        sections =
            MkSatDown Refl (MkLocForall (\Refl (MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel ->
                let into = MkLocImp (\Refl (MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl (MkLocReidx MkACWRel (MkSatDown Refl h))))) ->
                        case picks h of
                            (Refl, Refl) -> MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl (MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr (SectionMember value)))))))
                    out = MkLocImp (\Refl (MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl (MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr (SectionMember _))))))) ->
                        MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl (MkLocReidx MkACWRel (MkSatDown Refl edge)))))
                 in MkSatDown Refl (MkLocMeet (MkSatDown Refl into) (MkSatDown Refl out))))
        selected = MkSatDown Refl (MkLocReidx MkPairGRel (MkSatDown Refl (MkLocMeet supported sections)))
     in MkSatDown Refl (MkLocMeet base selected)

-- Read the new graph by applying its forward implication to a fresh edge.
readForward ::
    forall rel w v.
    rel (MkTriPair (MkTriPair MkTriUnit w) v) True ->
    Holds (ForwardGraph rel (MkTriPair w (MkTriPair MkTriUnit (SectionAt v)))) ->
    Bool
readForward edge (MkSatDown Refl (MkLocMeet _ (MkSatDown Refl (MkLocReidx MkPairGRel (MkSatDown Refl (MkLocMeet _ (MkSatDown Refl (MkLocForall section)))))))) =
    let point = MkTripleOk (MkPairOk MkAllOk MkAllOk) MkAllOk MkAllOk
        input :: Holds (AtInput rel (MkTriTriple (MkTriPair MkTriUnit v) w (SectionAt v)))
        input = MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl (MkLocReidx MkACWRel (MkSatDown Refl edge))))
     in case section Refl point MkProj23Rel of
            MkSatDown Refl (MkLocMeet (MkSatDown Refl (MkLocImp into)) _) ->
                case into Refl input of
                    MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl (MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr (SectionMember v)))))) ->
                        case v of
                            FalseValue -> False
                            TrueValue -> True

readForwardBoth :: forall f t. Value f -> Value t -> (Bool, Bool)
readForwardBoth first second =
    let proof =
            triPullPiFwdCong boolTripos MkLocReidxGraph MkLocReidxGraph
                (forwardLamSpec @(Forward Direct f t))
                (forwardLamSpec @(Forward Routed f t))
                forwardPairSpec forwardPairSpec forwardRepresentatives
        point = MkPairOk MkAllOk (MkPairOk MkAllOk MkAllOk)
        sourceFalse = makeForward (\(OnFalse Direct) -> (Refl, Refl)) (OnFalse Direct) first
        sourceTrue = makeForward (\(OnTrue Routed) -> (Refl, Refl)) (OnTrue Routed) second
     in case proof of
            MkPreEquiv (MkLocEnt fwd) (MkLocEnt bwd) ->
                ( readForward (OnFalse Routed) (fwd point sourceFalse)
                , readForward (OnTrue Direct) (bwd point sourceTrue)
                )

-- | Force both graph entailments on the switch and on the identity.
checkPiForwardRepresentative :: Bool
checkPiForwardRepresentative =
    readForwardBoth TrueValue FalseValue == (True, False)
        && readForwardBoth FalseValue TrueValue == (False, True)

-- | Read the output of the source arrow and demand the corresponding target
-- edge at the same pair of points.
readPiTransport ::
    Sigma.Morphism Bool Sigma.BoolPoint Sigma.Same x okX eqX input ->
    Sigma.Morphism x okX eqX Bool Sigma.BoolPoint Sigma.Same source ->
    Sigma.Ent (TriPair x Bool) (PairOk x Bool okX Sigma.BoolPoint) source target ->
    (forall x0 y0. target (MkTriPair x0 y0) True -> ()) ->
    Sigma.BoolPoint v ->
    Bool
readPiTransport input source (MkLocEnt transport) inspectTarget point =
    case (tmTotal input MkLocReidxGraph MkLocExistsGraph, tmStrictR input MkLocReidxGraph) of
        (MkLocEnt findInput, MkLocEnt support) ->
            case findInput point (MkSatDown Refl (MkLocReidx MkDiagRel (MkSatDown Refl Sigma.Same))) of
                MkSatDown Refl (MkLocExists sourceInput@(MkPairOk _ inPoint) MkFstRel edge) ->
                    case (support sourceInput edge, tmTotal source MkLocReidxGraph MkLocExistsGraph) of
                        (MkSatDown Refl (MkLocReidx MkDiagSndRel self), MkLocEnt findOutput) ->
                            case findOutput inPoint (MkSatDown Refl (MkLocReidx MkDiagRel self)) of
                                MkSatDown Refl (MkLocExists inputOutput@(MkPairOk _ result) MkFstRel before) ->
                                    case transport inputOutput before of
                                        MkSatDown Refl after -> after `seq` inspectTarget after `seq` Sigma.pointValue result

-- The localic constructors determine the result predicates of these
-- composition and pullback specifications.
type LocalComp x y z okX okY okZ f g =
    E (TriTriple x y z) (TriPair x z) (TripleOk x y z okX okY okZ) (Proj13Rel x y z)
        (M (TriTriple x y z)
            (R (TriTriple x y z) (TriPair x y) (Proj12Rel x y z) f)
            (R (TriTriple x y z) (TriPair y z) (Proj23Rel x y z) g))

type LocalProdEq a w ea ew =
    M (TriPair (TriPair a w) (TriPair a w))
        (R (TriPair (TriPair a w) (TriPair a w)) (TriPair a a) (PPFstRel a w) ea)
        (R (TriPair (TriPair a w) (TriPair a w)) (TriPair w w) (PPSndRel a w) ew)

type LocalPbEq a w ea ew domain =
    M (TriPair (TriPair a w) (TriPair a w)) (LocalProdEq a w ea ew) domain

type LocalFst a w ea ew =
    M (TriPair (TriPair a w) a)
        (R (TriPair (TriPair a w) a) (TriPair a a) (PFstXRel a w) ea)
        (R (TriPair (TriPair a w) a) (TriPair w w) (PFstYRel a w) ew)

type LocalSnd a w ea ew =
    M (TriPair (TriPair a w) w)
        (R (TriPair (TriPair a w) w) (TriPair a a) (PSndXRel a w) ea)
        (R (TriPair (TriPair a w) w) (TriPair w w) (PSndYRel a w) ew)

type LocalP1 a w okA okW ea ew domain =
    LocalComp (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA
        (LocalPbEq a w ea ew domain) (LocalFst a w ea ew)

type LocalP2 a w okA okW ea ew domain =
    LocalComp (TriPair a w) (TriPair a w) w (PairOk a w okA okW) (PairOk a w okA okW) okW
        (LocalPbEq a w ea ew domain) (LocalSnd a w ea ew)

type LocalPair x a v f g =
    M (TriPair x (TriPair a v))
        (R (TriPair x (TriPair a v)) (TriPair x a) (PairFRel x a v) f)
        (R (TriPair x (TriPair a v)) (TriPair x v) (PairGRel x a v) g)

type LocalPull a w v okA okW okV ea ew domain u =
    LocalPair (TriPair a w) a v
        (LocalP1 a w okA okW ea ew domain)
        (LocalComp (TriPair a w) w v (PairOk a w okA okW) okW okV
            (LocalP2 a w okA okW ea ew domain) u)

type LocalBwd a c w s okA okC okW select ev =
    R (TriPair (TriPair a w) c) (TriPair (TriPair a c) w) (AWCRel a w c)
        (E (TriTriple (TriPair a c) w s) (TriPair (TriPair a c) w)
            (TripleOk (TriPair a c) w s (PairOk a c okA okC) okW (AllOk s))
            (Proj12Rel (TriPair a c) w s)
            (M (TriTriple (TriPair a c) w s)
                (R (TriTriple (TriPair a c) w s) (TriPair w s) (Proj23Rel (TriPair a c) w s) select)
                (R (TriTriple (TriPair a c) w s) (TriPair (TriPair a c) s) (Proj13Rel (TriPair a c) w s) ev)))

-- | Introduce evidence at the current world of the discrete localic tripos.
here :: p u -> SatDown Bool (:~:) p u
here = MkSatDown Refl

-- | Eliminate a downward witness over discrete worlds.
unHere :: SatDown Bool (:~:) p u -> p u
unHere (MkSatDown Refl edge) = edge

-- | Introduce an edge of the actual localic composition predicate.
localCompEdge ::
    TripleOk x y z okX okY okZ (MkTriTriple x0 y0 z0) ->
    SatDown Bool (:~:) (f (MkTriPair x0 y0)) world ->
    SatDown Bool (:~:) (g (MkTriPair y0 z0)) world ->
    SatDown Bool (:~:) (LocalComp x y z okX okY okZ f g (MkTriPair x0 z0)) world
localCompEdge points f g =
    here (MkLocExists points MkProj13Rel
        (here (MkLocMeet (here (MkLocReidx MkProj12Rel f)) (here (MkLocReidx MkProj23Rel g)))))

-- | Open the intermediate point and both edges of a localic composition.
withLocalCompEdge ::
    SatDown Bool (:~:) (LocalComp x y z okX okY okZ f g (MkTriPair x0 z0)) world ->
    (forall y0. okY y0 -> SatDown Bool (:~:) (f (MkTriPair x0 y0)) world ->
        SatDown Bool (:~:) (g (MkTriPair y0 z0)) world -> result) ->
    result
withLocalCompEdge edge use =
    case unHere edge of
        MkLocExists (MkTripleOk _ mid _) MkProj13Rel
            (MkSatDown Refl (MkLocMeet
                (MkSatDown Refl (MkLocReidx MkProj12Rel left))
                (MkSatDown Refl (MkLocReidx MkProj23Rel right)))) ->
                    use mid left right

type LocalBwdAfter a c w v s okA okC okW okV ea ew domain u selectV membership =
    LocalComp (TriPair a w) (TriPair a v) c (PairOk a w okA okW) (PairOk a v okA okV) okC
        (LocalPull a w v okA okW okV ea ew domain u)
        (LocalBwd a c v s okA okC okV selectV membership)

-- | Build the pullback and evaluation edges from a factored selection.
localPiPrecomposeFromSelection ::
    forall {a} {c} {w} {v} {s} {okA :: a -> Type} {okC :: c -> Type} {okW :: w -> Type} {okV :: v -> Type}
        {ea} {ew} {ec} {domain} {u} {selectW} {selectV} {membership}.
    (forall w0 s0 world. okW w0 -> AllOk s s0 ->
        SatDown Bool (:~:) (selectW (MkTriPair w0 s0)) world ->
        SatDown Bool (:~:) (LocalComp w v s okW okV (AllOk s) u selectV (MkTriPair w0 s0)) world) ->
    Sigma.Morphism (TriPair a w) (PairOk a w okA okW) (LocalPbEq a w ea ew domain) c okC ec
        (LocalBwd a c w s okA okC okW selectW membership) ->
    Sigma.Morphism (TriPair a w) (PairOk a w okA okW) (LocalPbEq a w ea ew domain) c okC ec
        (LocalBwdAfter a c w v s okA okC okW okV ea ew domain u selectV membership) ->
    TriMorEq (LocProp Bool) (LocEnt Bool (:~:)) (TriPair a w) (PairOk a w okA okW) c okC
        (LocalBwd a c w s okA okC okW selectW membership)
        (LocalBwdAfter a c w v s okA okC okW okV ea ew domain u selectV membership)
localPiPrecomposeFromSelection split source target =
    case tmStrictL source MkLocReidxGraph of
        MkLocEnt sourceSupport ->
            triMorEqFromLeft boolTripos source target $
                MkLocEnt $ \points@(MkPairOk input@(MkPairOk aPoint wPoint) cPoint) edge ->
                    case (unHere (sourceSupport points edge), unHere edge) of
                        (MkLocReidx MkDiagFstRel diagonal, MkLocReidx MkAWCRel selected) ->
                            case unHere diagonal of
                                MkLocMeet (MkSatDown Refl (MkLocMeet
                                    (MkSatDown Refl (MkLocReidx MkPPFstRel aSelf))
                                    (MkSatDown Refl (MkLocReidx MkPPSndRel wSelf)))) _ ->
                                    case unHere selected of
                                        MkLocExists (MkTripleOk _ _ sPoint) MkProj12Rel
                                            (MkSatDown Refl (MkLocMeet
                                                (MkSatDown Refl (MkLocReidx MkProj23Rel selectW))
                                                (MkSatDown Refl (MkLocReidx MkProj13Rel member)))) ->
                                                withLocalCompEdge (split wPoint sPoint selectW) $ \vPoint uEdge selectV ->
                                                    let p1 = localCompEdge (MkTripleOk input input aPoint) diagonal
                                                            (here (MkLocMeet (here (MkLocReidx MkPFstXRel aSelf))
                                                                (here (MkLocReidx MkPFstYRel wSelf))))
                                                        p2 = localCompEdge (MkTripleOk input input wPoint) diagonal
                                                            (here (MkLocMeet (here (MkLocReidx MkPSndXRel aSelf))
                                                                (here (MkLocReidx MkPSndYRel wSelf))))
                                                        pulled = localCompEdge (MkTripleOk input wPoint vPoint) p2 uEdge
                                                        pullGraph = here (MkLocMeet
                                                            (here (MkLocReidx MkPairFRel p1))
                                                            (here (MkLocReidx MkPairGRel pulled)))
                                                        atV = here (MkLocExists
                                                            (MkTripleOk (MkPairOk aPoint cPoint) vPoint sPoint) MkProj12Rel
                                                            (here (MkLocMeet (here (MkLocReidx MkProj23Rel selectV))
                                                                (here (MkLocReidx MkProj13Rel member)))))
                                                     in localCompEdge (MkTripleOk input (MkPairOk aPoint vPoint) cPoint)
                                                            pullGraph (here (MkLocReidx MkAWCRel atV))

-- | The backward transpose of a slice arrow agrees with the counit after its pullback.
localPiCounit ::
    forall {a} {c} {w} {v} {s} {okA :: a -> Type} {okC :: c -> Type} {okW :: w -> Type} {okV :: v -> Type}
        {ea} {ew} {ev} {ec} {domain} {u} {sndV} {membership}.
    Sigma.Morphism w okW ew v okV ev u ->
    Sigma.Morphism (TriPair a w) (PairOk a w okA okW) (LocalPbEq a w ea ew domain) c okC ec
        (LocalBwd a c w s okA okC okW (LocalComp w v s okW okV (AllOk s) u sndV) membership) ->
    Sigma.Morphism (TriPair a w) (PairOk a w okA okW) (LocalPbEq a w ea ew domain) c okC ec
        (LocalBwdAfter a c w v s okA okC okW okV ea ew domain u (LocalComp v v s okV okV (AllOk s) ev sndV) membership) ->
    TriMorEq (LocProp Bool) (LocEnt Bool (:~:)) (TriPair a w) (PairOk a w okA okW) c okC
        (LocalBwd a c w s okA okC okW (LocalComp w v s okW okV (AllOk s) u sndV) membership)
        (LocalBwdAfter a c w v s okA okC okW okV ea ew domain u (LocalComp v v s okV okV (AllOk s) ev sndV) membership)
localPiCounit u source target = case tmStrictR u MkLocReidxGraph of
    MkLocEnt sectionSupport ->
        localPiPrecomposeFromSelection
            (\wPoint sPoint selected ->
                withLocalCompEdge selected $ \vPoint uEdge sndEdge ->
                    case unHere (sectionSupport (MkPairOk wPoint vPoint) uEdge) of
                        MkLocReidx MkDiagSndRel vSelf ->
                            localCompEdge (MkTripleOk wPoint vPoint sPoint) uEdge
                                (localCompEdge (MkTripleOk vPoint vPoint sPoint) vSelf sndEdge))
            source target

-- | Reassociate the selected witnesses to move a slice arrow outside the backward transpose.
localPiPrecompose ::
    forall {a} {c} {w} {v} {z} {s} {okA :: a -> Type} {okC :: c -> Type} {okW :: w -> Type} {okV :: v -> Type} {okZ :: z -> Type}
        {ea} {ew} {ec} {domain} {u} {k} {sndZ} {membership}.
    Sigma.Morphism (TriPair a w) (PairOk a w okA okW) (LocalPbEq a w ea ew domain) c okC ec
        (LocalBwd a c w s okA okC okW
            (LocalComp w z s okW okZ (AllOk s) (LocalComp w v z okW okV okZ u k) sndZ) membership) ->
    Sigma.Morphism (TriPair a w) (PairOk a w okA okW) (LocalPbEq a w ea ew domain) c okC ec
        (LocalBwdAfter a c w v s okA okC okW okV ea ew domain u (LocalComp v z s okV okZ (AllOk s) k sndZ) membership) ->
    TriMorEq (LocProp Bool) (LocEnt Bool (:~:)) (TriPair a w) (PairOk a w okA okW) c okC
        (LocalBwd a c w s okA okC okW
            (LocalComp w z s okW okZ (AllOk s) (LocalComp w v z okW okV okZ u k) sndZ) membership)
        (LocalBwdAfter a c w v s okA okC okW okV ea ew domain u (LocalComp v z s okV okZ (AllOk s) k sndZ) membership)
localPiPrecompose =
    localPiPrecomposeFromSelection $ \wPoint sPoint selected ->
        withLocalCompEdge selected $ \zPoint composed sndEdge ->
            withLocalCompEdge composed $ \vPoint uEdge kEdge ->
                localCompEdge (MkTripleOk wPoint vPoint sPoint) uEdge
                    (localCompEdge (MkTripleOk vPoint zPoint sPoint) kEdge sndEdge)

-- | Demand the selected section and the evaluation member at the actual output.
inspectBackwardSection ::
    (forall x0 y0. select (MkTriPair x0 y0) True -> ()) ->
    LocalBwd TriUnit Bool w Section (AllOk TriUnit) Sigma.BoolPoint okW select EvalAt point True ->
    ()
inspectBackwardSection inspect (MkLocReidx MkAWCRel selected) =
    case unHere selected of
        MkLocExists _ MkProj12Rel (MkSatDown Refl (MkLocMeet
            (MkSatDown Refl (MkLocReidx MkProj23Rel selection))
            (MkSatDown Refl (MkLocReidx MkProj13Rel evaluated)))) ->
                case unHere evaluated of
                    MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr member)) ->
                        inspect (unHere selection) `seq` member `seq` ()

-- | Compose the dependent-product actions using beta, the two
-- precomposition equations, and cancellation by forward transposition.
piCompositionFromPrecompose ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr}
        {a} {b} {w} {t} {x} {y} {z}
        {okA :: a -> Type} {okB :: b -> Type} {okW :: w -> Type}
        {okT :: t -> Type} {okX :: x -> Type} {okY :: y -> Type} {okZ :: z -> Type}
        {es} {et} {ex} {ey} {ez}
        {pu} {evalX} {evalY} {g} {h} {bk} {bu} {bc} {bm}
        {k1} {k2} {k3} {pullK}
        {e1} {e2} {e3} {evalH}
        {a1} {a2} {a3} {pullEvalH}
        {u1} {u2} {u3} {pullEval}
        {b1} {b2} {b3} {hPullEval}
        {g1} {g2} {g3} {evalG}
        {d1} {d2} {d3} {hEvalG}
        {h1} {h2} {h3} {hg}
        {m1} {m2} {m3} {evalHG}
        {eqW} {domZ} {memberZ} {relQ} {bcSwap} {bmSwap}
        {cw} {cd} {cwd} {cr} {cev} {ci1} {ci2} {ciff} {call} {clam}
        {mw} {md} {mwd} {mr} {mev} {mi1} {mi2} {miff} {mall} {mlam}
        {cq} {cs} {fc} {mq} {ms} {fm} {c} {m}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR (TriPair a w) (PairOk a w okA okW) es t okT et pu ->
    TriMor prop ent meetR reidxR exR (TriPair a w) (PairOk a w okA okW) es x okX ex evalX ->
    TriMor prop ent meetR reidxR exR t okT et y okY ey evalY ->
    TriMor prop ent meetR reidxR exR x okX ex y okY ey g ->
    TriMor prop ent meetR reidxR exR y okY ey z okZ ez h ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) t z (PairOk a w okA okW) okT okZ pu bk k1 k2 k3 pullK ->
    TriCompSpec prop meetR reidxR exR t y z okT okY okZ evalY h e1 e2 e3 evalH ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) t z (PairOk a w okA okW) okT okZ pu evalH a1 a2 a3 pullEvalH ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) t y (PairOk a w okA okW) okT okY pu evalY u1 u2 u3 pullEval ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) y z (PairOk a w okA okW) okY okZ pullEval h b1 b2 b3 hPullEval ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) x y (PairOk a w okA okW) okX okY evalX g g1 g2 g3 evalG ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) y z (PairOk a w okA okW) okY okZ evalG h d1 d2 d3 hEvalG ->
    TriCompSpec prop meetR reidxR exR x y z okX okY okZ g h h1 h2 h3 hg ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) x z (PairOk a w okA okW) okX okZ evalX hg m1 m2 m3 evalHG ->
    TriMorEq prop ent (TriPair a w) (PairOk a w okA okW) z okZ bc pullK ->
    TriMorEq prop ent (TriPair a w) (PairOk a w okA okW) y okY bu pullEval ->
    TriMorEq prop ent (TriPair a w) (PairOk a w okA okW) y okY bu evalG ->
    TriMorEq prop ent t okT z okZ bk evalH ->
    TriMorEq prop ent (TriPair a w) (PairOk a w okA okW) z okZ bm evalHG ->
    reidxR (TriPair (TriPair a z) w) (TriPair (TriPair a w) z)
        (PairOk (TriPair a z) w (PairOk a z okA okZ) okW)
        (PairOk (TriPair a w) z (PairOk a w okA okW) okZ) (ACWRel a z w) bc bcSwap ->
    reidxR (TriPair (TriPair a z) w) (TriPair (TriPair a w) z)
        (PairOk (TriPair a z) w (PairOk a z okA okZ) okW)
        (PairOk (TriPair a w) z (PairOk a w okA okW) okZ) (ACWRel a z w) bm bmSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a z) w (PairOk a z okA okZ) okW
        eqW domZ memberZ bcSwap cw cd cwd cr cev ci1 ci2 ciff call clam ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a z) w (PairOk a z okA okZ) okW
        eqW domZ memberZ bmSwap mw md mwd mr mev mi1 mi2 miff mall mlam ->
    TriPairMorSpec prop meetR reidxR w b (TPred prop (TriPair a z)) okW okB
        (AllOk (TPred prop (TriPair a z))) relQ clam cq cs fc ->
    TriPairMorSpec prop meetR reidxR w b (TPred prop (TriPair a z)) okW okB
        (AllOk (TPred prop (TriPair a z))) relQ mlam mq ms fm ->
    TriMorEq prop ent w okW (TriPair b (TPred prop (TriPair a z)))
        (PairOk b (TPred prop (TriPair a z)) okB (AllOk (TPred prop (TriPair a z)))) fc c ->
    TriMorEq prop ent w okW (TriPair b (TPred prop (TriPair a z)))
        (PairOk b (TPred prop (TriPair a z)) okB (AllOk (TPred prop (TriPair a z)))) fm m ->
    TriMorEq prop ent w okW (TriPair b (TPred prop (TriPair a z)))
        (PairOk b (TPred prop (TriPair a z)) okB (AllOk (TPred prop (TriPair a z)))) c m
piCompositionFromPrecompose tp pull evalX evalY g h spK spEvalH spPullEvalH
        spPullEval spHPullEval spEvalG spHEvalG spHG spEvalHG
        precompose counit betaG betaH betaHG reindexC reindexM lamC lamM pairC pairM etaC etaM =
    let rewriteH = triCompCong tp spK spPullEvalH (triMorEqRefl tp) betaH
        moveH = triAssoc tp pull evalY h spPullEval spEvalH spPullEvalH spHPullEval
        rewriteG = triCompCong tp spHPullEval spHEvalG
            (triMorEqTrans tp (triMorEqSym counit) betaG) (triMorEqRefl tp)
        composeGH = triMorEqSym (triAssoc tp evalX g h spEvalG spHG spEvalHG spHEvalG)
        back = triMorEqTrans tp precompose
            (triMorEqTrans tp rewriteH
                (triMorEqTrans tp moveH
                    (triMorEqTrans tp rewriteG
                        (triMorEqTrans tp composeGH (triMorEqSym betaHG)))))
        lifted = triPullPiFwdCong tp reindexC reindexM lamC lamM pairC pairM back
     in triMorEqTrans tp (triMorEqSym etaC) (triMorEqTrans tp lifted etaM)

-- | A constant Boolean graph used to distinguish the two composition orders.
data ConstFalse (p :: TriPair Bool Bool) (at :: Bool) where
    ToConstantFalse :: ConstFalse (MkTriPair x False) at

-- | The constant False function on the discrete Boolean object.
boolConstFalse :: Sigma.Morphism Bool Sigma.BoolPoint Sigma.Same Bool Sigma.BoolPoint Sigma.Same ConstFalse
boolConstFalse =
    MkTriMor
        { tmDom = Sigma.boolObj
        , tmCod = Sigma.boolObj
        , tmStrictL = \MkLocReidxGraph ->
            MkLocEnt $ \_ (MkSatDown Refl ToConstantFalse) ->
                here (MkLocReidx MkDiagFstRel (here Sigma.Same))
        , tmStrictR = \MkLocReidxGraph ->
            MkLocEnt $ \_ (MkSatDown Refl ToConstantFalse) ->
                here (MkLocReidx MkDiagSndRel (here Sigma.Same))
        , tmExtL = \MkLocReidxGraph MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph ->
            MkLocEnt $ \_ (MkSatDown Refl (MkLocMeet
                (MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl Sigma.Same)))
                (MkSatDown Refl (MkLocReidx MkProj13Rel edge)))) ->
                    here (MkLocReidx MkProj23Rel edge)
        , tmExtR = \MkLocReidxGraph MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph ->
            MkLocEnt $ \_ (MkSatDown Refl (MkLocMeet
                (MkSatDown Refl (MkLocReidx MkProj12Rel edge))
                (MkSatDown Refl (MkLocReidx MkProj23Rel (MkSatDown Refl Sigma.Same))))) ->
                    here (MkLocReidx MkProj13Rel edge)
        , tmSingleVal = \MkLocReidxGraph MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph ->
            MkLocEnt $ \_ (MkSatDown Refl (MkLocMeet
                (MkSatDown Refl (MkLocReidx MkProj12Rel (MkSatDown Refl ToConstantFalse)))
                (MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl ToConstantFalse))))) ->
                    here (MkLocReidx MkProj23Rel (here Sigma.Same))
        , tmTotal = \MkLocReidxGraph MkLocExistsGraph ->
            MkLocEnt $ \point (MkSatDown Refl (MkLocReidx MkDiagRel (MkSatDown Refl Sigma.Same))) ->
                here (MkLocExists (MkPairOk point Sigma.PointFalse) MkFstRel (here ToConstantFalse))
        }

-- | Real sections over the terminal base, on both Boolean inputs.
checkPiAction :: Bool
checkPiAction =
    case hpTop (trFiber boolTripos @(TriPair TriUnit TriUnit) @(PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) of
        MkSomeTop _ isTop ->
            let p = triBangMor boolTripos Sigma.boolObj isTop MkLocReidxGraph
                f = triBangMor boolTripos (tmCod p) isTop MkLocReidxGraph
                slG =
                    mkTriSliceMor boolTripos Sigma.boolSwap Sigma.locComp
                        (triBangUnique boolTripos isTop MkLocReidxGraph (compTriMor boolTripos p Sigma.boolSwap Sigma.locComp))
                slG' = triSliceComp boolTripos p (triSliceId boolTripos p) slG Sigma.locComp
                sameG = triMorEqSym (triIdLeft boolTripos (tsmMor slG) Sigma.locComp)
                pc = localicPowerCarrier (discretePreorder @Bool)
                prodAC = MkTriProdEqSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph
                objAC = triProdObj boolTripos (tmDom f) (tmDom p) prodAC
             in withTriPowObj boolTripos objAC $ \pow@(MkTriPowEqSpec MkLocReidxGraph _ _ _ _ _ _ _ _ _ _ _) ->
                    withTriPiSec boolTripos $ \sec ->
                        let prodBP = MkTriProdEqSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph
                            fstBP = MkTriFstSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph
                            sndBP = MkTriSndSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph
                            sub = MkTriSubObjSpec MkLocReidxGraph MkLocMeetGraph
                            q = triPiProjMor boolTripos f p prodAC pow prodBP fstBP sec sub Sigma.locComp
                         in withTriPb boolTripos f p $ \prodW fstW sndW spFW spPW eqW p1W p2W ->
                                withTriPb boolTripos f q $
                                \ prodQ@(MkTriProdEqSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph)
                                   fstQ@(MkTriFstSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph)
                                   sndQ@(MkTriSndSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph)
                                   spFQ spQQ eqQ@(MkTriEqObjSpec _ _ _ MkLocMeetGraph)
                                   p1Q@(MkTriCompSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph)
                                   p2Q@(MkTriCompSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph) ->
                                    withTriLam boolTripos $ \lamInput ->
                                        let lamSpec =
                                                MkTriLamSpec MkLocReidxGraph MkLocReidxGraph MkLocMeetGraph
                                                    MkLocReidxGraph MkLocReidxGraph
                                                    (MkTriIffSpec MkLocImpGraph MkLocImpGraph MkLocMeetGraph)
                                                    MkLocForallGraph MkLocMeetGraph
                                            w1 = triPbP1Mor boolTripos f p prodW fstW sndW spFW spPW eqW p1W
                                            w2 = triPbP2Mor boolTripos f p prodW fstW sndW spFW spPW eqW p2W
                                            over1 = triMorEqSym (triBangUnique boolTripos isTop MkLocReidxGraph w1)
                                            over2 = triBangUnique boolTripos isTop MkLocReidxGraph (compTriMor boolTripos p w2 Sigma.locComp)
                                            proj = mkTriSliceMor boolTripos w2 Sigma.locComp (triMorEqTrans boolTripos over2 over1)
                                            section = triPullPiFwd boolTripos pc f p p
                                                prodW fstW sndW spFW spPW eqW p1W
                                                prodAC pow prodBP fstBP sec sub Sigma.locComp
                                                proj MkLocReidxGraph lamInput Sigma.locPair
                                            pbSection = triPullMor boolTripos f p q
                                                prodW fstW sndW spFW spPW eqW p1W p2W
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                section Sigma.locComp Sigma.locPair
                                            leftBase = triBangUnique boolTripos isTop MkLocReidxGraph (compTriMor boolTripos f p Sigma.locComp)
                                            rightBase = triIdRight boolTripos p Sigma.locComp
                                            intoW = triPbFactorMor boolTripos f p prodW fstW sndW spFW spPW eqW
                                                p (idTriMor boolTripos (tmDom p)) Sigma.locPair Sigma.locComp Sigma.locComp
                                                (triMorEqTrans boolTripos leftBase (triMorEqSym rightBase))
                                            intoQ = compTriMor boolTripos (tsmMor pbSection) intoW Sigma.locComp
                                            evaluation = triPullPiBwd boolTripos f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                (triSliceId boolTripos q)
                                                Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            direct = triSliceComp boolTripos p slG evaluation Sigma.locComp
                                            (action, beta) = triPiMor boolTripos pc f p p
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                slG Sigma.locComp MkLocReidxGraph lamSpec Sigma.locPair
                                                Sigma.locComp MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            (action', _) = triPiMor boolTripos pc f p p
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                slG' Sigma.locComp MkLocReidxGraph lamSpec Sigma.locPair
                                                Sigma.locComp MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            back = triPullPiBwd boolTripos f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                action Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            back' = triPullPiBwd boolTripos f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                action' Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            cong = triPiMorCong boolTripos Sigma.locComp Sigma.locComp
                                                MkLocReidxGraph MkLocReidxGraph lamSpec lamSpec Sigma.locPair Sigma.locPair sameG
                                            backCong = triPullPiBwdCong boolTripos
                                                Sigma.locComp MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                Sigma.locComp MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph cong
                                            (identityAction, _) = triPiMor boolTripos pc f p p
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                (triSliceId boolTripos p) Sigma.locComp MkLocReidxGraph lamSpec Sigma.locPair
                                                Sigma.locComp MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            pullAction = triPullMor boolTripos f q q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q p2Q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                action Sigma.locComp Sigma.locPair
                                            rhs = triSliceComp boolTripos p evaluation pullAction Sigma.locComp
                                            counitLaw = localPiCounit (tsmMor action) (tsmMor back) (tsmMor rhs)
                                            twiceAction = triSliceComp boolTripos q action action Sigma.locComp
                                            twiceBack = triPullPiBwd boolTripos f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                twiceAction Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            twiceRhs = triSliceComp boolTripos p back pullAction Sigma.locComp
                                            twiceLaw = localPiPrecompose (tsmMor twiceBack) (tsmMor twiceRhs)
                                            slConst =
                                                mkTriSliceMor boolTripos boolConstFalse Sigma.locComp
                                                    (triBangUnique boolTripos isTop MkLocReidxGraph (compTriMor boolTripos p boolConstFalse Sigma.locComp))
                                            composedInput = triSliceComp boolTripos p slConst slG Sigma.locComp
                                            reversedInput = triSliceComp boolTripos p slG slConst Sigma.locComp
                                            (constAction, betaConst) = triPiMor boolTripos pc f p p
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                slConst Sigma.locComp MkLocReidxGraph lamSpec Sigma.locPair
                                                Sigma.locComp MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            (composedDirect, betaComposed) = triPiMor boolTripos pc f p p
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                composedInput Sigma.locComp MkLocReidxGraph lamSpec Sigma.locPair
                                                Sigma.locComp MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            (reversedAction, _) = triPiMor boolTripos pc f p p
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                reversedInput Sigma.locComp MkLocReidxGraph lamSpec Sigma.locPair
                                                Sigma.locComp MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            composedAction = triSliceComp boolTripos q constAction action Sigma.locComp
                                            constBack = triPullPiBwd boolTripos f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                constAction Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            composedBack = triPullPiBwd boolTripos f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                composedAction Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            directBack = triPullPiBwd boolTripos f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                composedDirect Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            reversedBack = triPullPiBwd boolTripos f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                reversedAction Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            constAfterPull = triSliceComp boolTripos p constBack pullAction Sigma.locComp
                                            precomposeConst = localPiPrecompose (tsmMor composedBack) (tsmMor constAfterPull)
                                            etaComposed = triPullPiRoundTripR boolTripos pc f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                composedAction Sigma.locComp MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                MkLocReidxGraph lamSpec Sigma.locPair
                                            etaDirect = triPullPiRoundTripR boolTripos pc f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                composedDirect Sigma.locComp MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                MkLocReidxGraph lamSpec Sigma.locPair
                                            composition = piCompositionFromPrecompose boolTripos
                                                (tsmMor pullAction) (tsmMor evaluation) (tsmMor evaluation) (tsmMor slG) (tsmMor slConst)
                                                Sigma.locComp Sigma.locComp Sigma.locComp
                                                Sigma.locComp Sigma.locComp Sigma.locComp
                                                Sigma.locComp Sigma.locComp Sigma.locComp
                                                precomposeConst counitLaw beta betaConst betaComposed
                                                MkLocReidxGraph MkLocReidxGraph lamSpec lamSpec Sigma.locPair Sigma.locPair etaComposed etaDirect
                                            observeComposition = triPullPiBwdCong boolTripos
                                                Sigma.locComp MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                Sigma.locComp MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph composition
                                            pullIdentity = triPullMor boolTripos f q q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q p2Q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                identityAction Sigma.locComp Sigma.locPair
                                            rhsIdentity = triSliceComp boolTripos p evaluation pullIdentity Sigma.locComp
                                            identityLaw = triPiMorId boolTripos pc f p
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                Sigma.locComp MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                Sigma.locComp MkLocReidxGraph lamSpec Sigma.locPair
                                                MkLocReidxGraph lamSpec Sigma.locPair
                                            backIdentityAction = triPullPiBwd boolTripos f p q
                                                prodQ fstQ sndQ spFQ spQQ eqQ p1Q
                                                prodAC pow prodBP fstBP sndBP sec sub Sigma.locComp
                                                identityAction Sigma.locComp MkLocReidxGraph MkLocReidxGraph
                                                MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                            backIdentityCong = triPullPiBwdCong boolTripos
                                                Sigma.locComp MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph
                                                Sigma.locComp MkLocReidxGraph MkLocMeetGraph MkLocExistsGraph MkLocReidxGraph identityLaw
                                         in ( readPiTransport intoQ (tsmMor back) (preFwd beta) (const ()) Sigma.PointFalse
                                            , readPiTransport intoQ (tsmMor direct) (preBwd beta)
                                                (\(MkLocReidx MkAWCRel (MkSatDown Refl
                                                    (MkLocExists _ MkProj12Rel (MkSatDown Refl (MkLocMeet _ evaluated))))) ->
                                                        case evaluated of
                                                            MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl
                                                                (MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr member))))) ->
                                                                    member `seq` ()
                                                )
                                                Sigma.PointTrue
                                            ) == (True, False)
                                              && ( readPiTransport intoQ (tsmMor back) (preFwd backCong) (const ()) Sigma.PointFalse
                                                 , readPiTransport intoQ (tsmMor back') (preBwd backCong) (const ()) Sigma.PointTrue
                                                 ) == (True, False)
                                              && ( readPiTransport intoQ (tsmMor backIdentityAction) (preFwd backIdentityCong) (const ()) Sigma.PointFalse
                                                 , readPiTransport intoQ (tsmMor evaluation) (preBwd backIdentityCong)
                                                     (\(MkLocReidx MkAWCRel (MkSatDown Refl
                                                         (MkLocExists _ MkProj12Rel (MkSatDown Refl (MkLocMeet _ evaluated))))) ->
                                                             case evaluated of
                                                                 MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl
                                                                     (MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr member))))) ->
                                                                         member `seq` ()
                                                     )
                                                     Sigma.PointTrue
                                                 ) == (False, True)
                                              && ( readPiTransport intoQ (tsmMor back) (preFwd counitLaw)
                                                    (\(MkLocExists (MkTripleOk _ (MkPairOk _ _) _) MkProj13Rel
                                                        (MkSatDown Refl (MkLocMeet
                                                            (MkSatDown Refl (MkLocReidx MkProj12Rel pullEdge))
                                                            (MkSatDown Refl (MkLocReidx MkProj23Rel evalEdge))))) ->
                                                            case (unHere pullEdge, unHere evalEdge) of
                                                                ( MkLocMeet (MkSatDown Refl (MkLocReidx MkPairFRel first))
                                                                    (MkSatDown Refl (MkLocReidx MkPairGRel second))
                                                                    , MkLocReidx MkAWCRel (MkSatDown Refl (MkLocExists _ MkProj12Rel
                                                                        (MkSatDown Refl (MkLocMeet _
                                                                            (MkSatDown Refl (MkLocReidx MkProj13Rel evaluated)))))) ) ->
                                                                                case (unHere first, unHere second, unHere evaluated) of
                                                                                    ( MkLocExists _ MkProj13Rel _
                                                                                        , MkLocExists _ MkProj13Rel
                                                                                            (MkSatDown Refl (MkLocMeet
                                                                                                (MkSatDown Refl (MkLocReidx MkProj12Rel secondProjection))
                                                                                                (MkSatDown Refl (MkLocReidx MkProj23Rel chosenArrow))))
                                                                                        , MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr member)) ) ->
                                                                                            case unHere secondProjection of
                                                                                                MkLocExists _ MkProj13Rel _ ->
                                                                                                    unHere chosenArrow `seq` member `seq` ())
                                                    Sigma.PointFalse
                                                 , readPiTransport intoQ (tsmMor rhs) (preBwd counitLaw)
                                                    (\(MkLocReidx MkAWCRel (MkSatDown Refl (MkLocExists _ MkProj12Rel
                                                        (MkSatDown Refl (MkLocMeet _ evaluated))))) ->
                                                            case evaluated of
                                                                MkSatDown Refl (MkLocReidx MkProj13Rel (MkSatDown Refl
                                                                    (MkLocReidx MkEvalPredRel (MkSatDown Refl (MkLocTr member))))) ->
                                                                        member `seq` ())
                                                    Sigma.PointTrue
                                                 ) == (True, False)
                                              && ( readPiTransport intoQ (tsmMor rhsIdentity) (preFwd (triMorEqRefl boolTripos)) (const ()) Sigma.PointFalse
                                                 , readPiTransport intoQ (tsmMor rhsIdentity) (preFwd (triMorEqRefl boolTripos)) (const ()) Sigma.PointTrue
                                                 ) == (False, True)
                                              && ( readPiTransport intoQ (tsmMor twiceBack) (preFwd twiceLaw)
                                                    (\edge -> withLocalCompEdge (here edge) $ \_ pullEdge evalEdge ->
                                                        case unHere pullEdge of
                                                            MkLocMeet (MkSatDown Refl (MkLocReidx MkPairFRel first))
                                                                (MkSatDown Refl (MkLocReidx MkPairGRel second)) ->
                                                                    withLocalCompEdge first $ \_ pb1 fstEdge ->
                                                                        withLocalCompEdge second $ \_ projectionEdge uEdge ->
                                                                            withLocalCompEdge projectionEdge $ \_ pb2 sndEdge ->
                                                                                unHere pb1 `seq` unHere fstEdge `seq` unHere pb2 `seq` unHere sndEdge `seq`
                                                                                unHere uEdge `seq`
                                                                                inspectBackwardSection
                                                                                    (\selection -> withLocalCompEdge (here selection) $ \_ kEdge sndZ ->
                                                                                        unHere kEdge `seq` unHere sndZ `seq` ())
                                                                                    (unHere evalEdge))
                                                    Sigma.PointFalse
                                                 , readPiTransport intoQ (tsmMor twiceRhs) (preBwd twiceLaw)
                                                    (inspectBackwardSection
                                                        (\selection -> withLocalCompEdge (here selection) $ \_ compEdge sndZ ->
                                                            withLocalCompEdge compEdge $ \_ uEdge kEdge ->
                                                                unHere uEdge `seq` unHere kEdge `seq` unHere sndZ `seq` ()))
                                                    Sigma.PointTrue
                                                 ) == (False, True)
                                              && ( readPiTransport intoQ (tsmMor rhs) (preFwd (triMorEqRefl boolTripos)) (const ()) Sigma.PointFalse
                                                 , readPiTransport intoQ (tsmMor rhs) (preFwd (triMorEqRefl boolTripos)) (const ()) Sigma.PointTrue
                                                 ) == (True, False)
                                              && ( readPiTransport intoQ (tsmMor composedBack) (preFwd observeComposition)
                                                    (inspectBackwardSection
                                                        (\selection -> withLocalCompEdge (here selection) $ \_ lifted sndEdge ->
                                                            case unHere lifted of
                                                                MkLocMeet
                                                                    (MkSatDown Refl (MkLocReidx MkPairFRel baseEdge))
                                                                    (MkSatDown Refl (MkLocReidx MkPairGRel sectionEdge)) ->
                                                                        unHere baseEdge `seq` unHere sectionEdge `seq` unHere sndEdge `seq` ()))
                                                    Sigma.PointFalse
                                                 , readPiTransport intoQ (tsmMor directBack) (preBwd observeComposition)
                                                    (inspectBackwardSection
                                                        (\selection -> withLocalCompEdge (here selection) $ \_ composed sndEdge ->
                                                            withLocalCompEdge composed $ \_ gEdge hEdge ->
                                                                unHere gEdge `seq` unHere hEdge `seq` unHere sndEdge `seq` ()))
                                                    Sigma.PointTrue
                                                 ) == (False, False)
                                              && ( readPiTransport intoQ (tsmMor reversedBack) (preFwd (triMorEqRefl boolTripos)) (const ()) Sigma.PointFalse
                                                 , readPiTransport intoQ (tsmMor reversedBack) (preFwd (triMorEqRefl boolTripos)) (const ()) Sigma.PointTrue
                                                 ) == (True, True)
