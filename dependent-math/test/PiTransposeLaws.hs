{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}

module PiTransposeLaws (checkPiAction, checkPiForwardRepresentative, checkPiTransposeRepresentative) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.LCCC.Dependent
import Data.Category.Tripos.Topos.Dependent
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
    (forall edge. target edge True -> ()) ->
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
                                withTriPb boolTripos f q $ \prodQ fstQ sndQ spFQ spQQ eqQ p1Q _ ->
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
