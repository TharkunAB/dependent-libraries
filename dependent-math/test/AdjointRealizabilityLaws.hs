{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}

module AdjointRealizabilityLaws (checkAdjointRealizabilityLaws) where

import Data.Algebra.Combinatory.Dependent (IsCombinatoryAlgebra (caRefl))
import Data.Algebra.Combinatory.Lowering.Dependent (skIsCombinatoryAlgebra, skLowering)
import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Category.Slice.Rel.LCCC.Dependent (SliceLCCC (..))
import Data.Category.Slice.Rel.Nat.LCCC.Dependent (natLCCC)
import Data.Category.Tripos.Dependent qualified as Tri
import Data.Category.Tripos.FromLCCC.Dependent qualified as FromLCCC
import Data.Category.Tripos.LCCC.Dependent qualified as TriLCCC
import Data.Category.Tripos.Topos.Dependent qualified as TriTopos
import Data.Combinator.Confluence.Dependent (CombConv)
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Decision (Dec (..))
import Data.Logic.Adjoint.DependentLNL.Dependent qualified as DepLNL
import Data.Logic.Adjoint.Herbelin.Dependent qualified as Herb
import Data.Logic.Adjoint.Mode.Dependent qualified as AdjMode
import Data.Logic.Adjoint.NatDed.Dependent qualified as AdjND
import Data.Logic.Adjoint.Sequent.Dependent qualified as AdjSeq
import Data.Logic.Hilbert.OnePoint.Dependent qualified as OnePt
import Data.Logic.SystemT.Dependent qualified as SysT
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.Dependent (selfAssembly)
import Data.Realizability.Assembly.LCCC.Dependent qualified as Asm
import Data.Realizability.Assembly.Tripos.Dependent qualified as AsmTri
import Data.Realizability.SystemT.Dependent qualified as RealSysT
import Data.Realizability.Topos.Embed.Dependent (asmToRTObj)
import Data.Realizability.Topos.Functor.Dependent qualified as RTFun
import Data.Realizability.Topos.Geometric.Dependent qualified as RTGeo
import Data.Realizability.Topos.Limits.Dependent qualified as RT
import Data.Realizability.Tripos.Dependent qualified as RealTri
import Data.Realizability.Tripos.Topos.Dependent qualified as RealTriTopos
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void)
import PiTransposeLaws (checkPiAction, checkPiForwardRepresentative, checkPiTransposeRepresentative)
import SigmaNaturalityLaws (checkSigmaNaturality)

checkAdjointLogic :: Bool
checkAdjointLogic =
    let n0 = Zero
        n1 = Succ n0
        modesOk =
            (case AdjMode.lnlModeTheory of AdjMode.MkModeTheory{} -> True)
                && (case AdjMode.affineModeTheory of AdjMode.MkModeTheory{} -> True)
                && (case AdjMode.laxModeTheory of AdjMode.MkModeTheory{} -> True)
                && (case AdjMode.cbpvModeTheory of AdjMode.MkModeTheory{} -> True)
        seqOk =
            const True AdjSeq.cutElim
                && const True AdjSeq.shiftAdjRight
                && const True AdjSeq.shiftAdjLeft
        ndOk =
            const True AdjND.checkToSeqCutFree
                && const True AdjND.stepCheck
        herbOk =
            ( case Herb.herbelinCollapse n0 n1 of
                Herb.MkDerivableCC _ -> True
            )
                && ( case Herb.herbelinTypedEtaCollapse n0 n1 of
                        Herb.MkDerivableT _ -> True
                   )
        lnlOk =
            let _nonDeg :: DepLNL.DerivableU '[] (DepLNL.UFEq (DepLNL.UVar Zero) (DepLNL.UVar (Succ Zero))) -> Void
                _nonDeg = DepLNL.modeSeparatedNonDegenerate n0 n1 Refl
                _boolDist :: DepLNL.DerivableU '[] (DepLNL.UFEq (DepLNL.UBool True) (DepLNL.UBool False)) -> Void
                _boolDist = DepLNL.modeSeparatedBoolDistinct
                _consist :: DepLNL.DerivableU '[] DepLNL.UFBot -> Void
                _consist = DepLNL.modeSeparatedConsistent
             in case DepLNL.herbelinCollapseVsModeSeparation n0 n1 Refl of
                    DepLNL.MkCollapseContrast (Herb.MkDerivableCC _) (Herb.MkDerivableT _) _ -> True
     in modesOk && seqOk && ndOk && herbOk && lnlOk

-- | A computation that returns a proof with a Boolean witness.
type ZetaResult = DepLNL.CFF (DepLNL.UFSigma DepLNL.UFTop)

-- | Return a proof with the supplied Boolean witness.
returnWitness ::
    foreach (b :: Bool) ->
    DepLNL.HasTypeC g d (DepLNL.CReturn (DepLNL.UPPair (DepLNL.UBool b) DepLNL.UPUnit)) ZetaResult
returnWitness b =
    DepLNL.HTCReturn
        (DepLNL.UFSigma DepLNL.UFTop)
        (DepLNL.UPPair (DepLNL.UBool b) DepLNL.UPUnit)
        (DepLNL.HTUPair DepLNL.UFTop (DepLNL.UBool b) DepLNL.UPUnit DepLNL.HTUUnit)

-- | Bind a returned witness in another computation of the same result type.
bindWitness ::
    DepLNL.HasTypeC g d c ZetaResult ->
    DepLNL.HasTypeC (DepLNL.UFSigma DepLNL.UFTop : DepLNL.shiftPrfCtxU Zero g) (DepLNL.shiftPrfCtxC Zero d) b ZetaResult ->
    DepLNL.HasTypeC g d (DepLNL.CLet c b) ZetaResult
bindWitness = DepLNL.HTCLet (DepLNL.UFSigma DepLNL.UFTop) (DepLNL.CFF (DepLNL.UFSigma DepLNL.UFTop))

-- | Both Boolean witnesses survive return, bind, and substitution.
checkReturnBindBeta :: Bool
checkReturnBindBeta =
    let check ::
            DepLNL.StepC c c' ->
            DepLNL.HasTypeC '[] '[] c ZetaResult ->
            DepLNL.HasTypeC '[] '[] c' ZetaResult ->
            Bool ->
            Bool
        check step before after witness =
            step `seq`
                ( checkWith (const False)
                    && checkWith (const True)
                    && checkWith (either (const False) (const True))
                    && checkWith (either (const True) (const False))
                )
          where
            checkWith k = run before k == k expected && run after k == k expected
            expected = if witness then Right () else Left ()
            run :: DepLNL.HasTypeC '[] '[] t ZetaResult -> (Either () () -> Bool) -> Bool
            run t = DepLNL.soundC @Bool [] [] t (Herb.EnvInit Zero) DepLNL.ValEnvNil DepLNL.VESNil DepLNL.KESNil
        body = DepLNL.HTCReturn (DepLNL.UFSigma DepLNL.UFTop) (DepLNL.UPVar Zero) (DepLNL.HTUVar DepLNL.ULZero)
     in check DepLNL.SCBetaF (bindWitness (returnWitness False) body) (returnWitness False) False
            && check DepLNL.SCBetaF (bindWitness (returnWitness True) body) (returnWitness True) True

-- | Throw selects the saved continuation and discards the let body.
checkZetaThrow :: Bool
checkZetaThrow =
    let check ::
            DepLNL.StepC c c' ->
            DepLNL.HasTypeC '[] '[ZetaResult] c ZetaResult ->
            DepLNL.HasTypeC '[] '[ZetaResult] c' ZetaResult ->
            (Either () () -> Bool) ->
            Bool
        check step before after current =
            step `seq` (run before current && run after current)
          where
            run :: DepLNL.HasTypeC '[] '[ZetaResult] t ZetaResult -> (Either () () -> Bool) -> Bool
            run t =
                DepLNL.soundC
                    @Bool
                    []
                    [DepLNL.CFF (DepLNL.UFSigma DepLNL.UFTop)]
                    t
                    (Herb.EnvInit Zero)
                    DepLNL.ValEnvNil
                    DepLNL.VESNil
                    (DepLNL.KESCons (either (const False) (const True)) DepLNL.KESNil)
        thrown = DepLNL.HTCThrow DepLNL.KLZero (returnWitness True)
        unused :: DepLNL.HasTypeC '[DepLNL.UFSigma DepLNL.UFTop] '[ZetaResult] (DepLNL.CReturn (DepLNL.UPPair (DepLNL.UBool False) DepLNL.UPUnit)) ZetaResult
        unused = error "throw evaluated the discarded let body"
     in check DepLNL.SCZetaThrow (bindWitness thrown (returnWitness False)) thrown (const False)
            && check DepLNL.SCZetaThrow (bindWitness thrown unused) thrown (error "throw invoked the current continuation")

-- | Evaluate a zeta step whose captured refutation must run the let body.
checkZetaRefutation :: Bool
checkZetaRefutation =
    let callPair :: DepLNL.HasTypeC g (ZetaResult : d) c ZetaResult -> DepLNL.HasTypeC g d (DepLNL.CCallCC c) ZetaResult
        callPair = DepLNL.HTCCallCC (DepLNL.CFF (DepLNL.UFSigma DepLNL.UFTop))
        send = DepLNL.HTCApplyNeg (DepLNL.HTCRefute DepLNL.KLZero) (returnWitness False)
        reified =
            DepLNL.wrapLetRefuteHasType
                Zero
                (DepLNL.UFSigma DepLNL.UFTop)
                (DepLNL.CFF (DepLNL.UFSigma DepLNL.UFTop))
                (DepLNL.CFF (DepLNL.UFSigma DepLNL.UFTop))
                DepLNL.ConvCRefl
                DepLNL.KLZero
                (returnWitness True)
        observe :: DepLNL.HasTypeC '[] '[] c ZetaResult -> Bool
        observe t = DepLNL.soundC @Bool [] [] t (Herb.EnvInit Zero) DepLNL.ValEnvNil DepLNL.VESNil DepLNL.KESNil (either (const False) (const True))
        preservesTrue ::
            DepLNL.StepC c c' ->
            DepLNL.HasTypeC '[] '[] c ZetaResult ->
            DepLNL.HasTypeC '[] '[] c' ZetaResult ->
            Bool
        preservesTrue step before after = step `seq` (observe before && observe after)
     in preservesTrue
            DepLNL.SCZetaLet
            (bindWitness (callPair send) (returnWitness True))
            (callPair (bindWitness (DepLNL.HTCApplyNeg reified (returnWitness False)) (returnWitness True)))
            && not (observe (callPair (bindWitness send (returnWitness True))))

-- | Check zeta below a continuation binder when the captured argument
-- type needs conversion and the final result is a domain value.
checkZetaConvertedRefutation :: Bool
checkZetaConvertedRefutation =
    let yes = DepLNL.UBool True
        test = DepLNL.UIf (DepLNL.UBool False) yes (DepLNL.UBool False)
        a = DepLNL.UFEq yes yes
        input = DepLNL.UFEq test yes
        inputC = DepLNL.CFF input
        normalize = DepLNL.SUFEqL DepLNL.SUTIfFalse
        conversion = DepLNL.ConvCStep (DepLNL.SCFF normalize)
        proof = DepLNL.UPRefl yes
        value :: forall {g} {d}. DepLNL.HasTypeC g d (DepLNL.CReturn proof) (DepLNL.CFF input)
        value =
            DepLNL.HTCReturn input proof
                (DepLNL.HTUConv proof (DepLNL.ConvUSym (DepLNL.ConvUStep normalize)) DepLNL.HTURefl)
        body :: forall {g} {d}. DepLNL.HasTypeC g d (DepLNL.CRetDom yes) DepLNL.CFDom
        body = DepLNL.HTCRetDom yes
        source =
            DepLNL.HTCLet a DepLNL.CFDom
                ( DepLNL.HTCConv conversion
                    ( DepLNL.HTCCallCC inputC
                        ( DepLNL.HTCCallCC inputC
                            (DepLNL.HTCApplyNeg (DepLNL.HTCRefute (DepLNL.KLSucc DepLNL.KLZero)) value)
                        )
                    )
                )
                body
        old :: DepLNL.KInsert (Succ Zero) inputC '[inputC] '[inputC, inputC]
        old = DepLNL.KIThere DepLNL.KIHere
        new :: DepLNL.KInsert (Succ Zero) DepLNL.CFDom '[inputC] '[inputC, DepLNL.CFDom]
        new = DepLNL.KIThere DepLNL.KIHere
        untouchedBody :: forall {g} {d}. DepLNL.HasTypeC g d (DepLNL.CRetDom yes) DepLNL.CFDom
        untouchedBody = error "replacement evaluated the untouched slot's let body"
        reified ::
            DepLNL.HasTypeC
                '[]
                '[inputC, DepLNL.CFDom]
                (DepLNL.wrapLetC (Succ Zero) (DepLNL.CRetDom yes) (DepLNL.CRefute (Succ Zero)))
                (DepLNL.CFNeg inputC)
        reified =
            DepLNL.replaceKRefuteHasType
                a inputC DepLNL.CFDom old new conversion (DepLNL.KLSucc DepLNL.KLZero) body
        matchedThrow ::
            DepLNL.HasTypeC
                '[]
                '[inputC, DepLNL.CFDom]
                (DepLNL.CThrow (Succ Zero) (DepLNL.CLet (DepLNL.CReturn proof) (DepLNL.CRetDom yes)))
                DepLNL.CFDom
        matchedThrow =
            DepLNL.replaceKThrowHasType
                a DepLNL.CFDom old new conversion (DepLNL.KLSucc DepLNL.KLZero) value body
        otherThrow ::
            DepLNL.HasTypeC '[] '[inputC, DepLNL.CFDom] (DepLNL.CThrow Zero (DepLNL.CReturn proof)) DepLNL.CFDom
        otherThrow =
            DepLNL.replaceKThrowHasType a DepLNL.CFDom old new conversion DepLNL.KLZero value untouchedBody
        otherRefute ::
            DepLNL.HasTypeC '[] '[inputC, DepLNL.CFDom] (DepLNL.CRefute Zero) (DepLNL.CFNeg inputC)
        otherRefute =
            DepLNL.replaceKRefuteHasType a inputC DepLNL.CFDom old new conversion DepLNL.KLZero untouchedBody
        observeOpen :: DepLNL.HasTypeC '[] '[inputC, DepLNL.CFDom] c DepLNL.CFDom -> Bool
        observeOpen t =
            DepLNL.soundC
                @Bool
                []
                [inputC, DepLNL.CFDom]
                t
                (Herb.EnvInit Zero)
                DepLNL.ValEnvNil
                DepLNL.VESNil
                (DepLNL.KESCons (const False) (DepLNL.KESCons id DepLNL.KESNil))
                (error "throw invoked the current continuation")
        target =
            DepLNL.HTCCallCC DepLNL.CFDom
                ( DepLNL.HTCLet a DepLNL.CFDom
                    (DepLNL.HTCConv conversion (DepLNL.HTCCallCC inputC (DepLNL.HTCApplyNeg reified value)))
                    body
                )
        observe :: DepLNL.HasTypeC '[] '[] c DepLNL.CFDom -> Bool
        observe t = DepLNL.soundC @Bool [] [] t (Herb.EnvInit Zero) DepLNL.ValEnvNil DepLNL.VESNil DepLNL.KESNil id
        check ::
            DepLNL.StepC c c' ->
            DepLNL.HasTypeC '[] '[] c DepLNL.CFDom ->
            DepLNL.HasTypeC '[] '[] c' DepLNL.CFDom ->
            Bool
        check step before after = step `seq` (observe before && observe after)
     in check DepLNL.SCZetaLet source target
            && observeOpen matchedThrow
            && not (observeOpen otherThrow)
            && not (observeOpen (DepLNL.HTCApplyNeg otherRefute value))

-- | Check continuation targets and proof-variable binding in a moved let body.
checkZetaLet :: Bool
checkZetaLet =
    let k0 = Zero
        k1 = Succ k0
        k2 = Succ k1
        k3 = Succ k2
        bindProof = DepLNL.CReturn DepLNL.UPUnit
        bound = DepLNL.CReturn (DepLNL.UPVar Zero)
        free = DepLNL.CReturn (DepLNL.UPVar (Succ Zero))
        freeShifted = DepLNL.CReturn (DepLNL.UPVar (Succ (Succ Zero)))
        body = DepLNL.CThrow k1 bound
        refuteThroughLet k u =
            DepLNL.CCallCC (DepLNL.CThrow k (DepLNL.CLet (DepLNL.CCallCC (DepLNL.CThrow k1 (DepLNL.CRefute k0))) u))
     in DepLNL.wrapLetC k0 body (DepLNL.CRefute k0) == refuteThroughLet k1 (DepLNL.CThrow k2 bound)
            && DepLNL.wrapLetC k0 body (DepLNL.CRefute k1) == DepLNL.CRefute k1
            && DepLNL.wrapLetC k0 body (DepLNL.CCallCC (DepLNL.CRefute k1))
                == DepLNL.CCallCC (refuteThroughLet k2 (DepLNL.CThrow k3 bound))
            && DepLNL.wrapLetC k0 bound (DepLNL.CLet bindProof (DepLNL.CThrow k0 bindProof))
                == DepLNL.CLet bindProof (DepLNL.CThrow k0 (DepLNL.CLet bindProof bound))
            && DepLNL.wrapLetC k0 free (DepLNL.CLam (DepLNL.CThrow k0 bindProof))
                == DepLNL.CLam (DepLNL.CThrow k0 (DepLNL.CLet bindProof freeShifted))

checkSliceAndTripos :: Bool
checkSliceAndTripos =
    let sliceOk = case natLCCC of MkSliceLCCC{} -> True
        triposOk =
            (case Tri.setPropTripos of Tri.MkTripos{} -> True)
                && (case Tri.sierpinskiTripos of Tri.MkTripos{} -> True)
                && (case Tri.boolTripos of Tri.MkTripos{} -> True)
                && (case RealTriTopos.combTermTriposTopos of TriTopos.MkTriposTopos{} -> True)
                && (case RealTriTopos.skTriposTopos of TriTopos.MkTriposTopos{} -> True)
                && (case RealTriTopos.iotaTriposTopos of TriTopos.MkTriposTopos{} -> True)
                && (case AsmTri.combTermAsmSubTriposLCCC of TriLCCC.MkTriposLCCC{} -> True)
                && (case AsmTri.skAsmSubTriposLCCC of TriLCCC.MkTriposLCCC{} -> True)
                && (case AsmTri.iotaAsmSubTriposLCCC of TriLCCC.MkTriposLCCC{} -> True)
                && (case FromLCCC.natLCCCHyperdoctrine of Tri.MkHyperdoctrine{} -> True)
                && const True FromLCCC.toposSubTripos
     in sliceOk && triposOk && checkSigmaRepresentative && checkSigmaNaturality && checkPiTransposeRepresentative && checkPiForwardRepresentative && checkPiAction

-- | The unchanged first leg of the cone.
data DiagonalEdge (p :: Tri.TriPair Bool Bool) (at :: Bool) where
    DiagonalEdge :: DiagonalEdge (Tri.MkTriPair b b) at

-- | The second leg exchanges the two points.
data SwitchEdge (p :: Tri.TriPair Bool Bool) (at :: Bool) where
    ToTrue :: SwitchEdge (Tri.MkTriPair False True) at
    ToFalse :: SwitchEdge (Tri.MkTriPair True False) at

-- | A distinct predicate presents the same second leg.
data RoutedEdge (p :: Tri.TriPair Bool Bool) (at :: Bool) where
    ViaTrue :: RoutedEdge (Tri.MkTriPair False True) at
    ViaFalse :: RoutedEdge (Tri.MkTriPair True False) at

-- | Both entailments preserve the transposition's endpoints.
switchEquiv :: TriTopos.TriMorEq (Tri.LocProp Bool) (Tri.LocEnt Bool (:~:)) Bool (Tri.AllOk Bool) Bool (Tri.AllOk Bool) SwitchEdge RoutedEdge
switchEquiv =
    Tri.MkPreEquiv
        ( Tri.MkLocEnt
            ( \_ (Tri.MkSatDown Refl edge) -> case edge of
                ToTrue -> Tri.MkSatDown Refl ViaTrue
                ToFalse -> Tri.MkSatDown Refl ViaFalse
            )
        )
        ( Tri.MkLocEnt
            ( \_ (Tri.MkSatDown Refl edge) -> case edge of
                ViaTrue -> Tri.MkSatDown Refl ToTrue
                ViaFalse -> Tri.MkSatDown Refl ToFalse
            )
        )

-- | The first projection of the pairing graph.
type PairLeft = Tri.LocReidx Bool (:~:) (Tri.TriPair Bool (Tri.TriPair Bool Bool)) (Tri.TriPair Bool Bool) (TriTopos.PairFRel Bool Bool Bool) DiagonalEdge

-- | The second projection of the pairing graph.
type PairRight rel = Tri.LocReidx Bool (:~:) (Tri.TriPair Bool (Tri.TriPair Bool Bool)) (Tri.TriPair Bool Bool) (TriTopos.PairGRel Bool Bool Bool) rel

-- | The graph of the pairing into the chosen pullback.
type SwitchPair rel = Tri.LocMeet Bool (:~:) (Tri.TriPair Bool (Tri.TriPair Bool Bool)) PairLeft (PairRight rel)

-- | Use the actual pairing specification of the forward transpose.
switchPair :: TriTopos.TriPairMorSpec (Tri.LocProp Bool) (Tri.LocMeetGraph Bool (:~:)) (Tri.LocReidxGraph Bool (:~:)) Bool Bool Bool (Tri.AllOk Bool) (Tri.AllOk Bool) (Tri.AllOk Bool) DiagonalEdge rel PairLeft (PairRight rel) (SwitchPair rel)
switchPair = TriTopos.MkTriPairMorSpec Tri.MkLocReidxGraph Tri.MkLocReidxGraph Tri.MkLocMeetGraph

-- | Read both directions on independent, asymmetric cone points.
checkSigmaRepresentative :: Bool
checkSigmaRepresentative =
    let proof = TriLCCC.triSigmaPullFwdCong Tri.boolTripos switchPair switchPair switchEquiv
        pairOk = Tri.MkPairOk Tri.MkAllOk (Tri.MkPairOk Tri.MkAllOk Tri.MkAllOk)
        left = Tri.MkSatDown Refl (Tri.MkLocReidx TriTopos.MkPairFRel (Tri.MkSatDown Refl DiagonalEdge))
        right input = Tri.MkSatDown Refl (Tri.MkLocReidx TriTopos.MkPairGRel (Tri.MkSatDown Refl input))
        fromFalse :: Tri.SatDown Bool (:~:) (SwitchPair SwitchEdge (Tri.MkTriPair False (Tri.MkTriPair False True))) True
        fromFalse = Tri.MkSatDown Refl (Tri.MkLocMeet left (right ToTrue))
        fromTrue :: Tri.SatDown Bool (:~:) (SwitchPair RoutedEdge (Tri.MkTriPair True (Tri.MkTriPair True False))) True
        fromTrue = Tri.MkSatDown Refl (Tri.MkLocMeet left (right ViaFalse))
     in case proof of
            Tri.MkPreEquiv (Tri.MkLocEnt fwd) (Tri.MkLocEnt bwd) ->
                case (fwd pairOk fromFalse, bwd pairOk fromTrue) of
                    ( Tri.MkSatDown Refl (Tri.MkLocMeet (Tri.MkSatDown Refl (Tri.MkLocReidx TriTopos.MkPairFRel (Tri.MkSatDown Refl DiagonalEdge))) (Tri.MkSatDown Refl (Tri.MkLocReidx TriTopos.MkPairGRel (Tri.MkSatDown Refl ViaTrue))))
                        , Tri.MkSatDown Refl (Tri.MkLocMeet (Tri.MkSatDown Refl (Tri.MkLocReidx TriTopos.MkPairFRel (Tri.MkSatDown Refl DiagonalEdge))) (Tri.MkSatDown Refl (Tri.MkLocReidx TriTopos.MkPairGRel (Tri.MkSatDown Refl ToFalse))))
                        ) -> True

-- | Two supported points and a point outside the PER.
data ProbePoint = ProbeLeft | ProbeRight | ProbeOutside

-- | Support in the PER.
data ProbeSupport (p :: ProbePoint) where
    SupportLeft :: ProbeSupport ProbeLeft
    SupportRight :: ProbeSupport ProbeRight

-- | Decide whether an endpoint is supported.
probeSupport :: foreach (p :: ProbePoint) -> Dec (ProbeSupport p)
probeSupport ProbeLeft = Yes SupportLeft
probeSupport ProbeRight = Yes SupportRight
probeSupport ProbeOutside = No (\p -> case p of {})

-- | A diagonal PER with support at just the first two points.
data ProbeEq (p :: ProbePoint) (q :: ProbePoint) (r :: CombTerm) where
    ProbeAt :: ProbeSupport p -> ProbeEq p p r

-- | The graph of the transposition on the two supported points.
data ProbeSwap (p :: ProbePoint) (q :: ProbePoint) (r :: CombTerm) where
    LeftToRight :: ProbeSwap ProbeLeft ProbeRight r
    RightToLeft :: ProbeSwap ProbeRight ProbeLeft r

-- | Saturation only changes the realizer of this graph.
retagProbeSwap :: ProbeSwap p q r -> ProbeSwap p q s
retagProbeSwap LeftToRight = LeftToRight
retagProbeSwap RightToLeft = RightToLeft

-- | The partial setoid realized by the combinator term model.
probeSet :: RT.RTSet CombTerm CApp CombConv ProbePoint ProbeEq
probeSet =
    RT.MkRTSet
        (\_ _ _ (ProbeAt p) -> ProbeAt p)
        (CComb CK)
        (\_ (ProbeAt p) -> ProbeAt p)
        (CComb CK)
        (\_ _ (ProbeAt p) (ProbeAt _) -> ProbeAt p)

-- | A tracked arrow that exchanges the two supported points.
probeSwap :: RT.RTMor CombTerm CApp CombConv ProbePoint ProbeEq ProbePoint ProbeEq ProbeSwap
probeSwap =
    RT.MkRTMor
        probeSet
        probeSet
        (\_ _ _ edge -> retagProbeSwap edge)
        (CComb CK)
        (\_ edge -> case edge of
            LeftToRight -> ProbeAt SupportLeft
            RightToLeft -> ProbeAt SupportRight
        )
        (CComb CK)
        (\_ edge -> case edge of
            LeftToRight -> ProbeAt SupportRight
            RightToLeft -> ProbeAt SupportLeft
        )
        (CComb CK)
        (\_ _ _ edge (ProbeAt _) (ProbeAt _) -> retagProbeSwap edge)
        (CComb CK)
        (\_ _ first second -> case (first, second) of
            (LeftToRight, LeftToRight) -> ProbeAt SupportRight
            (RightToLeft, RightToLeft) -> ProbeAt SupportLeft
        )
        (CComb CK)
        (\_ (ProbeAt p) -> case p of
            SupportLeft -> RT.MkSomeRel LeftToRight
            SupportRight -> RT.MkSomeRel RightToLeft
        )

-- | Read whether the target of an edge is the right point.
targetIsRight :: ProbeSwap p q r -> Bool
targetIsRight LeftToRight = True
targetIsRight RightToLeft = False

-- | Read whether the target of an identity edge is the right point.
identityIsRight :: ProbeEq p q r -> Bool
identityIsRight (ProbeAt SupportLeft) = False
identityIsRight (ProbeAt SupportRight) = True

-- | Exercise both directions of unit naturality on independently obtained
-- composite edges. The identity arrow gives a separate control.
checkEquivAt :: ProbeSupport p -> (Bool, Bool, Bool)
checkEquivAt point =
    let k = CComb CK
        s = CComb CS
        ca = combTermIsCombinatoryAlgebra
        support =
            RealTriTopos.MkTriToRTEq Tri.MkAllOk Tri.MkAllOk
                (RT.satPredIntro ca k (RealTriTopos.MkRTToTriEq (ProbeAt point)))
        mapped = RealTriTopos.triMorToRTMor k s ca (RealTriTopos.rtMorToTriMor k s ca probeSwap)
     in case RealTriTopos.rtEquivUnit k s ca probeSet of
            RT.MkRTIso unit _ _ _ ->
                case ( RT.compRT k s ca unit probeSwap
                     , RT.compRT k s ca mapped unit
                     , RealTriTopos.rtEquivUnitNat k s ca probeSwap
                     , RT.idRT k s ca probeSet
                     ) of
                    ( RT.MkRTMor _ _ _ _ _ _ _ _ _ _ _ lTrack lTotal
                        , RT.MkRTMor _ _ _ _ _ _ _ _ _ _ _ rTrack rTotal
                        , RT.MkRTMorEq _ forward _ backward
                        , RT.MkRTMor _ _ _ _ _ _ _ _ _ _ _ _ idTotal
                        ) ->
                            case (lTotal k support, rTotal k support, idTotal k (ProbeAt point)) of
                                (RT.MkSomeRel left, RT.MkSomeRel right, RT.MkSomeRel same) ->
                                    case (forward (CApp lTrack k) left, backward (CApp rTrack k) right) of
                                        ( RT.MkRTComp (RealTriTopos.MkTriToRTRel _ _ (RT.MkSatPred _ _ (RealTriTopos.MkRTToTriRel edgeR))) _
                                            , RT.MkRTComp _ edgeL
                                            ) -> (targetIsRight edgeR, targetIsRight edgeL, identityIsRight same)

-- | The two naturality directions track a nonidentity arrow.
checkRTEquivalence :: Bool
checkRTEquivalence =
    case (probeSupport ProbeLeft, probeSupport ProbeRight, probeSupport ProbeOutside) of
        (Yes left, Yes right, No _) ->
            checkEquivAt left == (True, True, False)
                && checkEquivAt right == (False, False, True)
        _ -> False

-- | The Set graph of the transposition, with its endpoint witness retained.
data AsmProbeSwap (p :: ProbePoint) (q :: ProbePoint) where
    MkAsmProbeSwap :: ProbeSwap p q (CComb CK) -> AsmProbeSwap p q

-- | The transposition as a function between restricted Set carriers.
probeSwapFunction :: Tri.SetFun ProbePoint ProbePoint ProbeSupport ProbeSupport AsmProbeSwap
probeSwapFunction =
    Tri.MkSetFun
        (\point -> case point of
            SupportLeft -> Tri.MkSomeRelOut SupportRight (MkAsmProbeSwap LeftToRight)
            SupportRight -> Tri.MkSomeRelOut SupportLeft (MkAsmProbeSwap RightToLeft)
        )
        (\_ first second -> case (first, second) of
            (MkAsmProbeSwap LeftToRight, MkAsmProbeSwap LeftToRight) -> Refl
            (MkAsmProbeSwap RightToLeft, MkAsmProbeSwap RightToLeft) -> Refl
        )
        (\_ edge -> case edge of
            MkAsmProbeSwap LeftToRight -> SupportRight
            MkAsmProbeSwap RightToLeft -> SupportLeft
        )

-- | The chosen assembly has the same support as the PER probe.
type ProbeAsmReal = AsmTri.CodiscOkReal CombTerm ProbePoint ProbeSupport

-- | Realizability on the pullback of identity along transposition.
type ProbePullbackReal =
    Asm.AsmPbReal CombTerm CApp (CComb CK) (CComb CS)
        ProbePoint ProbeAsmReal ProbePoint ProbeAsmReal ProbePoint
        (Tri.IdRel ProbePoint) AsmProbeSwap

-- | Realizability on the iterated pullback in the domain of the Σ comparison.
type ProbeSigmaLeft =
    Asm.AsmPbReal CombTerm CApp (CComb CK) (CComb CS)
        ProbePoint ProbeAsmReal (RT.RTPair ProbePoint ProbePoint) ProbePullbackReal ProbePoint
        AsmProbeSwap (Asm.AsmPbFstGr ProbePoint ProbePoint (:~:))

-- | Realizability on the pullback in the codomain of the Σ comparison.
type ProbeSigmaRight =
    Asm.AsmPbReal CombTerm CApp (CComb CK) (CComb CS)
        ProbePoint ProbeAsmReal ProbePoint ProbeAsmReal ProbePoint
        (Asm.AsmCompGr ProbePoint ProbePoint ProbePoint AsmProbeSwap (Tri.IdRel ProbePoint)) AsmProbeSwap

-- | Apply the two Σ comparison arrows at a point in the changed fiber.
-- Check the forward projection and the recovered intermediate point.
checkSigmaAt ::
    forall {p :: ProbePoint} {q :: ProbePoint}.
    ProbeSupport p -> ProbeSupport q -> ProbeSwap p q (CComb CK) -> (Bool, Bool)
checkSigmaAt point image edge =
    let k = CComb CK
        s = CComb CS
        ca = combTermIsCombinatoryAlgebra
        identity = AsmTri.codiscOkAsmMor k s ca Tri.idSetFun
        swap = AsmTri.codiscOkAsmMor k s ca probeSwapFunction
        lhs :: ProbeSigmaLeft (RT.MkRTPair p (RT.MkRTPair q p)) (CComb CK)
        lhs =
            Asm.MkAsmPbReal
                (AsmTri.MkCodiscOkReal point)
                (Asm.MkAsmPbReal (AsmTri.MkCodiscOkReal image) (AsmTri.MkCodiscOkReal point)
                    Tri.MkIdRel (MkAsmProbeSwap edge))
                (MkAsmProbeSwap edge)
                (Asm.MkAsmPbFstGr Refl)
        rhs :: ProbeSigmaRight (RT.MkRTPair p p) (CComb CK)
        rhs =
            Asm.MkAsmPbReal (AsmTri.MkCodiscOkReal point) (AsmTri.MkCodiscOkReal point)
                (Asm.MkAsmCompGr (MkAsmProbeSwap edge) Tri.MkIdRel) (MkAsmProbeSwap edge)
        middle ::
            Asm.AsmPbSndGr ProbePoint (RT.RTPair ProbePoint ProbePoint)
                (Asm.AsmPbEq ProbePoint ProbePoint (:~:) (:~:))
                (RT.MkRTPair p (RT.MkRTPair q p)) (RT.MkRTPair q p)
        middle = Asm.MkAsmPbSndGr (Asm.MkAsmPbEq Refl Refl)
     in case Asm.asmBeckChevalleySigma k s ca identity swap (Asm.MkAsmSliceObj swap) of
            Asm.MkAsmSliceIso
                (Asm.MkAsmSliceMor _ _ (Asm.MkAsmSetMor _ _ fTotal _ _ _ fTrack) (Asm.MkAsmSetMorEq fLeg))
                (Asm.MkAsmSliceMor _ _ (Asm.MkAsmSetMor _ _ bTotal _ _ _ _) _)
                _
                _ ->
                    case (fTotal k lhs, bTotal k rhs) of
                        (Asm.MkSomeAsmVal fwd, Asm.MkSomeAsmVal (Asm.MkBCSigmaBwdGr _ (MkAsmProbeSwap backEdge) _)) ->
                            case fLeg k lhs
                                (Asm.MkAsmCompGr fwd (Asm.MkAsmPbSndGr Refl))
                                (Asm.MkAsmCompGr middle (Asm.MkAsmPbSndGr Refl)) of
                                Refl ->
                                    case fTrack k lhs fwd of
                                        Asm.MkAsmPbReal _ _ (Asm.MkAsmCompGr (MkAsmProbeSwap frontEdge) Tri.MkIdRel) _ ->
                                            (targetIsRight frontEdge, targetIsRight backEdge)

-- | In each fiber the intermediate point is its opposite.
checkAssemblySigma :: Bool
checkAssemblySigma =
    checkSigmaAt SupportLeft SupportRight LeftToRight == (True, True)
        && checkSigmaAt SupportRight SupportLeft RightToLeft == (False, False)

-- | A transposition edge in the opposite direction.
reverseProbeSwap :: ProbeSwap p q r -> ProbeSwap q p r
reverseProbeSwap LeftToRight = RightToLeft
reverseProbeSwap RightToLeft = LeftToRight

-- | Realizability on sections of transposition over the identity.
type ProbeSectionReal =
    Asm.AsmPiReal CombTerm CApp (CComb CK) (CComb CS)
        ProbePoint (:~:) ProbeAsmReal ProbePoint ProbeAsmReal ProbePoint (:~:) ProbeAsmReal
        (Tri.IdRel ProbePoint) AsmProbeSwap

-- | Realizability on the reindexed dependent product.
type ProbePiLeft =
    Asm.AsmPbReal CombTerm CApp (CComb CK) (CComb CS)
        (RT.RTPair ProbePoint (Asm.AsmSecRel ProbePoint ProbePoint)) ProbeSectionReal
        ProbePoint ProbeAsmReal ProbePoint
        (Asm.AsmPiProjGr ProbePoint ProbePoint ProbePoint (:~:)) AsmProbeSwap

-- | Evaluate the compared section in a nonempty changed fiber.
-- The result carries the original section value and the new point over the base.
checkPiAt ::
    forall {p :: ProbePoint} {q :: ProbePoint}.
    ProbeSupport p -> ProbeSupport q -> ProbeSwap p q (CComb CK) -> (Bool, Bool)
checkPiAt point image edge =
    let k = CComb CK
        s = CComb CS
        ca = combTermIsCombinatoryAlgebra
        identity = AsmTri.codiscOkAsmMor k s ca Tri.idSetFun
        swap = AsmTri.codiscOkAsmMor k s ca probeSwapFunction
        pullback :: ProbePullbackReal (RT.MkRTPair q p) (CComb CK)
        pullback =
            Asm.MkAsmPbReal (AsmTri.MkCodiscOkReal image) (AsmTri.MkCodiscOkReal point)
                Tri.MkIdRel (MkAsmProbeSwap edge)
        source :: ProbePiLeft (RT.MkRTPair (RT.MkRTPair q AsmProbeSwap) p) (CComb CK)
        source =
            Asm.MkAsmPbReal
                (Asm.MkAsmPiReal
                    (AsmTri.MkCodiscOkReal image)
                    (\_ (AsmTri.MkCodiscOkReal i) _ -> case Tri.sfTotal probeSwapFunction i of
                        Tri.MkSomeRelOut _ section -> Asm.MkSomeAsmVal section
                    )
                    (\_ _ _ (MkAsmProbeSwap section) -> MkAsmProbeSwap (reverseProbeSwap section))
                    (\_ _ (AsmTri.MkCodiscOkReal i) _ _ Refl -> Tri.sfFun probeSwapFunction i)
                    (\_ (AsmTri.MkCodiscOkReal i) _ section ->
                        AsmTri.MkCodiscOkReal (Tri.sfCodOk probeSwapFunction i section)
                    )
                )
                (AsmTri.MkCodiscOkReal point)
                (Asm.MkAsmPiProjGr Refl)
                (MkAsmProbeSwap edge)
     in case Asm.asmBeckChevalleyPi k s ca identity swap (Asm.MkAsmSliceObj swap) of
            Asm.MkAsmSliceIso
                (Asm.MkAsmSliceMor _ _ (Asm.MkAsmSetMor _ _ fTotal _ _ fTracker fTrack) _)
                (Asm.MkAsmSliceMor _ _ (Asm.MkAsmSetMor _ _ bTotal _ _ _ _) _)
                _
                _ ->
                    case fTotal k source of
                        Asm.MkSomeAsmVal fwd@(Asm.MkBCPiFwdGr (Asm.MkAsmPiEq baseEq _ pullBackEq)) ->
                            let sectionReal = fTrack k source fwd
                             in case (sectionReal, bTotal (CApp fTracker k) sectionReal) of
                                    ( Asm.MkAsmPiReal _ secTotal _ _ _
                                        , Asm.MkSomeAsmVal (Asm.MkBCPiBwdGr (MkAsmProbeSwap returnedBase) _ _)
                                        ) ->
                                            let overBase = Asm.MkAsmPbSndGr baseEq
                                             in case secTotal k pullback overBase of
                                                    Asm.MkSomeAsmVal newValue ->
                                                        case pullBackEq k pullback overBase newValue of
                                                            Asm.MkSomeEq (Asm.MkBCPiFwdSec (MkAsmProbeSwap returnedValue) _ _) _ ->
                                                                (targetIsRight returnedValue, targetIsRight returnedBase)

-- | The changed fiber selects a section value independently of its base image.
checkAssemblyPi :: Bool
checkAssemblyPi =
    checkPiAt SupportLeft SupportRight LeftToRight == (False, True)
        && checkPiAt SupportRight SupportLeft RightToLeft == (True, False)

-- | Compare the first projection after lowering with the lowered first
-- projection. Observe the second projection separately on the same pair.
checkLoweredProductAt :: ProbeSupport p -> ProbeSupport q -> (Bool, Bool, Bool)
checkLoweredProductAt left right =
    let k = CComb CK
        s = CComb CS
        ca = combTermIsCombinatoryAlgebra
        sk = skIsCombinatoryAlgebra
        pair =
            RTFun.MkMapRTRel k k
                (RT.MkRTProdEq (ProbeAt left) (ProbeAt right))
                (caRefl sk k) (caRefl sk k)
     in case RTGeo.skLoweringGeometricMorphism of
            MkExists _ (RTGeo.MkRTGeometricMorphism inverseObject inverseArrow _ productIso _ _ _ _ _ _ _ _) ->
                case productIso probeSet probeSet of
                    RT.MkRTIso toProduct _ _ _ ->
                        let mapped = inverseObject probeSet
                         in case ( RT.compRT k s sk toProduct (RT.rtFstMor k s sk mapped mapped)
                                 , inverseArrow (RT.rtFstMor k s ca probeSet probeSet)
                                 , RT.compRT k s sk toProduct (RT.rtSndMor k s sk mapped mapped)
                                 , RTFun.rtMapPreservesProdFst k s k s ca sk skLowering probeSet probeSet
                                 ) of
                                ( RT.MkRTMor _ _ _ _ _ _ _ _ _ _ _ lTrack lTotal
                                    , RT.MkRTMor _ _ _ _ _ _ _ _ _ _ _ rTrack rTotal
                                    , RT.MkRTMor _ _ _ _ _ _ _ _ _ _ _ _ sndTotal
                                    , RT.MkRTMorEq _ forward _ backward
                                    ) ->
                                        case (lTotal k pair, rTotal k pair, sndTotal k pair) of
                                            (RT.MkSomeRel leftEdge, RT.MkSomeRel rightEdge, RT.MkSomeRel sndEdge) ->
                                                case (forward (CApp lTrack k) leftEdge, backward (CApp rTrack k) rightEdge, sndEdge) of
                                                    ( RTFun.MkMapRTRel _ _ (RT.MkRTFstRel firstFwd _) _ _
                                                        , RT.MkRTComp _ (RT.MkRTFstRel (RTFun.MkMapRTRel _ _ firstBwd _ _) _)
                                                        , RT.MkRTComp _ (RT.MkRTSndRel _ (RTFun.MkMapRTRel _ _ second _ _))
                                                        ) -> (identityIsRight firstFwd, identityIsRight firstBwd, identityIsRight second)

-- | Lowering commutes with the first projection on pairs of distinct points.
checkLoweredProduct :: Bool
checkLoweredProduct =
    checkLoweredProductAt SupportLeft SupportRight == (False, False, True)
        && checkLoweredProductAt SupportRight SupportLeft == (True, True, False)

checkRealizability :: Bool
checkRealizability =
    let kTerm = CComb CK
        sTerm = CComb CS
        sysTTerm :: OnePt.TTerm
        sysTTerm = OnePt.TApp (OnePt.TApp OnePt.TK OnePt.TZ) OnePt.TZ
        sysTTy :: SysT.HasSysT (OnePt.TApp (OnePt.TApp OnePt.TK OnePt.TZ) OnePt.TZ) OnePt.TNat
        sysTTy =
            SysT.HTApp
                (Is OnePt.TNat)
                (SysT.HTApp (Is OnePt.TNat) (SysT.HTK (Is OnePt.TNat) (Is OnePt.TNat)) SysT.HTZ)
                SysT.HTZ
        sysTOk =
            case RealSysT.realizeSysT kTerm sTerm kTerm (CComb CJ) RealSysT.recMhs RealSysT.mhsSysT sysTTerm OnePt.TNat sysTTy of
                RealSysT.MkNatReal Zero _ -> True
                RealSysT.MkNatReal (Succ _) _ -> False
        realOk =
            (case asmToRTObj (CComb CK) (CComb CS) combTermIsCombinatoryAlgebra (selfAssembly combTermIsCombinatoryAlgebra) of _ -> True)
                && ( case AsmTri.asmSetToTriObj
                        (CComb CK)
                        (CComb CS)
                        combTermIsCombinatoryAlgebra
                        (Asm.assemblyToAsmSet (selfAssembly combTermIsCombinatoryAlgebra)) of
                        _ -> True
                   )
                && (case RealTri.combTermTripos of Tri.MkTripos{} -> True)
                && (case RealTri.skTripos of Tri.MkTripos{} -> True)
                && (case RealTri.iotaTripos of Tri.MkTripos{} -> True)
                && (case AsmTri.combTermAsmSubTriposEquivPA of AsmTri.MkTriposEquivAsmPA{} -> True)
                && (case AsmTri.skAsmSubTriposEquivPA of AsmTri.MkTriposEquivAsmPA{} -> True)
                && (case AsmTri.iotaAsmSubTriposEquivPA of AsmTri.MkTriposEquivAsmPA{} -> True)
                && (case AsmTri.skLoweringTriposGeomBridge of MkExists _ _ -> True)
     in sysTOk && realOk && checkRTEquivalence && checkAssemblySigma && checkAssemblyPi && checkLoweredProduct

checkAdjointRealizabilityLaws :: Bool
checkAdjointRealizabilityLaws =
    checkAdjointLogic
        && checkReturnBindBeta
        && checkZetaThrow
        && checkZetaLet
        && checkZetaRefutation
        && checkZetaConvertedRefutation
        && checkSliceAndTripos
        && checkRealizability
