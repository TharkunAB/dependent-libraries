{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}

module AdjointRealizabilityLaws (checkAdjointRealizabilityLaws) where

import Data.Algebra.Combinatory.Morphism.Dependent (Exists (..))
import Data.Algebra.Combinatory.Term.Dependent (combTermIsCombinatoryAlgebra)
import Data.Category.Slice.Rel.LCCC.Dependent (SliceLCCC (..))
import Data.Category.Slice.Rel.Nat.LCCC.Dependent (natLCCC)
import Data.Category.Tripos.Dependent qualified as Tri
import Data.Category.Tripos.FromLCCC.Dependent qualified as FromLCCC
import Data.Category.Tripos.LCCC.Dependent qualified as TriLCCC
import Data.Category.Tripos.Topos.Dependent qualified as TriTopos
import Data.Combinator.Dependent (CombOp (..), CombTerm (..))
import Data.Logic.Adjoint.DependentLNL.Dependent qualified as DepLNL
import Data.Logic.Adjoint.Herbelin.Dependent qualified as Herb
import Data.Logic.Adjoint.Mode.Dependent qualified as AdjMode
import Data.Logic.Adjoint.NatDed.Dependent qualified as AdjND
import Data.Logic.Adjoint.Sequent.Dependent qualified as AdjSeq
import Data.Logic.Hilbert.OnePoint.Dependent qualified as OnePt
import Data.Logic.SystemT.Dependent qualified as SysT
import Data.Nat.Dependent (Nat (..))
import Data.Realizability.Assembly.Dependent (selfAssembly)
import Data.Realizability.Assembly.LCCC.Dependent (assemblyToAsmSet)
import Data.Realizability.Assembly.Tripos.Dependent qualified as AsmTri
import Data.Realizability.SystemT.Dependent qualified as RealSysT
import Data.Realizability.Topos.Embed.Dependent (asmToRTObj)
import Data.Realizability.Tripos.Dependent qualified as RealTri
import Data.Realizability.Tripos.Topos.Dependent qualified as RealTriTopos
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void)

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

-- | Evaluate a zeta step whose captured refutation must run the let body.
checkZetaRefutation :: Bool
checkZetaRefutation =
    let ret ::
            foreach (b :: Bool) ->
            DepLNL.HasTypeC g d (DepLNL.CReturn (DepLNL.UPPair (DepLNL.UBool b) DepLNL.UPUnit)) ZetaResult
        ret b =
            DepLNL.HTCReturn
                (DepLNL.UFSigma DepLNL.UFTop)
                (DepLNL.UPPair (DepLNL.UBool b) DepLNL.UPUnit)
                (DepLNL.HTUPair DepLNL.UFTop (DepLNL.UBool b) DepLNL.UPUnit DepLNL.HTUUnit)
        letPair ::
            DepLNL.HasTypeC g d c ZetaResult ->
            DepLNL.HasTypeC (DepLNL.UFSigma DepLNL.UFTop : DepLNL.shiftPrfCtxU Zero g) (DepLNL.shiftPrfCtxC Zero d) b ZetaResult ->
            DepLNL.HasTypeC g d (DepLNL.CLet c b) ZetaResult
        letPair = DepLNL.HTCLet (DepLNL.UFSigma DepLNL.UFTop) (DepLNL.CFF (DepLNL.UFSigma DepLNL.UFTop))
        callPair :: DepLNL.HasTypeC g (ZetaResult : d) c ZetaResult -> DepLNL.HasTypeC g d (DepLNL.CCallCC c) ZetaResult
        callPair = DepLNL.HTCCallCC (DepLNL.CFF (DepLNL.UFSigma DepLNL.UFTop))
        send = DepLNL.HTCApplyNeg (DepLNL.HTCRefute DepLNL.KLZero) (ret False)
        reified =
            DepLNL.HTCCallCC
                (DepLNL.CFNeg (DepLNL.CFF (DepLNL.UFSigma DepLNL.UFTop)))
                ( DepLNL.HTCThrow
                    (DepLNL.KLSucc DepLNL.KLZero)
                    (letPair (callPair (DepLNL.HTCThrow (DepLNL.KLSucc DepLNL.KLZero) (DepLNL.HTCRefute DepLNL.KLZero))) (ret True))
                )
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
            (letPair (callPair send) (ret True))
            (callPair (letPair (DepLNL.HTCApplyNeg reified (ret False)) (ret True)))
            && not (observe (callPair (letPair send (ret True))))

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
     in sliceOk && triposOk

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
                        (assemblyToAsmSet (selfAssembly combTermIsCombinatoryAlgebra)) of
                        _ -> True
                   )
                && (case RealTri.combTermTripos of Tri.MkTripos{} -> True)
                && (case RealTri.skTripos of Tri.MkTripos{} -> True)
                && (case RealTri.iotaTripos of Tri.MkTripos{} -> True)
                && (case AsmTri.combTermAsmSubTriposEquivPA of AsmTri.MkTriposEquivAsmPA{} -> True)
                && (case AsmTri.skAsmSubTriposEquivPA of AsmTri.MkTriposEquivAsmPA{} -> True)
                && (case AsmTri.iotaAsmSubTriposEquivPA of AsmTri.MkTriposEquivAsmPA{} -> True)
                && (case AsmTri.skLoweringTriposGeomBridge of MkExists _ _ -> True)
     in sysTOk && realOk

checkAdjointRealizabilityLaws :: Bool
checkAdjointRealizabilityLaws =
    checkAdjointLogic && checkZetaLet && checkZetaRefutation && checkSliceAndTripos && checkRealizability
