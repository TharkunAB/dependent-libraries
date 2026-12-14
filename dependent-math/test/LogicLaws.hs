{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

module LogicLaws (checkLogicLaws) where

import Data.Logic.Hilbert.Certificate.Dependent qualified as Cert
import Data.Logic.Hilbert.Certificate.Properties.Dependent qualified as CertP
import Data.Logic.Hilbert.Dependent qualified as Hilb
import Data.Logic.Hilbert.FiniteModels.Dependent qualified as FM
import Data.Logic.Hilbert.OnePoint.Dependent qualified as OnePt
import Data.Logic.Hilbert.OnePoint.LinearBasis.Dependent qualified as OnePtL
import Data.Logic.Hilbert.Substructural.Properties.Dependent qualified as SubP
import Data.Logic.LF.Dag.Dependent qualified as LFDag
import Data.Logic.LF.Dag.Properties.Dependent qualified as LFDagP
import Data.Logic.LF.Dependent qualified as LF
import Data.Logic.LF.Properties.Dependent qualified as LFP
import Data.Logic.SystemT.Confluence.Dependent qualified as SysTConf
import Data.Logic.SystemT.Dependent qualified as SysT
import Data.Logic.SystemT.Open.Dependent qualified as SysTOpen
import Data.Logic.SystemT.Relation.Dependent qualified as SysTRel
import Data.Logic.SystemT.StrongNormalization.Dependent qualified as SysTSN
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Relation.Rewriting.Dependent qualified as Rw
import Data.Retained.Dependent (Is (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))

reveal :: forall {a}. foreach (x :: a) -> Inspect x
reveal x = Reveal x Refl

checkCertSound :: foreach (tier :: Hilb.Tier) (cert :: Cert.HilbertCert) -> (Hilb.Form -> Bool) -> Bool
checkCertSound tier cert okForm = case reveal (Cert.checkHilbertCert tier cert) of
    Reveal (Just f) eq ->
        okForm f
            && case CertP.checkHilbertCertSound tier cert f eq of
                CertP.MkSomeClosedHilbert _ _ -> True
    Reveal Nothing _ -> False

checkLFTreeBridge :: foreach (sig :: LF.LFSig) (ctx :: LF.LFCtx) (obj :: LF.LFObj) (ty :: LF.LFFam) -> Bool
checkLFTreeBridge sig ctx obj ty = case reveal (LF.checkLFObj sig ctx obj ty) of
    Reveal True eq -> case LFP.checkLFObjSound sig ctx obj ty eq of _ -> True
    Reveal False _ -> False

checkLFDagBridge :: foreach (sig :: LF.LFSig) (dag :: LFDag.LFDag) (ty :: LF.LFFam) -> Bool
checkLFDagBridge sig dag ty = case reveal (LFDag.checkLFDag sig dag ty) of
    Reveal True eq -> case LFDagP.checkLFDagToLF sig dag ty eq of _ -> True
    Reveal False _ -> False

checkHilbert :: Bool
checkHilbert =
    let fId = Hilb.FArr (Hilb.FAtom Zero) (Hilb.FAtom Zero)
        isIdForm :: Hilb.Form -> Bool
        isIdForm (Hilb.FArr a b) = Hilb.eqForm a b
        isIdForm (Hilb.FAtom _) = False
        certOk =
            checkCertSound Hilb.TierBCI CertP.certIdentityBCI (`Hilb.eqForm` fId)
                && checkCertSound Hilb.TierSK CertP.certIdentitySK isIdForm
                && checkCertSound Hilb.TierBCI CertP.certComposeBB_BCI (const True)
                && ( case CertP.certBitsRoundTrip CertP.certIdentitySK of
                        Refl -> Cert.decodeCertBits (Cert.encodeCertBits CertP.certIdentitySK) == Just CertP.certIdentitySK
                   )
                && ( case CertP.certBitsRoundTrip CertP.certComposeBB_BCI of
                        Refl -> True
                   )
        fmOk =
            const True FM.noBCIDerivK
                && const True FM.noBCIDerivW
                && const True FM.noBCKDerivW
                && const True FM.noBCIWDerivK
                && const True FM.noPeirceSK
        onePtOk =
            ( case OnePtL.betaBitsRoundTrip (OnePt.BApp OnePt.BLeaf OnePt.BLeaf) of
                Refl -> True
            )
                && const True OnePtL.iotaIotaUntypable
                && (case SubP.etaOmegaWhnfPreservedSK of _ -> True)
                && const True SubP.hOmegaSKDiverges
     in certOk && fmOk && onePtOk

checkLF :: Bool
checkLF =
    let lfTreeOk =
            checkLFTreeBridge LFP.sigHilbertLF [] LFP.lfProofIdObj LFP.lfProofIdTy
                && checkLFTreeBridge LFP.sigHilbertLF [] LFP.lfBetaCastObj LFP.lfBetaCastTy
        sigHilbertAtom :: LF.LFSig
        sigHilbertAtom = case LFP.sigHilbertLF of
            LF.MkLFSig ks fs rs -> LF.MkLFSig ks (fs ++ [LF.LFCon Zero]) rs
        lfDagOk =
            checkLFDagBridge sigHilbertAtom LFDagP.dagHilbertExample LFDagP.dagHilbertExampleTy
                && not (LFDag.checkLFDag sigHilbertAtom LFDagP.dagHilbertExample (LF.LFCon Zero))
                && ( case LFDagP.lfDagBitsRoundTrip LFDagP.dagHilbertExample of
                        Refl ->
                            LFDag.decodeLFDagBits (LFDag.encodeLFDagBits LFDagP.dagHilbertExample)
                                == Just LFDagP.dagHilbertExample
                   )
     in lfTreeOk && lfDagOk

checkSystemT :: Bool
checkSystemT =
    let kOneTerm :: OnePt.TTerm
        kOneTerm = OnePt.TApp (OnePt.TApp OnePt.TK (OnePt.TApp OnePt.TSucc OnePt.TZ)) OnePt.TZ
        kOneTy :: SysT.HasSysT (OnePt.TApp (OnePt.TApp OnePt.TK (OnePt.TApp OnePt.TSucc OnePt.TZ)) OnePt.TZ) OnePt.TNat
        kOneTy =
            SysT.HTApp
                (Is OnePt.TNat)
                (SysT.HTApp (Is OnePt.TNat) (SysT.HTK (Is OnePt.TNat) (Is OnePt.TNat)) (SysT.HTApp (Is OnePt.TNat) SysT.HTSucc SysT.HTZ))
                SysT.HTZ
        normOk = case SysTRel.sysTNormalizes kOneTerm kOneTy of
            SysT.MkHaltsNat (Is n) _ -> natToInt n == 1
        snOk = case SysTSN.sysTStronglyNormalizes kOneTerm OnePt.TNat kOneTy of
            _ -> True
        openK :: SysTOpen.TOpen
        openK = SysTOpen.TOApp (SysTOpen.TOApp SysTOpen.TOK (SysTOpen.TOApp SysTOpen.TOSucc SysTOpen.TOZ)) SysTOpen.TOZ
        openKTy ::
            SysTRel.HasTOpen
                '[]
                (SysTOpen.TOApp (SysTOpen.TOApp SysTOpen.TOK (SysTOpen.TOApp SysTOpen.TOSucc SysTOpen.TOZ)) SysTOpen.TOZ)
                OnePt.TNat
        openKTy =
            SysTRel.HTOApp
                (Is OnePt.TNat)
                (Is OnePt.TNat)
                ( SysTRel.HTOApp
                    (Is OnePt.TNat)
                    (Is (OnePt.TArr OnePt.TNat OnePt.TNat))
                    (SysTRel.HTOK (Is OnePt.TNat) (Is OnePt.TNat))
                    (SysTRel.HTOApp (Is OnePt.TNat) (Is OnePt.TNat) SysTRel.HTOSucc SysTRel.HTOZ)
                )
                SysTRel.HTOZ
        conflOk =
            case SysTConf.fullTOpenTypedConfluent
                []
                openK
                OnePt.TNat
                openKTy
                (Rw.starSingle SysTSN.FTOStepK)
                Rw.StarRefl of
                Rw.MkJoin _ _ -> True
        closeOk = SysTOpen.closeTO openK == kOneTerm
     in normOk && snOk && conflOk && closeOk

checkLogicLaws :: Bool
checkLogicLaws = checkHilbert && checkLF && checkSystemT
