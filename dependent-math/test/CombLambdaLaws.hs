{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

module CombLambdaLaws (checkCombLambdaLaws) where

import Data.Automata.ECTA.Dependent qualified as ECTA
import Data.Combinator.Bracket.Dependent qualified as Brk
import Data.Combinator.Confluence.Dependent qualified as Conf
import Data.Combinator.Dependent qualified as Comb
import Data.Combinator.Elimination.Dependent qualified as Elim
import Data.Combinator.Iota.Dependent qualified as Iota
import Data.Combinator.Iota.Properties.Dependent qualified as IotaP
import Data.Combinator.Nontrivial.Dependent qualified as NonTriv
import Data.Combinator.Properties.Dependent qualified as CombP
import Data.Combinator.Tag.Dependent qualified as Tag
import Data.Decision (Dec (..))
import Data.Lambda.Binary.Dependent qualified as BLC
import Data.Lambda.Binary.Properties.Dependent qualified as BLCP
import Data.Lambda.Dependent qualified as Lam
import Data.Lambda.Substitution.Dependent qualified as LamSub
import Data.List.Dependent.All qualified as All
import Data.Nat.Dependent (LE (..), Nat (..), natToInt)
import Data.Relation.Rewriting.Dependent qualified as Rw
import Data.Retained.Dependent (Is (..), Is2 (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void)

checkRetained :: Bool
checkRetained =
    let r1 :: Is (Succ Zero)
        r1 = Is (Succ Zero)
        r2 :: Is2 Zero True
        r2 = Is2 Zero True
     in (case r1 of Is n -> n == Succ Zero)
            && (case r2 of Is2 n b -> n == Zero && b)

checkECTA :: Bool
checkECTA =
    let n0 = Zero
        n1 = Succ n0
        n2 = Succ n1
        leaves = ECTA.Union (ECTA.Transition n0 [] []) (ECTA.Transition n1 [] [])
        pairs = ECTA.Transition n2 [leaves, leaves] (ECTA.equalClass [[n0], [n1]])
        t00 = ECTA.Node n2 [ECTA.Node n0 [], ECTA.Node n0 []]
        t01 = ECTA.Node n2 [ECTA.Node n0 [], ECTA.Node n1 []]
        t11 = ECTA.Node n2 [ECTA.Node n1 [], ECTA.Node n1 []]
        enumOk = case ECTA.enumerate pairs of
            ECTA.Enumerated ts sound _ _ ->
                length ts == 2
                    && ( case ts of
                            (x : _) -> case ECTA.enumerationSound sound (All.Here Refl) of
                                ECTA.ByTransition _ _ -> case ECTA.decideTree x t00 of
                                    Yes Refl -> True
                                    No _ -> case ECTA.decideTree x t11 of
                                        Yes Refl -> True
                                        No _ -> False
                                _ -> False
                            [] -> False
                       )
        decOk =
            ECTA.accepts pairs t00
                && ECTA.accepts pairs t11
                && not (ECTA.accepts pairs t01)
                && (case ECTA.decideAccepts pairs t00 of Yes _ -> True; No _ -> False)
                && (case ECTA.decideAccepts pairs t01 of No _ -> True; Yes _ -> False)
                && length (ECTA.terms pairs) == 2
     in enumOk && decOk

checkLambdaAndBLC :: Bool
checkLambdaAndBLC =
    let n0 = Zero
        n1 = Succ n0
        tApp = Lam.LApp Lam.lId (Lam.LVar n0)
        subOk =
            (case LamSub.shiftShiftL n0 n1 LEZero tApp of Refl -> True)
                && (case LamSub.substShiftL n0 Lam.lId tApp of Refl -> True)
        pureId :: BLCP.PureLam Lam.lId
        pureId = BLCP.PLLam BLCP.PLVar
        noProbeY :: BLCP.NoProbeLam (Lam.LApp Lam.LY Lam.lId)
        noProbeY = BLCP.NPLApp BLCP.NPLY (BLCP.NPLLam BLCP.NPLVar)
        blcOk =
            (case BLCP.yTrompBitLen of Refl -> natToInt (BLC.blcBitLen (BLC.elimYLam Lam.LY)) == 25)
                && (case BLCP.blcRoundTrip Lam.lId pureId of Refl -> BLC.decodeBLC (BLC.encodeBLC Lam.lId) == Just Lam.lId)
                && (case BLCP.blcRoundTrip (BLC.elimYLam (Lam.LApp Lam.LY Lam.lId)) (BLCP.elimYLamPure noProbeY) of Refl -> True)
                && (case BLCP.optLamPure Lam.lId pureId of BLCP.PLLam BLCP.PLVar -> True)
                && (case BLCP.optLamSound tApp of Rw.StarStep _ _ -> True; Rw.StarRefl -> False)
                && (case BLCP.blcOptJoin n1 tApp of Rw.MkJoin _ _ -> True)
     in subOk && blcOk

checkCombinatorAndIota :: Bool
checkCombinatorAndIota =
    let n0 = Zero
        cId = Comb.compileOpt Lam.lId
        cSK = Comb.lowerToSK cId
        iId = Iota.skToIota cSK
        kRedex = Comb.CApp (Comb.CApp (Comb.CComb Comb.CK) (Comb.CComb Comb.CI)) (Comb.CComb Comb.CS)
        tagOk = Tag.opTagL Comb.CS == Comb.opTag Comb.CS && Comb.opTag Comb.CS == n0
        propOk = case CombP.andBoolSound True True Refl of (Refl, Refl) -> True
        confOk =
            ( case Conf.combConfluentR kRedex (Rw.starSingle Conf.CStepK) Rw.StarRefl of
                Rw.MkJoin _ _ -> True
            )
                && ( case Conf.combChurchRosser (Conf.CCFwd (Comb.CComb Comb.CI) Conf.CStepK Conf.CCRefl) of
                        Rw.MkJoin _ _ -> True
                   )
        noKStep :: Conf.CombStep (Comb.CComb Comb.CK) (Comb.CComb Comb.CS) -> Void
        noKStep = NonTriv.combNoStep
        nonTrivOk = const True noKStep && const True NonTriv.combKNotConvS
        elimBrkOk =
            (case Elim.inBasisAllMhs cId of Elim.IBComb _ -> True; _ -> False)
                && (case Brk.psubstCombNil cSK of Refl -> True)
                && (case Brk.improveTSound (Comb.compileOpen Lam.lId) of _ -> True)
        iotaOk =
            (case IotaP.iotaOpClosedPure Comb.CS of IotaP.CPIApp _ _ -> True)
                && (case IotaP.skToIotaPure cSK of IotaP.PIApp _ _ -> True; _ -> False)
                && (case IotaP.skiToIotaPure cId of IotaP.PIApp _ _ -> True; _ -> False)
                && (case IotaP.iotaConfluentR iId Rw.StarRefl Rw.StarRefl of Rw.MkJoin _ _ -> True)
     in tagOk && propOk && confOk && nonTrivOk && elimBrkOk && iotaOk

checkCombLambdaLaws :: Bool
checkCombLambdaLaws =
    checkRetained && checkECTA && checkLambdaAndBLC && checkCombinatorAndIota
