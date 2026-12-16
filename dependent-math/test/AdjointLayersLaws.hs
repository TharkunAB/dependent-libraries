{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}

module AdjointLayersLaws (checkAdjointLayersLaws) where

import Data.Logic.Adjoint.Dual.Dependent qualified as Dual
import Data.Logic.Adjoint.HOL.Dependent qualified as HOL
import Data.Logic.Adjoint.Level.Dependent qualified as Lvl
import Data.Logic.Adjoint.Mode.Dependent qualified as AdjMode
import Data.Logic.Adjoint.NonComputable.Dependent qualified as NC
import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Void (Void)

checkProductModeTheory :: Bool
checkProductModeTheory =
    let prodMT = AdjMode.prodModeTheory AdjMode.lnlModeTheory AdjMode.affineModeTheory
        pLL = AdjMode.MkProdMode AdjMode.ModeL AdjMode.AffL
        geUL :: AdjMode.ProdGe AdjMode.LNLGe AdjMode.AffGe (AdjMode.MkProdMode AdjMode.ModeU AdjMode.AffU) (AdjMode.MkProdMode AdjMode.ModeL AdjMode.AffL)
        geUL = AdjMode.MkProdGe AdjMode.LNLGeUL AdjMode.AffGeUL
        geRefl :: AdjMode.ProdGe AdjMode.LNLGe AdjMode.AffGe (AdjMode.MkProdMode AdjMode.ModeU AdjMode.AffU) (AdjMode.MkProdMode AdjMode.ModeU AdjMode.AffU)
        geRefl = AdjMode.mtRefl prodMT
        geReflOk = case geRefl of AdjMode.MkProdGe _ _ -> True
        pBoth = AdjMode.MkStructPerm True True
        pWeak = AdjMode.MkStructPerm True False
        inBothWeak :: AdjMode.InPerm AdjMode.SRWeak (AdjMode.permAnd (AdjMode.MkStructPerm True True) (AdjMode.MkStructPerm True False))
        inBothWeak =
            AdjMode.inPermAndIntro
                (AdjMode.InPermWeak :: AdjMode.InPerm AdjMode.SRWeak (AdjMode.MkStructPerm True True))
                (AdjMode.InPermWeak :: AdjMode.InPerm AdjMode.SRWeak (AdjMode.MkStructPerm True False))
        permOk =
            AdjMode.permAnd AdjMode.permBoth AdjMode.permWeak == AdjMode.permWeak
                && (case inBothWeak of AdjMode.InPermWeak -> True)
                && (case AdjMode.inPermAndFst pBoth pWeak inBothWeak of AdjMode.InPermWeak -> True)
                && (case AdjMode.inPermAndSnd pBoth pWeak inBothWeak of AdjMode.InPermWeak -> True)
        ctxOk =
            let g1 = AdjMode.CtxGeCons AdjMode.LNLGeUL AdjMode.CtxGeNil
                g2 = AdjMode.CtxGeCons AdjMode.AffGeUL AdjMode.CtxGeNil
                gProd ::
                    AdjMode.CtxGe
                        (AdjMode.ProdGe AdjMode.LNLGe AdjMode.AffGe)
                        (AdjMode.MkProdMode AdjMode.ModeL AdjMode.AffL)
                        '[AdjMode.MkModeAnn (AdjMode.MkProdMode AdjMode.ModeU AdjMode.AffU) Zero]
                gProd = AdjMode.ctxGeProd [AdjMode.MkModeAnn (AdjMode.MkProdMode AdjMode.ModeU AdjMode.AffU) Zero] g1 g2
             in case (AdjMode.ctxGeProdFst gProd, AdjMode.ctxGeProdSnd gProd) of
                    (AdjMode.CtxGeCons _ AdjMode.CtxGeNil, AdjMode.CtxGeCons _ AdjMode.CtxGeNil) ->
                        case AdjMode.prodGeFst geUL of
                            AdjMode.LNLGeUL -> case AdjMode.prodGeSnd geUL of
                                AdjMode.AffGeUL -> AdjMode.prodFst pLL == AdjMode.ModeL && AdjMode.prodSnd pLL == AdjMode.AffL
     in geReflOk && permOk && ctxOk

checkDualAndHOL :: Bool
checkDualAndHOL =
    let dualOk =
            (case Dual.lkDualModeTheory of Dual.MkDualModeTheory{} -> True)
                && (case Dual.llDualModeTheory of Dual.MkDualModeTheory{} -> True)
                && (case Dual.ghostModeTheory of Dual.MkDualModeTheory{} -> True)
                && (case Dual.ghostKappaHom of Dual.MkDualModeHom{} -> True)
                && (case Dual.ghostEraseHom of Dual.MkDualModeHom{} -> True)
                && (case Dual.ghostEraseIdem Dual.GMU0 of Refl -> True)
                && (case Dual.ghostKappaAfterErase Dual.GML0 of Refl -> True)
                && const True Dual.lemma92ForcedShape
                && const True Dual.rigidNoCriticalPair
                && const True Dual.prop926LevelsCollapse
        holOk =
            (case HOL.holDualModeTheory of Dual.MkDualModeTheory{} -> True)
                && (case HOL.holLKEmbedHom of Dual.MkDualModeHom{} -> True)
                && const True HOL.holCProofIrrel
                && const True HOL.holSoundness
                && const True HOL.holCalcConsistent
                && const True HOL.holNoHerbelinCollapse
                && (case HOL.linDrinkerWithEps of _ -> True)
                && const True HOL.linDrinkerNoEps
                && (case HOL.holTripos of _ -> True)
                && (case HOL.holHyperdoctrine of _ -> True)
                && (case HOL.intTriposModeTheory of AdjMode.MkModeTheory{} -> True)
                && (case HOL.setPropTriposBridge of HOL.MkTriposALBridge{} -> True)
                && (case HOL.sierpinskiTriposBridge of HOL.MkTriposALBridge{} -> True)
                && (case HOL.combTermTriposBridge of HOL.MkTriposALBridge{} -> True)
                && (case HOL.skTriposBridge of HOL.MkTriposALBridge{} -> True)
     in dualOk && holOk

-- | Check substitution under quantifiers and instantiation with a bound variable.
checkLinSubstitution :: Bool
checkLinSubstitution =
    let v0 = HOL.LTVar Zero
        v2 = HOL.LTVar (Succ (Succ Zero))
        v3 = HOL.LTVar (Succ (Succ (Succ Zero)))
        constant = HOL.LTConst Zero
        nested x older =
            HOL.LFForall (HOL.LFExists (HOL.LFPar (HOL.LFNegAtom x) (HOL.LFPar (HOL.LFAtom v0) (HOL.LFAtom older))))
        witness ::
            HOL.LinSeq
                HOL.NoEps
                Zero
                '[ HOL.LFForall
                    ( HOL.LFExists
                        ( HOL.LFForall
                            ( HOL.LFExists
                                ( HOL.LFPar
                                    (HOL.LFNegAtom (HOL.LTVar (Succ (Succ Zero))))
                                    (HOL.LFAtom (HOL.LTVar (Succ (Succ (Succ Zero)))))
                                )
                            )
                        )
                    )
                 ]
        witness =
            HOL.LSForall
                HOL.RemHere
                ( HOL.LSExists
                    @(HOL.LTVar Zero)
                    HOL.RemHere
                    (HOL.ISVar HOL.FinZero)
                    ( HOL.LSForall
                        HOL.RemHere
                        ( HOL.LSExists
                            @(HOL.LTConst Zero)
                            HOL.RemHere
                            HOL.ISConst
                            (HOL.LSPar HOL.RemHere (HOL.LSAx HOL.RemHere))
                        )
                    )
                )
        scope =
            HOL.ScopedLinCons
                ( HOL.ScopedLinForall
                    ( HOL.ScopedLinExists
                        ( HOL.ScopedLinForall
                            ( HOL.ScopedLinExists
                                ( HOL.ScopedLinPar
                                    (HOL.ScopedLinNegAtom (HOL.ISVar (HOL.FinSucc (HOL.FinSucc HOL.FinZero))))
                                    (HOL.ScopedLinAtom (HOL.ISVar (HOL.FinSucc (HOL.FinSucc (HOL.FinSucc HOL.FinZero)))))
                                )
                            )
                        )
                    )
                )
                HOL.ScopedLinNil
     in HOL.substLinForm Zero v0 (nested v2 v3) == nested v2 v2
            && HOL.substLinForm Zero constant (nested v2 v3) == nested constant v2
            && scopeSteps (HOL.ScopedLinSeq scope witness) == 5

-- | Follow the checked premise of each rule.
scopeSteps :: HOL.ScopedLinSeq ef d ctx -> Int
scopeSteps (HOL.ScopedLinSeq scope deriv) = go scope deriv
  where
    go :: HOL.ScopedLinContext ef d ctx -> HOL.LinSeq ef d ctx -> Int
    go current (HOL.LSAx _) = current `seq` 0
    go current (HOL.LSPar at premise) = 1 + go (HOL.scopedParPremise at current) premise
    go current (HOL.LSForall at premise) = 1 + go (HOL.scopedForallPremise at current) premise
    go current (HOL.LSExists at witness premise) = 1 + go (HOL.scopedExistsPremise at witness current) premise
    go current (HOL.LSEps at witness premise) = 1 + go (HOL.scopedEpsPremise at witness current) premise

-- | Refute a scoped Drinker derivation at depth zero without epsilon.
refuteScopedDrinker :: HOL.ScopedLinSeq HOL.NoEps Zero '[HOL.LinDrinker] -> Void
refuteScopedDrinker (HOL.ScopedLinSeq _ deriv) = HOL.linDrinkerNoEps deriv

-- | Check scope at an open axiom, a lifted side context and an epsilon rule.
checkLinScope :: Bool
checkLinScope =
    let openAx ::
            HOL.LinSeq
                HOL.NoEps
                (Succ Zero)
                '[HOL.LFAtom (HOL.LTVar Zero), HOL.LFNegAtom (HOL.LTVar Zero)]
        openAx = HOL.LSAx (HOL.RemThere HOL.RemHere)
        openScope =
            HOL.ScopedLinCons
                (HOL.ScopedLinAtom (HOL.ISVar HOL.FinZero))
                (HOL.ScopedLinCons (HOL.ScopedLinNegAtom (HOL.ISVar HOL.FinZero)) HOL.ScopedLinNil)
        lifted ::
            HOL.LinSeq
                HOL.NoEps
                (Succ Zero)
                '[HOL.LFAtom (HOL.LTVar Zero), HOL.LFForall (HOL.LFNegAtom (HOL.LTVar (Succ Zero)))]
        lifted = HOL.LSForall (HOL.RemThere HOL.RemHere) (HOL.LSAx HOL.RemHere)
        liftedScope =
            HOL.ScopedLinCons
                (HOL.ScopedLinAtom (HOL.ISVar HOL.FinZero))
                ( HOL.ScopedLinCons
                    (HOL.ScopedLinForall (HOL.ScopedLinNegAtom (HOL.ISVar (HOL.FinSucc HOL.FinZero))))
                    HOL.ScopedLinNil
                )
        drinkerScope =
            HOL.ScopedLinCons
                ( HOL.ScopedLinExists
                    ( HOL.ScopedLinPar
                        (HOL.ScopedLinForall (HOL.ScopedLinNegAtom (HOL.ISVar HOL.FinZero)))
                        (HOL.ScopedLinAtom (HOL.ISVar HOL.FinZero))
                    )
                )
                HOL.ScopedLinNil
     in scopeSteps (HOL.ScopedLinSeq openScope openAx) == 0
            && scopeSteps (HOL.ScopedLinSeq liftedScope lifted) == 1
            && scopeSteps (HOL.ScopedLinSeq drinkerScope HOL.linDrinkerWithEps) == 4
            && const True refuteScopedDrinker

checkLevelAndNonComputable :: Bool
checkLevelAndNonComputable =
    let u0 = Lvl.L0
        u1 = Lvl.LUp u0
        uMax = Lvl.LMax u0 u1
        lvlOk =
            ( case Lvl.decLevelLe u0 u1 of
                Lvl.DecLevelLeYes _ _ -> True
                Lvl.DecLevelLeNo _ _ -> False
            )
                && ( case Lvl.decLevelLe u1 u0 of
                        Lvl.DecLevelLeNo _ _ -> True
                        Lvl.DecLevelLeYes _ _ -> False
                   )
                && ( case Lvl.decLevelEq uMax u1 of
                        Lvl.DecLevelEqYes Refl _ _ -> True
                        Lvl.DecLevelEqNo _ -> False
                   )
                && const True Lvl.levelLeNotUpSelf
                && const True Lvl.noHookHoweSigmaInSameUniv
                && const True Lvl.levelGapNoCompat
                && ( case Lvl.checkModePBoundary (Lvl.MPProd Lvl.MPBool Lvl.MPNat) of
                        Just (Lvl.MkSomeStratified _ _) -> True
                        Nothing -> False
                   )
                && const True Lvl.noHurkensCrossing
        ncOk =
            let _logCons :: NC.NCTerm '[] NC.MLogical NC.TYVoid -> Void
                _logCons = NC.logicalConsistent
                _logNe :: NC.NCTerm '[] NC.MLogical (NC.TYBoolEq True False) -> Void
                _logNe = NC.logicalTrueNeFalse
                _ncCons :: NC.NCTerm '[] NC.MNonComputable NC.TYVoid -> Void
                _ncCons = NC.nonComputableConsistentDirect
                _ncNe :: NC.NCTerm '[] NC.MNonComputable (NC.TYBoolEq True False) -> Void
                _ncNe = NC.nonComputableTrueNeFalseDirect
             in (case NC.fullModeTheory of AdjMode.MkModeTheory{} -> True)
                    && (case NC.ncDualModeTheory of Dual.MkDualModeTheory{} -> True)
                    && (case NC.holToNCDualHom of Dual.MkDualModeHom{} -> True)
                    && (case NC.ncDualEraseHom of Dual.MkDualModeHom{} -> True)
                    && (case NC.ncDualForgetHom of Dual.MkDualModeHom{} -> True)
                    && (case NC.extractTrueEq of Refl -> True)
                    && (case NC.extractFalseEq of Refl -> True)
                    && (case NC.ncSemLEM NC.NCPropFalse of Refl -> True)
                    && (case NC.ncSemHilbertEpsHit False of Refl -> True)
                    && (case NC.logicalBoolCanonicity NC.NCTrue of _ -> True)
                    && const True _logCons
                    && const True _logNe
                    && const True _ncCons
                    && const True _ncNe
     in lvlOk && ncOk

checkAdjointLayersLaws :: Bool
checkAdjointLayersLaws =
    checkProductModeTheory && checkDualAndHOL && checkLinSubstitution && checkLinScope && checkLevelAndNonComputable
