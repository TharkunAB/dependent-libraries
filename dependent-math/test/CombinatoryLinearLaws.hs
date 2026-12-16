{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}

module CombinatoryLinearLaws (checkCombinatoryLinearLaws) where

import Data.Algebra.Combinatory.Density.Dependent qualified as Dens
import Data.Algebra.Combinatory.Dependent qualified as CA
import Data.Algebra.Combinatory.GoI.Dependent qualified as GoI
import Data.Algebra.Combinatory.GoI.Exp.Dependent qualified as GoIExp
import Data.Algebra.Combinatory.GoI.INet.Dependent qualified as INet
import Data.Algebra.Combinatory.Iota.Dependent qualified as CAIota
import Data.Algebra.Combinatory.Linear.Dependent qualified as LinCA
import Data.Algebra.Combinatory.Lowering.Dependent qualified as Low
import Data.Algebra.Combinatory.Morphism.Dependent qualified as Morph
import Data.Algebra.Combinatory.Term.Dependent qualified as CATerm
import Data.Algebra.Semiring.Dependent qualified as Semi
import Data.Bool.Dependent qualified as DBool
import Data.Combinator.Dependent qualified as Comb
import Data.Fin.Dependent (Fin (..))
import Data.Lambda.Dependent qualified as Lam
import Data.Lambda.Scott.Dependent qualified as Scott
import Data.List.Dependent.All (Lookup (..))
import Data.List.Thinning.Dependent (Len (..))
import Data.Logic.Hilbert.Dependent (HTerm (..))
import Data.Matrix.Semiring.Dependent qualified as Mat
import Data.Nat.Dependent (LE (..), Nat (..), mul (..), plus (..))
import Data.Type.Equality.Dependent (Inspect (..), (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))

checkLambdaScott :: Bool
checkLambdaScott =
    let n0 = Zero
        n1 = Succ n0
        n2 = Succ n1
        shiftOk = case Scott.scottConShift n2 n1 n0 [Lam.lId] of Refl -> True
        substOk = case Scott.scottConSubst n2 n1 n0 Lam.lId [Lam.LVar n0] of Refl -> True
        caseOk =
            case Scott.scottCaseSim
                n2
                n0
                []
                [Lam.lId, Lam.LVar n0]
                Lam.lId
                (LenCons (LenCons LenNil))
                LHere of
                _ -> True
        probeOk = case Scott.scottConProbe n1 n0 (LESucc LEZero) of _ -> True
     in shiftOk && substOk && caseOk && probeOk

checkCombinatoryAlgebras :: Bool
checkCombinatoryAlgebras =
    let kTerm = Comb.CComb Comb.CK
        sTerm = Comb.CComb Comb.CS
        caTerm = CATerm.combTermIsCombinatoryAlgebra
        idM = Morph.idAM kTerm sTerm caTerm
        compM = Morph.compAM caTerm kTerm sTerm caTerm idM idM
        leR = Morph.amLeRefl kTerm sTerm caTerm idM
        isoR = Morph.amIsoRefl kTerm sTerm caTerm idM
        quotAdj = Morph.quotientAdjunction kTerm sTerm caTerm (\_ _ e -> e)
        idDense = Dens.idCompDense kTerm sTerm caTerm
        termOk = case caTerm of CA.MkIsCombinatoryAlgebra{} -> True
        skOk = case Low.skIsCombinatoryAlgebra of CA.MkIsCombinatoryAlgebra{} -> True
        iotaOk = case CAIota.iotaIsCombinatoryAlgebra of CA.MkIsCombinatoryAlgebra{} -> True
        morphOk =
            (case idM of Morph.MkApplicativeMorphism{} -> True)
                && (case compM of Morph.MkApplicativeMorphism{} -> True)
                && (case leR of Morph.MkExists _ _ -> True)
                && (case isoR of Morph.MkAMIso _ _ -> True)
                && (case quotAdj of Morph.MkCombAdjunction{} -> True)
                && (case Low.skLowering of Morph.MkApplicativeMorphism{} -> True)
                && (case Low.skLoweringAdjunction of Morph.MkCombAdjunction{} -> True)
                && (case Low.skRetraction of Morph.MkAMIso _ _ -> True)
                && (case CAIota.skToIotaMorphism of Morph.MkApplicativeMorphism{} -> True)
        densOk =
            (case idDense of Morph.MkExists _ _ -> True)
                && (case Dens.skLoweringDense of Morph.MkExists _ _ -> True)
     in termOk && skOk && iotaOk && morphOk && densOk

checkSubstructuralAndMatrix :: Bool
checkSubstructuralAndMatrix =
    let n0 = Zero
        n1 = Succ n0
        n2 = Succ n1
        n3 = Succ n2
        caOk =
            (case LinCA.hTermBCILinearCA of LinCA.MkIsLinearCA{} -> True)
                && (case LinCA.hTermBCKAffineCA of LinCA.MkIsAffineCA{} -> True)
                && (case LinCA.hTermBCIWRelevantCA of LinCA.MkIsRelevantCA{} -> True)
                && (case LinCA.combTermLinearCA of LinCA.MkIsLinearCA{} -> True)
                && (case LinCA.combTermAffineCA of LinCA.MkIsAffineCA{} -> True)
                && (case LinCA.combTermRelevantCA of LinCA.MkIsRelevantCA{} -> True)
                && (case LinCA.lcaTermIsExpLinearCA of LinCA.MkIsExpLinearCA{} -> True)
                && (case LinCA.lcaTermKleisliCA of CA.MkIsCombinatoryAlgebra{} -> True)
        semiOk =
            (case Semi.natIsCommSemiring of Semi.MkIsCommutativeSemiring{} -> True)
                && (case Semi.boolIsCommSemiring of Semi.MkIsCommutativeSemiring{} -> True)
                && (case Semi.gradeIsCommSemiring of Semi.MkIsCommutativeSemiring{} -> True)
                && (case Semi.natToGradeHom of Semi.MkSemiringHom{} -> True)
                && (Semi.natToGrade n0, Semi.natToGrade n1, Semi.natToGrade n2, Semi.natToGrade n3)
                    == (Semi.MZero, Semi.MOne, Semi.MMany, Semi.MMany)
        matNatA :: Mat.Matrix Nat (Succ (Succ Zero)) (Succ (Succ Zero))
        matNatA = VCons (VCons n1 (VCons n2 VNil)) (VCons (VCons n0 (VCons n1 VNil)) VNil)
        matNatB :: Mat.Matrix Nat (Succ (Succ Zero)) (Succ (Succ Zero))
        matNatB = VCons (VCons n2 (VCons n0 VNil)) (VCons (VCons n1 (VCons n3 VNil)) VNil)
        matGradeA :: Mat.Matrix Semi.MultGrade (Succ (Succ Zero)) (Succ (Succ Zero))
        matGradeA =
            VCons
                (VCons Semi.MOne (VCons Semi.MZero VNil))
                (VCons (VCons Semi.MOne (VCons Semi.MOne VNil)) VNil)
        boolMat :: Mat.Matrix Bool (Succ (Succ Zero)) (Succ (Succ Zero))
        boolMat = VCons (VCons True (VCons False VNil)) (VCons (VCons True (VCons True VNil)) VNil)
        matLawsOk =
            (case Mat.natMatrixIsSemiring (Succ (Succ Zero)) of Semi.MkIsSemiring{} -> True)
                && (case Mat.boolMatrixIsSemiring (Succ (Succ Zero)) of Semi.MkIsSemiring{} -> True)
                && (case Mat.gradeMatrixIsSemiring (Succ (Succ Zero)) of Semi.MkIsSemiring{} -> True)
                && ( case Mat.matMulIdL
                        plus
                        (\x y -> Reveal (plus x y) Refl)
                        Zero
                        mul
                        (\x y -> Reveal (mul x y) Refl)
                        (Succ Zero)
                        Semi.natIsSemiring
                        (Succ (Succ Zero))
                        (Succ (Succ Zero))
                        matNatA of
                        Refl -> True
                   )
                && ( case Mat.matMulIdR
                        plus
                        (\x y -> Reveal (plus x y) Refl)
                        Zero
                        mul
                        (\x y -> Reveal (mul x y) Refl)
                        (Succ Zero)
                        Semi.natIsSemiring
                        (Succ (Succ Zero))
                        matNatA of
                        Refl -> True
                   )
                && (case Mat.matTransposeInvolutive (Succ (Succ Zero)) (Succ (Succ Zero)) matNatA of Refl -> True)
                && ( case Mat.matTransposeMul
                        plus
                        Zero
                        mul
                        (Succ Zero)
                        Semi.natIsCommSemiring
                        (Succ (Succ Zero))
                        (Succ (Succ Zero))
                        (Succ (Succ Zero))
                        matNatA
                        matNatB of
                        Refl -> True
                   )
                && ( case Mat.matMulIdL
                        Semi.gradeAdd
                        (\x y -> Reveal (Semi.gradeAdd x y) Refl)
                        Semi.MZero
                        Semi.gradeMul
                        (\x y -> Reveal (Semi.gradeMul x y) Refl)
                        Semi.MOne
                        Semi.gradeIsSemiring
                        (Succ (Succ Zero))
                        (Succ (Succ Zero))
                        matGradeA of
                        Refl -> True
                   )
        abNat :: Mat.Matrix Nat (Succ (Succ Zero)) (Succ (Succ Zero))
        abNat = Mat.matMulAcc plus mul (Mat.vecZero Zero (Succ (Succ Zero))) matNatA matNatB
        boolSq :: Mat.Matrix Bool (Succ (Succ Zero)) (Succ (Succ Zero))
        boolSq = Mat.matMulAcc (DBool.||) (DBool.&&) (Mat.vecZero False (Succ (Succ Zero))) boolMat boolMat
        matRunOk =
            Mat.matEntry FZ FZ abNat == plus (mul n1 n2) (mul n2 n1)
                && Mat.matEntry (FS FZ) (FS FZ) abNat == n3
                && boolSq == boolMat
     in caOk && semiOk && matLawsOk && matRunOk

checkGoIAndINet :: Bool
checkGoIAndINet =
    let n0 = Zero
        n1 = Succ n0
        n20 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))))))
        swapWires = [GoI.MkWire (GoI.Base n0) (GoI.Base n1), GoI.MkWire (GoI.Base n1) (GoI.Base n0)]
        sw = GoI.goiTable swapWires
        bciOk =
            (case GoI.goiIsLinearCA of LinCA.MkIsLinearCA{} -> True)
                && GoI.isValidWires swapWires
                && GoI.evalNet n20 (GoI.compileGoI (GoI.GApp GoI.goiI sw)) (GoI.Base n0) == Just (GoI.Base n1)
                && ( case GoI.compileBCINet (HApp (HApp HB HI) HI) of
                        Nothing -> False
                        Just bciNet ->
                            GoI.runToken n20 bciNet (GoI.MkGoIToken (GoI.netRoot bciNet) GoI.DirDown (GoI.TagR (GoI.Base n0)))
                                == GoI.StepExit (GoI.TagL (GoI.Base n0))
                   )
                && GoI.compileBCI HK == Nothing
        inetTerm = HApp HB HI
        inetOk = case (GoI.compileBCI inetTerm, INet.compileBCIToINet inetTerm) of
            (Just circuit, Just compiled) -> INet.compileGoIToINet circuit == Just compiled
            _ -> False
        u = INet.RootCell n0
        v = INet.RootCell n1
        w = INet.RootCell (Succ n1)
        z = INet.RootCell (Succ (Succ n1))
        input = INet.EFree n0
        output = INet.EFree n1
        cells = map (\c -> INet.MkCellEntry c (Just INet.CKCon)) [u, v, w, z]
        wires =
            INet.applyWireOps
                [ INet.WOConnectFresh (INet.EPort u INet.SPrin) (INet.EPort v INet.SPrin)
                , INet.WOConnectFresh (INet.EPort w INet.SPrin) (INet.EPort z INet.SPrin)
                , INet.WOConnectFresh input (INet.EPort u INet.SAux1)
                , INet.WOConnectFresh (INet.EPort v INet.SAux1) (INet.EPort w INet.SAux1)
                , INet.WOConnectFresh (INet.EPort z INet.SAux1) output
                ]
                []
        net = INet.MkINet cells wires
        pairs = [INet.MkActivePair u v, INet.MkActivePair w z]
        batch = INet.stepParallelLockFree pairs net
        checkBoundary result =
            INet.lookupWire (INet.netWires result) input == Just output
                && INet.lookupWire (INet.netWires result) output == Just input
        batchOk =
            all (INet.isActivePairBool net) pairs
                && batch == INet.stepSeq pairs net
                && checkBoundary batch
                && checkBoundary (INet.stepParallelLockFree (reverse pairs) net)
        expOk =
            (case GoIExp.goiExpIsExpLinearCA of LinCA.MkIsExpLinearCA{} -> True)
                && (case GoIExp.goiExpKleisliCA of CA.MkIsCombinatoryAlgebra{} -> True)
                && ( case (GoIExp.compileSKINet (HApp (HApp HK HI) HK), GoIExp.compileSKINet HI) of
                        (Just before, Just after) ->
                            let fuel = foldr (const Succ) Zero [1 .. (512 :: Int)]
                                src = GoIExp.ETagR (GoIExp.EBase n0)
                                -- In S K K, K uses the first copy and ignores the second.
                                dst = Just (GoIExp.ETagL (GoIExp.EPair (GoIExp.CTL GoIExp.CTUnit) (GoIExp.EBase n0)))
                                direct = Just (GoIExp.ETagL (GoIExp.EPair GoIExp.CTUnit (GoIExp.EBase n0)))
                                actual = GoIExp.evalExpNet fuel after src
                             in GoIExp.evalExpNet fuel before src == dst
                                    && actual == dst
                                    && GoIExp.evalED src == direct
                                    && actual /= direct
                                    && GoIExp.evalExpNet Zero after src == Nothing
                        _ -> False
                   )
     in bciOk && inetOk && batchOk && expOk

-- These aliases check the proof signatures during compilation.
_compileBCIIsConOnly ::
    foreach (t :: HTerm) (net :: INet.INet) ->
    INet.compileBCIToINet t :~: Just net ->
    INet.IsConOnly net
_compileBCIIsConOnly = INet.compileBCIIsConOnly

_compileBCIValidNet ::
    foreach (t :: HTerm) (net :: INet.INet) ->
    INet.compileBCIToINet t :~: Just net ->
    INet.ValidNet net
_compileBCIValidNet = INet.compileBCIValidNet

_stepPairCommutes ::
    foreach (net :: INet.INet) (u1 :: INet.CellId) (v1 :: INet.CellId) (u2 :: INet.CellId) (v2 :: INet.CellId) ->
    INet.ValidNet net ->
    INet.IsActivePair net u1 v1 ->
    INet.IsActivePair net u2 v2 ->
    INet.DisjointPairs (INet.MkActivePair u1 v1) (INet.MkActivePair u2 v2) ->
    INet.NetEqv
        (INet.stepPair (INet.MkActivePair u2 v2) (INet.stepPair (INet.MkActivePair u1 v1) net))
        (INet.stepPair (INet.MkActivePair u1 v1) (INet.stepPair (INet.MkActivePair u2 v2) net))
_stepPairCommutes = INet.stepPairCommutes

_stepParallelLockFreeEqSeq ::
    foreach (ps :: [INet.ActivePair]) (net :: INet.INet) ->
    INet.ValidNet net ->
    INet.DisjointActiveBatch net ps ->
    INet.stepParallelLockFree ps net :~: INet.stepSeq ps net
_stepParallelLockFreeEqSeq = INet.stepParallelLockFreeEqSeq

_skiReducesSound ::
    forall {t1 :: HTerm} {t2 :: HTerm} {g1 :: GoIExp.GoIExp} {g2 :: GoIExp.GoIExp}.
    GoIExp.SKIReduces t1 t2 ->
    GoIExp.CompiledSKI t1 g1 ->
    GoIExp.CompiledSKI t2 g2 ->
    GoIExp.GoIExpEqv g1 g2
_skiReducesSound = GoIExp.skiReducesSound

checkCombinatoryLinearLaws :: Bool
checkCombinatoryLinearLaws =
    checkLambdaScott && checkCombinatoryAlgebras && checkSubstructuralAndMatrix && checkGoIAndINet
