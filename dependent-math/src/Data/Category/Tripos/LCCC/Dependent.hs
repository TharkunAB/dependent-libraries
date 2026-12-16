{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Chosen slice constructions for the tripos-to-topos category @Set[P]@
over a 'Tripos' with 'HasPowerCarrier':

  * Sub-PER factoring and lifting ('triSubFactorMor', 'triSubLiftCod') and
    pullback diagonal and projection characterizations ('triPbDiagEquiv',
    'triPbP1Char').
  * Slice categories @Set[P] / B@ ('TriSliceMor', 'triSliceId',
    'triSliceComp', and slice category laws).
  * Dependent sum @Sigma_f@ and base change @f*@, with forward and
    backward transposes and both round trips. The forward transpose respects
    equivalent graphs and pre- and postcomposition at the chosen pullbacks.
  * Dependent product @Pi_f@ as a sub-PER of @B x P(A x C)@, with
    transposes and round trips for fixed slice objects. This construction
    also supplies currying and uncurrying for @Y^X = Pi_{!_X}(X* Y)@.

The two sum naturality laws use the given pullback specifications.
Comparing different choices of pullback requires comparison maps.
Both product transposes preserve equivalent arrow graphs at fixed choices. Product naturality and comparisons
of different pullback choices require further laws.

See Note [Locally cartesian closed structure on Set[P]] and
Note [Comparison with SliceLCCC].
-}
module Data.Category.Tripos.LCCC.Dependent (
    -- * Sub-PER factoring and pullback diagonal helpers
    triSubFactorMor,
    triSubLiftCod,
    AwBToAbRel (..),
    awBToAbSetFun,
    AwBToWbRel (..),
    awBToWbSetFun,
    triPbDiagEquiv,
    triPbP1Char,

    -- * Slice categories Set[P] / B
    TriSliceMor (..),
    mkTriSliceMor,
    triSliceId,
    triSliceComp,
    triSliceIdLeft,
    triSliceIdRight,
    triSliceAssoc,
    triSliceCompCong,

    -- * Dependent sum Sigma_f, base-change pullback f*, and Sigma_f -| f*
    triSigmaObj,
    triSigmaMor,
    triPullObj,
    triPullMor,
    triSigmaPullFwd,
    triSigmaPullFwdCong,
    triSigmaPullFwdPrecompose,
    triSigmaPullFwdPostcompose,
    triSigmaPullBwd,
    triSigmaPullRoundTripL,
    triSigmaPullRoundTripR,

    -- * Dependent product Pi_f as a sub-PER of B x P(A x C)
    AcbToAbRel (..),
    acbToAbSetFun,
    AcbToCaRel (..),
    acbToCaSetFun,
    QAc1SRel (..),
    qAc1SSetFun,
    QAc2SRel (..),
    qAc2SSetFun,
    Q4Rel (..),
    q4SetFun,
    AcSFstRel (..),
    acSFstSetFun,
    ACWRel (..),
    acwSetFun,
    AWCRel (..),
    awcSetFun,
    TriPiFibSpec (..),
    TriPiSglSpec (..),
    TriPiTotSpec (..),
    TriPiSecSpec (..),
    withTriPiSec,
    triPiObj,
    triPiInclMor,
    triPiInclIsMono,
    triPiProjMor,

    -- * Dependent product adjunction f* -| Pi_f, exponentials, and TriposLCCC
    triPiSliceFstEq,
    triPullPiLamMor,
    triPullPiFwd,
    triPullPiFwdCong,
    triPiMor,
    triPiMorCong,
    triPiMorId,
    triPiKToQ,
    triPiK2ToQSec,
    triPiK2EvToFib,
    triPullPiBwd,
    triPullPiBwdCong,
    triPullPiRoundTripL,
    triPullPiRoundTripR,
    triExpCurry,
    triExpUncurry,
    triExpRoundTripL,
    triExpRoundTripR,
    TriposLCCC (..),
    triposToLCCC,
) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.LCCC.Product.Dependent
import Data.Category.Tripos.LCCC.Product.Transpose.Dependent
import Data.Category.Tripos.LCCC.Slice.Dependent
import Data.Category.Tripos.LCCC.Subobject.Dependent
import Data.Category.Tripos.Topos.Dependent
import Data.Kind (Type)

{- Note [Locally cartesian closed structure on Set[P]]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every elementary topos is locally cartesian closed: for every morphism
@f : A -> B@, the base-change pullback functor @f* : Set[P]/B -> Set[P]/A@
has both a left adjoint @Sigma_f@ (post-composition with @f@) and a right
adjoint @Pi_f@ (dependent product of fiberwise sections).

In @Set[P]@, constructing @Pi_f (p : C -> A)@ directly as a sub-PER of the
binary product @B x P(A x C)@ reuses the power-object machinery of
"Data.Category.Tripos.Topos.Dependent":

  * An element @(b, s)@ of @B x P(A x C)@ lies in @Pi_f(p)@ when @s@ is a
    strict, extensional relation on @A x C@ (already enforced by @P(A x C)@)
    that lies over the fiber @f^(-1)(b)@ and is a section of @p@, is
    single-valued in @C@, and is total over @f^(-1)(b)@.
  * The projection @pi : Pi_f(p) -> B@ is @fst . incl@, where
    @incl : Pi_f(p) -> B x P(A x C)@ is the sub-PER inclusion.
  * The transpose @h^ : W -> Pi_f(p)@ of @h : f*(W, q) -> (C, p)@ is the
    pairing @<q, lambda_h>@ factored into the sub-PER @Pi_f(p)@ via
    'triLamMor', 'triPairMor', and 'triSubFactorMor'.
  * Both round-trip identities of @f* -| Pi_f@ reduce directly to
    'triPowBeta', 'triPowUnique', 'triProdBeta2', and 'triProdUnique'.
-}

{- Note [Comparison with SliceLCCC]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
"Data.Category.Slice.Rel.LCCC.Dependent" defines 'SliceLCCC' for categories
whose objects and morphisms are retained values wrapped in 'Inspect'
('SObj', 'SHom'). Objects of @Set[P]@ carry erased carrier types @(x :: Type)@
and first-order predicate families @eqX :: TPred prop (TriPair x x)@, which
cannot be retained in 'Inspect' without inspecting types. Accordingly,
'TriposLCCC' packages the topos, slice identity and composition, and the
object actions of @Sigma_f@, @f*@, and @Pi_f@. The transpose functions and
their round trips are separate proofs for the chosen constructions. A
natural hom-set correspondence also requires compatibility with pre- and
postcomposition. 'triSigmaPullFwdPrecompose' and
'triSigmaPullFwdPostcompose' prove these equations for the sum transpose.
"Data.Category.Tripos.FromLCCC.Dependent" connects
'SliceLCCC' (including 'natLCCC') back to 'Hyperdoctrine'.
-}

-- ---------------------------------------------------------------------------
-- 6. Exponentials Y^X = Pi_{!_X}(X* Y) from LCCC and TriposLCCC record
-- ---------------------------------------------------------------------------

-- | Exponential currying @h : X x_1 W -> Y |-> h^ : W -> Pi_{!_X}(X* Y)@ derived from @f* -| Pi_f@.
triExpCurry ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {eq1 :: TPred prop (TriPair TriUnit TriUnit)}
        {bangX :: TPred prop (TriPair x TriUnit)}
        {bangY :: TPred prop (TriPair y TriUnit)}
        {bangW :: TPred prop (TriPair w TriUnit)}
        {eXY1 :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eXY2 :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fxY :: TPred prop (TriPair (TriPair x y) x)}
        {fyY :: TPred prop (TriPair (TriPair x y) x)}
        {fstXY :: TPred prop (TriPair (TriPair x y) x)}
        {sxY :: TPred prop (TriPair (TriPair x y) y)}
        {syY :: TPred prop (TriPair (TriPair x y) y)}
        {sndXY :: TPred prop (TriPair (TriPair x y) y)}
        {xyf12 :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyf23 :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyfm :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyf :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyg12 :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xyg23 :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xygm :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xyg :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyfg :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyEx :: TPred prop (TriPair x y)}
        {xyDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPbXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p1xya :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1xyb :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1xym :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1XY :: TPred prop (TriPair (TriPair x y) x)}
        {eXW1 :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eXW2 :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eqXW :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {fxW :: TPred prop (TriPair (TriPair x w) x)}
        {fyW :: TPred prop (TriPair (TriPair x w) x)}
        {fstXW :: TPred prop (TriPair (TriPair x w) x)}
        {sxW :: TPred prop (TriPair (TriPair x w) w)}
        {syW :: TPred prop (TriPair (TriPair x w) w)}
        {sndXW :: TPred prop (TriPair (TriPair x w) w)}
        {xwf12 :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwf23 :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwfm :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwf :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwg12 :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwg23 :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwgm :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwg :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwfg :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwEx :: TPred prop (TriPair x w)}
        {xwDom :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eqPbXW :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {p1xwa :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1xwb :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1xwm :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1XW :: TPred prop (TriPair (TriPair x w) x)}
        {eXPb1 :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {eXPb2 :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {eqXPb :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {evTr :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {eqXX :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {strictImp :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {strictP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {eq12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {ev13P :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {ev23P :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {mEqEv :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {extImp :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {extP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {domP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {pe12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pe13 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pImp12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pImp21 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pIff :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {allIff :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom1 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom2 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom12 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {eqPow :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {e1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {e1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {eq1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {f1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {f1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {fst1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {fAb :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {pCa :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {mFP :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {ev13 :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {fibImp :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {secFib :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {ev1 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {ev2 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {mEv12 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {eqC23 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {sglImp :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {secSglS :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {secSgl :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {exC :: TPred prop (TriPair x (TPred prop (TriPair x (TriPair x y))))}
        {f12 :: TPred prop (TriTriple x TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {ex13 :: TPred prop (TriTriple x TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {totImp :: TPred prop (TriTriple x TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {secTot :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {mFibSgl :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {isSec :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {isSec1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {eqExp :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {pr12 :: TPred prop (TriTriple (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {pr23 :: TPred prop (TriTriple (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {prm :: TPred prop (TriTriple (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {relExpProj :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {relH :: TPred prop (TriPair (TriPair x w) y)}
        {ph1 :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {ph2 :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {relPairH :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {relPairHSwap :: TPred prop (TriPair (TriPair x (TriPair x y)) w)}
        {eqWW :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {dom2' :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {eqDomL :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {r12L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {ev13L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {imp12L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {imp21L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {iffL :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {allLam :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {relLam :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {pq :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {plam :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {relExpCurry :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eq1 ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriObj prop ent meetR reidxR y okY eqY ->
    TriObj prop ent meetR reidxR w okW eqW ->
    reidxR (TriPair x TriUnit) (TriPair x x) (PairOk x TriUnit okX (AllOk TriUnit)) (PairOk x x okX okX) (DiagFstRel x TriUnit) eqX bangX ->
    reidxR (TriPair y TriUnit) (TriPair y y) (PairOk y TriUnit okY (AllOk TriUnit)) (PairOk y y okY okY) (DiagFstRel y TriUnit) eqY bangY ->
    reidxR (TriPair w TriUnit) (TriPair w w) (PairOk w TriUnit okW (AllOk TriUnit)) (PairOk w w okW okW) (DiagFstRel w TriUnit) eqW bangW ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eXY1 eXY2 eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fxY fyY fstXY ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sxY syY sndXY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x TriUnit (PairOk x y okX okY) okX (AllOk TriUnit) fstXY bangX xyf12 xyf23 xyfm xyf ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y TriUnit (PairOk x y okX okY) okY (AllOk TriUnit) sndXY bangY xyg12 xyg23 xygm xyg ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) TriUnit (PairOk x y okX okY) (AllOk TriUnit) eqXY xyf xyg xyfg xyEx xyDom eqPbXY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX eqPbXY fstXY p1xya p1xyb p1xym p1XY ->
    TriProdEqSpec prop meetR reidxR x w okX okW eqX eqW eXW1 eXW2 eqXW ->
    TriFstSpec prop meetR reidxR x w okX okW eqX eqW fxW fyW fstXW ->
    TriSndSpec prop meetR reidxR x w okX okW eqX eqW sxW syW sndXW ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) x TriUnit (PairOk x w okX okW) okX (AllOk TriUnit) fstXW bangX xwf12 xwf23 xwfm xwf ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) w TriUnit (PairOk x w okX okW) okW (AllOk TriUnit) sndXW bangW xwg12 xwg23 xwgm xwg ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x w) TriUnit (PairOk x w okX okW) (AllOk TriUnit) eqXW xwf xwg xwfg xwEx xwDom eqPbXW ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) (TriPair x w) x (PairOk x w okX okW) (PairOk x w okX okW) okX eqPbXW fstXW p1xwa p1xwb p1xwm p1XW ->
    TriProdEqSpec prop meetR reidxR x (TriPair x y) okX (PairOk x y okX okY) eqX eqPbXY eXPb1 eXPb2 eqXPb ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair x (TriPair x y)) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) eqXPb evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow e1P1 e1P2 eq1P ->
    TriFstSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow f1P1 f1P2 fst1P ->
    TriPiSecSpec prop meetR impR reidxR exR allR x (TriPair x y) TriUnit okX (PairOk x y okX okY) (AllOk TriUnit) eqPbXY bangX p1XY evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) eq1P isSec isSec1 eqExp ->
    TriCompSpec prop meetR reidxR exR (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) (AllOk TriUnit) eqExp fst1P pr12 pr23 prm relExpProj ->
    TriMor prop ent meetR reidxR exR (TriPair x w) (PairOk x w okX okW) eqPbXW y okY eqY relH ->
    TriPairMorSpec prop meetR reidxR (TriPair x w) x y (PairOk x w okX okW) okX okY p1XW relH ph1 ph2 relPairH ->
    reidxR (TriPair (TriPair x (TriPair x y)) w) (TriPair (TriPair x w) (TriPair x y)) (PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) (PairOk (TriPair x w) (TriPair x y) (PairOk x w okX okW) (PairOk x y okX okY)) (ACWRel x (TriPair x y) w) relPairH relPairHSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW eqW domP evTr relPairHSwap eqWW dom2' eqDomL r12L ev13L imp12L imp21L iffL allLam relLam ->
    TriPairMorSpec prop meetR reidxR w TriUnit (TPred prop (TriPair x (TriPair x y))) okW (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) bangW relLam pq plam relExpCurry ->
    TriMor prop ent meetR reidxR exR w okW eqW (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) eqExp relExpCurry
triExpCurry tp pc isTop objX objY objW rBangX rBangY rBangW prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW prodXPb powSp prod1P fst1P secSp subSp spExpProj morH pairSpH rPairHSwap lamSp pairExpSp =
    let morBangX = triBangMor tp objX isTop rBangX
        morBangY = triBangMor tp objY isTop rBangY
        morBangW = triBangMor tp objW isTop rBangW
        morP1XY = triPbP1Mor tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY
        morP1XW = triPbP1Mor tp morBangX morBangW prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW
     in case (triCompTot tp @(TriPair x w) @x @TriUnit @(PairOk x w okX okW) @okX @(AllOk TriUnit) @p1XW @bangX, triCompTot tp @(TriPair x w) @y @TriUnit @(PairOk x w okX okW) @okY @(AllOk TriUnit) @relH @bangY, triBangTot tp @(TriPair x w) @(PairOk x w okX okW) @eqPbXW) of
            (MkSome4 spFA, MkSome4 spGB, MkSomeTriposPred rBangXW) ->
                let eqCone = triMorEqTrans tp (triBangUnique tp isTop rBangXW (compTriMor tp morBangX morP1XW spFA)) (triMorEqSym (triBangUnique tp isTop rBangXW (compTriMor tp morBangY morH spGB)))
                    slPairH =
                        MkTriSliceMor
                            { tsmMor = triPbFactorMor tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY morP1XW morH pairSpH spFA spGB eqCone
                            , tsmComm = \sp -> triPbBeta1 tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY morP1XW morH pairSpH spFA spGB eqCone sp
                            }
                 in tsmMor (triPullPiFwd tp pc morBangX morP1XY morBangW prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW prodXPb powSp prod1P fst1P secSp subSp spExpProj slPairH rPairHSwap lamSp pairExpSp)

-- | Exponential uncurrying @k : W -> Pi_{!_X}(X* Y) |-> k_ : X x_1 W -> Y@ derived from @f* -| Pi_f@.
triExpUncurry ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {eq1 :: TPred prop (TriPair TriUnit TriUnit)}
        {bangX :: TPred prop (TriPair x TriUnit)}
        {bangY :: TPred prop (TriPair y TriUnit)}
        {bangW :: TPred prop (TriPair w TriUnit)}
        {eXY1 :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eXY2 :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fxY :: TPred prop (TriPair (TriPair x y) x)}
        {fyY :: TPred prop (TriPair (TriPair x y) x)}
        {fstXY :: TPred prop (TriPair (TriPair x y) x)}
        {sxY :: TPred prop (TriPair (TriPair x y) y)}
        {syY :: TPred prop (TriPair (TriPair x y) y)}
        {sndXY :: TPred prop (TriPair (TriPair x y) y)}
        {xyf12 :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyf23 :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyfm :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyf :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyg12 :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xyg23 :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xygm :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xyg :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyfg :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyEx :: TPred prop (TriPair x y)}
        {xyDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPbXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p1xya :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1xyb :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1xym :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1XY :: TPred prop (TriPair (TriPair x y) x)}
        {p2xya :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2xyb :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2xym :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2XY :: TPred prop (TriPair (TriPair x y) y)}
        {eXW1 :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eXW2 :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eqXW :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {fxW :: TPred prop (TriPair (TriPair x w) x)}
        {fyW :: TPred prop (TriPair (TriPair x w) x)}
        {fstXW :: TPred prop (TriPair (TriPair x w) x)}
        {sxW :: TPred prop (TriPair (TriPair x w) w)}
        {syW :: TPred prop (TriPair (TriPair x w) w)}
        {sndXW :: TPred prop (TriPair (TriPair x w) w)}
        {xwf12 :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwf23 :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwfm :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwf :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwg12 :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwg23 :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwgm :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwg :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwfg :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwEx :: TPred prop (TriPair x w)}
        {xwDom :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eqPbXW :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {p1xwa :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1xwb :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1xwm :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1XW :: TPred prop (TriPair (TriPair x w) x)}
        {eXPb1 :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {eXPb2 :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {eqXPb :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {evTr :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {eqXX :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {strictImp :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {strictP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {eq12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {ev13P :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {ev23P :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {mEqEv :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {extImp :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {extP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {domP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {pe12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pe13 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pImp12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pImp21 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pIff :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {allIff :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom1 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom2 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom12 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {eqPow :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {e1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {e1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {eq1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {f1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {f1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {fst1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {s1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {s1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {snd1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {fAb :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {pCa :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {mFP :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {ev13 :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {fibImp :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {secFib :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {ev1 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {ev2 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {mEv12 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {eqC23 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {sglImp :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {secSglS :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {secSgl :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {exC :: TPred prop (TriPair x (TPred prop (TriPair x (TriPair x y))))}
        {f12 :: TPred prop (TriTriple x TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {ex13 :: TPred prop (TriTriple x TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {totImp :: TPred prop (TriTriple x TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {secTot :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {mFibSgl :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {isSec :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {isSec1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {eqExp :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {pr12 :: TPred prop (TriTriple (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {pr23 :: TPred prop (TriTriple (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {prm :: TPred prop (TriTriple (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {relExpProj :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {relK :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {k212 :: TPred prop (TriTriple w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {k223 :: TPred prop (TriTriple w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {k2m :: TPred prop (TriTriple w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {relK2 :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {k23 :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {ev13' :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {mKEv :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {exKEv :: TPred prop (TriPair (TriPair x (TriPair x y)) w)}
        {relUn :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {u2a :: TPred prop (TriTriple (TriPair x w) (TriPair x y) y)}
        {u2b :: TPred prop (TriTriple (TriPair x w) (TriPair x y) y)}
        {u2m :: TPred prop (TriTriple (TriPair x w) (TriPair x y) y)}
        {relExpUncurry :: TPred prop (TriPair (TriPair x w) y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eq1 ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriObj prop ent meetR reidxR y okY eqY ->
    TriObj prop ent meetR reidxR w okW eqW ->
    reidxR (TriPair x TriUnit) (TriPair x x) (PairOk x TriUnit okX (AllOk TriUnit)) (PairOk x x okX okX) (DiagFstRel x TriUnit) eqX bangX ->
    reidxR (TriPair y TriUnit) (TriPair y y) (PairOk y TriUnit okY (AllOk TriUnit)) (PairOk y y okY okY) (DiagFstRel y TriUnit) eqY bangY ->
    reidxR (TriPair w TriUnit) (TriPair w w) (PairOk w TriUnit okW (AllOk TriUnit)) (PairOk w w okW okW) (DiagFstRel w TriUnit) eqW bangW ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eXY1 eXY2 eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fxY fyY fstXY ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sxY syY sndXY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x TriUnit (PairOk x y okX okY) okX (AllOk TriUnit) fstXY bangX xyf12 xyf23 xyfm xyf ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y TriUnit (PairOk x y okX okY) okY (AllOk TriUnit) sndXY bangY xyg12 xyg23 xygm xyg ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) TriUnit (PairOk x y okX okY) (AllOk TriUnit) eqXY xyf xyg xyfg xyEx xyDom eqPbXY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX eqPbXY fstXY p1xya p1xyb p1xym p1XY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY eqPbXY sndXY p2xya p2xyb p2xym p2XY ->
    TriProdEqSpec prop meetR reidxR x w okX okW eqX eqW eXW1 eXW2 eqXW ->
    TriFstSpec prop meetR reidxR x w okX okW eqX eqW fxW fyW fstXW ->
    TriSndSpec prop meetR reidxR x w okX okW eqX eqW sxW syW sndXW ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) x TriUnit (PairOk x w okX okW) okX (AllOk TriUnit) fstXW bangX xwf12 xwf23 xwfm xwf ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) w TriUnit (PairOk x w okX okW) okW (AllOk TriUnit) sndXW bangW xwg12 xwg23 xwgm xwg ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x w) TriUnit (PairOk x w okX okW) (AllOk TriUnit) eqXW xwf xwg xwfg xwEx xwDom eqPbXW ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) (TriPair x w) x (PairOk x w okX okW) (PairOk x w okX okW) okX eqPbXW fstXW p1xwa p1xwb p1xwm p1XW ->
    TriProdEqSpec prop meetR reidxR x (TriPair x y) okX (PairOk x y okX okY) eqX eqPbXY eXPb1 eXPb2 eqXPb ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair x (TriPair x y)) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) eqXPb evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow e1P1 e1P2 eq1P ->
    TriFstSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow f1P1 f1P2 fst1P ->
    TriSndSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow s1P1 s1P2 snd1P ->
    TriPiSecSpec prop meetR impR reidxR exR allR x (TriPair x y) TriUnit okX (PairOk x y okX okY) (AllOk TriUnit) eqPbXY bangX p1XY evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) eq1P isSec isSec1 eqExp ->
    TriCompSpec prop meetR reidxR exR (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) (AllOk TriUnit) eqExp fst1P pr12 pr23 prm relExpProj ->
    TriMor prop ent meetR reidxR exR w okW eqW (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) eqExp relK ->
    TriCompSpec prop meetR reidxR exR w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))) okW (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) (AllOk (TPred prop (TriPair x (TriPair x y)))) relK snd1P k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TriPair w (TPred prop (TriPair x (TriPair x y)))) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk w (TPred prop (TriPair x (TriPair x y))) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (Proj23Rel (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) relK2 k23 ->
    reidxR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y)))) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) (AllOk (TPred prop (TriPair x (TriPair x y))))) (Proj13Rel (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) evTr ev13' ->
    meetR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) k23 ev13' mKEv ->
    exR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TriPair (TriPair x (TriPair x y)) w) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) (Proj12Rel (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) mKEv exKEv ->
    reidxR (TriPair (TriPair x w) (TriPair x y)) (TriPair (TriPair x (TriPair x y)) w) (PairOk (TriPair x w) (TriPair x y) (PairOk x w okX okW) (PairOk x y okX okY)) (PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) (AWCRel x w (TriPair x y)) exKEv relUn ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) (TriPair x y) y (PairOk x w okX okW) (PairOk x y okX okY) okY relUn p2XY u2a u2b u2m relExpUncurry ->
    TriMor prop ent meetR reidxR exR (TriPair x w) (PairOk x w okX okW) eqPbXW y okY eqY relExpUncurry
triExpUncurry tp isTop objX objY objW rBangX rBangY rBangW prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY spP2XY prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW prodXPb powSp prod1P fst1P snd1P secSp subSp spExpProj morK spK2 rK23 rEv13' mrKEv eKEv rUn spP2Un =
    let morBangX = triBangMor tp objX isTop rBangX
        morBangY = triBangMor tp objY isTop rBangY
        morBangW = triBangMor tp objW isTop rBangW
        morP1XY = triPbP1Mor tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY
        morP2XY = triPbP2Mor tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY spP2XY
        morExpProj = triPiProjMor tp morBangX morP1XY prodXPb powSp prod1P fst1P secSp subSp spExpProj
        slK = MkTriSliceMor morK (\sp -> triBangUnique tp isTop rBangW (compTriMor tp morExpProj morK sp))
        slUn = triPullPiBwd tp morBangX morP1XY morBangW prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW prodXPb powSp prod1P fst1P snd1P secSp subSp spExpProj slK spK2 rK23 rEv13' mrKEv eKEv rUn
     in compTriMor tp morP2XY (tsmMor slUn) spP2Un

-- | Left exponential round-trip: @uncurry (curry h) <=> h@.
triExpRoundTripL ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {eq1 :: TPred prop (TriPair TriUnit TriUnit)}
        {bangX :: TPred prop (TriPair x TriUnit)}
        {bangY :: TPred prop (TriPair y TriUnit)}
        {bangW :: TPred prop (TriPair w TriUnit)}
        {eXY1 :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eXY2 :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fxY :: TPred prop (TriPair (TriPair x y) x)}
        {fyY :: TPred prop (TriPair (TriPair x y) x)}
        {fstXY :: TPred prop (TriPair (TriPair x y) x)}
        {sxY :: TPred prop (TriPair (TriPair x y) y)}
        {syY :: TPred prop (TriPair (TriPair x y) y)}
        {sndXY :: TPred prop (TriPair (TriPair x y) y)}
        {xyf12 :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyf23 :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyfm :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyf :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyg12 :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xyg23 :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xygm :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xyg :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyfg :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyEx :: TPred prop (TriPair x y)}
        {xyDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPbXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p1xya :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1xyb :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1xym :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1XY :: TPred prop (TriPair (TriPair x y) x)}
        {p2xya :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2xyb :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2xym :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2XY :: TPred prop (TriPair (TriPair x y) y)}
        {eXW1 :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eXW2 :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eqXW :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {fxW :: TPred prop (TriPair (TriPair x w) x)}
        {fyW :: TPred prop (TriPair (TriPair x w) x)}
        {fstXW :: TPred prop (TriPair (TriPair x w) x)}
        {sxW :: TPred prop (TriPair (TriPair x w) w)}
        {syW :: TPred prop (TriPair (TriPair x w) w)}
        {sndXW :: TPred prop (TriPair (TriPair x w) w)}
        {xwf12 :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwf23 :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwfm :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwf :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwg12 :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwg23 :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwgm :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwg :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwfg :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwEx :: TPred prop (TriPair x w)}
        {xwDom :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eqPbXW :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {p1xwa :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1xwb :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1xwm :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1XW :: TPred prop (TriPair (TriPair x w) x)}
        {eXPb1 :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {eXPb2 :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {eqXPb :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {evTr :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {eqXX :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {strictImp :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {strictP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {eq12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {ev13P :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {ev23P :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {mEqEv :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {extImp :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {extP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {domP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {pe12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pe13 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pImp12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pImp21 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pIff :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {allIff :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom1 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom2 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom12 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {eqPow :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {e1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {e1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {eq1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {s1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {s1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {snd1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {relH :: TPred prop (TriPair (TriPair x w) y)}
        {ph1 :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {ph2 :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {relPairH :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {relPairHSwap :: TPred prop (TriPair (TriPair x (TriPair x y)) w)}
        {eqWW :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {dom2' :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {eqDomL :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {r12L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {ev13L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {imp12L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {imp21L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {iffL :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {allLam :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {relLam :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {pq :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {plam :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {relExpCurry :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {k212 :: TPred prop (TriTriple w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {k223 :: TPred prop (TriTriple w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {k2m :: TPred prop (TriTriple w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {relK2 :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {k23 :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {mKEv :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {exKEv :: TPred prop (TriPair (TriPair x (TriPair x y)) w)}
        {relUn :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {u2a :: TPred prop (TriTriple (TriPair x w) (TriPair x y) y)}
        {u2b :: TPred prop (TriTriple (TriPair x w) (TriPair x y) y)}
        {u2m :: TPred prop (TriTriple (TriPair x w) (TriPair x y) y)}
        {relExpUncurry :: TPred prop (TriPair (TriPair x w) y)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eq1 ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriObj prop ent meetR reidxR y okY eqY ->
    TriObj prop ent meetR reidxR w okW eqW ->
    reidxR (TriPair x TriUnit) (TriPair x x) (PairOk x TriUnit okX (AllOk TriUnit)) (PairOk x x okX okX) (DiagFstRel x TriUnit) eqX bangX ->
    reidxR (TriPair y TriUnit) (TriPair y y) (PairOk y TriUnit okY (AllOk TriUnit)) (PairOk y y okY okY) (DiagFstRel y TriUnit) eqY bangY ->
    reidxR (TriPair w TriUnit) (TriPair w w) (PairOk w TriUnit okW (AllOk TriUnit)) (PairOk w w okW okW) (DiagFstRel w TriUnit) eqW bangW ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eXY1 eXY2 eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fxY fyY fstXY ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sxY syY sndXY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x TriUnit (PairOk x y okX okY) okX (AllOk TriUnit) fstXY bangX xyf12 xyf23 xyfm xyf ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y TriUnit (PairOk x y okX okY) okY (AllOk TriUnit) sndXY bangY xyg12 xyg23 xygm xyg ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) TriUnit (PairOk x y okX okY) (AllOk TriUnit) eqXY xyf xyg xyfg xyEx xyDom eqPbXY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX eqPbXY fstXY p1xya p1xyb p1xym p1XY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY eqPbXY sndXY p2xya p2xyb p2xym p2XY ->
    TriProdEqSpec prop meetR reidxR x w okX okW eqX eqW eXW1 eXW2 eqXW ->
    TriFstSpec prop meetR reidxR x w okX okW eqX eqW fxW fyW fstXW ->
    TriSndSpec prop meetR reidxR x w okX okW eqX eqW sxW syW sndXW ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) x TriUnit (PairOk x w okX okW) okX (AllOk TriUnit) fstXW bangX xwf12 xwf23 xwfm xwf ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) w TriUnit (PairOk x w okX okW) okW (AllOk TriUnit) sndXW bangW xwg12 xwg23 xwgm xwg ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x w) TriUnit (PairOk x w okX okW) (AllOk TriUnit) eqXW xwf xwg xwfg xwEx xwDom eqPbXW ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) (TriPair x w) x (PairOk x w okX okW) (PairOk x w okX okW) okX eqPbXW fstXW p1xwa p1xwb p1xwm p1XW ->
    TriProdEqSpec prop meetR reidxR x (TriPair x y) okX (PairOk x y okX okY) eqX eqPbXY eXPb1 eXPb2 eqXPb ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair x (TriPair x y)) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) eqXPb evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow e1P1 e1P2 eq1P ->
    TriSndSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow s1P1 s1P2 snd1P ->
    TriMor prop ent meetR reidxR exR (TriPair x w) (PairOk x w okX okW) eqPbXW y okY eqY relH ->
    TriPairMorSpec prop meetR reidxR (TriPair x w) x y (PairOk x w okX okW) okX okY p1XW relH ph1 ph2 relPairH ->
    reidxR (TriPair (TriPair x (TriPair x y)) w) (TriPair (TriPair x w) (TriPair x y)) (PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) (PairOk (TriPair x w) (TriPair x y) (PairOk x w okX okW) (PairOk x y okX okY)) (ACWRel x (TriPair x y) w) relPairH relPairHSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW eqW domP evTr relPairHSwap eqWW dom2' eqDomL r12L ev13L imp12L imp21L iffL allLam relLam ->
    TriPairMorSpec prop meetR reidxR w TriUnit (TPred prop (TriPair x (TriPair x y))) okW (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) bangW relLam pq plam relExpCurry ->
    TriCompSpec prop meetR reidxR exR w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))) okW (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) (AllOk (TPred prop (TriPair x (TriPair x y)))) relExpCurry snd1P k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TriPair w (TPred prop (TriPair x (TriPair x y)))) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk w (TPred prop (TriPair x (TriPair x y))) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (Proj23Rel (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) relK2 k23 ->
    meetR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) k23 ev13L mKEv ->
    exR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TriPair (TriPair x (TriPair x y)) w) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) (Proj12Rel (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) mKEv exKEv ->
    reidxR (TriPair (TriPair x w) (TriPair x y)) (TriPair (TriPair x (TriPair x y)) w) (PairOk (TriPair x w) (TriPair x y) (PairOk x w okX okW) (PairOk x y okX okY)) (PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) (AWCRel x w (TriPair x y)) exKEv relUn ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) (TriPair x y) y (PairOk x w okX okW) (PairOk x y okX okY) okY relUn p2XY u2a u2b u2m relExpUncurry ->
    TriMorEq prop ent (TriPair x w) (PairOk x w okX okW) y okY relExpUncurry relH
triExpRoundTripL tp pc isTop objX objY objW rBangX rBangY rBangW prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY spP2XY prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW prodXPb powSp prod1P snd1P morH pairSpH rPairHSwap lamSp pairExpSp spK2 rK23 mrKEv eKEv rUn spP2Un =
    let morBangX = triBangMor tp objX isTop rBangX
        morBangY = triBangMor tp objY isTop rBangY
        morBangW = triBangMor tp objW isTop rBangW
        morP1XY = triPbP1Mor tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY
        morP1XW = triPbP1Mor tp morBangX morBangW prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW
     in case (triCompTot tp @(TriPair x w) @x @TriUnit @(PairOk x w okX okW) @okX @(AllOk TriUnit) @p1XW @bangX, triCompTot tp @(TriPair x w) @y @TriUnit @(PairOk x w okX okW) @okY @(AllOk TriUnit) @relH @bangY, triBangTot tp @(TriPair x w) @(PairOk x w okX okW) @eqPbXW, triCompTot tp @(TriPair x w) @(TriPair x y) @y @(PairOk x w okX okW) @(PairOk x y okX okY) @okY @relPairH @p2XY) of
            (MkSome4 spFA, MkSome4 spGB, MkSomeTriposPred rBangXW, MkSome4 spP2Pair) ->
                let eqCone = triMorEqTrans tp (triBangUnique tp isTop rBangXW (compTriMor tp morBangX morP1XW spFA)) (triMorEqSym (triBangUnique tp isTop rBangXW (compTriMor tp morBangY morH spGB)))
                    morPairH = triPbFactorMor tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY morP1XW morH pairSpH spFA spGB eqCone
                    eqUnPair = triPullPiRoundTripL tp pc morBangX morP1XY morBangW prodXW eqSpXW prodXPb powSp prod1P snd1P morPairH rPairHSwap lamSp pairExpSp spK2 rK23 mrKEv eKEv rUn
                    eqP2 = triCompCong tp spP2Un spP2Pair eqUnPair (triMorEqRefl tp)
                 in triMorEqTrans tp eqP2 (triPbBeta2 tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY spP2XY morP1XW morH pairSpH spFA spGB eqCone spP2Pair)

-- | Right exponential round-trip: @curry (uncurry k) <=> k@.
triExpRoundTripR ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}
        {x :: Type}
        {okX :: x -> Type}
        {eqX :: TPred prop (TriPair x x)}
        {y :: Type}
        {okY :: y -> Type}
        {eqY :: TPred prop (TriPair y y)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {eq1 :: TPred prop (TriPair TriUnit TriUnit)}
        {bangX :: TPred prop (TriPair x TriUnit)}
        {bangY :: TPred prop (TriPair y TriUnit)}
        {bangW :: TPred prop (TriPair w TriUnit)}
        {eXY1 :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eXY2 :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {fxY :: TPred prop (TriPair (TriPair x y) x)}
        {fyY :: TPred prop (TriPair (TriPair x y) x)}
        {fstXY :: TPred prop (TriPair (TriPair x y) x)}
        {sxY :: TPred prop (TriPair (TriPair x y) y)}
        {syY :: TPred prop (TriPair (TriPair x y) y)}
        {sndXY :: TPred prop (TriPair (TriPair x y) y)}
        {xyf12 :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyf23 :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyfm :: TPred prop (TriTriple (TriPair x y) x TriUnit)}
        {xyf :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyg12 :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xyg23 :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xygm :: TPred prop (TriTriple (TriPair x y) y TriUnit)}
        {xyg :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyfg :: TPred prop (TriPair (TriPair x y) TriUnit)}
        {xyEx :: TPred prop (TriPair x y)}
        {xyDom :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {eqPbXY :: TPred prop (TriPair (TriPair x y) (TriPair x y))}
        {p1xya :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1xyb :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1xym :: TPred prop (TriTriple (TriPair x y) (TriPair x y) x)}
        {p1XY :: TPred prop (TriPair (TriPair x y) x)}
        {p2xya :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2xyb :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2xym :: TPred prop (TriTriple (TriPair x y) (TriPair x y) y)}
        {p2XY :: TPred prop (TriPair (TriPair x y) y)}
        {eXW1 :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eXW2 :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eqXW :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {fxW :: TPred prop (TriPair (TriPair x w) x)}
        {fyW :: TPred prop (TriPair (TriPair x w) x)}
        {fstXW :: TPred prop (TriPair (TriPair x w) x)}
        {sxW :: TPred prop (TriPair (TriPair x w) w)}
        {syW :: TPred prop (TriPair (TriPair x w) w)}
        {sndXW :: TPred prop (TriPair (TriPair x w) w)}
        {xwf12 :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwf23 :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwfm :: TPred prop (TriTriple (TriPair x w) x TriUnit)}
        {xwf :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwg12 :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwg23 :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwgm :: TPred prop (TriTriple (TriPair x w) w TriUnit)}
        {xwg :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwfg :: TPred prop (TriPair (TriPair x w) TriUnit)}
        {xwEx :: TPred prop (TriPair x w)}
        {xwDom :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {eqPbXW :: TPred prop (TriPair (TriPair x w) (TriPair x w))}
        {p1xwa :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1xwb :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1xwm :: TPred prop (TriTriple (TriPair x w) (TriPair x w) x)}
        {p1XW :: TPred prop (TriPair (TriPair x w) x)}
        {eXPb1 :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {eXPb2 :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {eqXPb :: TPred prop (TriPair (TriPair x (TriPair x y)) (TriPair x (TriPair x y)))}
        {evTr :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {eqXX :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {strictImp :: TPred prop (TriPair (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {strictP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {eq12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {ev13P :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {ev23P :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {mEqEv :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {extImp :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))))}
        {extP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {domP :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {pe12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pe13 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pImp12 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pImp21 :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {pIff :: TPred prop (TriTriple (TriPair x (TriPair x y)) (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {allIff :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom1 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom2 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {dom12 :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {eqPow :: TPred prop (TriPair (TPred prop (TriPair x (TriPair x y))) (TPred prop (TriPair x (TriPair x y))))}
        {e1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {e1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {eq1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {f1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {f1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {fst1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {s1P1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {s1P2 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {snd1P :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {fAb :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {pCa :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {mFP :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {ev13 :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {fibImp :: TPred prop (TriTriple (TriPair x (TriPair x y)) TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {secFib :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {ev1 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {ev2 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {mEv12 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {eqC23 :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {sglImp :: TPred prop (TriQuad x (TriPair x y) (TriPair x y) (TPred prop (TriPair x (TriPair x y))))}
        {secSglS :: TPred prop (TPred prop (TriPair x (TriPair x y)))}
        {secSgl :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {exC :: TPred prop (TriPair x (TPred prop (TriPair x (TriPair x y))))}
        {f12 :: TPred prop (TriTriple x TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {ex13 :: TPred prop (TriTriple x TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {totImp :: TPred prop (TriTriple x TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {secTot :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {mFibSgl :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {isSec :: TPred prop (TriPair TriUnit (TPred prop (TriPair x (TriPair x y))))}
        {isSec1 :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {eqExp :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {pr12 :: TPred prop (TriTriple (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {pr23 :: TPred prop (TriTriple (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {prm :: TPred prop (TriTriple (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {relExpProj :: TPred prop (TriPair (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit)}
        {relK :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {k212 :: TPred prop (TriTriple w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {k223 :: TPred prop (TriTriple w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {k2m :: TPred prop (TriTriple w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))))}
        {relK2 :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {k23 :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {ev13' :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {mKEv :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {exKEv :: TPred prop (TriPair (TriPair x (TriPair x y)) w)}
        {relUn :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {u2a :: TPred prop (TriTriple (TriPair x w) (TriPair x y) y)}
        {u2b :: TPred prop (TriTriple (TriPair x w) (TriPair x y) y)}
        {u2m :: TPred prop (TriTriple (TriPair x w) (TriPair x y) y)}
        {relExpUncurry :: TPred prop (TriPair (TriPair x w) y)}
        {ph1 :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {ph2 :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {relPairUn :: TPred prop (TriPair (TriPair x w) (TriPair x y))}
        {relPairUnSwap :: TPred prop (TriPair (TriPair x (TriPair x y)) w)}
        {eqWW :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {dom2' :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {eqDomL :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {r12L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {imp12L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {imp21L :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {iffL :: TPred prop (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))))}
        {allLam :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {relLamPair :: TPred prop (TriPair w (TPred prop (TriPair x (TriPair x y))))}
        {pq :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {plam :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}
        {relExpCurry :: TPred prop (TriPair w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    IsTop (AllOk (TPred prop (TriPair TriUnit TriUnit))) (ent (TriPair TriUnit TriUnit) (PairOk TriUnit TriUnit (AllOk TriUnit) (AllOk TriUnit))) eq1 ->
    TriObj prop ent meetR reidxR x okX eqX ->
    TriObj prop ent meetR reidxR y okY eqY ->
    TriObj prop ent meetR reidxR w okW eqW ->
    reidxR (TriPair x TriUnit) (TriPair x x) (PairOk x TriUnit okX (AllOk TriUnit)) (PairOk x x okX okX) (DiagFstRel x TriUnit) eqX bangX ->
    reidxR (TriPair y TriUnit) (TriPair y y) (PairOk y TriUnit okY (AllOk TriUnit)) (PairOk y y okY okY) (DiagFstRel y TriUnit) eqY bangY ->
    reidxR (TriPair w TriUnit) (TriPair w w) (PairOk w TriUnit okW (AllOk TriUnit)) (PairOk w w okW okW) (DiagFstRel w TriUnit) eqW bangW ->
    TriProdEqSpec prop meetR reidxR x y okX okY eqX eqY eXY1 eXY2 eqXY ->
    TriFstSpec prop meetR reidxR x y okX okY eqX eqY fxY fyY fstXY ->
    TriSndSpec prop meetR reidxR x y okX okY eqX eqY sxY syY sndXY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) x TriUnit (PairOk x y okX okY) okX (AllOk TriUnit) fstXY bangX xyf12 xyf23 xyfm xyf ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) y TriUnit (PairOk x y okX okY) okY (AllOk TriUnit) sndXY bangY xyg12 xyg23 xygm xyg ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x y) TriUnit (PairOk x y okX okY) (AllOk TriUnit) eqXY xyf xyg xyfg xyEx xyDom eqPbXY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) x (PairOk x y okX okY) (PairOk x y okX okY) okX eqPbXY fstXY p1xya p1xyb p1xym p1XY ->
    TriCompSpec prop meetR reidxR exR (TriPair x y) (TriPair x y) y (PairOk x y okX okY) (PairOk x y okX okY) okY eqPbXY sndXY p2xya p2xyb p2xym p2XY ->
    TriProdEqSpec prop meetR reidxR x w okX okW eqX eqW eXW1 eXW2 eqXW ->
    TriFstSpec prop meetR reidxR x w okX okW eqX eqW fxW fyW fstXW ->
    TriSndSpec prop meetR reidxR x w okX okW eqX eqW sxW syW sndXW ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) x TriUnit (PairOk x w okX okW) okX (AllOk TriUnit) fstXW bangX xwf12 xwf23 xwfm xwf ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) w TriUnit (PairOk x w okX okW) okW (AllOk TriUnit) sndXW bangW xwg12 xwg23 xwgm xwg ->
    TriEqObjSpec prop meetR reidxR exR (TriPair x w) TriUnit (PairOk x w okX okW) (AllOk TriUnit) eqXW xwf xwg xwfg xwEx xwDom eqPbXW ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) (TriPair x w) x (PairOk x w okX okW) (PairOk x w okX okW) okX eqPbXW fstXW p1xwa p1xwb p1xwm p1XW ->
    TriProdEqSpec prop meetR reidxR x (TriPair x y) okX (PairOk x y okX okY) eqX eqPbXY eXPb1 eXPb2 eqXPb ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair x (TriPair x y)) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) eqXPb evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow e1P1 e1P2 eq1P ->
    TriFstSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow f1P1 f1P2 fst1P ->
    TriSndSpec prop meetR reidxR TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) eq1 eqPow s1P1 s1P2 snd1P ->
    TriPiSecSpec prop meetR impR reidxR exR allR x (TriPair x y) TriUnit okX (PairOk x y okX okY) (AllOk TriUnit) eqPbXY bangX p1XY evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) eq1P isSec isSec1 eqExp ->
    TriCompSpec prop meetR reidxR exR (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) TriUnit (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) (AllOk TriUnit) eqExp fst1P pr12 pr23 prm relExpProj ->
    TriMor prop ent meetR reidxR exR w okW eqW (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) eqExp relK ->
    TriCompSpec prop meetR reidxR exR w (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (TPred prop (TriPair x (TriPair x y))) okW (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) (AllOk (TPred prop (TriPair x (TriPair x y)))) relK snd1P k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TriPair w (TPred prop (TriPair x (TriPair x y)))) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk w (TPred prop (TriPair x (TriPair x y))) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (Proj23Rel (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) relK2 k23 ->
    meetR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) k23 ev13' mKEv ->
    exR (TriTriple (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) (TriPair (TriPair x (TriPair x y)) w) (TripleOk (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y))) (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW (AllOk (TPred prop (TriPair x (TriPair x y))))) (PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) (Proj12Rel (TriPair x (TriPair x y)) w (TPred prop (TriPair x (TriPair x y)))) mKEv exKEv ->
    reidxR (TriPair (TriPair x w) (TriPair x y)) (TriPair (TriPair x (TriPair x y)) w) (PairOk (TriPair x w) (TriPair x y) (PairOk x w okX okW) (PairOk x y okX okY)) (PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) (AWCRel x w (TriPair x y)) exKEv relUn ->
    TriCompSpec prop meetR reidxR exR (TriPair x w) (TriPair x y) y (PairOk x w okX okW) (PairOk x y okX okY) okY relUn p2XY u2a u2b u2m relExpUncurry ->
    TriPairMorSpec prop meetR reidxR (TriPair x w) x y (PairOk x w okX okW) okX okY p1XW relExpUncurry ph1 ph2 relPairUn ->
    reidxR (TriPair (TriPair x (TriPair x y)) w) (TriPair (TriPair x w) (TriPair x y)) (PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) (PairOk (TriPair x w) (TriPair x y) (PairOk x w okX okW) (PairOk x y okX okY)) (ACWRel x (TriPair x y) w) relPairUn relPairUnSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW eqW domP evTr relPairUnSwap eqWW dom2' eqDomL r12L ev13' imp12L imp21L iffL allLam relLamPair ->
    TriPairMorSpec prop meetR reidxR w TriUnit (TPred prop (TriPair x (TriPair x y))) okW (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y)))) bangW relLamPair pq plam relExpCurry ->
    TriMorEq prop ent w okW (TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) (PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) relExpCurry relK
triExpRoundTripR tp pc isTop objX objY objW rBangX rBangY rBangW prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY spP2XY prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW prodXPb powSp prod1P fst1P snd1P secSp subSp spExpProj morK spK2 rK23 mrKEv eKEv rUn spP2Un pairUnSp rPairUnSwap lamPairSp@(MkTriLamSpec _ _ _ _ rEv13' _ _ _) pairExpSp =
    let morBangX = triBangMor tp objX isTop rBangX
        morBangY = triBangMor tp objY isTop rBangY
        morBangW = triBangMor tp objW isTop rBangW
        morP1XY = triPbP1Mor tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY
        morP2XY = triPbP2Mor tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY spP2XY
        morP1XW = triPbP1Mor tp morBangX morBangW prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW
        morExpProj = triPiProjMor tp morBangX morP1XY prodXPb powSp prod1P fst1P secSp subSp spExpProj
        slK = MkTriSliceMor morK (\sp -> triBangUnique tp isTop rBangW (compTriMor tp morExpProj morK sp))
        slUn = triPullPiBwd tp morBangX morP1XY morBangW prodXW fstXW sndXW spXWF spXWG eqSpXW spP1XW prodXPb powSp prod1P fst1P snd1P secSp subSp spExpProj slK spK2 rK23 rEv13' mrKEv eKEv rUn
        morUncurry = compTriMor tp morP2XY (tsmMor slUn) spP2Un
        objPow = triPowObj tp powSp
        obj1P = triProdObj tp (triTermObj tp isTop) objPow prod1P
        morKLift = triSubLiftCod tp obj1P subSp morK
        sndM = triSndMor tp (triTermObj tp isTop) objPow prod1P snd1P
        morK2 = compTriMor tp sndM morKLift spK2
        hpACW = trFiber tp @(TriPair (TriPair x (TriPair x y)) w) @(PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW)
        acw = acwSetFun @x @(TriPair x y) @w @okX @(PairOk x y okX okY) @okW
        awc = awcSetFun @x @w @(TriPair x y) @okX @okW @(PairOk x y okX okY)
        idACW = idSetFun @(TriPair (TriPair x (TriPair x y)) w) @(PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW)
     in case (triCompTot tp @(TriPair x w) @x @TriUnit @(PairOk x w okX okW) @okX @(AllOk TriUnit) @p1XW @bangX, triCompTot tp @(TriPair x w) @y @TriUnit @(PairOk x w okX okW) @okY @(AllOk TriUnit) @relExpUncurry @bangY, triBangTot tp @(TriPair x w) @(PairOk x w okX okW) @eqPbXW, triCompTot tp @(TriPair x w) @(TriPair x y) @x @(PairOk x w okX okW) @(PairOk x y okX okY) @okX @relUn @p1XY, trReidxTot tp @(TriPair (TriPair x (TriPair x y)) w) @(TriPair (TriPair x w) (TriPair x y)) @(PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) @(PairOk (TriPair x w) (TriPair x y) (PairOk x w okX okW) (PairOk x y okX okY)) @(ACWRel x (TriPair x y) w) @relUn acw, trReidxTot tp @(TriPair (TriPair x (TriPair x y)) w) @(TriPair (TriPair x (TriPair x y)) w) @(PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) @(PairOk (TriPair x (TriPair x y)) w (PairOk x (TriPair x y) okX (PairOk x y okX okY)) okW) @(IdRel (TriPair (TriPair x (TriPair x y)) w)) @exKEv idACW, triCompTot tp @w @(TriPair TriUnit (TPred prop (TriPair x (TriPair x y)))) @TriUnit @okW @(PairOk TriUnit (TPred prop (TriPair x (TriPair x y))) (AllOk TriUnit) (AllOk (TPred prop (TriPair x (TriPair x y))))) @(AllOk TriUnit) @relK @fst1P) of
            (MkSome4 spFA, MkSome4 spGB, MkSomeTriposPred rBangXW, MkSome4 spP1Un, MkSomeTriposPred rUnSwap, MkSomeTriposPred rIdEx, MkSome4 spFstK) ->
                let eqCone = triMorEqTrans tp (triBangUnique tp isTop rBangXW (compTriMor tp morBangX morP1XW spFA)) (triMorEqSym (triBangUnique tp isTop rBangXW (compTriMor tp morBangY morUncurry spGB)))
                    morPairUn = triPbFactorMor tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY morP1XW morUncurry pairUnSp spFA spGB eqCone
                    morLamPair = triPullPiLamMor tp pc objX (tmDom morP1XY) objW prodXW eqSpXW prodXPb powSp morPairUn rPairUnSwap lamPairSp
                    eqUnPair = triPbUnique tp morBangX morBangY prodXY fstXY sndXY spXYF spXYG eqSpXY spP1XY spP2XY morP1XW morUncurry pairUnSp spFA spGB eqCone (tsmMor slUn) spP1Un spP2Un (tsmComm slUn spP1Un) (triMorEqRefl tp)
                    eqUnPairSwap = MkPreEquiv (trReidxMono tp acw rUnSwap rPairUnSwap (preFwd eqUnPair)) (trReidxMono tp acw rPairUnSwap rUnSwap (preBwd eqUnPair))
                    eqExUnSwap = preEquivTrans hpACW (preEquivSym (trReidxId tp rIdEx)) (triReidxCompExt tp acw awc idACW (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkIdRel -> MkTriCompRel MkACWRel MkAWCRel) (\_ (MkTriCompRel MkACWRel MkAWCRel) -> MkIdRel)) rUn rUnSwap rIdEx)
                    eqExPairSwap = preEquivTrans hpACW eqExUnSwap eqUnPairSwap
                    eqK2Lam = triPowUnique tp powSp lamPairSp morLamPair morK2 rK23 mrKEv eKEv eqExPairSwap
                    eqFstQ = triPiSliceFstEq tp morBangX morP1XY prodXPb powSp prod1P fst1P secSp subSp spExpProj slK spFstK
                 in triMorEqSym (triProdUnique tp morBangW morLamPair prod1P fst1P snd1P pairExpSp morKLift spFstK spK2 eqFstQ eqK2Lam)

{- | Chosen slice objects and operations for @Set[P]@ over a 'Tripos' with
'HasPowerCarrier'. The record contains the elementary topos witness,
slice identity and composition, and the object actions of dependent sum,
base change, and dependent product.

See Note [Locally cartesian closed structure on Set[P]] and
Note [Comparison with SliceLCCC].
-}
type TriposLCCC ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    TPred prop prop ->
    (forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type) ->
    Type
data TriposLCCC prop ent meetR impR reidxR exR allR tr curryR where
    MkTriposLCCC ::
        forall
            (prop :: Type)
            (ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (tr :: TPred prop prop)
            (curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type).
        { tlTopos :: TriposTopos prop ent meetR impR reidxR exR allR tr curryR
        , tlSliceId ::
            forall (b :: Type) (okB :: b -> Type) (eqB :: TPred prop (TriPair b b)) (x :: Type) (okX :: x -> Type) (eqX :: TPred prop (TriPair x x)) (relP :: TPred prop (TriPair x b)).
            TriMor prop ent meetR reidxR exR x okX eqX b okB eqB relP ->
            TriSliceMor prop ent meetR reidxR exR b okB eqB x okX eqX relP x okX eqX relP eqX
        , tlSliceComp ::
            forall
                (b :: Type)
                (okB :: b -> Type)
                (eqB :: TPred prop (TriPair b b))
                (x :: Type)
                (okX :: x -> Type)
                (eqX :: TPred prop (TriPair x x))
                (relP :: TPred prop (TriPair x b))
                (y :: Type)
                (okY :: y -> Type)
                (eqY :: TPred prop (TriPair y y))
                (relQ :: TPred prop (TriPair y b))
                (z :: Type)
                (okZ :: z -> Type)
                (eqZ :: TPred prop (TriPair z z))
                (relR :: TPred prop (TriPair z b))
                (relF :: TPred prop (TriPair x y))
                (relG :: TPred prop (TriPair y z))
                (c12 :: TPred prop (TriTriple x y z))
                (c23 :: TPred prop (TriTriple x y z))
                (cm :: TPred prop (TriTriple x y z))
                (relGF :: TPred prop (TriPair x z)).
            TriMor prop ent meetR reidxR exR z okZ eqZ b okB eqB relR ->
            TriSliceMor prop ent meetR reidxR exR b okB eqB y okY eqY relQ z okZ eqZ relR relG ->
            TriSliceMor prop ent meetR reidxR exR b okB eqB x okX eqX relP y okY eqY relQ relF ->
            TriCompSpec prop meetR reidxR exR x y z okX okY okZ relF relG c12 c23 cm relGF ->
            TriSliceMor prop ent meetR reidxR exR b okB eqB x okX eqX relP z okZ eqZ relR relGF
        , tlSigmaObj ::
            forall
                (a :: Type)
                (okA :: a -> Type)
                (eqA :: TPred prop (TriPair a a))
                (b :: Type)
                (okB :: b -> Type)
                (eqB :: TPred prop (TriPair b b))
                (c :: Type)
                (okC :: c -> Type)
                (eqC :: TPred prop (TriPair c c))
                (relF :: TPred prop (TriPair a b))
                (relP :: TPred prop (TriPair c a))
                (c12 :: TPred prop (TriTriple c a b))
                (c23 :: TPred prop (TriTriple c a b))
                (cm :: TPred prop (TriTriple c a b))
                (relFP :: TPred prop (TriPair c b)).
            TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
            TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
            TriCompSpec prop meetR reidxR exR c a b okC okA okB relP relF c12 c23 cm relFP ->
            TriMor prop ent meetR reidxR exR c okC eqC b okB eqB relFP
        , tlPullObj ::
            forall
                (a :: Type)
                (okA :: a -> Type)
                (eqA :: TPred prop (TriPair a a))
                (b :: Type)
                (okB :: b -> Type)
                (eqB :: TPred prop (TriPair b b))
                (d :: Type)
                (okD :: d -> Type)
                (eqD :: TPred prop (TriPair d d))
                (relF :: TPred prop (TriPair a b))
                (relQ :: TPred prop (TriPair d b))
                (e1 :: TPred prop (TriPair (TriPair a d) (TriPair a d)))
                (e2 :: TPred prop (TriPair (TriPair a d) (TriPair a d)))
                (eqAD :: TPred prop (TriPair (TriPair a d) (TriPair a d)))
                (fx :: TPred prop (TriPair (TriPair a d) a))
                (fy :: TPred prop (TriPair (TriPair a d) a))
                (relFst :: TPred prop (TriPair (TriPair a d) a))
                (sx :: TPred prop (TriPair (TriPair a d) d))
                (sy :: TPred prop (TriPair (TriPair a d) d))
                (relSnd :: TPred prop (TriPair (TriPair a d) d))
                (ff12 :: TPred prop (TriTriple (TriPair a d) a b))
                (ff23 :: TPred prop (TriTriple (TriPair a d) a b))
                (ffm :: TPred prop (TriTriple (TriPair a d) a b))
                (fFst :: TPred prop (TriPair (TriPair a d) b))
                (qs12 :: TPred prop (TriTriple (TriPair a d) d b))
                (qs23 :: TPred prop (TriTriple (TriPair a d) d b))
                (qsm :: TPred prop (TriTriple (TriPair a d) d b))
                (qSnd :: TPred prop (TriPair (TriPair a d) b))
                (fgMeet :: TPred prop (TriPair (TriPair a d) b))
                (exEq :: TPred prop (TriPair a d))
                (eqDom :: TPred prop (TriPair (TriPair a d) (TriPair a d)))
                (eqPb :: TPred prop (TriPair (TriPair a d) (TriPair a d))).
            TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
            TriMor prop ent meetR reidxR exR d okD eqD b okB eqB relQ ->
            TriProdEqSpec prop meetR reidxR a d okA okD eqA eqD e1 e2 eqAD ->
            TriFstSpec prop meetR reidxR a d okA okD eqA eqD fx fy relFst ->
            TriSndSpec prop meetR reidxR a d okA okD eqA eqD sx sy relSnd ->
            TriCompSpec prop meetR reidxR exR (TriPair a d) a b (PairOk a d okA okD) okA okB relFst relF ff12 ff23 ffm fFst ->
            TriCompSpec prop meetR reidxR exR (TriPair a d) d b (PairOk a d okA okD) okD okB relSnd relQ qs12 qs23 qsm qSnd ->
            TriEqObjSpec prop meetR reidxR exR (TriPair a d) b (PairOk a d okA okD) okB eqAD fFst qSnd fgMeet exEq eqDom eqPb ->
            TriObj prop ent meetR reidxR (TriPair a d) (PairOk a d okA okD) eqPb
        , tlPiObj ::
            forall
                (a :: Type)
                (okA :: a -> Type)
                (eqA :: TPred prop (TriPair a a))
                (b :: Type)
                (okB :: b -> Type)
                (eqB :: TPred prop (TriPair b b))
                (c :: Type)
                (okC :: c -> Type)
                (eqC :: TPred prop (TriPair c c))
                (relF :: TPred prop (TriPair a b))
                (relP :: TPred prop (TriPair c a))
                (eAC1 :: TPred prop (TriPair (TriPair a c) (TriPair a c)))
                (eAC2 :: TPred prop (TriPair (TriPair a c) (TriPair a c)))
                (eqAC :: TPred prop (TriPair (TriPair a c) (TriPair a c)))
                (evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))))
                (eqXX :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))))
                (strictImp :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))))
                (strictP :: TPred prop (TPred prop (TriPair a c)))
                (eq12 :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))))
                (ev13P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))))
                (ev23P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))))
                (mEqEv :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))))
                (extImp :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))))
                (extP :: TPred prop (TPred prop (TriPair a c)))
                (domP :: TPred prop (TPred prop (TriPair a c)))
                (pe12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (pe13 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (pImp12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (pImp21 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (pIff :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (allIff :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (dom1 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (dom2 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (dom12 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (eqPow :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
                (eBP1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))))
                (eBP2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))))
                (eqBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))))
                (fAb :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
                (pCa :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
                (mFP :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
                (ev13 :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
                (fibImp :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
                (secFib :: TPred prop (TriPair b (TPred prop (TriPair a c))))
                (ev1 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
                (ev2 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
                (mEv12 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
                (eqC23 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
                (sglImp :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
                (secSglS :: TPred prop (TPred prop (TriPair a c)))
                (secSgl :: TPred prop (TriPair b (TPred prop (TriPair a c))))
                (exC :: TPred prop (TriPair a (TPred prop (TriPair a c))))
                (f12 :: TPred prop (TriTriple a b (TPred prop (TriPair a c))))
                (ex13 :: TPred prop (TriTriple a b (TPred prop (TriPair a c))))
                (totImp :: TPred prop (TriTriple a b (TPred prop (TriPair a c))))
                (secTot :: TPred prop (TriPair b (TPred prop (TriPair a c))))
                (mFibSgl :: TPred prop (TriPair b (TPred prop (TriPair a c))))
                (isSec :: TPred prop (TriPair b (TPred prop (TriPair a c))))
                (isSec1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))))
                (eqPi :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))).
            TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
            TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
            TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
            TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
            TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
            TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
            TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
            TriObj prop ent meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi
        } ->
        TriposLCCC prop ent meetR impR reidxR exR allR tr curryR

-- | Construct the chosen slice objects and operations in 'TriposLCCC'.
triposToLCCC ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {curryR :: forall (x :: Type) (z :: Type) -> TPred prop (TriPair x z) -> z -> TPred prop x -> Type}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    TriposLCCC prop ent meetR impR reidxR exR allR tr curryR
triposToLCCC tp pc =
    MkTriposLCCC
        { tlTopos = triposToTopos tp pc
        , tlSliceId = triSliceId tp
        , tlSliceComp = triSliceComp tp
        , tlSigmaObj = triSigmaObj tp
        , tlPullObj = triPbObj tp
        , tlPiObj = triPiObj tp
        }
