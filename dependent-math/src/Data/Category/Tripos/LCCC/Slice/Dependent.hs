{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Slice categories, dependent sum, and base change in @Set[P]@.
-}
module Data.Category.Tripos.LCCC.Slice.Dependent (
    TriSliceMor (..),
    mkTriSliceMor,
    triSliceId,
    triSliceComp,
    triSliceIdLeft,
    triSliceIdRight,
    triSliceAssoc,
    triSliceCompCong,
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
) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.Topos.Dependent
import Data.Kind (Type)

-- ---------------------------------------------------------------------------
-- 2. Slice categories Set[P] / B
-- ---------------------------------------------------------------------------

-- | A morphism in the slice category @Set[P] / (B, okB, eqB)@ from @(A, p)@ to @(C, q)@.
type TriSliceMor ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (b :: Type) ->
    (b -> Type) ->
    TPred prop (TriPair b b) ->
    forall (a :: Type) ->
    (a -> Type) ->
    TPred prop (TriPair a a) ->
    TPred prop (TriPair a b) ->
    forall (c :: Type) ->
    (c -> Type) ->
    TPred prop (TriPair c c) ->
    TPred prop (TriPair c b) ->
    TPred prop (TriPair a c) ->
    Type
data TriSliceMor prop ent meetR reidxR exR b okB eqB a okA eqA relP c okC eqC relQ relH where
    MkTriSliceMor ::
        forall
            (prop :: Type)
            (ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (b :: Type)
            (okB :: b -> Type)
            (eqB :: TPred prop (TriPair b b))
            (a :: Type)
            (okA :: a -> Type)
            (eqA :: TPred prop (TriPair a a))
            (relP :: TPred prop (TriPair a b))
            (c :: Type)
            (okC :: c -> Type)
            (eqC :: TPred prop (TriPair c c))
            (relQ :: TPred prop (TriPair c b))
            (relH :: TPred prop (TriPair a c)).
        { tsmMor :: TriMor prop ent meetR reidxR exR a okA eqA c okC eqC relH
        , tsmComm ::
            forall
                {qh12 :: TPred prop (TriTriple a c b)}
                {qh23 :: TPred prop (TriTriple a c b)}
                {qhm :: TPred prop (TriTriple a c b)}
                {qh :: TPred prop (TriPair a b)}.
            TriCompSpec prop meetR reidxR exR a c b okA okC okB relH relQ qh12 qh23 qhm qh ->
            TriMorEq prop ent a okA b okB qh relP
        } ->
        TriSliceMor prop ent meetR reidxR exR b okB eqB a okA eqA relP c okC eqC relQ relH

-- | Build a 'TriSliceMor' from a single commuting composition witness.
mkTriSliceMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {relP :: TPred prop (TriPair a b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {relQ :: TPred prop (TriPair c b)}
        {relH :: TPred prop (TriPair a c)}
        {qh12 :: TPred prop (TriTriple a c b)}
        {qh23 :: TPred prop (TriTriple a c b)}
        {qhm :: TPred prop (TriTriple a c b)}
        {qh :: TPred prop (TriPair a b)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA c okC eqC relH ->
    TriCompSpec prop meetR reidxR exR a c b okA okC okB relH relQ qh12 qh23 qhm qh ->
    TriMorEq prop ent a okA b okB qh relP ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB a okA eqA relP c okC eqC relQ relH
mkTriSliceMor tp morH sp0 eq0 =
    MkTriSliceMor
        { tsmMor = morH
        , tsmComm = \sp -> triMorEqTrans tp (triCompCong tp sp sp0 (triMorEqRefl tp) (triMorEqRefl tp)) eq0
        }

-- | Identity morphism in @Set[P] / B@.
triSliceId ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {relP :: TPred prop (TriPair a b)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relP ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB a okA eqA relP a okA eqA relP eqA
triSliceId tp morP =
    MkTriSliceMor
        { tsmMor = idTriMor tp (tmDom morP)
        , tsmComm = \sp -> triIdRight tp morP sp
        }

-- | Composition of morphisms in @Set[P] / B@.
triSliceComp ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {relP :: TPred prop (TriPair a b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {relQ :: TPred prop (TriPair c b)}
        {d :: Type}
        {okD :: d -> Type}
        {eqD :: TPred prop (TriPair d d)}
        {relR :: TPred prop (TriPair d b)}
        {relH :: TPred prop (TriPair a c)}
        {relK :: TPred prop (TriPair c d)}
        {kh12 :: TPred prop (TriTriple a c d)}
        {kh23 :: TPred prop (TriTriple a c d)}
        {khm :: TPred prop (TriTriple a c d)}
        {relKH :: TPred prop (TriPair a d)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR d okD eqD b okB eqB relR ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB c okC eqC relQ d okD eqD relR relK ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB a okA eqA relP c okC eqC relQ relH ->
    TriCompSpec prop meetR reidxR exR a c d okA okC okD relH relK kh12 kh23 khm relKH ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB a okA eqA relP d okD eqD relR relKH
triSliceComp tp morR slK slH spKH =
    MkTriSliceMor
        { tsmMor = compTriMor tp (tsmMor slK) (tsmMor slH) spKH
        , tsmComm = \spRKH ->
            case triCompTot tp @c @d @b @okC @okD @okB @relK @relR of
                MkSome4 @_ @_ @_ @rk spRK ->
                    case (triCompTot tp @a @c @b @okA @okC @okB @relH @rk, triCompTot tp @a @c @b @okA @okC @okB @relH @relQ) of
                        (MkSome4 spRKH2, MkSome4 spQH) ->
                            triMorEqTrans
                                tp
                                (triMorEqSym (triAssoc tp (tsmMor slH) (tsmMor slK) morR spKH spRK spRKH2 spRKH))
                                (triMorEqTrans tp (triCompCong tp spRKH2 spQH (triMorEqRefl tp) (tsmComm slK spRK)) (tsmComm slH spQH))
        }

-- | Left identity law in @Set[P] / B@.
triSliceIdLeft ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {relP :: TPred prop (TriPair a b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {relQ :: TPred prop (TriPair c b)}
        {relH :: TPred prop (TriPair a c)}
        {c12 :: TPred prop (TriTriple a c c)}
        {c23 :: TPred prop (TriTriple a c c)}
        {cm :: TPred prop (TriTriple a c c)}
        {ih :: TPred prop (TriPair a c)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB a okA eqA relP c okC eqC relQ relH ->
    TriCompSpec prop meetR reidxR exR a c c okA okC okC relH eqC c12 c23 cm ih ->
    TriMorEq prop ent a okA c okC ih relH
triSliceIdLeft tp slH = triIdLeft tp (tsmMor slH)

-- | Right identity law in @Set[P] / B@.
triSliceIdRight ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {relP :: TPred prop (TriPair a b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {relQ :: TPred prop (TriPair c b)}
        {relH :: TPred prop (TriPair a c)}
        {c12 :: TPred prop (TriTriple a a c)}
        {c23 :: TPred prop (TriTriple a a c)}
        {cm :: TPred prop (TriTriple a a c)}
        {hi :: TPred prop (TriPair a c)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB a okA eqA relP c okC eqC relQ relH ->
    TriCompSpec prop meetR reidxR exR a a c okA okA okC eqA relH c12 c23 cm hi ->
    TriMorEq prop ent a okA c okC hi relH
triSliceIdRight tp slH = triIdRight tp (tsmMor slH)

-- | Associativity of composition in @Set[P] / B@.
triSliceAssoc ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {relP :: TPred prop (TriPair a b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {relQ :: TPred prop (TriPair c b)}
        {d :: Type}
        {okD :: d -> Type}
        {eqD :: TPred prop (TriPair d d)}
        {relR :: TPred prop (TriPair d b)}
        {e :: Type}
        {okE :: e -> Type}
        {eqE :: TPred prop (TriPair e e)}
        {relS :: TPred prop (TriPair e b)}
        {relF :: TPred prop (TriPair a c)}
        {relG :: TPred prop (TriPair c d)}
        {relH :: TPred prop (TriPair d e)}
        {gf12 :: TPred prop (TriTriple a c d)}
        {gf23 :: TPred prop (TriTriple a c d)}
        {gfm :: TPred prop (TriTriple a c d)}
        {gf :: TPred prop (TriPair a d)}
        {hg12 :: TPred prop (TriTriple c d e)}
        {hg23 :: TPred prop (TriTriple c d e)}
        {hgm :: TPred prop (TriTriple c d e)}
        {hg :: TPred prop (TriPair c e)}
        {l12 :: TPred prop (TriTriple a c e)}
        {l23 :: TPred prop (TriTriple a c e)}
        {lm :: TPred prop (TriTriple a c e)}
        {lhs :: TPred prop (TriPair a e)}
        {r12 :: TPred prop (TriTriple a d e)}
        {r23 :: TPred prop (TriTriple a d e)}
        {rm :: TPred prop (TriTriple a d e)}
        {rhs :: TPred prop (TriPair a e)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB a okA eqA relP c okC eqC relQ relF ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB c okC eqC relQ d okD eqD relR relG ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB d okD eqD relR e okE eqE relS relH ->
    TriCompSpec prop meetR reidxR exR a c d okA okC okD relF relG gf12 gf23 gfm gf ->
    TriCompSpec prop meetR reidxR exR c d e okC okD okE relG relH hg12 hg23 hgm hg ->
    TriCompSpec prop meetR reidxR exR a c e okA okC okE relF hg l12 l23 lm lhs ->
    TriCompSpec prop meetR reidxR exR a d e okA okD okE gf relH r12 r23 rm rhs ->
    TriMorEq prop ent a okA e okE lhs rhs
triSliceAssoc tp slF slG slH = triAssoc tp (tsmMor slF) (tsmMor slG) (tsmMor slH)

-- | Congruence of slice composition with respect to morphism equality.
triSliceCompCong ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {c :: Type}
        {okC :: c -> Type}
        {d :: Type}
        {okD :: d -> Type}
        {relF1 :: TPred prop (TriPair a c)}
        {relF2 :: TPred prop (TriPair a c)}
        {relG1 :: TPred prop (TriPair c d)}
        {relG2 :: TPred prop (TriPair c d)}
        {a12 :: TPred prop (TriTriple a c d)}
        {a23 :: TPred prop (TriTriple a c d)}
        {am :: TPred prop (TriTriple a c d)}
        {gf1 :: TPred prop (TriPair a d)}
        {b12 :: TPred prop (TriTriple a c d)}
        {b23 :: TPred prop (TriTriple a c d)}
        {bm :: TPred prop (TriTriple a c d)}
        {gf2 :: TPred prop (TriPair a d)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriCompSpec prop meetR reidxR exR a c d okA okC okD relF1 relG1 a12 a23 am gf1 ->
    TriCompSpec prop meetR reidxR exR a c d okA okC okD relF2 relG2 b12 b23 bm gf2 ->
    TriMorEq prop ent a okA c okC relF1 relF2 ->
    TriMorEq prop ent c okC d okD relG1 relG2 ->
    TriMorEq prop ent a okA d okD gf1 gf2
triSliceCompCong = triCompCong

-- ---------------------------------------------------------------------------
-- 3. Dependent sum Sigma_f, base-change pullback f*, and Sigma_f -| f*
-- ---------------------------------------------------------------------------

-- | Object map of dependent sum @Sigma_f : Set[P]/A -> Set[P]/B@: post-composition @f . p@.
triSigmaObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {relF :: TPred prop (TriPair a b)}
        {relP :: TPred prop (TriPair c a)}
        {fp12 :: TPred prop (TriTriple c a b)}
        {fp23 :: TPred prop (TriTriple c a b)}
        {fpm :: TPred prop (TriTriple c a b)}
        {fp :: TPred prop (TriPair c b)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriCompSpec prop meetR reidxR exR c a b okC okA okB relP relF fp12 fp23 fpm fp ->
    TriMor prop ent meetR reidxR exR c okC eqC b okB eqB fp
triSigmaObj = compTriMor

-- | Morphism map of @Sigma_f : Set[P]/A -> Set[P]/B@.
triSigmaMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {d :: Type}
        {okD :: d -> Type}
        {eqD :: TPred prop (TriPair d d)}
        {relF :: TPred prop (TriPair a b)}
        {relP :: TPred prop (TriPair c a)}
        {relQ :: TPred prop (TriPair d a)}
        {relH :: TPred prop (TriPair c d)}
        {fp12 :: TPred prop (TriTriple c a b)}
        {fp23 :: TPred prop (TriTriple c a b)}
        {fpm :: TPred prop (TriTriple c a b)}
        {fp :: TPred prop (TriPair c b)}
        {fq12 :: TPred prop (TriTriple d a b)}
        {fq23 :: TPred prop (TriTriple d a b)}
        {fqm :: TPred prop (TriTriple d a b)}
        {fq :: TPred prop (TriPair d b)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR d okD eqD a okA eqA relQ ->
    TriCompSpec prop meetR reidxR exR c a b okC okA okB relP relF fp12 fp23 fpm fp ->
    TriCompSpec prop meetR reidxR exR d a b okD okA okB relQ relF fq12 fq23 fqm fq ->
    TriSliceMor prop ent meetR reidxR exR a okA eqA c okC eqC relP d okD eqD relQ relH ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB c okC eqC fp d okD eqD fq relH
triSigmaMor tp morF morQ spFP spFQ slH =
    MkTriSliceMor
        { tsmMor = tsmMor slH
        , tsmComm = \spFQH ->
            case triCompTot tp @c @d @a @okC @okD @okA @relH @relQ of
                MkSome4 @_ @_ @_ @qh spQH ->
                    case triCompTot tp @c @a @b @okC @okA @okB @qh @relF of
                        MkSome4 spF_QH ->
                            triMorEqTrans
                                tp
                                (triAssoc tp (tsmMor slH) morQ morF spQH spFQ spFQH spF_QH)
                                (triCompCong tp spF_QH spFP (tsmComm slH spQH) (triMorEqRefl tp))
        }

-- | Object map of base-change pullback @f* : Set[P]/B -> Set[P]/A@: first pullback projection @p1 : A x_B W -> A@.
triPullObj ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {relF :: TPred prop (TriPair a b)}
        {relQ :: TPred prop (TriPair w b)}
        {eA :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fx :: TPred prop (TriPair (TriPair a w) a)}
        {fy :: TPred prop (TriPair (TriPair a w) a)}
        {relFst :: TPred prop (TriPair (TriPair a w) a)}
        {sx :: TPred prop (TriPair (TriPair a w) w)}
        {sy :: TPred prop (TriPair (TriPair a w) w)}
        {relSnd :: TPred prop (TriPair (TriPair a w) w)}
        {ff12 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffm :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qs12 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsm :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1 :: TPred prop (TriPair (TriPair a w) a)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB relSnd relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb relFst p1a p1b p1m p1 ->
    TriMor prop ent meetR reidxR exR (TriPair a w) (PairOk a w okA okW) eqPb a okA eqA p1
triPullObj = triPbP1Mor

-- | Morphism map of base-change pullback @f* : Set[P]/B -> Set[P]/A@.
triPullMor ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {v :: Type}
        {okV :: v -> Type}
        {eqV :: TPred prop (TriPair v v)}
        {relF :: TPred prop (TriPair a b)}
        {relQ :: TPred prop (TriPair w b)}
        {relR :: TPred prop (TriPair v b)}
        {relK :: TPred prop (TriPair w v)}
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fxW :: TPred prop (TriPair (TriPair a w) a)}
        {fyW :: TPred prop (TriPair (TriPair a w) a)}
        {fstW :: TPred prop (TriPair (TriPair a w) a)}
        {sxW :: TPred prop (TriPair (TriPair a w) w)}
        {syW :: TPred prop (TriPair (TriPair a w) w)}
        {sndW :: TPred prop (TriPair (TriPair a w) w)}
        {ff12W :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23W :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffmW :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFstW :: TPred prop (TriPair (TriPair a w) b)}
        {qs12W :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23W :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsmW :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSndW :: TPred prop (TriPair (TriPair a w) b)}
        {fgW :: TPred prop (TriPair (TriPair a w) b)}
        {exW :: TPred prop (TriPair a w)}
        {domW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPbW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1aW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1bW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1mW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1W :: TPred prop (TriPair (TriPair a w) a)}
        {p2aW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2bW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2mW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2W :: TPred prop (TriPair (TriPair a w) w)}
        {eAV1 :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {eAV2 :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {eqAV :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {fxV :: TPred prop (TriPair (TriPair a v) a)}
        {fyV :: TPred prop (TriPair (TriPair a v) a)}
        {fstV :: TPred prop (TriPair (TriPair a v) a)}
        {sxV :: TPred prop (TriPair (TriPair a v) v)}
        {syV :: TPred prop (TriPair (TriPair a v) v)}
        {sndV :: TPred prop (TriPair (TriPair a v) v)}
        {ff12V :: TPred prop (TriTriple (TriPair a v) a b)}
        {ff23V :: TPred prop (TriTriple (TriPair a v) a b)}
        {ffmV :: TPred prop (TriTriple (TriPair a v) a b)}
        {fFstV :: TPred prop (TriPair (TriPair a v) b)}
        {rs12V :: TPred prop (TriTriple (TriPair a v) v b)}
        {rs23V :: TPred prop (TriTriple (TriPair a v) v b)}
        {rsmV :: TPred prop (TriTriple (TriPair a v) v b)}
        {rSndV :: TPred prop (TriPair (TriPair a v) b)}
        {fgV :: TPred prop (TriPair (TriPair a v) b)}
        {exV :: TPred prop (TriPair a v)}
        {domV :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {eqPbV :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {p1aV :: TPred prop (TriTriple (TriPair a v) (TriPair a v) a)}
        {p1bV :: TPred prop (TriTriple (TriPair a v) (TriPair a v) a)}
        {p1mV :: TPred prop (TriTriple (TriPair a v) (TriPair a v) a)}
        {p1V :: TPred prop (TriPair (TriPair a v) a)}
        {kp12 :: TPred prop (TriTriple (TriPair a w) w v)}
        {kp23 :: TPred prop (TriTriple (TriPair a w) w v)}
        {kpm :: TPred prop (TriTriple (TriPair a w) w v)}
        {kp2 :: TPred prop (TriPair (TriPair a w) v)}
        {pa :: TPred prop (TriPair (TriPair a w) (TriPair a v))}
        {pb :: TPred prop (TriPair (TriPair a w) (TriPair a v))}
        {relPullK :: TPred prop (TriPair (TriPair a w) (TriPair a v))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriMor prop ent meetR reidxR exR v okV eqV b okB eqB relR ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fxW fyW fstW ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sxW syW sndW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB fstW relF ff12W ff23W ffmW fFstW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB sndW relQ qs12W qs23W qsmW qSndW ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFstW qSndW fgW exW domW eqPbW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPbW fstW p1aW p1bW p1mW p1W ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) w (PairOk a w okA okW) (PairOk a w okA okW) okW eqPbW sndW p2aW p2bW p2mW p2W ->
    TriProdEqSpec prop meetR reidxR a v okA okV eqA eqV eAV1 eAV2 eqAV ->
    TriFstSpec prop meetR reidxR a v okA okV eqA eqV fxV fyV fstV ->
    TriSndSpec prop meetR reidxR a v okA okV eqA eqV sxV syV sndV ->
    TriCompSpec prop meetR reidxR exR (TriPair a v) a b (PairOk a v okA okV) okA okB fstV relF ff12V ff23V ffmV fFstV ->
    TriCompSpec prop meetR reidxR exR (TriPair a v) v b (PairOk a v okA okV) okV okB sndV relR rs12V rs23V rsmV rSndV ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a v) b (PairOk a v okA okV) okB eqAV fFstV rSndV fgV exV domV eqPbV ->
    TriCompSpec prop meetR reidxR exR (TriPair a v) (TriPair a v) a (PairOk a v okA okV) (PairOk a v okA okV) okA eqPbV fstV p1aV p1bV p1mV p1V ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ v okV eqV relR relK ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w v (PairOk a w okA okW) okW okV p2W relK kp12 kp23 kpm kp2 ->
    TriPairMorSpec prop meetR reidxR (TriPair a w) a v (PairOk a w okA okW) okA okV p1W kp2 pa pb relPullK ->
    TriSliceMor prop ent meetR reidxR exR a okA eqA (TriPair a w) (PairOk a w okA okW) eqPbW p1W (TriPair a v) (PairOk a v okA okV) eqPbV p1V relPullK
triPullMor tp morF morQ morR prodW fstW sndW spFFW spQSW eqW spP1W spP2W prodV fstV sndV spFFV spRSV eqV spP1V slK spKP2 pairSp =
    withTriPullCone tp morF morQ morR prodW fstW sndW spFFW spQSW eqW spP1W spP2W slK spKP2 $ \p1WM kp2M spFP1 spRKP2 eqRK ->
        MkTriSliceMor
            { tsmMor = triPbFactorMor tp morF morR prodV fstV sndV spFFV spRSV eqV p1WM kp2M pairSp spFP1 spRKP2 eqRK
            , tsmComm = \spP1U -> triPbBeta1 tp morF morR prodV fstV sndV spFFV spRSV eqV spP1V p1WM kp2M pairSp spFP1 spRKP2 eqRK spP1U
            }

-- | Construct the two legs and the commuting triangle for base change.
withTriPullCone ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {v :: Type}
        {okV :: v -> Type}
        {eqV :: TPred prop (TriPair v v)}
        {relF :: TPred prop (TriPair a b)}
        {relQ :: TPred prop (TriPair w b)}
        {relR :: TPred prop (TriPair v b)}
        {relK :: TPred prop (TriPair w v)}
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fxW :: TPred prop (TriPair (TriPair a w) a)}
        {fyW :: TPred prop (TriPair (TriPair a w) a)}
        {fstW :: TPred prop (TriPair (TriPair a w) a)}
        {sxW :: TPred prop (TriPair (TriPair a w) w)}
        {syW :: TPred prop (TriPair (TriPair a w) w)}
        {sndW :: TPred prop (TriPair (TriPair a w) w)}
        {ff12W :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23W :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffmW :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFstW :: TPred prop (TriPair (TriPair a w) b)}
        {qs12W :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23W :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsmW :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSndW :: TPred prop (TriPair (TriPair a w) b)}
        {fgW :: TPred prop (TriPair (TriPair a w) b)}
        {exW :: TPred prop (TriPair a w)}
        {domW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPbW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1aW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1bW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1mW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1W :: TPred prop (TriPair (TriPair a w) a)}
        {p2aW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2bW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2mW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2W :: TPred prop (TriPair (TriPair a w) w)}
        {kp12 :: TPred prop (TriTriple (TriPair a w) w v)}
        {kp23 :: TPred prop (TriTriple (TriPair a w) w v)}
        {kpm :: TPred prop (TriTriple (TriPair a w) w v)}
        {kp2 :: TPred prop (TriPair (TriPair a w) v)}
        {result :: Type}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriMor prop ent meetR reidxR exR v okV eqV b okB eqB relR ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fxW fyW fstW ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sxW syW sndW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB fstW relF ff12W ff23W ffmW fFstW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB sndW relQ qs12W qs23W qsmW qSndW ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFstW qSndW fgW exW domW eqPbW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPbW fstW p1aW p1bW p1mW p1W ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) w (PairOk a w okA okW) (PairOk a w okA okW) okW eqPbW sndW p2aW p2bW p2mW p2W ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ v okV eqV relR relK ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w v (PairOk a w okA okW) okW okV p2W relK kp12 kp23 kpm kp2 ->
    ( forall
      {fp112 :: TPred prop (TriTriple (TriPair a w) a b)}
      {fp123 :: TPred prop (TriTriple (TriPair a w) a b)}
      {fp1m :: TPred prop (TriTriple (TriPair a w) a b)}
      {fP1 :: TPred prop (TriPair (TriPair a w) b)}
      {rkp12 :: TPred prop (TriTriple (TriPair a w) v b)}
      {rkp23 :: TPred prop (TriTriple (TriPair a w) v b)}
      {rkpm :: TPred prop (TriTriple (TriPair a w) v b)}
      {rKP2 :: TPred prop (TriPair (TriPair a w) b)}.
      TriMor prop ent meetR reidxR exR (TriPair a w) (PairOk a w okA okW) eqPbW a okA eqA p1W ->
      TriMor prop ent meetR reidxR exR (TriPair a w) (PairOk a w okA okW) eqPbW v okV eqV kp2 ->
      TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB p1W relF fp112 fp123 fp1m fP1 ->
      TriCompSpec prop meetR reidxR exR (TriPair a w) v b (PairOk a w okA okW) okV okB kp2 relR rkp12 rkp23 rkpm rKP2 ->
      TriMorEq prop ent (TriPair a w) (PairOk a w okA okW) b okB fP1 rKP2 ->
      result
    ) ->
    result
withTriPullCone tp morF morQ morR prodW fstW sndW spFFW spQSW eqW spP1W spP2W slK spKP2 k =
    let p1WM = triPbP1Mor tp morF morQ prodW fstW sndW spFFW spQSW eqW spP1W
        p2WM = triPbP2Mor tp morF morQ prodW fstW sndW spFFW spQSW eqW spP2W
        kp2M = compTriMor tp (tsmMor slK) p2WM spKP2
     in case (triCompTot tp @(TriPair a w) @a @b @(PairOk a w okA okW) @okA @okB @p1W @relF, triCompTot tp @(TriPair a w) @w @b @(PairOk a w okA okW) @okW @okB @p2W @relQ, triCompTot tp @(TriPair a w) @v @b @(PairOk a w okA okW) @okV @okB @kp2 @relR, triCompTot tp @w @v @b @okW @okV @okB @relK @relR) of
            (MkSome4 spFP1, MkSome4 spQP2, MkSome4 spRKP2, MkSome4 @_ @_ @_ @rk spRK) ->
                case triCompTot tp @(TriPair a w) @w @b @(PairOk a w okA okW) @okW @okB @p2W @rk of
                    MkSome4 spRKP2_2 ->
                        let sqW = triPbSquare tp morF morQ prodW fstW sndW spFFW spQSW eqW spP1W spP2W spFP1 spQP2
                            eqRK = triMorEqTrans tp sqW (triMorEqTrans tp (triCompCong tp spQP2 spRKP2_2 (triMorEqRefl tp) (triMorEqSym (tsmComm slK spRK))) (triAssoc tp p2WM (tsmMor slK) morR spKP2 spRK spRKP2_2 spRKP2))
                         in k p1WM kp2M spFP1 spRKP2 eqRK

-- | Forward transpose of @Sigma_f -| f*@: from @g : (C, f . p) -> (W, q)@ over @B@ to @<p, g> : (C, p) -> f*(W, q)@ over @A@.
triSigmaPullFwd ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {relF :: TPred prop (TriPair a b)}
        {relP :: TPred prop (TriPair c a)}
        {relQ :: TPred prop (TriPair w b)}
        {relG :: TPred prop (TriPair c w)}
        {fp12 :: TPred prop (TriTriple c a b)}
        {fp23 :: TPred prop (TriTriple c a b)}
        {fpm :: TPred prop (TriTriple c a b)}
        {fp :: TPred prop (TriPair c b)}
        {eA :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fx :: TPred prop (TriPair (TriPair a w) a)}
        {fy :: TPred prop (TriPair (TriPair a w) a)}
        {relFst :: TPred prop (TriPair (TriPair a w) a)}
        {sx :: TPred prop (TriPair (TriPair a w) w)}
        {sy :: TPred prop (TriPair (TriPair a w) w)}
        {relSnd :: TPred prop (TriPair (TriPair a w) w)}
        {ff12 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffm :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qs12 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsm :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1 :: TPred prop (TriPair (TriPair a w) a)}
        {pa :: TPred prop (TriPair c (TriPair a w))}
        {pb :: TPred prop (TriPair c (TriPair a w))}
        {relPG :: TPred prop (TriPair c (TriPair a w))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriCompSpec prop meetR reidxR exR c a b okC okA okB relP relF fp12 fp23 fpm fp ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB relSnd relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb relFst p1a p1b p1m p1 ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB c okC eqC fp w okW eqW relQ relG ->
    TriPairMorSpec prop meetR reidxR c a w okC okA okW relP relG pa pb relPG ->
    TriSliceMor prop ent meetR reidxR exR a okA eqA c okC eqC relP (TriPair a w) (PairOk a w okA okW) eqPb p1 relPG
triSigmaPullFwd tp morF morP morQ spFP prodSp fstSp sndSp spFFst spQSnd eqSp spP1 slG pairSp =
    case triCompTot tp @c @w @b @okC @okW @okB @relG @relQ of
        MkSome4 spQG ->
            let eqFPQG = triMorEqSym (tsmComm slG spQG)
                facM = triPbFactorMor tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp morP (tsmMor slG) pairSp spFP spQG eqFPQG
             in MkTriSliceMor
                    { tsmMor = facM
                    , tsmComm = \spP1U -> triPbBeta1 tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp spP1 morP (tsmMor slG) pairSp spFP spQG eqFPQG spP1U
                    }

-- | Replacing a slice arrow with an equivalent relation preserves its forward
-- transpose into the same chosen pullback. The pairing specifications give
-- the two graphs of 'triSigmaPullFwd'. Factoring into the pullback keeps them.
triSigmaPullFwdCong ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {c :: Type}
        {a :: Type}
        {w :: Type}
        {okC :: c -> Type}
        {okA :: a -> Type}
        {okW :: w -> Type}
        {relP :: TPred prop (TriPair c a)}
        {relG :: TPred prop (TriPair c w)}
        {relG' :: TPred prop (TriPair c w)}
        {pa :: TPred prop (TriPair c (TriPair a w))}
        {pb :: TPred prop (TriPair c (TriPair a w))}
        {pa' :: TPred prop (TriPair c (TriPair a w))}
        {pb' :: TPred prop (TriPair c (TriPair a w))}
        {relPG :: TPred prop (TriPair c (TriPair a w))}
        {relPG' :: TPred prop (TriPair c (TriPair a w))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriPairMorSpec prop meetR reidxR c a w okC okA okW relP relG pa pb relPG ->
    TriPairMorSpec prop meetR reidxR c a w okC okA okW relP relG' pa' pb' relPG' ->
    TriMorEq prop ent c okC w okW relG relG' ->
    TriMorEq prop ent c okC (TriPair a w) (PairOk a w okA okW) relPG relPG'
triSigmaPullFwdCong tp (MkTriPairMorSpec rP rG meet) (MkTriPairMorSpec rP' rG' meet') eqG =
    let projP = pairFSetFun @c @a @w @okC @okA @okW
        projG = pairGSetFun @c @a @w @okC @okA @okW
        reflP = triMorEqRefl tp
     in MkPreEquiv
            (triMeetCong tp meet meet' (trReidxMono tp projP rP rP' (preFwd reflP)) (trReidxMono tp projG rG rG' (preFwd eqG)))
            (triMeetCong tp meet' meet (trReidxMono tp projP rP' rP (preBwd reflP)) (trReidxMono tp projG rG' rG (preBwd eqG)))

-- | Backward transpose of @Sigma_f -| f*@: from @h : (C, p) -> f*(W, q)@ over @A@ to @p2 . h : (C, f . p) -> (W, q)@ over @B@.
triSigmaPullBwd ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {relF :: TPred prop (TriPair a b)}
        {relP :: TPred prop (TriPair c a)}
        {relQ :: TPred prop (TriPair w b)}
        {relH :: TPred prop (TriPair c (TriPair a w))}
        {fp12 :: TPred prop (TriTriple c a b)}
        {fp23 :: TPred prop (TriTriple c a b)}
        {fpm :: TPred prop (TriTriple c a b)}
        {fp :: TPred prop (TriPair c b)}
        {eA :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fx :: TPred prop (TriPair (TriPair a w) a)}
        {fy :: TPred prop (TriPair (TriPair a w) a)}
        {relFst :: TPred prop (TriPair (TriPair a w) a)}
        {sx :: TPred prop (TriPair (TriPair a w) w)}
        {sy :: TPred prop (TriPair (TriPair a w) w)}
        {relSnd :: TPred prop (TriPair (TriPair a w) w)}
        {ff12 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffm :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qs12 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsm :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1 :: TPred prop (TriPair (TriPair a w) a)}
        {p2a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2 :: TPred prop (TriPair (TriPair a w) w)}
        {h2a :: TPred prop (TriTriple c (TriPair a w) w)}
        {h2b :: TPred prop (TriTriple c (TriPair a w) w)}
        {h2m :: TPred prop (TriTriple c (TriPair a w) w)}
        {p2h :: TPred prop (TriPair c w)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriCompSpec prop meetR reidxR exR c a b okC okA okB relP relF fp12 fp23 fpm fp ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB relSnd relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb relFst p1a p1b p1m p1 ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) w (PairOk a w okA okW) (PairOk a w okA okW) okW eqPb relSnd p2a p2b p2m p2 ->
    TriSliceMor prop ent meetR reidxR exR a okA eqA c okC eqC relP (TriPair a w) (PairOk a w okA okW) eqPb p1 relH ->
    TriCompSpec prop meetR reidxR exR c (TriPair a w) w okC (PairOk a w okA okW) okW relH p2 h2a h2b h2m p2h ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB c okC eqC fp w okW eqW relQ p2h
triSigmaPullBwd tp morF morQ spFP prodSp fstSp sndSp spFFst spQSnd eqSp spP1 spP2 slH spP2H =
    let p1M = triPbP1Mor tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp spP1
        p2M = triPbP2Mor tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp spP2
        p2hM = compTriMor tp p2M (tsmMor slH) spP2H
     in MkTriSliceMor
            { tsmMor = p2hM
            , tsmComm = \spQP2H ->
                case (triCompTot tp @(TriPair a w) @a @b @(PairOk a w okA okW) @okA @okB @p1 @relF, triCompTot tp @(TriPair a w) @w @b @(PairOk a w okA okW) @okW @okB @p2 @relQ, triCompTot tp @c @(TriPair a w) @a @okC @(PairOk a w okA okW) @okA @relH @p1) of
                    (MkSome4 @_ @_ @_ @fp1 spFP1, MkSome4 @_ @_ @_ @qp2 spQP2, MkSome4 @_ @_ @_ @p1h spP1H) ->
                        case (triCompTot tp @c @(TriPair a w) @b @okC @(PairOk a w okA okW) @okB @relH @qp2, triCompTot tp @c @(TriPair a w) @b @okC @(PairOk a w okA okW) @okB @relH @fp1, triCompTot tp @c @a @b @okC @okA @okB @p1h @relF) of
                            (MkSome4 spQP2_H, MkSome4 spFP1_H, MkSome4 spF_P1H) ->
                                let sq = triPbSquare tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp spP1 spP2 spFP1 spQP2
                                    e1 = triMorEqSym (triAssoc tp (tsmMor slH) p2M morQ spP2H spQP2 spQP2_H spQP2H)
                                    e2 = triCompCong tp spQP2_H spFP1_H (triMorEqRefl tp) (triMorEqSym sq)
                                    e3 = triAssoc tp (tsmMor slH) p1M morF spP1H spFP1 spFP1_H spF_P1H
                                    e4 = triCompCong tp spF_P1H spFP (tsmComm slH spP1H) (triMorEqRefl tp)
                                 in triMorEqTrans tp e1 (triMorEqTrans tp e2 (triMorEqTrans tp e3 e4))
            }

-- | Round-trip identity @bwd (fwd g) <=> g@ for @Sigma_f -| f*@.
triSigmaPullRoundTripL ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {relF :: TPred prop (TriPair a b)}
        {relP :: TPred prop (TriPair c a)}
        {relQ :: TPred prop (TriPair w b)}
        {relG :: TPred prop (TriPair c w)}
        {fp12 :: TPred prop (TriTriple c a b)}
        {fp23 :: TPred prop (TriTriple c a b)}
        {fpm :: TPred prop (TriTriple c a b)}
        {fp :: TPred prop (TriPair c b)}
        {eA :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fx :: TPred prop (TriPair (TriPair a w) a)}
        {fy :: TPred prop (TriPair (TriPair a w) a)}
        {relFst :: TPred prop (TriPair (TriPair a w) a)}
        {sx :: TPred prop (TriPair (TriPair a w) w)}
        {sy :: TPred prop (TriPair (TriPair a w) w)}
        {relSnd :: TPred prop (TriPair (TriPair a w) w)}
        {ff12 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffm :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qs12 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsm :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p2a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2 :: TPred prop (TriPair (TriPair a w) w)}
        {pa :: TPred prop (TriPair c (TriPair a w))}
        {pb :: TPred prop (TriPair c (TriPair a w))}
        {relPG :: TPred prop (TriPair c (TriPair a w))}
        {g2a :: TPred prop (TriTriple c (TriPair a w) w)}
        {g2b :: TPred prop (TriTriple c (TriPair a w) w)}
        {g2m :: TPred prop (TriTriple c (TriPair a w) w)}
        {p2pg :: TPred prop (TriPair c w)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriCompSpec prop meetR reidxR exR c a b okC okA okB relP relF fp12 fp23 fpm fp ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB relSnd relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) w (PairOk a w okA okW) (PairOk a w okA okW) okW eqPb relSnd p2a p2b p2m p2 ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB c okC eqC fp w okW eqW relQ relG ->
    TriPairMorSpec prop meetR reidxR c a w okC okA okW relP relG pa pb relPG ->
    TriCompSpec prop meetR reidxR exR c (TriPair a w) w okC (PairOk a w okA okW) okW relPG p2 g2a g2b g2m p2pg ->
    TriMorEq prop ent c okC w okW p2pg relG
triSigmaPullRoundTripL tp morF morP morQ spFP prodSp fstSp sndSp spFFst spQSnd eqSp spP2 slG pairSp spP2PG =
    case triCompTot tp @c @w @b @okC @okW @okB @relG @relQ of
        MkSome4 spQG ->
            triPbBeta2 tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp spP2 morP (tsmMor slG) pairSp spFP spQG (triMorEqSym (tsmComm slG spQG)) spP2PG

-- | Round-trip identity @fwd (bwd h) <=> h@ for @Sigma_f -| f*@.
triSigmaPullRoundTripR ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {relF :: TPred prop (TriPair a b)}
        {relP :: TPred prop (TriPair c a)}
        {relQ :: TPred prop (TriPair w b)}
        {relH :: TPred prop (TriPair c (TriPair a w))}
        {fp12 :: TPred prop (TriTriple c a b)}
        {fp23 :: TPred prop (TriTriple c a b)}
        {fpm :: TPred prop (TriTriple c a b)}
        {fp :: TPred prop (TriPair c b)}
        {eA :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fx :: TPred prop (TriPair (TriPair a w) a)}
        {fy :: TPred prop (TriPair (TriPair a w) a)}
        {relFst :: TPred prop (TriPair (TriPair a w) a)}
        {sx :: TPred prop (TriPair (TriPair a w) w)}
        {sy :: TPred prop (TriPair (TriPair a w) w)}
        {relSnd :: TPred prop (TriPair (TriPair a w) w)}
        {ff12 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffm :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qs12 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsm :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1 :: TPred prop (TriPair (TriPair a w) a)}
        {p2a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2 :: TPred prop (TriPair (TriPair a w) w)}
        {h2a :: TPred prop (TriTriple c (TriPair a w) w)}
        {h2b :: TPred prop (TriTriple c (TriPair a w) w)}
        {h2m :: TPred prop (TriTriple c (TriPair a w) w)}
        {p2h :: TPred prop (TriPair c w)}
        {pa :: TPred prop (TriPair c (TriPair a w))}
        {pb :: TPred prop (TriPair c (TriPair a w))}
        {relP_P2H :: TPred prop (TriPair c (TriPair a w))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriCompSpec prop meetR reidxR exR c a b okC okA okB relP relF fp12 fp23 fpm fp ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB relSnd relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb relFst p1a p1b p1m p1 ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) w (PairOk a w okA okW) (PairOk a w okA okW) okW eqPb relSnd p2a p2b p2m p2 ->
    TriSliceMor prop ent meetR reidxR exR a okA eqA c okC eqC relP (TriPair a w) (PairOk a w okA okW) eqPb p1 relH ->
    TriCompSpec prop meetR reidxR exR c (TriPair a w) w okC (PairOk a w okA okW) okW relH p2 h2a h2b h2m p2h ->
    TriPairMorSpec prop meetR reidxR c a w okC okA okW relP p2h pa pb relP_P2H ->
    TriMorEq prop ent c okC (TriPair a w) (PairOk a w okA okW) relH relP_P2H
triSigmaPullRoundTripR tp morF morP morQ spFP prodSp fstSp sndSp spFFst spQSnd eqSp spP1 spP2 slH spP2H pairSp =
    let slBwd = triSigmaPullBwd tp morF morQ spFP prodSp fstSp sndSp spFFst spQSnd eqSp spP1 spP2 slH spP2H
     in case (triCompTot tp @c @w @b @okC @okW @okB @p2h @relQ, triCompTot tp @c @(TriPair a w) @a @okC @(PairOk a w okA okW) @okA @relH @p1) of
            (MkSome4 spQP2H, MkSome4 spP1H) ->
                triPbUnique tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp spP1 spP2 morP (tsmMor slBwd) pairSp spFP spQP2H (triMorEqSym (tsmComm slBwd spQP2H)) (tsmMor slH) spP1H spP2H (tsmComm slH spP1H) (triMorEqRefl tp)

-- | The forward sum transpose commutes with precomposition in the source.
-- The two relation indices are @fwd (g . Sigma_f u)@ and @fwd g . u@.
triSigmaPullFwdPrecompose ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {relF :: TPred prop (TriPair a b)}
        {relP :: TPred prop (TriPair c a)}
        {relQ :: TPred prop (TriPair w b)}
        {fp12 :: TPred prop (TriTriple c a b)}
        {fp23 :: TPred prop (TriTriple c a b)}
        {fpm :: TPred prop (TriTriple c a b)}
        {fp :: TPred prop (TriPair c b)}
        {eA :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fx :: TPred prop (TriPair (TriPair a w) a)}
        {fy :: TPred prop (TriPair (TriPair a w) a)}
        {relFst :: TPred prop (TriPair (TriPair a w) a)}
        {sx :: TPred prop (TriPair (TriPair a w) w)}
        {sy :: TPred prop (TriPair (TriPair a w) w)}
        {relSnd :: TPred prop (TriPair (TriPair a w) w)}
        {ff12 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23 :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffm :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qs12 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23 :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsm :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1 :: TPred prop (TriPair (TriPair a w) a)}
        {p2a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2 :: TPred prop (TriPair (TriPair a w) w)}
        {d :: Type}
        {okD :: d -> Type}
        {eqD :: TPred prop (TriPair d d)}
        {relPD :: TPred prop (TriPair d a)}
        {relU :: TPred prop (TriPair d c)}
        {relG :: TPred prop (TriPair c w)}
        {relH :: TPred prop (TriPair c (TriPair a w))}
        {pa :: TPred prop (TriPair c (TriPair a w))}
        {pb :: TPred prop (TriPair c (TriPair a w))}
        {da :: TPred prop (TriPair d (TriPair a w))}
        {db :: TPred prop (TriPair d (TriPair a w))}
        {relPairGU :: TPred prop (TriPair d (TriPair a w))}
        {df12 :: TPred prop (TriTriple d a b)}
        {df23 :: TPred prop (TriTriple d a b)}
        {dfm :: TPred prop (TriTriple d a b)}
        {dfp :: TPred prop (TriPair d b)}
        {gu12 :: TPred prop (TriTriple d c w)}
        {gu23 :: TPred prop (TriTriple d c w)}
        {gum :: TPred prop (TriTriple d c w)}
        {relGU :: TPred prop (TriPair d w)}
        {hu12 :: TPred prop (TriTriple d c (TriPair a w))}
        {hu23 :: TPred prop (TriTriple d c (TriPair a w))}
        {hum :: TPred prop (TriTriple d c (TriPair a w))}
        {relHU :: TPred prop (TriPair d (TriPair a w))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriCompSpec prop meetR reidxR exR c a b okC okA okB relP relF fp12 fp23 fpm fp ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB relSnd relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb relFst p1a p1b p1m p1 ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) w (PairOk a w okA okW) (PairOk a w okA okW) okW eqPb relSnd p2a p2b p2m p2 ->
    TriMor prop ent meetR reidxR exR d okD eqD a okA eqA relPD ->
    TriCompSpec prop meetR reidxR exR d a b okD okA okB relPD relF df12 df23 dfm dfp ->
    TriSliceMor prop ent meetR reidxR exR a okA eqA d okD eqD relPD c okC eqC relP relU ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB c okC eqC fp w okW eqW relQ relG ->
    TriPairMorSpec prop meetR reidxR c a w okC okA okW relP relG pa pb relH ->
    TriCompSpec prop meetR reidxR exR d c w okD okC okW relU relG gu12 gu23 gum relGU ->
    TriPairMorSpec prop meetR reidxR d a w okD okA okW relPD relGU da db relPairGU ->
    TriCompSpec prop meetR reidxR exR d c (TriPair a w) okD okC (PairOk a w okA okW) relU relH hu12 hu23 hum relHU ->
    TriMorEq prop ent d okD (TriPair a w) (PairOk a w okA okW) relPairGU relHU
triSigmaPullFwdPrecompose tp morF morP morQ spFP prodSp fstSp sndSp spFFst spQSnd eqSp spP1 spP2 morPD spDFP slU slG pairG spGU pairGU spHU =
    let slSigmaU = triSigmaMor tp morF morP spDFP spFP slU
        slGU = triSliceComp tp morQ slG slSigmaU spGU
        slH = triSigmaPullFwd tp morF morP morQ spFP prodSp fstSp sndSp spFFst spQSnd eqSp spP1 slG pairG
        p1M = triPbP1Mor tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp spP1
        p2M = triPbP2Mor tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp spP2
        slHU = triSliceComp tp p1M slH slU spHU
     in case triCompTot tp @c @(TriPair a w) @w @okC @(PairOk a w okA okW) @okW @relH @p2 of
            MkSome4 @_ @_ @_ @p2h spP2H ->
                case (triCompTot tp @d @c @w @okD @okC @okW @relU @p2h, triCompTot tp @d @(TriPair a w) @w @okD @(PairOk a w okA okW) @okW @relHU @p2, triCompTot tp @d @(TriPair a w) @a @okD @(PairOk a w okA okW) @okA @relHU @p1, triCompTot tp @d @w @b @okD @okW @okB @relGU @relQ) of
                    (MkSome4 spP2H_U, MkSome4 spP2HU, MkSome4 spP1HU, MkSome4 spQGU) ->
                        let reassoc = triMorEqSym (triAssoc tp (tsmMor slU) (tsmMor slH) p2M spHU spP2H spP2H_U spP2HU)
                            dropP2H = triSigmaPullRoundTripL tp morF morP morQ spFP prodSp fstSp sndSp spFFst spQSnd eqSp spP2 slG pairG spP2H
                            second = triMorEqTrans tp reassoc (triCompCong tp spP2H_U spGU (triMorEqRefl tp) dropP2H)
                         in triMorEqSym (triPbUnique tp morF morQ prodSp fstSp sndSp spFFst spQSnd eqSp spP1 spP2 morPD (tsmMor slGU) pairGU spDFP spQGU (triMorEqSym (tsmComm slGU spQGU)) (tsmMor slHU) spP1HU spP2HU (tsmComm slHU spP1HU) second)


-- | The forward sum transpose commutes with postcomposition in the target.
-- The two relation indices are @fwd (k . g)@ and @f* k . fwd g@.
triSigmaPullFwdPostcompose ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {v :: Type}
        {okV :: v -> Type}
        {eqV :: TPred prop (TriPair v v)}
        {relF :: TPred prop (TriPair a b)}
        {relQ :: TPred prop (TriPair w b)}
        {relR :: TPred prop (TriPair v b)}
        {relK :: TPred prop (TriPair w v)}
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fxW :: TPred prop (TriPair (TriPair a w) a)}
        {fyW :: TPred prop (TriPair (TriPair a w) a)}
        {fstW :: TPred prop (TriPair (TriPair a w) a)}
        {sxW :: TPred prop (TriPair (TriPair a w) w)}
        {syW :: TPred prop (TriPair (TriPair a w) w)}
        {sndW :: TPred prop (TriPair (TriPair a w) w)}
        {ff12W :: TPred prop (TriTriple (TriPair a w) a b)}
        {ff23W :: TPred prop (TriTriple (TriPair a w) a b)}
        {ffmW :: TPred prop (TriTriple (TriPair a w) a b)}
        {fFstW :: TPred prop (TriPair (TriPair a w) b)}
        {qs12W :: TPred prop (TriTriple (TriPair a w) w b)}
        {qs23W :: TPred prop (TriTriple (TriPair a w) w b)}
        {qsmW :: TPred prop (TriTriple (TriPair a w) w b)}
        {qSndW :: TPred prop (TriPair (TriPair a w) b)}
        {fgW :: TPred prop (TriPair (TriPair a w) b)}
        {exW :: TPred prop (TriPair a w)}
        {domW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPbW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1aW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1bW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1mW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1W :: TPred prop (TriPair (TriPair a w) a)}
        {p2aW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2bW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2mW :: TPred prop (TriTriple (TriPair a w) (TriPair a w) w)}
        {p2W :: TPred prop (TriPair (TriPair a w) w)}
        {eAV1 :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {eAV2 :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {eqAV :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {fxV :: TPred prop (TriPair (TriPair a v) a)}
        {fyV :: TPred prop (TriPair (TriPair a v) a)}
        {fstV :: TPred prop (TriPair (TriPair a v) a)}
        {sxV :: TPred prop (TriPair (TriPair a v) v)}
        {syV :: TPred prop (TriPair (TriPair a v) v)}
        {sndV :: TPred prop (TriPair (TriPair a v) v)}
        {ff12V :: TPred prop (TriTriple (TriPair a v) a b)}
        {ff23V :: TPred prop (TriTriple (TriPair a v) a b)}
        {ffmV :: TPred prop (TriTriple (TriPair a v) a b)}
        {fFstV :: TPred prop (TriPair (TriPair a v) b)}
        {rs12V :: TPred prop (TriTriple (TriPair a v) v b)}
        {rs23V :: TPred prop (TriTriple (TriPair a v) v b)}
        {rsmV :: TPred prop (TriTriple (TriPair a v) v b)}
        {rSndV :: TPred prop (TriPair (TriPair a v) b)}
        {fgV :: TPred prop (TriPair (TriPair a v) b)}
        {exV :: TPred prop (TriPair a v)}
        {domV :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {eqPbV :: TPred prop (TriPair (TriPair a v) (TriPair a v))}
        {p1aV :: TPred prop (TriTriple (TriPair a v) (TriPair a v) a)}
        {p1bV :: TPred prop (TriTriple (TriPair a v) (TriPair a v) a)}
        {p1mV :: TPred prop (TriTriple (TriPair a v) (TriPair a v) a)}
        {p1V :: TPred prop (TriPair (TriPair a v) a)}
        {kp12 :: TPred prop (TriTriple (TriPair a w) w v)}
        {kp23 :: TPred prop (TriTriple (TriPair a w) w v)}
        {kpm :: TPred prop (TriTriple (TriPair a w) w v)}
        {kp2 :: TPred prop (TriPair (TriPair a w) v)}
        {pa :: TPred prop (TriPair (TriPair a w) (TriPair a v))}
        {pb :: TPred prop (TriPair (TriPair a w) (TriPair a v))}
        {relPullK :: TPred prop (TriPair (TriPair a w) (TriPair a v))}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {relP :: TPred prop (TriPair c a)}
        {relG :: TPred prop (TriPair c w)}
        {ha :: TPred prop (TriPair c (TriPair a w))}
        {hb :: TPred prop (TriPair c (TriPair a w))}
        {relH :: TPred prop (TriPair c (TriPair a w))}
        {ga :: TPred prop (TriPair c (TriPair a v))}
        {gb :: TPred prop (TriPair c (TriPair a v))}
        {relPairKG :: TPred prop (TriPair c (TriPair a v))}
        {p2v12 :: TPred prop (TriTriple (TriPair a v) (TriPair a v) v)}
        {p2v23 :: TPred prop (TriTriple (TriPair a v) (TriPair a v) v)}
        {p2vm :: TPred prop (TriTriple (TriPair a v) (TriPair a v) v)}
        {p2V :: TPred prop (TriPair (TriPair a v) v)}
        {fp12 :: TPred prop (TriTriple c a b)}
        {fp23 :: TPred prop (TriTriple c a b)}
        {fpm :: TPred prop (TriTriple c a b)}
        {fp :: TPred prop (TriPair c b)}
        {kg12 :: TPred prop (TriTriple c w v)}
        {kg23 :: TPred prop (TriTriple c w v)}
        {kgm :: TPred prop (TriTriple c w v)}
        {relKG :: TPred prop (TriPair c v)}
        {kh12 :: TPred prop (TriTriple c (TriPair a w) (TriPair a v))}
        {kh23 :: TPred prop (TriTriple c (TriPair a w) (TriPair a v))}
        {khm :: TPred prop (TriTriple c (TriPair a w) (TriPair a v))}
        {relKH :: TPred prop (TriPair c (TriPair a v))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriMor prop ent meetR reidxR exR v okV eqV b okB eqB relR ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fxW fyW fstW ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sxW syW sndW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB fstW relF ff12W ff23W ffmW fFstW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB sndW relQ qs12W qs23W qsmW qSndW ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFstW qSndW fgW exW domW eqPbW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPbW fstW p1aW p1bW p1mW p1W ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) w (PairOk a w okA okW) (PairOk a w okA okW) okW eqPbW sndW p2aW p2bW p2mW p2W ->
    TriProdEqSpec prop meetR reidxR a v okA okV eqA eqV eAV1 eAV2 eqAV ->
    TriFstSpec prop meetR reidxR a v okA okV eqA eqV fxV fyV fstV ->
    TriSndSpec prop meetR reidxR a v okA okV eqA eqV sxV syV sndV ->
    TriCompSpec prop meetR reidxR exR (TriPair a v) a b (PairOk a v okA okV) okA okB fstV relF ff12V ff23V ffmV fFstV ->
    TriCompSpec prop meetR reidxR exR (TriPair a v) v b (PairOk a v okA okV) okV okB sndV relR rs12V rs23V rsmV rSndV ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a v) b (PairOk a v okA okV) okB eqAV fFstV rSndV fgV exV domV eqPbV ->
    TriCompSpec prop meetR reidxR exR (TriPair a v) (TriPair a v) a (PairOk a v okA okV) (PairOk a v okA okV) okA eqPbV fstV p1aV p1bV p1mV p1V ->
    TriCompSpec prop meetR reidxR exR (TriPair a v) (TriPair a v) v (PairOk a v okA okV) (PairOk a v okA okV) okV eqPbV sndV p2v12 p2v23 p2vm p2V ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ v okV eqV relR relK ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w v (PairOk a w okA okW) okW okV p2W relK kp12 kp23 kpm kp2 ->
    TriPairMorSpec prop meetR reidxR (TriPair a w) a v (PairOk a w okA okW) okA okV p1W kp2 pa pb relPullK ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriCompSpec prop meetR reidxR exR c a b okC okA okB relP relF fp12 fp23 fpm fp ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB c okC eqC fp w okW eqW relQ relG ->
    TriPairMorSpec prop meetR reidxR c a w okC okA okW relP relG ha hb relH ->
    TriCompSpec prop meetR reidxR exR c w v okC okW okV relG relK kg12 kg23 kgm relKG ->
    TriPairMorSpec prop meetR reidxR c a v okC okA okV relP relKG ga gb relPairKG ->
    TriCompSpec prop meetR reidxR exR c (TriPair a w) (TriPair a v) okC (PairOk a w okA okW) (PairOk a v okA okV) relH relPullK kh12 kh23 khm relKH ->
    TriMorEq prop ent c okC (TriPair a v) (PairOk a v okA okV) relPairKG relKH
triSigmaPullFwdPostcompose tp morF morQ morR prodW fstW sndW spFFW spQSW eqW spP1W spP2W prodV fstV sndV spFFV spRSV eqV spP1V spP2V slK spKP2 pairK morP spFP slG pairG spKG pairKG spKH =
    withTriPullCone tp morF morQ morR prodW fstW sndW spFFW spQSW eqW spP1W spP2W slK spKP2 $ \p1WM kp2M spFP1 spRKP2 eqRK ->
        let slPullK = triPullMor tp morF morQ morR prodW fstW sndW spFFW spQSW eqW spP1W spP2W prodV fstV sndV spFFV spRSV eqV spP1V slK spKP2 pairK
            p2WM = triPbP2Mor tp morF morQ prodW fstW sndW spFFW spQSW eqW spP2W
            p1VM = triPbP1Mor tp morF morR prodV fstV sndV spFFV spRSV eqV spP1V
            p2VM = triPbP2Mor tp morF morR prodV fstV sndV spFFV spRSV eqV spP2V
            slH = triSigmaPullFwd tp morF morP morQ spFP prodW fstW sndW spFFW spQSW eqW spP1W slG pairG
            slKH = triSliceComp tp p1VM slPullK slH spKH
            slKG = triSliceComp tp morR slK slG spKG
         in case (triCompTot tp @(TriPair a w) @(TriPair a v) @v @(PairOk a w okA okW) @(PairOk a v okA okV) @okV @relPullK @p2V, triCompTot tp @c @(TriPair a w) @w @okC @(PairOk a w okA okW) @okW @relH @p2W) of
                (MkSome4 @_ @_ @_ @p2vK spP2VK, MkSome4 @_ @_ @_ @p2wH spP2WH) ->
                    case (triCompTot tp @c @(TriPair a w) @v @okC @(PairOk a w okA okW) @okV @relH @p2vK, triCompTot tp @c @(TriPair a w) @v @okC @(PairOk a w okA okW) @okV @relH @kp2, triCompTot tp @c @w @v @okC @okW @okV @p2wH @relK, triCompTot tp @c @(TriPair a v) @a @okC @(PairOk a v okA okV) @okA @relKH @p1V, triCompTot tp @c @(TriPair a v) @v @okC @(PairOk a v okA okV) @okV @relKH @p2V, triCompTot tp @c @v @b @okC @okV @okB @relKG @relR) of
                        (MkSome4 spP2VK_H, MkSome4 spKP2_H, MkSome4 spK_P2WH, MkSome4 spP1KH, MkSome4 spP2KH, MkSome4 spRKG) ->
                            let reassoc = triMorEqSym (triAssoc tp (tsmMor slH) (tsmMor slPullK) p2VM spKH spP2VK spP2VK_H spP2KH)
                                dropP2VK = triPbBeta2 tp morF morR prodV fstV sndV spFFV spRSV eqV spP2V p1WM kp2M pairK spFP1 spRKP2 eqRK spP2VK
                                slideK = triCompCong tp spP2VK_H spKP2_H (triMorEqRefl tp) dropP2VK
                                regroup = triAssoc tp (tsmMor slH) p2WM (tsmMor slK) spP2WH spKP2 spKP2_H spK_P2WH
                                dropP2WH = triSigmaPullRoundTripL tp morF morP morQ spFP prodW fstW sndW spFFW spQSW eqW spP2W slG pairG spP2WH
                                finish = triCompCong tp spK_P2WH spKG dropP2WH (triMorEqRefl tp)
                                second = triMorEqTrans tp reassoc (triMorEqTrans tp slideK (triMorEqTrans tp regroup finish))
                             in triMorEqSym (triPbUnique tp morF morR prodV fstV sndV spFFV spRSV eqV spP1V spP2V morP (tsmMor slKG) pairKG spFP spRKG (triMorEqSym (tsmComm slKG spRKG)) (tsmMor slKH) spP1KH spP2KH (tsmComm slKH spP1KH) second)
