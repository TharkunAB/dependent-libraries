{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Dependent product objects and their projections in @Set[P]@.
-}
module Data.Category.Tripos.LCCC.Product.Dependent (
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
) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.Topos.Dependent
import Data.Kind (Type)
import Data.Type.Equality.Dependent ((:~:) (Refl))

-- ---------------------------------------------------------------------------
-- 4. Dependent product Pi_f as a sub-PER of B x P(A x C)
-- ---------------------------------------------------------------------------

-- | Auxiliary relation @((a, c), b, s) |-> (a, b)@.
data AcbToAbRel (a :: Type) (c :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) b s) (p :: TriPair a b) where
    MkAcbToAbRel :: forall {a :: Type} {c :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: b} {q :: s}. AcbToAbRel a c b s (MkTriTriple (MkTriPair u v) z q) (MkTriPair u z)

-- | 'SetFun' for 'AcbToAbRel'.
acbToAbSetFun ::
    forall (a :: Type) (c :: Type) (b :: Type) (s :: Type) (okA :: a -> Type) (okC :: c -> Type) (okB :: b -> Type) (okS :: s -> Type).
    SetFun (TriTriple (TriPair a c) b s) (TriPair a b) (TripleOk (TriPair a c) b s (PairOk a c okA okC) okB okS) (PairOk a b okA okB) (AcbToAbRel a c b s)
acbToAbSetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk (MkPairOk oa _) ob _) -> MkSomeRelOut (MkPairOk oa ob) MkAcbToAbRel
        , sfFun = \_ MkAcbToAbRel MkAcbToAbRel -> Refl
        , sfCodOk = \(MkTripleOk (MkPairOk oa _) ob _) MkAcbToAbRel -> MkPairOk oa ob
        }

-- | Auxiliary relation @((a, c), b, s) |-> (c, a)@.
data AcbToCaRel (a :: Type) (c :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) b s) (p :: TriPair c a) where
    MkAcbToCaRel :: forall {a :: Type} {c :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: b} {q :: s}. AcbToCaRel a c b s (MkTriTriple (MkTriPair u v) z q) (MkTriPair v u)

-- | 'SetFun' for 'AcbToCaRel'.
acbToCaSetFun ::
    forall (a :: Type) (c :: Type) (b :: Type) (s :: Type) (okA :: a -> Type) (okC :: c -> Type) (okB :: b -> Type) (okS :: s -> Type).
    SetFun (TriTriple (TriPair a c) b s) (TriPair c a) (TripleOk (TriPair a c) b s (PairOk a c okA okC) okB okS) (PairOk c a okC okA) (AcbToCaRel a c b s)
acbToCaSetFun =
    MkSetFun
        { sfTotal = \(MkTripleOk (MkPairOk oa oc) _ _) -> MkSomeRelOut (MkPairOk oc oa) MkAcbToCaRel
        , sfFun = \_ MkAcbToCaRel MkAcbToCaRel -> Refl
        , sfCodOk = \(MkTripleOk (MkPairOk oa oc) _ _) MkAcbToCaRel -> MkPairOk oc oa
        }

-- | Auxiliary relation @(a, c1, c2, s) |-> ((a, c1), s)@.
data QAc1SRel (a :: Type) (c :: Type) (s :: Type) (q :: TriQuad a c c s) (p :: TriPair (TriPair a c) s) where
    MkQAc1SRel :: forall {a :: Type} {c :: Type} {s :: Type} {u :: a} {v1 :: c} {v2 :: c} {r :: s}. QAc1SRel a c s (MkTriQuad u v1 v2 r) (MkTriPair (MkTriPair u v1) r)

-- | 'SetFun' for 'QAc1SRel'.
qAc1SSetFun ::
    forall (a :: Type) (c :: Type) (s :: Type) (okA :: a -> Type) (okC :: c -> Type) (okS :: s -> Type).
    SetFun (TriQuad a c c s) (TriPair (TriPair a c) s) (QuadOk a c c s okA okC okC okS) (PairOk (TriPair a c) s (PairOk a c okA okC) okS) (QAc1SRel a c s)
qAc1SSetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk oa oc1 _ os) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc1) os) MkQAc1SRel
        , sfFun = \_ MkQAc1SRel MkQAc1SRel -> Refl
        , sfCodOk = \(MkQuadOk oa oc1 _ os) MkQAc1SRel -> MkPairOk (MkPairOk oa oc1) os
        }

-- | Auxiliary relation @(a, c1, c2, s) |-> ((a, c2), s)@.
data QAc2SRel (a :: Type) (c :: Type) (s :: Type) (q :: TriQuad a c c s) (p :: TriPair (TriPair a c) s) where
    MkQAc2SRel :: forall {a :: Type} {c :: Type} {s :: Type} {u :: a} {v1 :: c} {v2 :: c} {r :: s}. QAc2SRel a c s (MkTriQuad u v1 v2 r) (MkTriPair (MkTriPair u v2) r)

-- | 'SetFun' for 'QAc2SRel'.
qAc2SSetFun ::
    forall (a :: Type) (c :: Type) (s :: Type) (okA :: a -> Type) (okC :: c -> Type) (okS :: s -> Type).
    SetFun (TriQuad a c c s) (TriPair (TriPair a c) s) (QuadOk a c c s okA okC okC okS) (PairOk (TriPair a c) s (PairOk a c okA okC) okS) (QAc2SRel a c s)
qAc2SSetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk oa _ oc2 os) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc2) os) MkQAc2SRel
        , sfFun = \_ MkQAc2SRel MkQAc2SRel -> Refl
        , sfCodOk = \(MkQuadOk oa _ oc2 os) MkQAc2SRel -> MkPairOk (MkPairOk oa oc2) os
        }

-- | Auxiliary fourth projection @(a, b, c, d) |-> d@.
data Q4Rel (a :: Type) (b :: Type) (c :: Type) (d :: Type) (q :: TriQuad a b c d) (z :: d) where
    MkQ4Rel :: forall {a :: Type} {b :: Type} {c :: Type} {d :: Type} {u :: a} {v :: b} {w :: c} {z :: d}. Q4Rel a b c d (MkTriQuad u v w z) z

-- | 'SetFun' for 'Q4Rel'.
q4SetFun ::
    forall (a :: Type) (b :: Type) (c :: Type) (d :: Type) (okA :: a -> Type) (okB :: b -> Type) (okC :: c -> Type) (okD :: d -> Type).
    SetFun (TriQuad a b c d) d (QuadOk a b c d okA okB okC okD) okD (Q4Rel a b c d)
q4SetFun =
    MkSetFun
        { sfTotal = \(MkQuadOk _ _ _ od) -> MkSomeRelOut od MkQ4Rel
        , sfFun = \_ MkQ4Rel MkQ4Rel -> Refl
        , sfCodOk = \(MkQuadOk _ _ _ od) MkQ4Rel -> od
        }

-- | Auxiliary relation @((a, c), s) |-> (a, s)@.
data AcSFstRel (a :: Type) (c :: Type) (s :: Type) (p :: TriPair (TriPair a c) s) (q :: TriPair a s) where
    MkAcSFstRel :: forall {a :: Type} {c :: Type} {s :: Type} {u :: a} {v :: c} {r :: s}. AcSFstRel a c s (MkTriPair (MkTriPair u v) r) (MkTriPair u r)

-- | 'SetFun' for 'AcSFstRel'.
acSFstSetFun ::
    forall (a :: Type) (c :: Type) (s :: Type) (okA :: a -> Type) (okC :: c -> Type) (okS :: s -> Type).
    SetFun (TriPair (TriPair a c) s) (TriPair a s) (PairOk (TriPair a c) s (PairOk a c okA okC) okS) (PairOk a s okA okS) (AcSFstRel a c s)
acSFstSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk (MkPairOk oa _) os) -> MkSomeRelOut (MkPairOk oa os) MkAcSFstRel
        , sfFun = \_ MkAcSFstRel MkAcSFstRel -> Refl
        , sfCodOk = \(MkPairOk (MkPairOk oa _) os) MkAcSFstRel -> MkPairOk oa os
        }

-- | Reassociation @((a, c), w) |-> ((a, w), c)@.
data ACWRel (a :: Type) (c :: Type) (w :: Type) (p :: TriPair (TriPair a c) w) (q :: TriPair (TriPair a w) c) where
    MkACWRel :: forall {a :: Type} {c :: Type} {w :: Type} {u :: a} {v :: c} {z :: w}. ACWRel a c w (MkTriPair (MkTriPair u v) z) (MkTriPair (MkTriPair u z) v)

-- | 'SetFun' for 'ACWRel'.
acwSetFun ::
    forall (a :: Type) (c :: Type) (w :: Type) (okA :: a -> Type) (okC :: c -> Type) (okW :: w -> Type).
    SetFun (TriPair (TriPair a c) w) (TriPair (TriPair a w) c) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (ACWRel a c w)
acwSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk (MkPairOk oa oc) ow) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) oc) MkACWRel
        , sfFun = \_ MkACWRel MkACWRel -> Refl
        , sfCodOk = \(MkPairOk (MkPairOk oa oc) ow) MkACWRel -> MkPairOk (MkPairOk oa ow) oc
        }

-- | Inverse reassociation @((a, w), c) |-> ((a, c), w)@.
data AWCRel (a :: Type) (w :: Type) (c :: Type) (p :: TriPair (TriPair a w) c) (q :: TriPair (TriPair a c) w) where
    MkAWCRel :: forall {a :: Type} {w :: Type} {c :: Type} {u :: a} {z :: w} {v :: c}. AWCRel a w c (MkTriPair (MkTriPair u z) v) (MkTriPair (MkTriPair u v) z)

-- | 'SetFun' for 'AWCRel'.
awcSetFun ::
    forall (a :: Type) (w :: Type) (c :: Type) (okA :: a -> Type) (okW :: w -> Type) (okC :: c -> Type).
    SetFun (TriPair (TriPair a w) c) (TriPair (TriPair a c) w) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AWCRel a w c)
awcSetFun =
    MkSetFun
        { sfTotal = \(MkPairOk (MkPairOk oa ow) oc) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc) ow) MkAWCRel
        , sfFun = \_ MkAWCRel MkAWCRel -> Refl
        , sfCodOk = \(MkPairOk (MkPairOk oa ow) oc) MkAWCRel -> MkPairOk (MkPairOk oa oc) ow
        }

-- Internal projections for section extensionality (all plain Type parameters for strict positivity).
data FibLRel (a :: Type) (c :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) (TriPair b s) (TriPair b s)) (u :: TriTriple (TriPair a c) b s) where
    MkFibLRel :: forall {a :: Type} {c :: Type} {b :: Type} {s :: Type} {x :: a} {y :: c} {b1 :: b} {s1 :: s} {b2 :: b} {s2 :: s}. FibLRel a c b s (MkTriTriple (MkTriPair x y) (MkTriPair b1 s1) (MkTriPair b2 s2)) (MkTriTriple (MkTriPair x y) b1 s1)

data FibRRel (a :: Type) (c :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) (TriPair b s) (TriPair b s)) (u :: TriTriple (TriPair a c) b s) where
    MkFibRRel :: forall {a :: Type} {c :: Type} {b :: Type} {s :: Type} {x :: a} {y :: c} {b1 :: b} {s1 :: s} {b2 :: b} {s2 :: s}. FibRRel a c b s (MkTriTriple (MkTriPair x y) (MkTriPair b1 s1) (MkTriPair b2 s2)) (MkTriTriple (MkTriPair x y) b2 s2)

data FibSSRel (a :: Type) (c :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) (TriPair b s) (TriPair b s)) (u :: TriTriple (TriPair a c) s s) where
    MkFibSSRel :: forall {a :: Type} {c :: Type} {b :: Type} {s :: Type} {x :: a} {y :: c} {b1 :: b} {s1 :: s} {b2 :: b} {s2 :: s}. FibSSRel a c b s (MkTriTriple (MkTriPair x y) (MkTriPair b1 s1) (MkTriPair b2 s2)) (MkTriTriple (MkTriPair x y) s1 s2)

data FibABBRel (a :: Type) (c :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) (TriPair b s) (TriPair b s)) (u :: TriTriple a b b) where
    MkFibABBRel :: forall {a :: Type} {c :: Type} {b :: Type} {s :: Type} {x :: a} {y :: c} {b1 :: b} {s1 :: s} {b2 :: b} {s2 :: s}. FibABBRel a c b s (MkTriTriple (MkTriPair x y) (MkTriPair b1 s1) (MkTriPair b2 s2)) (MkTriTriple x b1 b2)

data SglLRel (a :: Type) (c :: Type) (s :: Type) (q :: TriQuad a c c (TriPair s s)) (u :: TriQuad a c c s) where
    MkSglLRel :: forall {a :: Type} {c :: Type} {s :: Type} {x :: a} {y1 :: c} {y2 :: c} {s1 :: s} {s2 :: s}. SglLRel a c s (MkTriQuad x y1 y2 (MkTriPair s1 s2)) (MkTriQuad x y1 y2 s1)

data SglRRel (a :: Type) (c :: Type) (s :: Type) (q :: TriQuad a c c (TriPair s s)) (u :: TriQuad a c c s) where
    MkSglRRel :: forall {a :: Type} {c :: Type} {s :: Type} {x :: a} {y1 :: c} {y2 :: c} {s1 :: s} {s2 :: s}. SglRRel a c s (MkTriQuad x y1 y2 (MkTriPair s1 s2)) (MkTriQuad x y1 y2 s2)

data Sgl1SSRel (a :: Type) (c :: Type) (s :: Type) (q :: TriQuad a c c (TriPair s s)) (u :: TriTriple (TriPair a c) s s) where
    MkSgl1SSRel :: forall {a :: Type} {c :: Type} {s :: Type} {x :: a} {y1 :: c} {y2 :: c} {s1 :: s} {s2 :: s}. Sgl1SSRel a c s (MkTriQuad x y1 y2 (MkTriPair s1 s2)) (MkTriTriple (MkTriPair x y1) s1 s2)

data Sgl2SSRel (a :: Type) (c :: Type) (s :: Type) (q :: TriQuad a c c (TriPair s s)) (u :: TriTriple (TriPair a c) s s) where
    MkSgl2SSRel :: forall {a :: Type} {c :: Type} {s :: Type} {x :: a} {y1 :: c} {y2 :: c} {s1 :: s} {s2 :: s}. Sgl2SSRel a c s (MkTriQuad x y1 y2 (MkTriPair s1 s2)) (MkTriTriple (MkTriPair x y2) s1 s2)

data TotLRel (a :: Type) (b :: Type) (s :: Type) (t :: TriTriple a (TriPair b s) (TriPair b s)) (u :: TriTriple a b s) where
    MkTotLRel :: forall {a :: Type} {b :: Type} {s :: Type} {x :: a} {b1 :: b} {s1 :: s} {b2 :: b} {s2 :: s}. TotLRel a b s (MkTriTriple x (MkTriPair b1 s1) (MkTriPair b2 s2)) (MkTriTriple x b1 s1)

data TotRRel (a :: Type) (b :: Type) (s :: Type) (t :: TriTriple a (TriPair b s) (TriPair b s)) (u :: TriTriple a b s) where
    MkTotRRel :: forall {a :: Type} {b :: Type} {s :: Type} {x :: a} {b1 :: b} {s1 :: s} {b2 :: b} {s2 :: s}. TotRRel a b s (MkTriTriple x (MkTriPair b1 s1) (MkTriPair b2 s2)) (MkTriTriple x b2 s2)

data TotABBRel (a :: Type) (b :: Type) (s :: Type) (t :: TriTriple a (TriPair b s) (TriPair b s)) (u :: TriTriple a b b) where
    MkTotABBRel :: forall {a :: Type} {b :: Type} {s :: Type} {x :: a} {b1 :: b} {s1 :: s} {b2 :: b} {s2 :: s}. TotABBRel a b s (MkTriTriple x (MkTriPair b1 s1) (MkTriPair b2 s2)) (MkTriTriple x b2 b1)

data PPFstSwapRel (b :: Type) (s :: Type) (p :: TriPair (TriPair b s) (TriPair b s)) (q :: TriPair b b) where
    MkPPFstSwapRel :: forall {b :: Type} {s :: Type} {b1 :: b} {s1 :: s} {b2 :: b} {s2 :: s}. PPFstSwapRel b s (MkTriPair (MkTriPair b1 s1) (MkTriPair b2 s2)) (MkTriPair b2 b1)

data TotASSRel (a :: Type) (b :: Type) (s :: Type) (t :: TriTriple a (TriPair b s) (TriPair b s)) (u :: TriTriple a s s) where
    MkTotASSRel :: forall {a :: Type} {b :: Type} {s :: Type} {x :: a} {b1 :: b} {s1 :: s} {b2 :: b} {s2 :: s}. TotASSRel a b s (MkTriTriple x (MkTriPair b1 s1) (MkTriPair b2 s2)) (MkTriTriple x s1 s2)

data AcSStoASSRel (a :: Type) (c :: Type) (s :: Type) (t :: TriTriple (TriPair a c) s s) (u :: TriTriple a s s) where
    MkAcSStoASSRel :: forall {a :: Type} {c :: Type} {s :: Type} {x :: a} {y :: c} {s1 :: s} {s2 :: s}. AcSStoASSRel a c s (MkTriTriple (MkTriPair x y) s1 s2) (MkTriTriple x s1 s2)

-- | Fiberwise section condition: @forall (a, c). s(a, c) => f(a, b) /\ p(c, a)@.
type TriPiFibSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (a :: Type) (c :: Type) (b :: Type) ->
    (a -> Type) ->
    (c -> Type) ->
    (b -> Type) ->
    TPred prop (TriPair a b) ->
    TPred prop (TriPair c a) ->
    TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriPair b (TPred prop (TriPair a c))) ->
    Type
data TriPiFibSpec prop meetR impR reidxR allR a c b okA okC okB relF relP evTr fAb pCa mFP ev13 fibImp secFib where
    MkTriPiFibSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (a :: Type)
            (c :: Type)
            (b :: Type)
            (okA :: a -> Type)
            (okC :: c -> Type)
            (okB :: b -> Type)
            (relF :: TPred prop (TriPair a b))
            (relP :: TPred prop (TriPair c a))
            (evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))))
            (fAb :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
            (pCa :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
            (mFP :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
            (ev13 :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
            (fibImp :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))))
            (secFib :: TPred prop (TriPair b (TPred prop (TriPair a c)))).
        reidxR (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TriPair a b) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (PairOk a b okA okB) (AcbToAbRel a c b (TPred prop (TriPair a c))) relF fAb ->
        reidxR (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TriPair c a) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (PairOk c a okC okA) (AcbToCaRel a c b (TPred prop (TriPair a c))) relP pCa ->
        meetR (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) fAb pCa mFP ->
        reidxR (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (Proj13Rel (TriPair a c) b (TPred prop (TriPair a c))) evTr ev13 ->
        impR (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) ev13 mFP fibImp ->
        allR (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (Proj23Rel (TriPair a c) b (TPred prop (TriPair a c))) fibImp secFib ->
        TriPiFibSpec prop meetR impR reidxR allR a c b okA okC okB relF relP evTr fAb pCa mFP ev13 fibImp secFib

-- | Single-valuedness condition: @forall a c1 c2. s(a, c1) /\ s(a, c2) => eqC(c1, c2)@.
type TriPiSglSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (a :: Type) (c :: Type) (b :: Type) ->
    (a -> Type) ->
    (c -> Type) ->
    (b -> Type) ->
    TPred prop (TriPair c c) ->
    TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TPred prop (TriPair a c)) ->
    TPred prop (TriPair b (TPred prop (TriPair a c))) ->
    Type
data TriPiSglSpec prop meetR impR reidxR allR a c b okA okC okB eqC evTr ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl where
    MkTriPiSglSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (a :: Type)
            (c :: Type)
            (b :: Type)
            (okA :: a -> Type)
            (okC :: c -> Type)
            (okB :: b -> Type)
            (eqC :: TPred prop (TriPair c c))
            (evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))))
            (ev1 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
            (ev2 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
            (mEv12 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
            (eqC23 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
            (sglImp :: TPred prop (TriQuad a c c (TPred prop (TriPair a c))))
            (secSglS :: TPred prop (TPred prop (TriPair a c)))
            (secSgl :: TPred prop (TriPair b (TPred prop (TriPair a c)))).
        reidxR (TriQuad a c c (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (QAc1SRel a c (TPred prop (TriPair a c))) evTr ev1 ->
        reidxR (TriQuad a c c (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (QAc2SRel a c (TPred prop (TriPair a c))) evTr ev2 ->
        meetR (TriQuad a c c (TPred prop (TriPair a c))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) ev1 ev2 mEv12 ->
        reidxR (TriQuad a c c (TPred prop (TriPair a c))) (TriPair c c) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk c c okC okC) (Q23Rel a c c (TPred prop (TriPair a c))) eqC eqC23 ->
        impR (TriQuad a c c (TPred prop (TriPair a c))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) mEv12 eqC23 sglImp ->
        allR (TriQuad a c c (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) (Q4Rel a c c (TPred prop (TriPair a c))) sglImp secSglS ->
        reidxR (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) (SndRel b (TPred prop (TriPair a c))) secSglS secSgl ->
        TriPiSglSpec prop meetR impR reidxR allR a c b okA okC okB eqC evTr ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl

-- | Fiber totality condition: @forall a. f(a, b) => exists c. s(a, c)@.
type TriPiTotSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (a :: Type) (c :: Type) (b :: Type) ->
    (a -> Type) ->
    (c -> Type) ->
    (b -> Type) ->
    TPred prop (TriPair a b) ->
    TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))) ->
    TPred prop (TriPair a (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple a b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple a b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple a b (TPred prop (TriPair a c))) ->
    TPred prop (TriPair b (TPred prop (TriPair a c))) ->
    Type
data TriPiTotSpec prop impR reidxR exR allR a c b okA okC okB relF evTr exC f12 ex13 totImp secTot where
    MkTriPiTotSpec ::
        forall
            (prop :: Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (a :: Type)
            (c :: Type)
            (b :: Type)
            (okA :: a -> Type)
            (okC :: c -> Type)
            (okB :: b -> Type)
            (relF :: TPred prop (TriPair a b))
            (evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))))
            (exC :: TPred prop (TriPair a (TPred prop (TriPair a c))))
            (f12 :: TPred prop (TriTriple a b (TPred prop (TriPair a c))))
            (ex13 :: TPred prop (TriTriple a b (TPred prop (TriPair a c))))
            (totImp :: TPred prop (TriTriple a b (TPred prop (TriPair a c))))
            (secTot :: TPred prop (TriPair b (TPred prop (TriPair a c)))).
        exR (TriPair (TriPair a c) (TPred prop (TriPair a c))) (TriPair a (TPred prop (TriPair a c))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) (AcSFstRel a c (TPred prop (TriPair a c))) evTr exC ->
        reidxR (TriTriple a b (TPred prop (TriPair a c))) (TriPair a b) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) (PairOk a b okA okB) (Proj12Rel a b (TPred prop (TriPair a c))) relF f12 ->
        reidxR (TriTriple a b (TPred prop (TriPair a c))) (TriPair a (TPred prop (TriPair a c))) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) (PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) (Proj13Rel a b (TPred prop (TriPair a c))) exC ex13 ->
        impR (TriTriple a b (TPred prop (TriPair a c))) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) f12 ex13 totImp ->
        allR (TriTriple a b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (Proj23Rel a b (TPred prop (TriPair a c))) totImp secTot ->
        TriPiTotSpec prop impR reidxR exR allR a c b okA okC okB relF evTr exC f12 ex13 totImp secTot

-- | Combined fiber-section predicate @isSec(b, s) := secFib(b, s) /\ secSgl(b, s) /\ secTot(b, s)@.
type TriPiSecSpec ::
    forall (prop :: Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    (forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type) ->
    forall (a :: Type) (c :: Type) (b :: Type) ->
    (a -> Type) ->
    (c -> Type) ->
    (b -> Type) ->
    TPred prop (TriPair c c) ->
    TPred prop (TriPair a b) ->
    TPred prop (TriPair c a) ->
    TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) ->
    TPred prop (TriPair b (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TriQuad a c c (TPred prop (TriPair a c))) ->
    TPred prop (TPred prop (TriPair a c)) ->
    TPred prop (TriPair b (TPred prop (TriPair a c))) ->
    TPred prop (TriPair a (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple a b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple a b (TPred prop (TriPair a c))) ->
    TPred prop (TriTriple a b (TPred prop (TriPair a c))) ->
    TPred prop (TriPair b (TPred prop (TriPair a c))) ->
    TPred prop (TriPair b (TPred prop (TriPair a c))) ->
    TPred prop (TriPair b (TPred prop (TriPair a c))) ->
    Type
data TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec where
    MkTriPiSecSpec ::
        forall
            (prop :: Type)
            (meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type)
            (reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type)
            (exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type)
            (a :: Type)
            (c :: Type)
            (b :: Type)
            (okA :: a -> Type)
            (okC :: c -> Type)
            (okB :: b -> Type)
            (eqC :: TPred prop (TriPair c c))
            (relF :: TPred prop (TriPair a b))
            (relP :: TPred prop (TriPair c a))
            (evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c))))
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
            (isSec :: TPred prop (TriPair b (TPred prop (TriPair a c)))).
        TriPiFibSpec prop meetR impR reidxR allR a c b okA okC okB relF relP evTr fAb pCa mFP ev13 fibImp secFib ->
        TriPiSglSpec prop meetR impR reidxR allR a c b okA okC okB eqC evTr ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl ->
        TriPiTotSpec prop impR reidxR exR allR a c b okA okC okB relF evTr exC f12 ex13 totImp secTot ->
        meetR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) secFib secSgl mFibSgl ->
        meetR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) mFibSgl secTot isSec ->
        TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec

-- | Rank-2 CPS builder for 'TriPiSecSpec'.
withTriPiSec ::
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
        {c :: Type}
        {b :: Type}
        {okA :: a -> Type}
        {okC :: c -> Type}
        {okB :: b -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {relF :: TPred prop (TriPair a b)}
        {relP :: TPred prop (TriPair c a)}
        {evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {ans :: Type}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    ( forall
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
        (isSec :: TPred prop (TriPair b (TPred prop (TriPair a c)))).
      TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
      ans
    ) ->
    ans
withTriPiSec tp k =
    let hpACB = trFiber tp @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c))))
        hpQ = trFiber tp @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c))))
        hpABS = trFiber tp @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c))))
        hpBS = trFiber tp @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
     in case (trReidxTot tp @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TriPair a b) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk a b okA okB) @(AcbToAbRel a c b (TPred prop (TriPair a c))) @relF (acbToAbSetFun @a @c @b @(TPred prop (TriPair a c)) @okA @okC @okB @(AllOk (TPred prop (TriPair a c)))), trReidxTot tp @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TriPair c a) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk c a okC okA) @(AcbToCaRel a c b (TPred prop (TriPair a c))) @relP (acbToCaSetFun @a @c @b @(TPred prop (TriPair a c)) @okA @okC @okB @(AllOk (TPred prop (TriPair a c)))), trReidxTot tp @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel (TriPair a c) b (TPred prop (TriPair a c))) @evTr (proj13SetFun @(TriPair a c) @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okB @(AllOk (TPred prop (TriPair a c))))) of
            (MkSomeTriposPred @fAb rFAb, MkSomeTriposPred @pCa rPCa, MkSomeTriposPred @ev13 rEv13) ->
                case hpMeet hpACB (allOk @fAb) (allOk @pCa) of
                    MkSomeMeet @mFP _ mrFP _ ->
                        case hpImp hpACB (allOk @ev13) (allOk @mFP) of
                            MkSomeImp @fibImp _ irFib ->
                                case (trForallTot tp @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) b (TPred prop (TriPair a c))) @fibImp (proj23SetFun @(TriPair a c) @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okB @(AllOk (TPred prop (TriPair a c)))), trReidxTot tp @(TriQuad a c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QAc1SRel a c (TPred prop (TriPair a c))) @evTr (qAc1SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))), trReidxTot tp @(TriQuad a c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QAc2SRel a c (TPred prop (TriPair a c))) @evTr (qAc2SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))), trReidxTot tp @(TriQuad a c c (TPred prop (TriPair a c))) @(TriPair c c) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk c c okC okC) @(Q23Rel a c c (TPred prop (TriPair a c))) @eqC (q23SetFun @a @c @c @(TPred prop (TriPair a c)) @okA @okC @okC @(AllOk (TPred prop (TriPair a c))))) of
                                    (MkSomeTriposPred @secFib aFib, MkSomeTriposPred @ev1 rEv1, MkSomeTriposPred @ev2 rEv2, MkSomeTriposPred @eqC23 rEqC23) ->
                                        case hpMeet hpQ (allOk @ev1) (allOk @ev2) of
                                            MkSomeMeet @mEv12 _ mrEv12 _ ->
                                                case hpImp hpQ (allOk @mEv12) (allOk @eqC23) of
                                                    MkSomeImp @sglImp _ irSgl ->
                                                        case (trForallTot tp @(TriQuad a c c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(Q4Rel a c c (TPred prop (TriPair a c))) @sglImp (q4SetFun @a @c @c @(TPred prop (TriPair a c)) @okA @okC @okC @(AllOk (TPred prop (TriPair a c)))), trExistsTot tp @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(TriPair a (TPred prop (TriPair a c))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) @(AcSFstRel a c (TPred prop (TriPair a c))) @evTr (acSFstSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c))))) of
                                                            (MkSomeTriposPred @secSglS aSgl, MkSomeTriposPred @exC eExC) ->
                                                                case (trReidxTot tp @(TriPair b (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(SndRel b (TPred prop (TriPair a c))) @secSglS (sndSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))), trReidxTot tp @(TriTriple a b (TPred prop (TriPair a c))) @(TriPair a b) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(PairOk a b okA okB) @(Proj12Rel a b (TPred prop (TriPair a c))) @relF (proj12SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))), trReidxTot tp @(TriTriple a b (TPred prop (TriPair a c))) @(TriPair a (TPred prop (TriPair a c))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel a b (TPred prop (TriPair a c))) @exC (proj13SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c))))) of
                                                                    (MkSomeTriposPred @secSgl rSecSgl, MkSomeTriposPred @f12 rF12, MkSomeTriposPred @ex13 rEx13) ->
                                                                        case hpImp hpABS (allOk @f12) (allOk @ex13) of
                                                                            MkSomeImp @totImp _ irTot ->
                                                                                case (trForallTot tp @(TriTriple a b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel a b (TPred prop (TriPair a c))) @totImp (proj23SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))), hpMeet hpBS (allOk @secFib) (allOk @secSgl)) of
                                                                                    (MkSomeTriposPred @secTot aTot, MkSomeMeet @mFibSgl _ mrFibSgl _) ->
                                                                                        case hpMeet hpBS (allOk @mFibSgl) (allOk @secTot) of
                                                                                            MkSomeMeet _ mrIsSec _ ->
                                                                                                k
                                                                                                    ( MkTriPiSecSpec
                                                                                                        (MkTriPiFibSpec rFAb rPCa mrFP rEv13 irFib aFib)
                                                                                                        (MkTriPiSglSpec rEv1 rEv2 mrEv12 rEqC23 irSgl aSgl rSecSgl)
                                                                                                        (MkTriPiTotSpec eExC rF12 rEx13 irTot aTot)
                                                                                                        mrFibSgl
                                                                                                        mrIsSec
                                                                                                    )

-- | Dependent product object @Pi_f(p : C -> A)@ in @Set[P]@, as a sub-PER of @B x P(A x C)@.
triPiObj ::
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
        {eAC1 :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {eAC2 :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {eqAC :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {eqXX :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {strictImp :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {strictP :: TPred prop (TPred prop (TriPair a c))}
        {eq12 :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {ev13P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {ev23P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {mEqEv :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {extImp :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {extP :: TPred prop (TPred prop (TriPair a c))}
        {domP :: TPred prop (TPred prop (TriPair a c))}
        {pe12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pe13 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pImp12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pImp21 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pIff :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {allIff :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom1 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom2 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom12 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {eqPow :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {eBP1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eBP2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eqBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {fAb :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {pCa :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {mFP :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {ev13 :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {fibImp :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {secFib :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {ev1 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {ev2 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {mEv12 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {eqC23 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {sglImp :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {secSglS :: TPred prop (TPred prop (TriPair a c))}
        {secSgl :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {exC :: TPred prop (TriPair a (TPred prop (TriPair a c)))}
        {f12 :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {ex13 :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {totImp :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {secTot :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {mFibSgl :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {isSec :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {isSec1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eqPi :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
    TriObj prop ent meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi
triPiObj tp morF _ _ powSp@(MkTriPowEqSpec _ _ _ _ rPE12 rPE13 iffP aAllIff _ _ _ mrEqPow) prodBP@(MkTriProdEqSpec rBP1 rBP2 mrBP) (MkTriPiSecSpec (MkTriPiFibSpec rFAb rPCa mrFP rEv13 irFib aFib) (MkTriPiSglSpec rEv1 rEv2 mrEv12 rEqC23 irSgl aSgl rSecSgl) (MkTriPiTotSpec eExC rF12 rEx13 irTot aTot) mrFibSgl mrIsSec) subSp@(MkTriSubObjSpec rIsSec1 mrPi) =
    let objB = tmCod morF
        objPow = triPowObj tp powSp
        objBP = triProdObj tp objB objPow prodBP
        hpBP2 = trFiber tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))
        hpFib = trFiber tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))
        hpSglQ = trFiber tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))))
        hpTot = trFiber tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))
        hpABB = trFiber tp @(TriTriple a b b) @(TripleOk a b b okA okB okB)
        hpASS = trFiber tp @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))
        hpACSS = trFiber tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))
        hpSS = trFiber tp @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))
        fstBP2 = fstSetFun @(TriPair b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        sndBP2 = sndSetFun @(TriPair b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        ppB = ppFstSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        ppS = ppSndSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        sndBS = sndSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        fstSS = fstSetFun @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
        sndSS = sndSetFun @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
        p23ACSS = proj23SetFun @(TriPair a c) @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
        p12ACSS = proj12SetFun @(TriPair a c) @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
        p13ACSS = proj13SetFun @(TriPair a c) @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
        p23Fib = proj23SetFun @(TriPair a c) @(TriPair b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk a c okA okC) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        p23ACB = proj23SetFun @(TriPair a c) @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okB @(AllOk (TPred prop (TriPair a c)))
        p13ACB = proj13SetFun @(TriPair a c) @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okB @(AllOk (TPred prop (TriPair a c)))
        acbAb = acbToAbSetFun @a @c @b @(TPred prop (TriPair a c)) @okA @okC @okB @(AllOk (TPred prop (TriPair a c)))
        acbCa = acbToCaSetFun @a @c @b @(TPred prop (TriPair a c)) @okA @okC @okB @(AllOk (TPred prop (TriPair a c)))
        fibL :: SetFun (TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (FibLRel a c b (TPred prop (TriPair a c)))
        fibL = MkSetFun (\(MkTripleOk (MkPairOk oa oc) (MkPairOk ob1 os1) (MkPairOk _ _)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc) ob1 os1) MkFibLRel) (\_ MkFibLRel MkFibLRel -> Refl) (\(MkTripleOk oac (MkPairOk ob1 os1) _) MkFibLRel -> MkTripleOk oac ob1 os1)
        fibR :: SetFun (TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (FibRRel a c b (TPred prop (TriPair a c)))
        fibR = MkSetFun (\(MkTripleOk (MkPairOk oa oc) (MkPairOk _ _) (MkPairOk ob2 os2)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc) ob2 os2) MkFibRRel) (\_ MkFibRRel MkFibRRel -> Refl) (\(MkTripleOk oac _ (MkPairOk ob2 os2)) MkFibRRel -> MkTripleOk oac ob2 os2)
        fibSS :: SetFun (TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (FibSSRel a c b (TPred prop (TriPair a c)))
        fibSS = MkSetFun (\(MkTripleOk (MkPairOk oa oc) (MkPairOk _ os1) (MkPairOk _ os2)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc) os1 os2) MkFibSSRel) (\_ MkFibSSRel MkFibSSRel -> Refl) (\(MkTripleOk oac (MkPairOk _ os1) (MkPairOk _ os2)) MkFibSSRel -> MkTripleOk oac os1 os2)
        fibABB :: SetFun (TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriTriple a b b) (TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk a b b okA okB okB) (FibABBRel a c b (TPred prop (TriPair a c)))
        fibABB = MkSetFun (\(MkTripleOk (MkPairOk oa _) (MkPairOk ob1 _) (MkPairOk ob2 _)) -> MkSomeRelOut (MkTripleOk oa ob1 ob2) MkFibABBRel) (\_ MkFibABBRel MkFibABBRel -> Refl) (\(MkTripleOk (MkPairOk oa _) (MkPairOk ob1 _) (MkPairOk ob2 _)) MkFibABBRel -> MkTripleOk oa ob1 ob2)
        pbFib :: SetPullback (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriPair b (TPred prop (TriPair a c))) (TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (Proj23Rel (TriPair a c) b (TPred prop (TriPair a c))) (SndRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (FibRRel a c b (TPred prop (TriPair a c))) (Proj23Rel (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))
        pbFib = MkSetPullback p23ACB sndBP2 fibR p23Fib (\_ MkFibRRel MkProj23Rel MkProj23Rel MkSndRel -> Refl) (\(MkTripleOk (MkPairOk oa oc) _ _) (MkPairOk (MkPairOk ob1 os1) (MkPairOk ob2 os2)) MkProj23Rel MkSndRel -> MkSomePbWitness (MkTripleOk (MkPairOk oa oc) (MkPairOk ob1 os1) (MkPairOk ob2 os2)) MkFibRRel MkProj23Rel)
        sglL :: SetFun (TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) (TriQuad a c c (TPred prop (TriPair a c))) (QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (SglLRel a c (TPred prop (TriPair a c)))
        sglL = MkSetFun (\(MkQuadOk oa oc1 oc2 (MkPairOk os1 _)) -> MkSomeRelOut (MkQuadOk oa oc1 oc2 os1) MkSglLRel) (\_ MkSglLRel MkSglLRel -> Refl) (\(MkQuadOk oa oc1 oc2 (MkPairOk os1 _)) MkSglLRel -> MkQuadOk oa oc1 oc2 os1)
        sglR :: SetFun (TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) (TriQuad a c c (TPred prop (TriPair a c))) (QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (SglRRel a c (TPred prop (TriPair a c)))
        sglR = MkSetFun (\(MkQuadOk oa oc1 oc2 (MkPairOk _ os2)) -> MkSomeRelOut (MkQuadOk oa oc1 oc2 os2) MkSglRRel) (\_ MkSglRRel MkSglRRel -> Refl) (\(MkQuadOk oa oc1 oc2 (MkPairOk _ os2)) MkSglRRel -> MkQuadOk oa oc1 oc2 os2)
        sgl1SS :: SetFun (TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (Sgl1SSRel a c (TPred prop (TriPair a c)))
        sgl1SS = MkSetFun (\(MkQuadOk oa oc1 _ (MkPairOk os1 os2)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc1) os1 os2) MkSgl1SSRel) (\_ MkSgl1SSRel MkSgl1SSRel -> Refl) (\(MkQuadOk oa oc1 _ (MkPairOk os1 os2)) MkSgl1SSRel -> MkTripleOk (MkPairOk oa oc1) os1 os2)
        sgl2SS :: SetFun (TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (Sgl2SSRel a c (TPred prop (TriPair a c)))
        sgl2SS = MkSetFun (\(MkQuadOk oa _ oc2 (MkPairOk os1 os2)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc2) os1 os2) MkSgl2SSRel) (\_ MkSgl2SSRel MkSgl2SSRel -> Refl) (\(MkQuadOk oa _ oc2 (MkPairOk os1 os2)) MkSgl2SSRel -> MkTripleOk (MkPairOk oa oc2) os1 os2)
        q4S = q4SetFun @a @c @c @(TPred prop (TriPair a c)) @okA @okC @okC @(AllOk (TPred prop (TriPair a c)))
        q4SS = q4SetFun @a @c @c @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @okA @okC @okC @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))
        pbSgl :: SetPullback (TriQuad a c c (TPred prop (TriPair a c))) (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) (QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) (Q4Rel a c c (TPred prop (TriPair a c))) (SndRel (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (SglRRel a c (TPred prop (TriPair a c))) (Q4Rel a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))))
        pbSgl = MkSetPullback q4S sndSS sglR q4SS (\_ MkSglRRel MkQ4Rel MkQ4Rel MkSndRel -> Refl) (\(MkQuadOk oa oc1 oc2 _) (MkPairOk os1 os2) MkQ4Rel MkSndRel -> MkSomePbWitness (MkQuadOk oa oc1 oc2 (MkPairOk os1 os2)) MkSglRRel MkQ4Rel)
        p23Tot = proj23SetFun @a @(TriPair b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @okA @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        p23ABS = proj23SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))
        p12ABS = proj12SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))
        p13ABS = proj13SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))
        totL :: SetFun (TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriTriple a b (TPred prop (TriPair a c))) (TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) (TotLRel a b (TPred prop (TriPair a c)))
        totL = MkSetFun (\(MkTripleOk oa (MkPairOk ob1 os1) (MkPairOk _ _)) -> MkSomeRelOut (MkTripleOk oa ob1 os1) MkTotLRel) (\_ MkTotLRel MkTotLRel -> Refl) (\(MkTripleOk oa (MkPairOk ob1 os1) _) MkTotLRel -> MkTripleOk oa ob1 os1)
        totR :: SetFun (TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriTriple a b (TPred prop (TriPair a c))) (TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) (TotRRel a b (TPred prop (TriPair a c)))
        totR = MkSetFun (\(MkTripleOk oa (MkPairOk _ _) (MkPairOk ob2 os2)) -> MkSomeRelOut (MkTripleOk oa ob2 os2) MkTotRRel) (\_ MkTotRRel MkTotRRel -> Refl) (\(MkTripleOk oa _ (MkPairOk ob2 os2)) MkTotRRel -> MkTripleOk oa ob2 os2)
        totABB :: SetFun (TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriTriple a b b) (TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk a b b okA okB okB) (TotABBRel a b (TPred prop (TriPair a c)))
        totABB = MkSetFun (\(MkTripleOk oa (MkPairOk ob1 _) (MkPairOk ob2 _)) -> MkSomeRelOut (MkTripleOk oa ob2 ob1) MkTotABBRel) (\_ MkTotABBRel MkTotABBRel -> Refl) (\(MkTripleOk oa (MkPairOk ob1 _) (MkPairOk ob2 _)) MkTotABBRel -> MkTripleOk oa ob2 ob1)
        ppBSw :: SetFun (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriPair b b) (PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk b b okB okB) (PPFstSwapRel b (TPred prop (TriPair a c)))
        ppBSw = MkSetFun (\(MkPairOk (MkPairOk ob1 _) (MkPairOk ob2 _)) -> MkSomeRelOut (MkPairOk ob2 ob1) MkPPFstSwapRel) (\_ MkPPFstSwapRel MkPPFstSwapRel -> Refl) (\(MkPairOk (MkPairOk ob1 _) (MkPairOk ob2 _)) MkPPFstSwapRel -> MkPairOk ob2 ob1)
        totASS :: SetFun (TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (TotASSRel a b (TPred prop (TriPair a c)))
        totASS = MkSetFun (\(MkTripleOk oa (MkPairOk _ os1) (MkPairOk _ os2)) -> MkSomeRelOut (MkTripleOk oa os1 os2) MkTotASSRel) (\_ MkTotASSRel MkTotASSRel -> Refl) (\(MkTripleOk oa (MkPairOk _ os1) (MkPairOk _ os2)) MkTotASSRel -> MkTripleOk oa os1 os2)
        acSStoASS :: SetFun (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (AcSStoASSRel a c (TPred prop (TriPair a c)))
        acSStoASS = MkSetFun (\(MkTripleOk (MkPairOk oa _) os1 os2) -> MkSomeRelOut (MkTripleOk oa os1 os2) MkAcSStoASSRel) (\_ MkAcSStoASSRel MkAcSStoASSRel -> Refl) (\(MkTripleOk (MkPairOk oa _) os1 os2) MkAcSStoASSRel -> MkTripleOk oa os1 os2)
        pbTot :: SetPullback (TriTriple a b (TPred prop (TriPair a c))) (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TriPair b (TPred prop (TriPair a c))) (TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (Proj23Rel a b (TPred prop (TriPair a c))) (SndRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TotRRel a b (TPred prop (TriPair a c))) (Proj23Rel a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))
        pbTot = MkSetPullback p23ABS sndBP2 totR p23Tot (\_ MkTotRRel MkProj23Rel MkProj23Rel MkSndRel -> Refl) (\(MkTripleOk oa _ _) (MkPairOk (MkPairOk ob1 os1) (MkPairOk ob2 os2)) MkProj23Rel MkSndRel -> MkSomePbWitness (MkTripleOk oa (MkPairOk ob1 os1) (MkPairOk ob2 os2)) MkTotRRel MkProj23Rel)
        p12ASS = proj12SetFun @a @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @okA @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
        p13ASS = proj13SetFun @a @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @okA @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
        p23ASS = proj23SetFun @a @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @okA @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
        acSFst = acSFstSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))
        pbExC :: SetPullback (TriPair (TriPair a c) (TPred prop (TriPair a c))) (TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (TriPair a (TPred prop (TriPair a c))) (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (AcSFstRel a c (TPred prop (TriPair a c))) (Proj12Rel a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (Proj12Rel (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (AcSStoASSRel a c (TPred prop (TriPair a c)))
        pbExC = MkSetPullback acSFst p12ASS p12ACSS acSStoASS (\_ MkProj12Rel MkAcSStoASSRel MkAcSFstRel MkProj12Rel -> Refl) (\(MkPairOk oac _) (MkTripleOk _ os1 os2) MkAcSFstRel MkProj12Rel -> MkSomePbWitness (MkTripleOk oac os1 os2) MkProj12Rel MkAcSStoASSRel)
        p12ABB = proj12SetFun @a @b @b @okA @okB @okB
        p23ABB = proj23SetFun @a @b @b @okA @okB @okB
        p13ABB = proj13SetFun @a @b @b @okA @okB @okB
        swBB = swapSetFun @b @b @okB @okB
     in triSubObj tp objBP subSp $ \rIsSec2 ->
            case (trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @mFibSgl sndBP2, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @secFib sndBP2, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @secSgl sndBP2, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @secTot sndBP2, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(FstRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @secFib fstBP2, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(FstRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @secSgl fstBP2, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(FstRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @secTot fstBP2) of
                (MkSomeTriposPred @fs2 rFS2, MkSomeTriposPred @sf2 rSF2, MkSomeTriposPred @ss2 rSS2, MkSomeTriposPred @st2 rST2, MkSomeTriposPred @sf1 rSF1, MkSomeTriposPred rSS1, MkSomeTriposPred @st1 rST1) ->
                    case (hpMeet hpBP2 (allOk @sf2) (allOk @ss2), hpMeet hpBP2 (allOk @fs2) (allOk @st2)) of
                        (MkSomeMeet _ mrFS2 _, MkSomeMeet _ mrSec2 _) ->
                            let piToSec1 = triMeetR tp mrPi
                                piToSF1 = hpTrans hpBP2 piToSec1 (trReidxMono tp fstBP2 rIsSec1 rSF1 (hpTrans (trFiber tp @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (triMeetL tp mrIsSec) (triMeetL tp mrFibSgl)))
                                piToSS1 = hpTrans hpBP2 piToSec1 (trReidxMono tp fstBP2 rIsSec1 rSS1 (hpTrans (trFiber tp @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (triMeetL tp mrIsSec) (triMeetR tp mrFibSgl)))
                                piToST1 = hpTrans hpBP2 piToSec1 (trReidxMono tp fstBP2 rIsSec1 rST1 (triMeetR tp mrIsSec))
                                piToEqB = hpTrans hpBP2 (triMeetL tp mrPi) (triMeetL tp mrBP)
                                piToEqPow = hpTrans hpBP2 (triMeetL tp mrPi) (triMeetR tp mrBP)
                                -- 1. eqPi |- snd*(secFib)
                                toSF2 =
                                    case (trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibRRel a c b (TPred prop (TriPair a c))) @fibImp fibR, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @eqPi p23Fib, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibRRel a c b (TPred prop (TriPair a c))) @ev13 fibR, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibRRel a c b (TPred prop (TriPair a c))) @mFP fibR, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibRRel a c b (TPred prop (TriPair a c))) @fAb fibR, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibRRel a c b (TPred prop (TriPair a c))) @pCa fibR) of
                                        (MkSomeTriposPred @rImp rRImp, MkSomeTriposPred @piF rPiF, MkSomeTriposPred @rEv rREv, MkSomeTriposPred @rMFP rRMFP, MkSomeTriposPred @rFAb2 rRFAb2, MkSomeTriposPred @rPCa2 rRPCa2) ->
                                            case (trForallTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @rImp p23Fib, hpImp hpFib (allOk @rEv) (allOk @rMFP), hpMeet hpFib (allOk @piF) (allOk @rEv), hpMeet hpFib (allOk @rFAb2) (allOk @rPCa2)) of
                                                (MkSomeTriposPred aRFib, MkSomeImp _ irRFib, MkSomeMeet _ mrPiEv _, MkSomeMeet _ mrFP2 _) ->
                                                    case (trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(FibSSRel a c b (TPred prop (TriPair a c))) @pIff fibSS, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(FibSSRel a c b (TPred prop (TriPair a c))) @pe12 fibSS, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(FibSSRel a c b (TPred prop (TriPair a c))) @pe13 fibSS, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibLRel a c b (TPred prop (TriPair a c))) @fibImp fibL, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibLRel a c b (TPred prop (TriPair a c))) @ev13 fibL, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibLRel a c b (TPred prop (TriPair a c))) @mFP fibL, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibLRel a c b (TPred prop (TriPair a c))) @fAb fibL, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibLRel a c b (TPred prop (TriPair a c))) @pCa fibL) of
                                                        (MkSomeTriposPred rFIff, MkSomeTriposPred @fp1 rFP1, MkSomeTriposPred @fp2 rFP2, MkSomeTriposPred rLImp, MkSomeTriposPred @lEv rLEv, MkSomeTriposPred @lMFP rLMFP, MkSomeTriposPred rLFAb, MkSomeTriposPred rLPCa) ->
                                                            case (triIffTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @fp1 @fp2, hpImp hpFib (allOk @lEv) (allOk @lMFP), trReidxTot tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @allIff p23ACSS, trReidxTot tp @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) b (TPred prop (TriPair a c))) @secFib p23ACB, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PPSndRel b (TPred prop (TriPair a c))) @allIff ppS) of
                                                                (MkSome3 iffF, MkSomeImp _ irLImp, MkSomeTriposPred @p23AI rP23AI, MkSomeTriposPred @p23SF rP23SF, MkSomeTriposPred @ppAI rPPAI) ->
                                                                    case (trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(FibSSRel a c b (TPred prop (TriPair a c))) @p23AI fibSS, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @ppAI p23Fib, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(FibLRel a c b (TPred prop (TriPair a c))) @p23SF fibL, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @sf1 p23Fib, trReidxTot tp @(TriTriple a b b) @(TriPair a b) @(TripleOk a b b okA okB okB) @(PairOk a b okA okB) @(Proj12Rel a b b) @relF p12ABB, trReidxTot tp @(TriTriple a b b) @(TriPair b b) @(TripleOk a b b okA okB okB) @(PairOk b b okB okB) @(Proj23Rel a b b) @eqB p23ABB, trReidxTot tp @(TriTriple a b b) @(TriPair a b) @(TripleOk a b b okA okB okB) @(PairOk a b okA okB) @(Proj13Rel a b b) @relF p13ABB, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @eBP1 p23Fib) of
                                                                        (MkSomeTriposPred rFSSAI, MkSomeTriposPred rP23AI2, MkSomeTriposPred rFLSF, MkSomeTriposPred rP23SF1, MkSomeTriposPred @ab12 rAB12, MkSomeTriposPred @bb23 rBB23, MkSomeTriposPred @ab13 rAB13, MkSomeTriposPred rP23EB) ->
                                                                            case hpMeet hpABB (allOk @ab12) (allOk @bb23) of
                                                                                MkSomeMeet @mABB _ mrABB _ ->
                                                                                    case (trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b b) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b b okA okB okB) @(FibABBRel a c b (TPred prop (TriPair a c))) @ab12 fibABB, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b b) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b b okA okB okB) @(FibABBRel a c b (TPred prop (TriPair a c))) @bb23 fibABB, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b b) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b b okA okB okB) @(FibABBRel a c b (TPred prop (TriPair a c))) @ab13 fibABB, trReidxTot tp @(TriTriple (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b b) @(TripleOk (TriPair a c) (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b b okA okB okB) @(FibABBRel a c b (TPred prop (TriPair a c))) @mABB fibABB) of
                                                                                        (MkSomeTriposPred @fab12 rFAB12, MkSomeTriposPred @fbb23 rFBB23, MkSomeTriposPred rFAB13, MkSomeTriposPred rFMABB) ->
                                                                                            case hpMeet hpFib (allOk @fab12) (allOk @fbb23) of
                                                                                                MkSomeMeet _ mrFMABB _ ->
                                                                                                    let toFIff = hpTrans hpFib (triMeetL tp mrPiEv) (hpTrans hpFib (trReidxMono tp p23Fib rPiF rP23AI2 (hpTrans hpBP2 piToEqPow (trReidxMono tp ppS rBP2 rPPAI (triMeetR tp mrEqPow)))) (hpTrans hpFib (preFwd (triReidxSquare tp p23Fib ppS fibSS p23ACSS (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPPSndRel) -> MkTriCompRel MkFibSSRel MkProj23Rel) (\_ (MkTriCompRel MkFibSSRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPSndRel)) rPPAI rP23AI2 rP23AI rFSSAI)) (hpTrans hpFib (trReidxMono tp fibSS rFSSAI rFIff (trForallAdjFwd tp p23ACSS aAllIff rP23AI (hpRefl hpSS (allOk @allIff)))) (preFwd (triIffReidx tp fibSS iffP rFP1 rFP2 rFIff iffF)))))
                                                                                                        toLEv = hpTrans hpFib (triIffElimR tp iffF toFIff (hpTrans hpFib (triMeetR tp mrPiEv) (preFwd (triReidxSquare tp fibR p13ACB fibSS p13ACSS (MkSetFunExtEq (\_ (MkTriCompRel MkFibRRel MkProj13Rel) -> MkTriCompRel MkFibSSRel MkProj13Rel) (\_ (MkTriCompRel MkFibSSRel MkProj13Rel) -> MkTriCompRel MkFibRRel MkProj13Rel)) rEv13 rREv rPE13 rFP2)))) (preFwd (triReidxSquare tp fibSS p12ACSS fibL p13ACB (MkSetFunExtEq (\_ (MkTriCompRel MkFibSSRel MkProj12Rel) -> MkTriCompRel MkFibLRel MkProj13Rel) (\_ (MkTriCompRel MkFibLRel MkProj13Rel) -> MkTriCompRel MkFibSSRel MkProj12Rel)) rPE12 rFP1 rEv13 rLEv))
                                                                                                        toLImp = hpTrans hpFib (triMeetL tp mrPiEv) (hpTrans hpFib (trReidxMono tp p23Fib rPiF rP23SF1 piToSF1) (hpTrans hpFib (preFwd (triReidxSquare tp p23Fib fstBP2 fibL p23ACB (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkFibLRel MkProj23Rel) (\_ (MkTriCompRel MkFibLRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkFstRel)) rSF1 rP23SF1 rP23SF rFLSF)) (hpTrans hpFib (trReidxMono tp fibL rFLSF rLImp (trForallAdjFwd tp p23ACB aFib rP23SF (hpRefl (trFiber tp @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (allOk @secFib)))) (preFwd (triReidxImpEq tp fibL irFib rLEv rLMFP rLImp irLImp)))))
                                                                                                        toLMFP = triImpElim tp irLImp toLImp toLEv
                                                                                                        toFAB12 = hpTrans hpFib toLMFP (hpTrans hpFib (trReidxMono tp fibL rLMFP rLFAb (triMeetL tp mrFP)) (preFwd (triReidxSquare tp fibL acbAb fibABB p12ABB (MkSetFunExtEq (\_ (MkTriCompRel MkFibLRel MkAcbToAbRel) -> MkTriCompRel MkFibABBRel MkProj12Rel) (\_ (MkTriCompRel MkFibABBRel MkProj12Rel) -> MkTriCompRel MkFibLRel MkAcbToAbRel)) rFAb rLFAb rAB12 rFAB12)))
                                                                                                        toFBB23 = hpTrans hpFib (triMeetL tp mrPiEv) (hpTrans hpFib (trReidxMono tp p23Fib rPiF rP23EB piToEqB) (preFwd (triReidxSquare tp p23Fib ppB fibABB p23ABB (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPPFstRel) -> MkTriCompRel MkFibABBRel MkProj23Rel) (\_ (MkTriCompRel MkFibABBRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPFstRel)) rBP1 rP23EB rBB23 rFBB23)))
                                                                                                        toRFAb2 = hpTrans hpFib (hpTrans hpFib (triMeetIntro tp mrFMABB toFAB12 toFBB23) (preBwd (triReidxMeetEq tp fibABB mrABB rFAB12 rFBB23 rFMABB mrFMABB))) (hpTrans hpFib (trReidxMono tp fibABB rFMABB rFAB13 (tmExtR morF rAB12 rBB23 rAB13 mrABB)) (preFwd (triReidxSquare tp fibABB p13ABB fibR acbAb (MkSetFunExtEq (\_ (MkTriCompRel MkFibABBRel MkProj13Rel) -> MkTriCompRel MkFibRRel MkAcbToAbRel) (\_ (MkTriCompRel MkFibRRel MkAcbToAbRel) -> MkTriCompRel MkFibABBRel MkProj13Rel)) rAB13 rFAB13 rFAb rRFAb2)))
                                                                                                        toRPCa2 = hpTrans hpFib toLMFP (hpTrans hpFib (trReidxMono tp fibL rLMFP rLPCa (triMeetR tp mrFP)) (preFwd (triReidxSquare tp fibL acbCa fibR acbCa (MkSetFunExtEq (\_ (MkTriCompRel MkFibLRel MkAcbToCaRel) -> MkTriCompRel MkFibRRel MkAcbToCaRel) (\_ (MkTriCompRel MkFibRRel MkAcbToCaRel) -> MkTriCompRel MkFibLRel MkAcbToCaRel)) rPCa rLPCa rPCa rRPCa2)))
                                                                                                        toRMFP = hpTrans hpFib (triMeetIntro tp mrFP2 toRFAb2 toRPCa2) (preBwd (triReidxMeetEq tp fibR mrFP rRFAb2 rRPCa2 rRMFP mrFP2))
                                                                                                        toRImp = hpTrans hpFib (triImpIntro tp irRFib mrPiEv toRMFP) (preBwd (triReidxImpEq tp fibR irFib rREv rRMFP rRImp irRFib))
                                                                                                     in hpTrans hpBP2 (trForallAdjBwd tp p23Fib aRFib rPiF toRImp) (preBwd (trBCForall tp pbFib rRImp aRFib aFib rSF2))
                                -- 2. eqPi |- snd*(secSgl)
                                toSS2 =
                                    case (trReidxTot tp @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(FstRel (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @secSglS fstSS, trReidxTot tp @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(SndRel (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @secSglS sndSS) of
                                        (MkSomeTriposPred @sSgl1 rSSgl1, MkSomeTriposPred @sSgl2 rSSgl2) ->
                                            case (hpMeet hpSS (allOk @eqPow) (allOk @sSgl1), trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PPSndRel b (TPred prop (TriPair a c))) @sSgl1 ppS, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PPSndRel b (TPred prop (TriPair a c))) @sSgl2 ppS) of
                                                (MkSomeMeet @mPowSgl _ mrPowSgl _, MkSomeTriposPred @ppSgl1 rPPSgl1, MkSomeTriposPred rPPSgl2) ->
                                                    case (trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PPSndRel b (TPred prop (TriPair a c))) @mPowSgl ppS, hpMeet hpBP2 (allOk @eBP2) (allOk @ppSgl1), trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglRRel a c (TPred prop (TriPair a c))) @sglImp sglR, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q4Rel a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @mPowSgl q4SS, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglRRel a c (TPred prop (TriPair a c))) @mEv12 sglR, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglRRel a c (TPred prop (TriPair a c))) @eqC23 sglR) of
                                                        (MkSomeTriposPred rPPMS, MkSomeMeet _ mrPP _, MkSomeTriposPred @rqImp rRQImp, MkSomeTriposPred @qmPS rQMPS, MkSomeTriposPred @rqM rRQM, MkSomeTriposPred @rqEq rRQEq) ->
                                                            case (trForallTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q4Rel a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @rqImp q4SS, hpImp hpSglQ (allOk @rqM) (allOk @rqEq), hpMeet hpSglQ (allOk @qmPS) (allOk @rqM), trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglRRel a c (TPred prop (TriPair a c))) @ev1 sglR, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglRRel a c (TPred prop (TriPair a c))) @ev2 sglR, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglLRel a c (TPred prop (TriPair a c))) @sglImp sglL, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglLRel a c (TPred prop (TriPair a c))) @mEv12 sglL, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglLRel a c (TPred prop (TriPair a c))) @ev1 sglL, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglLRel a c (TPred prop (TriPair a c))) @ev2 sglL, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglLRel a c (TPred prop (TriPair a c))) @eqC23 sglL) of
                                                                (MkSomeTriposPred aRSgl, MkSomeImp _ irRSgl, MkSomeMeet _ mrQM _, MkSomeTriposPred @re1 rRE1, MkSomeTriposPred @re2 rRE2, MkSomeTriposPred rLQImp, MkSomeTriposPred @lqM rLQM, MkSomeTriposPred @le1 rLE1, MkSomeTriposPred @le2 rLE2, MkSomeTriposPred @lqEq rLQEq) ->
                                                                    case (hpMeet hpSglQ (allOk @re1) (allOk @re2), hpMeet hpSglQ (allOk @le1) (allOk @le2), hpImp hpSglQ (allOk @lqM) (allOk @lqEq), trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Sgl1SSRel a c (TPred prop (TriPair a c))) @pIff sgl1SS, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Sgl1SSRel a c (TPred prop (TriPair a c))) @pe12 sgl1SS, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Sgl1SSRel a c (TPred prop (TriPair a c))) @pe13 sgl1SS, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Sgl2SSRel a c (TPred prop (TriPair a c))) @pIff sgl2SS, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Sgl2SSRel a c (TPred prop (TriPair a c))) @pe12 sgl2SS, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Sgl2SSRel a c (TPred prop (TriPair a c))) @pe13 sgl2SS) of
                                                                        (MkSomeMeet _ mrRE _, MkSomeMeet _ mrLE _, MkSomeImp _ irLQ, MkSomeTriposPred rQ1Iff, MkSomeTriposPred @q1a rQ1a, MkSomeTriposPred @q1b rQ1b, MkSomeTriposPred rQ2Iff, MkSomeTriposPred @q2a rQ2a, MkSomeTriposPred @q2b rQ2b) ->
                                                                            case (triIffTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @q1a @q1b, triIffTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @q2a @q2b, trReidxTot tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @allIff p23ACSS, trReidxTot tp @(TriQuad a c c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(Q4Rel a c c (TPred prop (TriPair a c))) @secSglS q4S, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q4Rel a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @allIff q4SS, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q4Rel a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @sSgl1 q4SS) of
                                                                                (MkSome3 iffQ1, MkSome3 iffQ2, MkSomeTriposPred @p23AI rP23AI, MkSomeTriposPred @q4Sgl rQ4Sgl, MkSomeTriposPred rQ4AI, MkSomeTriposPred rQ4S1) ->
                                                                                    case (trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Sgl1SSRel a c (TPred prop (TriPair a c))) @p23AI sgl1SS, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Sgl2SSRel a c (TPred prop (TriPair a c))) @p23AI sgl2SS, trReidxTot tp @(TriQuad a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) okA okC okC (PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(SglLRel a c (TPred prop (TriPair a c))) @q4Sgl sglL) of
                                                                                        (MkSomeTriposPred rS1AI, MkSomeTriposPred rS2AI, MkSomeTriposPred rSLQ4) ->
                                                                                            let toAI = hpTrans hpSglQ (triMeetL tp mrQM) (trReidxMono tp q4SS rQMPS rQ4AI (hpTrans hpSS (triMeetL tp mrPowSgl) (triMeetR tp mrEqPow)))
                                                                                                toIff1 = hpTrans hpSglQ toAI (hpTrans hpSglQ (preFwd (triReidxCompExt tp sgl1SS p23ACSS q4SS (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQ4Rel -> MkTriCompRel MkSgl1SSRel MkProj23Rel) (\_ (MkTriCompRel MkSgl1SSRel MkProj23Rel) -> MkQ4Rel)) rP23AI rS1AI rQ4AI)) (hpTrans hpSglQ (trReidxMono tp sgl1SS rS1AI rQ1Iff (trForallAdjFwd tp p23ACSS aAllIff rP23AI (hpRefl hpSS (allOk @allIff)))) (preFwd (triIffReidx tp sgl1SS iffP rQ1a rQ1b rQ1Iff iffQ1))))
                                                                                                toIff2 = hpTrans hpSglQ toAI (hpTrans hpSglQ (preFwd (triReidxCompExt tp sgl2SS p23ACSS q4SS (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQ4Rel -> MkTriCompRel MkSgl2SSRel MkProj23Rel) (\_ (MkTriCompRel MkSgl2SSRel MkProj23Rel) -> MkQ4Rel)) rP23AI rS2AI rQ4AI)) (hpTrans hpSglQ (trReidxMono tp sgl2SS rS2AI rQ2Iff (trForallAdjFwd tp p23ACSS aAllIff rP23AI (hpRefl hpSS (allOk @allIff)))) (preFwd (triIffReidx tp sgl2SS iffP rQ2a rQ2b rQ2Iff iffQ2))))
                                                                                                spRE = hpTrans hpSglQ (triMeetR tp mrQM) (preFwd (triReidxMeetEq tp sglR mrEv12 rRE1 rRE2 rRQM mrRE))
                                                                                                toLE1 = hpTrans hpSglQ (triIffElimR tp iffQ1 toIff1 (hpTrans hpSglQ spRE (hpTrans hpSglQ (triMeetL tp mrRE) (preFwd (triReidxSquare tp sglR (qAc1SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))) sgl1SS p13ACSS (MkSetFunExtEq (\_ (MkTriCompRel MkSglRRel MkQAc1SRel) -> MkTriCompRel MkSgl1SSRel MkProj13Rel) (\_ (MkTriCompRel MkSgl1SSRel MkProj13Rel) -> MkTriCompRel MkSglRRel MkQAc1SRel)) rEv1 rRE1 rPE13 rQ1b))))) (preFwd (triReidxSquare tp sgl1SS p12ACSS sglL (qAc1SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))) (MkSetFunExtEq (\_ (MkTriCompRel MkSgl1SSRel MkProj12Rel) -> MkTriCompRel MkSglLRel MkQAc1SRel) (\_ (MkTriCompRel MkSglLRel MkQAc1SRel) -> MkTriCompRel MkSgl1SSRel MkProj12Rel)) rPE12 rQ1a rEv1 rLE1))
                                                                                                toLE2 = hpTrans hpSglQ (triIffElimR tp iffQ2 toIff2 (hpTrans hpSglQ spRE (hpTrans hpSglQ (triMeetR tp mrRE) (preFwd (triReidxSquare tp sglR (qAc2SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))) sgl2SS p13ACSS (MkSetFunExtEq (\_ (MkTriCompRel MkSglRRel MkQAc2SRel) -> MkTriCompRel MkSgl2SSRel MkProj13Rel) (\_ (MkTriCompRel MkSgl2SSRel MkProj13Rel) -> MkTriCompRel MkSglRRel MkQAc2SRel)) rEv2 rRE2 rPE13 rQ2b))))) (preFwd (triReidxSquare tp sgl2SS p12ACSS sglL (qAc2SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))) (MkSetFunExtEq (\_ (MkTriCompRel MkSgl2SSRel MkProj12Rel) -> MkTriCompRel MkSglLRel MkQAc2SRel) (\_ (MkTriCompRel MkSglLRel MkQAc2SRel) -> MkTriCompRel MkSgl2SSRel MkProj12Rel)) rPE12 rQ2a rEv2 rLE2))
                                                                                                toLQM = hpTrans hpSglQ (triMeetIntro tp mrLE toLE1 toLE2) (preBwd (triReidxMeetEq tp sglL mrEv12 rLE1 rLE2 rLQM mrLE))
                                                                                                toLQImp = hpTrans hpSglQ (triMeetL tp mrQM) (hpTrans hpSglQ (trReidxMono tp q4SS rQMPS rQ4S1 (triMeetR tp mrPowSgl)) (hpTrans hpSglQ (preFwd (triReidxSquare tp q4SS fstSS sglL q4S (MkSetFunExtEq (\_ (MkTriCompRel MkQ4Rel MkFstRel) -> MkTriCompRel MkSglLRel MkQ4Rel) (\_ (MkTriCompRel MkSglLRel MkQ4Rel) -> MkTriCompRel MkQ4Rel MkFstRel)) rSSgl1 rQ4S1 rQ4Sgl rSLQ4)) (hpTrans hpSglQ (trReidxMono tp sglL rSLQ4 rLQImp (trForallAdjFwd tp q4S aSgl rQ4Sgl (hpRefl (trFiber tp @(TPred prop (TriPair a c)) @(AllOk (TPred prop (TriPair a c)))) (allOk @secSglS)))) (preFwd (triReidxImpEq tp sglL irSgl rLQM rLQEq rLQImp irLQ)))))
                                                                                                toRQEq = hpTrans hpSglQ (triImpElim tp irLQ toLQImp toLQM) (preFwd (triReidxSquare tp sglL (q23SetFun @a @c @c @(TPred prop (TriPair a c)) @okA @okC @okC @(AllOk (TPred prop (TriPair a c)))) sglR (q23SetFun @a @c @c @(TPred prop (TriPair a c)) @okA @okC @okC @(AllOk (TPred prop (TriPair a c)))) (MkSetFunExtEq (\_ (MkTriCompRel MkSglLRel MkQ23Rel) -> MkTriCompRel MkSglRRel MkQ23Rel) (\_ (MkTriCompRel MkSglRRel MkQ23Rel) -> MkTriCompRel MkSglLRel MkQ23Rel)) rEqC23 rLQEq rEqC23 rRQEq))
                                                                                                sglOnSS = hpTrans hpSS (trForallAdjBwd tp q4SS aRSgl rQMPS (hpTrans hpSglQ (triImpIntro tp irRSgl mrQM toRQEq) (preBwd (triReidxImpEq tp sglR irSgl rRQM rRQEq rRQImp irRSgl)))) (preBwd (trBCForall tp pbSgl rRQImp aRSgl aSgl rSSgl2))
                                                                                                toPPSgl1 = hpTrans hpBP2 piToSS1 (preFwd (triReidxSquare tp fstBP2 sndBS ppS fstSS (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkFstRel MkSndRel) -> MkTriCompRel MkPPSndRel MkFstRel) (\_ (MkTriCompRel MkPPSndRel MkFstRel) -> MkTriCompRel MkFstRel MkSndRel)) rSecSgl rSS1 rSSgl1 rPPSgl1))
                                                                                             in hpTrans hpBP2 (hpTrans hpBP2 (triMeetIntro tp mrPP piToEqPow toPPSgl1) (preBwd (triReidxMeetEq tp ppS mrPowSgl rBP2 rPPSgl1 rPPMS mrPP))) (hpTrans hpBP2 (trReidxMono tp ppS rPPMS rPPSgl2 sglOnSS) (preFwd (triReidxSquare tp ppS sndSS sndBP2 sndBS (MkSetFunExtEq (\_ (MkTriCompRel MkPPSndRel MkSndRel) -> MkTriCompRel MkSndRel MkSndRel) (\(MkPairOk (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkSndRel MkSndRel) -> MkTriCompRel MkPPSndRel MkSndRel)) rSSgl2 rPPSgl2 rSecSgl rSS2)))
                                -- 3. eqPi |- snd*(secTot)
                                toST2 =
                                    case (trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(TotRRel a b (TPred prop (TriPair a c))) @totImp totR, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @eqPi p23Tot, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(TotRRel a b (TPred prop (TriPair a c))) @f12 totR, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(TotRRel a b (TPred prop (TriPair a c))) @ex13 totR, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(TotLRel a b (TPred prop (TriPair a c))) @totImp totL, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(TotLRel a b (TPred prop (TriPair a c))) @f12 totL, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(TotLRel a b (TPred prop (TriPair a c))) @ex13 totL) of
                                        (MkSomeTriposPred @rtImp rRTImp, MkSomeTriposPred @piT rPiT, MkSomeTriposPred @rtF rRTF, MkSomeTriposPred @rtEx rRTEx, MkSomeTriposPred rLTImp, MkSomeTriposPred @ltF rLTF, MkSomeTriposPred @ltEx rLTEx) ->
                                            case (trForallTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @rtImp p23Tot, hpImp hpTot (allOk @rtF) (allOk @rtEx), hpImp hpTot (allOk @ltF) (allOk @ltEx), hpMeet hpTot (allOk @piT) (allOk @rtF), trReidxTot tp @(TriPair b b) @(TriPair b b) @(PairOk b b okB okB) @(PairOk b b okB okB) @(SwapRel b b) @eqB swBB, trReidxTot tp @(TriTriple a b b) @(TriPair a b) @(TripleOk a b b okA okB okB) @(PairOk a b okA okB) @(Proj12Rel a b b) @relF p12ABB, trReidxTot tp @(TriTriple a b b) @(TriPair b b) @(TripleOk a b b okA okB okB) @(PairOk b b okB okB) @(Proj23Rel a b b) @eqB p23ABB, trReidxTot tp @(TriTriple a b b) @(TriPair a b) @(TripleOk a b b okA okB okB) @(PairOk a b okA okB) @(Proj13Rel a b b) @relF p13ABB) of
                                                (MkSomeTriposPred aRTot, MkSomeImp _ irRTot, MkSomeImp _ irLTot, MkSomeMeet _ mrPiF _, MkSomeTriposPred @swB rSwB, MkSomeTriposPred @ab12 rAB12, MkSomeTriposPred @bb23 rBB23, MkSomeTriposPred @ab13 rAB13) ->
                                                    case (hpMeet hpABB (allOk @ab12) (allOk @bb23), trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair b b) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b b okB okB) @(PPFstRel b (TPred prop (TriPair a c))) @swB ppB, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair b b) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b b okB okB) @(PPFstSwapRel b (TPred prop (TriPair a c))) @eqB ppBSw, trReidxTot tp @(TriTriple a b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel a b (TPred prop (TriPair a c))) @secTot p23ABS) of
                                                        (MkSomeMeet @mABB _ mrABB _, MkSomeTriposPred rPPSwB, MkSomeTriposPred @ppBSwE rPPBSwE, MkSomeTriposPred @p23ST rP23ST) ->
                                                            case (trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @ppBSwE p23Tot, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b b) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b b okA okB okB) @(TotABBRel a b (TPred prop (TriPair a c))) @ab12 totABB, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b b) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b b okA okB okB) @(TotABBRel a b (TPred prop (TriPair a c))) @bb23 totABB, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b b) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b b okA okB okB) @(TotABBRel a b (TPred prop (TriPair a c))) @ab13 totABB, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b b) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b b okA okB okB) @(TotABBRel a b (TPred prop (TriPair a c))) @mABB totABB, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(TotLRel a b (TPred prop (TriPair a c))) @p23ST totL, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @st1 p23Tot) of
                                                                (MkSomeTriposPred rP23SwB, MkSomeTriposPred @tab12 rTAB12, MkSomeTriposPred @tbb23 rTBB23, MkSomeTriposPred rTAB13, MkSomeTriposPred rTMABB, MkSomeTriposPred rTLST, MkSomeTriposPred rP23ST1) ->
                                                                    case (hpMeet hpTot (allOk @tab12) (allOk @tbb23), trReidxTot tp @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair a (TPred prop (TriPair a c))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) @(Proj12Rel a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @exC p12ASS, trReidxTot tp @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair a (TPred prop (TriPair a c))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @exC p13ASS, trReidxTot tp @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @allIff p23ASS) of
                                                                        (MkSomeMeet _ mrTABB _, MkSomeTriposPred @assEx1 rASSEx1, MkSomeTriposPred @assEx2 rASSEx2, MkSomeTriposPred @assAI rASSAI) ->
                                                                            case (hpMeet hpASS (allOk @assAI) (allOk @assEx1), trExistsTot tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(AcSStoASSRel a c (TPred prop (TriPair a c))) @pe12 acSStoASS, trReidxTot tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(AcSStoASSRel a c (TPred prop (TriPair a c))) @assAI acSStoASS, trReidxTot tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(AcSStoASSRel a c (TPred prop (TriPair a c))) @assEx2 acSStoASS, trReidxTot tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @allIff p23ACSS, trReidxTot tp @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(TriPair a (TPred prop (TriPair a c))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) @(AcSFstRel a c (TPred prop (TriPair a c))) @exC acSFst) of
                                                                                (MkSomeMeet @mAIEx _ mrAIEx _, MkSomeTriposPred @exPE12 ePE12, MkSomeTriposPred @acAI rAcAI, MkSomeTriposPred rAcEx2, MkSomeTriposPred rP23AI, MkSomeTriposPred @acExC rAcExC) ->
                                                                                    case (hpMeet hpASS (allOk @assAI) (allOk @exPE12), hpMeet hpACSS (allOk @acAI) (allOk @pe12), trReidxTot tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @acExC p13ACSS) of
                                                                                        (MkSomeMeet _ mrAIEx' _, MkSomeMeet @mAcAI _ mrAcAI _, MkSomeTriposPred rP13AcEx) ->
                                                                                            case (trExistsTot tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(AcSStoASSRel a c (TPred prop (TriPair a c))) @mAcAI acSStoASS, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PPSndRel b (TPred prop (TriPair a c))) @allIff ppS) of
                                                                                                (MkSomeTriposPred eMAcAI, MkSomeTriposPred @ppAI rPPAI) ->
                                                                                                    case (trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @ppAI p23Tot, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TotASSRel a b (TPred prop (TriPair a c))) @assAI totASS, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TotASSRel a b (TPred prop (TriPair a c))) @assEx1 totASS, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TotASSRel a b (TPred prop (TriPair a c))) @assEx2 totASS, trReidxTot tp @(TriTriple a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk a (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) okA (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TotASSRel a b (TPred prop (TriPair a c))) @mAIEx totASS) of
                                                                                                        (MkSomeTriposPred rP23AI2, MkSomeTriposPred @tAI rTAI, MkSomeTriposPred @tEx1 rTEx1, MkSomeTriposPred rTEx2, MkSomeTriposPred rTMAI) ->
                                                                                                            case hpMeet hpTot (allOk @tAI) (allOk @tEx1) of
                                                                                                                MkSomeMeet _ mrTMAI _ ->
                                                                                                                    let exTransfer =
                                                                                                                            let bc = trBCExists tp pbExC rPE12 ePE12 eExC rASSEx1
                                                                                                                                toFrob = hpTrans hpASS (triMeetIntro tp mrAIEx' (triMeetL tp mrAIEx) (hpTrans hpASS (triMeetR tp mrAIEx) (preBwd bc))) (preBwd (triposFrobenius tp acSStoASS rAcAI (hpMeetSpec hpACSS mrAcAI) eMAcAI ePE12 (hpMeetSpec hpASS mrAIEx')))
                                                                                                                                toIff = hpTrans hpACSS (triMeetL tp mrAcAI) (hpTrans hpACSS (preBwd (triReidxCompExt tp acSStoASS p23ASS p23ACSS (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkAcSStoASSRel MkProj23Rel) (\_ (MkTriCompRel MkAcSStoASSRel MkProj23Rel) -> MkProj23Rel)) rASSAI rAcAI rP23AI)) (trForallAdjFwd tp p23ACSS aAllIff rP23AI (hpRefl hpSS (allOk @allIff))))
                                                                                                                                stepAC = hpTrans hpACSS (triIffElimL tp iffP toIff (triMeetR tp mrAcAI)) (hpTrans hpACSS (trReidxMono tp p13ACSS rPE13 rP13AcEx (trExistsAdjFwd tp acSFst eExC rAcExC (hpRefl (trFiber tp @(TriPair a (TPred prop (TriPair a c))) @(PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))))) (allOk @exC)))) (preFwd (triReidxSquare tp p13ACSS acSFst acSStoASS p13ASS (MkSetFunExtEq (\_ (MkTriCompRel MkProj13Rel MkAcSFstRel) -> MkTriCompRel MkAcSStoASSRel MkProj13Rel) (\_ (MkTriCompRel MkAcSStoASSRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkAcSFstRel)) rAcExC rP13AcEx rASSEx2 rAcEx2)))
                                                                                                                             in hpTrans hpASS toFrob (trExistsAdjBwd tp acSStoASS eMAcAI rAcEx2 stepAC)
                                                                                                                        toTAB12 = hpTrans hpTot (triMeetR tp mrPiF) (preFwd (triReidxSquare tp totR p12ABS totABB p12ABB (MkSetFunExtEq (\_ (MkTriCompRel MkTotRRel MkProj12Rel) -> MkTriCompRel MkTotABBRel MkProj12Rel) (\_ (MkTriCompRel MkTotABBRel MkProj12Rel) -> MkTriCompRel MkTotRRel MkProj12Rel)) rF12 rRTF rAB12 rTAB12))
                                                                                                                        toPPBSwE = hpTrans hpBP2 (hpTrans hpBP2 piToEqB (trReidxMono tp ppB rBP1 rPPSwB (toSym objB rSwB))) (preBwd (triReidxCompExt tp ppB swBB ppBSw (MkSetFunExtEq (\_ MkPPFstSwapRel -> MkTriCompRel MkPPFstRel MkSwapRel) (\_ (MkTriCompRel MkPPFstRel MkSwapRel) -> MkPPFstSwapRel)) rSwB rPPSwB rPPBSwE))
                                                                                                                        toTBB23 = hpTrans hpTot (triMeetL tp mrPiF) (hpTrans hpTot (trReidxMono tp p23Tot rPiT rP23SwB toPPBSwE) (preFwd (triReidxSquare tp p23Tot ppBSw totABB p23ABB (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkPPFstSwapRel) -> MkTriCompRel MkTotABBRel MkProj23Rel) (\_ (MkTriCompRel MkTotABBRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPFstSwapRel)) rPPBSwE rP23SwB rBB23 rTBB23)))
                                                                                                                        toLTF = hpTrans hpTot (hpTrans hpTot (triMeetIntro tp mrTABB toTAB12 toTBB23) (preBwd (triReidxMeetEq tp totABB mrABB rTAB12 rTBB23 rTMABB mrTABB))) (hpTrans hpTot (trReidxMono tp totABB rTMABB rTAB13 (tmExtR morF rAB12 rBB23 rAB13 mrABB)) (preFwd (triReidxSquare tp totABB p13ABB totL p12ABS (MkSetFunExtEq (\_ (MkTriCompRel MkTotABBRel MkProj13Rel) -> MkTriCompRel MkTotLRel MkProj12Rel) (\_ (MkTriCompRel MkTotLRel MkProj12Rel) -> MkTriCompRel MkTotABBRel MkProj13Rel)) rAB13 rTAB13 rF12 rLTF)))
                                                                                                                        toLTImp = hpTrans hpTot (triMeetL tp mrPiF) (hpTrans hpTot (trReidxMono tp p23Tot rPiT rP23ST1 piToST1) (hpTrans hpTot (preFwd (triReidxSquare tp p23Tot fstBP2 totL p23ABS (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkFstRel) -> MkTriCompRel MkTotLRel MkProj23Rel) (\_ (MkTriCompRel MkTotLRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkFstRel)) rST1 rP23ST1 rP23ST rTLST)) (hpTrans hpTot (trReidxMono tp totL rTLST rLTImp (trForallAdjFwd tp p23ABS aTot rP23ST (hpRefl (trFiber tp @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (allOk @secTot)))) (preFwd (triReidxImpEq tp totL irTot rLTF rLTEx rLTImp irLTot)))))
                                                                                                                        toTAI = hpTrans hpTot (triMeetL tp mrPiF) (hpTrans hpTot (trReidxMono tp p23Tot rPiT rP23AI2 (hpTrans hpBP2 piToEqPow (trReidxMono tp ppS rBP2 rPPAI (triMeetR tp mrEqPow)))) (preFwd (triReidxSquare tp p23Tot ppS totASS p23ASS (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkPPSndRel) -> MkTriCompRel MkTotASSRel MkProj23Rel) (\_ (MkTriCompRel MkTotASSRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPPSndRel)) rPPAI rP23AI2 rASSAI rTAI)))
                                                                                                                        toTEx1 = hpTrans hpTot (triImpElim tp irLTot toLTImp toLTF) (preFwd (triReidxSquare tp totL p13ABS totASS p12ASS (MkSetFunExtEq (\_ (MkTriCompRel MkTotLRel MkProj13Rel) -> MkTriCompRel MkTotASSRel MkProj12Rel) (\_ (MkTriCompRel MkTotASSRel MkProj12Rel) -> MkTriCompRel MkTotLRel MkProj13Rel)) rEx13 rLTEx rASSEx1 rTEx1))
                                                                                                                        toRTEx = hpTrans hpTot (hpTrans hpTot (triMeetIntro tp mrTMAI toTAI toTEx1) (preBwd (triReidxMeetEq tp totASS mrAIEx rTAI rTEx1 rTMAI mrTMAI))) (hpTrans hpTot (trReidxMono tp totASS rTMAI rTEx2 exTransfer) (preFwd (triReidxSquare tp totASS p13ASS totR p13ABS (MkSetFunExtEq (\_ (MkTriCompRel MkTotASSRel MkProj13Rel) -> MkTriCompRel MkTotRRel MkProj13Rel) (\_ (MkTriCompRel MkTotRRel MkProj13Rel) -> MkTriCompRel MkTotASSRel MkProj13Rel)) rASSEx2 rTEx2 rEx13 rRTEx)))
                                                                                                                        toRTImp = hpTrans hpTot (triImpIntro tp irRTot mrPiF toRTEx) (preBwd (triReidxImpEq tp totR irTot rRTF rRTEx rRTImp irRTot))
                                                                                                                     in hpTrans hpBP2 (trForallAdjBwd tp p23Tot aRTot rPiT toRTImp) (preBwd (trBCForall tp pbTot rRTImp aRTot aTot rST2))
                                toFS2 = hpTrans hpBP2 (triMeetIntro tp mrFS2 toSF2 toSS2) (preBwd (triReidxMeetEq tp sndBP2 mrFibSgl rSF2 rSS2 rFS2 mrFS2))
                             in hpTrans hpBP2 (triMeetIntro tp mrSec2 toFS2 toST2) (preBwd (triReidxMeetEq tp sndBP2 mrIsSec rFS2 rST2 rIsSec2 mrSec2))

-- | Sub-PER inclusion @incl : Pi_f(p) -> B x P(A x C)@.
triPiInclMor ::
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
        {eAC1 :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {eAC2 :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {eqAC :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {eqXX :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {strictImp :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {strictP :: TPred prop (TPred prop (TriPair a c))}
        {eq12 :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {ev13P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {ev23P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {mEqEv :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {extImp :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {extP :: TPred prop (TPred prop (TriPair a c))}
        {domP :: TPred prop (TPred prop (TriPair a c))}
        {pe12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pe13 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pImp12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pImp21 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pIff :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {allIff :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom1 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom2 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom12 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {eqPow :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {eBP1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eBP2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eqBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {fAb :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {pCa :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {mFP :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {ev13 :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {fibImp :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {secFib :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {ev1 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {ev2 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {mEv12 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {eqC23 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {sglImp :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {secSglS :: TPred prop (TPred prop (TriPair a c))}
        {secSgl :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {exC :: TPred prop (TriPair a (TPred prop (TriPair a c)))}
        {f12 :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {ex13 :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {totImp :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {secTot :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {mFibSgl :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {isSec :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {isSec1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eqPi :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
    TriMor prop ent meetR reidxR exR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP eqPi
triPiInclMor tp morF morP prodAC powSp prodBP secSp subSp =
    let objBP = triProdObj tp (tmCod morF) (triPowObj tp powSp) prodBP
        objPi = triPiObj tp morF morP prodAC powSp prodBP secSp subSp
     in triSubInclMor tp objBP subSp objPi

-- | The sub-PER inclusion @incl : Pi_f(p) -> B x P(A x C)@ is a monomorphism.
triPiInclIsMono ::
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
        {eAC1 :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {eAC2 :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {eqAC :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {eqXX :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {strictImp :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {strictP :: TPred prop (TPred prop (TriPair a c))}
        {eq12 :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {ev13P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {ev23P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {mEqEv :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {extImp :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {extP :: TPred prop (TPred prop (TriPair a c))}
        {domP :: TPred prop (TPred prop (TriPair a c))}
        {pe12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pe13 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pImp12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pImp21 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pIff :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {allIff :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom1 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom2 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom12 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {eqPow :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {eBP1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eBP2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eqBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {fAb :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {pCa :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {mFP :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {ev13 :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {fibImp :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {secFib :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {ev1 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {ev2 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {mEv12 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {eqC23 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {sglImp :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {secSglS :: TPred prop (TPred prop (TriPair a c))}
        {secSgl :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {exC :: TPred prop (TriPair a (TPred prop (TriPair a c)))}
        {f12 :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {ex13 :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {totImp :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {secTot :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {mFibSgl :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {isSec :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {isSec1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eqPi :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
    TriIsMono prop ent meetR reidxR exR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP eqPi
triPiInclIsMono tp morF morP prodAC powSp prodBP secSp subSp =
    let objBP = triProdObj tp (tmCod morF) (triPowObj tp powSp) prodBP
        objPi = triPiObj tp morF morP prodAC powSp prodBP secSp subSp
     in triSubInclIsMono tp objBP subSp objPi

-- | Slice projection @pi : Pi_f(p) -> B@ defined as @fst . incl@.
triPiProjMor ::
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
        {eAC1 :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {eAC2 :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {eqAC :: TPred prop (TriPair (TriPair a c) (TriPair a c))}
        {evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {eqXX :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {strictImp :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {strictP :: TPred prop (TPred prop (TriPair a c))}
        {eq12 :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {ev13P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {ev23P :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {mEqEv :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {extImp :: TPred prop (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)))}
        {extP :: TPred prop (TPred prop (TriPair a c))}
        {domP :: TPred prop (TPred prop (TriPair a c))}
        {pe12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pe13 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pImp12 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pImp21 :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {pIff :: TPred prop (TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {allIff :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom1 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom2 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {dom12 :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {eqPow :: TPred prop (TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))}
        {eBP1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eBP2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eqBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {fb1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {fb2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {fstBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {fAb :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {pCa :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {mFP :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {ev13 :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {fibImp :: TPred prop (TriTriple (TriPair a c) b (TPred prop (TriPair a c)))}
        {secFib :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {ev1 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {ev2 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {mEv12 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {eqC23 :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {sglImp :: TPred prop (TriQuad a c c (TPred prop (TriPair a c)))}
        {secSglS :: TPred prop (TPred prop (TriPair a c))}
        {secSgl :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {exC :: TPred prop (TriPair a (TPred prop (TriPair a c)))}
        {f12 :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {ex13 :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {totImp :: TPred prop (TriTriple a b (TPred prop (TriPair a c)))}
        {secTot :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {mFibSgl :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {isSec :: TPred prop (TriPair b (TPred prop (TriPair a c)))}
        {isSec1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {eqPi :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))))}
        {pr12 :: TPred prop (TriTriple (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) b)}
        {pr23 :: TPred prop (TriTriple (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) b)}
        {prm :: TPred prop (TriTriple (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) b)}
        {relPiProj :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriFstSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow fb1 fb2 fstBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
    TriCompSpec prop meetR reidxR exR (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB eqPi fstBP pr12 pr23 prm relPiProj ->
    TriMor prop ent meetR reidxR exR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi b okB eqB relPiProj
triPiProjMor tp morF morP prodAC powSp prodBP fstSp secSp subSp spProj =
    let fstM = triFstMor tp (tmCod morF) (triPowObj tp powSp) prodBP fstSp
        inclM = triPiInclMor tp morF morP prodAC powSp prodBP secSp subSp
     in compTriMor tp fstM inclM spProj
