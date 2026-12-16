{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Dependent product transposes and round-trip proofs in @Set[P]@.
-}
module Data.Category.Tripos.LCCC.Product.Transpose.Dependent (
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
) where

import Data.Category.Tripos.Dependent
import Data.Category.Tripos.LCCC.Product.Dependent
import Data.Category.Tripos.LCCC.Slice.Dependent
import Data.Category.Tripos.LCCC.Subobject.Dependent
import Data.Category.Tripos.Topos.Dependent
import Data.Kind (Type)
import Data.Tuple (Tuple2)
import Data.Type.Equality.Dependent ((:~:) (Refl))

-- ---------------------------------------------------------------------------
-- 5. Dependent product adjunction f* -| Pi_f, exponentials, and TriposLCCC
-- ---------------------------------------------------------------------------

-- Internal projections for f* -| Pi_f (plain Type parameters for strict positivity).
data AwCToAaRel (a :: Type) (w :: Type) (c :: Type) (p :: TriPair (TriPair a w) c) (q :: TriPair a a) where
    MkAwCToAaRel :: forall {a :: Type} {w :: Type} {c :: Type} {u :: a} {v :: w} {z :: c}. AwCToAaRel a w c (MkTriPair (MkTriPair u v) z) (MkTriPair u u)

data AcwToAwDiagRel (a :: Type) (c :: Type) (w :: Type) (p :: TriPair (TriPair a c) w) (q :: TriPair (TriPair a w) (TriPair a w)) where
    MkAcwToAwDiagRel :: forall {a :: Type} {c :: Type} {w :: Type} {u :: a} {v :: c} {z :: w}. AcwToAwDiagRel a c w (MkTriPair (MkTriPair u v) z) (MkTriPair (MkTriPair u z) (MkTriPair u z))

data AcAcWToAw1Aw2CRel (a :: Type) (c :: Type) (w :: Type) (t :: TriTriple (TriPair a c) (TriPair a c) w) (q :: TriTriple (TriPair a w) (TriPair a w) c) where
    MkAcAcWToAw1Aw2CRel :: forall {a :: Type} {c :: Type} {w :: Type} {a1 :: a} {c1 :: c} {a2 :: a} {c2 :: c} {z :: w}. AcAcWToAw1Aw2CRel a c w (MkTriTriple (MkTriPair a1 c1) (MkTriPair a2 c2) z) (MkTriTriple (MkTriPair a1 z) (MkTriPair a2 z) c1)

data AcAcWToAw2C1C2Rel (a :: Type) (c :: Type) (w :: Type) (t :: TriTriple (TriPair a c) (TriPair a c) w) (q :: TriTriple (TriPair a w) c c) where
    MkAcAcWToAw2C1C2Rel :: forall {a :: Type} {c :: Type} {w :: Type} {a1 :: a} {c1 :: c} {a2 :: a} {c2 :: c} {z :: w}. AcAcWToAw2C1C2Rel a c w (MkTriTriple (MkTriPair a1 c1) (MkTriPair a2 c2) z) (MkTriTriple (MkTriPair a2 z) c1 c2)

data AcAcWToAw1Aw2Rel (a :: Type) (c :: Type) (w :: Type) (t :: TriTriple (TriPair a c) (TriPair a c) w) (q :: TriPair (TriPair a w) (TriPair a w)) where
    MkAcAcWToAw1Aw2Rel :: forall {a :: Type} {c :: Type} {w :: Type} {a1 :: a} {c1 :: c} {a2 :: a} {c2 :: c} {z :: w}. AcAcWToAw1Aw2Rel a c w (MkTriTriple (MkTriPair a1 c1) (MkTriPair a2 c2) z) (MkTriPair (MkTriPair a1 z) (MkTriPair a2 z))

data AcAcWToAw1DiagRel (a :: Type) (c :: Type) (w :: Type) (t :: TriTriple (TriPair a c) (TriPair a c) w) (q :: TriPair (TriPair a w) (TriPair a w)) where
    MkAcAcWToAw1DiagRel :: forall {a :: Type} {c :: Type} {w :: Type} {a1 :: a} {c1 :: c} {a2 :: a} {c2 :: c} {z :: w}. AcAcWToAw1DiagRel a c w (MkTriTriple (MkTriPair a1 c1) (MkTriPair a2 c2) z) (MkTriPair (MkTriPair a1 z) (MkTriPair a1 z))

data AcWWToAw1Aw2CRel (a :: Type) (c :: Type) (w :: Type) (t :: TriTriple (TriPair a c) w w) (q :: TriTriple (TriPair a w) (TriPair a w) c) where
    MkAcWWToAw1Aw2CRel :: forall {a :: Type} {c :: Type} {w :: Type} {u :: a} {v :: c} {w1 :: w} {w2 :: w}. AcWWToAw1Aw2CRel a c w (MkTriTriple (MkTriPair u v) w1 w2) (MkTriTriple (MkTriPair u w1) (MkTriPair u w2) v)

data AcWWToAw1DiagRel (a :: Type) (c :: Type) (w :: Type) (t :: TriTriple (TriPair a c) w w) (q :: TriPair (TriPair a w) (TriPair a w)) where
    MkAcWWToAw1DiagRel :: forall {a :: Type} {c :: Type} {w :: Type} {u :: a} {v :: c} {w1 :: w} {w2 :: w}. AcWWToAw1DiagRel a c w (MkTriTriple (MkTriPair u v) w1 w2) (MkTriPair (MkTriPair u w1) (MkTriPair u w1))

data AcWWToAw1Aw2Rel (a :: Type) (c :: Type) (w :: Type) (t :: TriTriple (TriPair a c) w w) (q :: TriPair (TriPair a w) (TriPair a w)) where
    MkAcWWToAw1Aw2Rel :: forall {a :: Type} {c :: Type} {w :: Type} {u :: a} {v :: c} {w1 :: w} {w2 :: w}. AcWWToAw1Aw2Rel a c w (MkTriTriple (MkTriPair u v) w1 w2) (MkTriPair (MkTriPair u w1) (MkTriPair u w2))

data AwbToAwRel (a :: Type) (w :: Type) (b :: Type) (t :: TriTriple a w b) (q :: TriPair a w) where
    MkAwbToAwRel :: forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {z :: b}. AwbToAwRel a w b (MkTriTriple u v z) (MkTriPair u v)

data AwbToAwBRel (a :: Type) (w :: Type) (b :: Type) (q :: TriQuad a w b b) (p :: TriPair (TriPair a w) b) where
    MkAwbToAwBRel :: forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {b1 :: b} {b2 :: b}. AwbToAwBRel a w b (MkTriQuad u v b1 b2) (MkTriPair (MkTriPair u v) b2)

data AwbToWbbRel (a :: Type) (w :: Type) (b :: Type) (q :: TriQuad a w b b) (t :: TriTriple w b b) where
    MkAwbToWbbRel :: forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {b1 :: b} {b2 :: b}. AwbToWbbRel a w b (MkTriQuad u v b1 b2) (MkTriTriple v b2 b1)

data AwbToAbbRel (a :: Type) (w :: Type) (b :: Type) (q :: TriQuad a w b b) (t :: TriTriple a b b) where
    MkAwbToAbbRel :: forall {a :: Type} {w :: Type} {b :: Type} {u :: a} {v :: w} {b1 :: b} {b2 :: b}. AwbToAbbRel a w b (MkTriQuad u v b1 b2) (MkTriTriple u b2 b1)

data AwCAtoCAARel (a :: Type) (w :: Type) (c :: Type) (t :: TriTriple (TriPair a w) c a) (q :: TriTriple c a a) where
    MkAwCAtoCAARel :: forall {a :: Type} {w :: Type} {c :: Type} {u :: a} {v :: w} {z :: c} {u' :: a}. AwCAtoCAARel a w c (MkTriTriple (MkTriPair u v) z u') (MkTriTriple z u' u)

data AwCAtoAARel (a :: Type) (w :: Type) (c :: Type) (t :: TriTriple (TriPair a w) c a) (q :: TriPair a a) where
    MkAwCAtoAARel :: forall {a :: Type} {w :: Type} {c :: Type} {u :: a} {v :: w} {z :: c} {u' :: a}. AwCAtoAARel a w c (MkTriTriple (MkTriPair u v) z u') (MkTriPair u u')

data AcWbsToAcbsRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) w (TriPair b s)) (q :: TriTriple (TriPair a c) b s) where
    MkAcWbsToAcbsRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. AcWbsToAcbsRel a c w b s (MkTriTriple (MkTriPair u v) z (MkTriPair zb zs)) (MkTriTriple (MkTriPair u v) zb zs)

data AcWbsToAcwsRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) w (TriPair b s)) (q :: TriTriple (TriPair a c) w s) where
    MkAcWbsToAcwsRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. AcWbsToAcwsRel a c w b s (MkTriTriple (MkTriPair u v) z (MkTriPair zb zs)) (MkTriTriple (MkTriPair u v) z zs)

data AcWbsToAwbRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) w (TriPair b s)) (q :: TriTriple a w b) where
    MkAcWbsToAwbRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. AcWbsToAwbRel a c w b s (MkTriTriple (MkTriPair u v) z (MkTriPair zb zs)) (MkTriTriple u z zb)

data AcWbsToAwcRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) w (TriPair b s)) (q :: TriPair (TriPair a w) c) where
    MkAcWbsToAwcRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. AcWbsToAwcRel a c w b s (MkTriTriple (MkTriPair u v) z (MkTriPair zb zs)) (MkTriPair (MkTriPair u z) v)

data AcWbsToAcwRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple (TriPair a c) w (TriPair b s)) (q :: TriPair (TriPair a c) w) where
    MkAcWbsToAcwRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. AcWbsToAcwRel a c w b s (MkTriTriple (MkTriPair u v) z (MkTriPair zb zs)) (MkTriPair (MkTriPair u v) z)

data QAccWsToSRel (a :: Type) (c :: Type) (w :: Type) (s :: Type) (q :: TriQuad a c c (TriPair w s)) (r :: TriQuad a c c s) where
    MkQAccWsToSRel :: forall {a :: Type} {c :: Type} {w :: Type} {s :: Type} {u :: a} {c1 :: c} {c2 :: c} {z :: w} {zs :: s}. QAccWsToSRel a c w s (MkTriQuad u c1 c2 (MkTriPair z zs)) (MkTriQuad u c1 c2 zs)

data QAccWsToAc1wsRel (a :: Type) (c :: Type) (w :: Type) (s :: Type) (q :: TriQuad a c c (TriPair w s)) (t :: TriTriple (TriPair a c) w s) where
    MkQAccWsToAc1wsRel :: forall {a :: Type} {c :: Type} {w :: Type} {s :: Type} {u :: a} {c1 :: c} {c2 :: c} {z :: w} {zs :: s}. QAccWsToAc1wsRel a c w s (MkTriQuad u c1 c2 (MkTriPair z zs)) (MkTriTriple (MkTriPair u c1) z zs)

data QAccWsToAc2wsRel (a :: Type) (c :: Type) (w :: Type) (s :: Type) (q :: TriQuad a c c (TriPair w s)) (t :: TriTriple (TriPair a c) w s) where
    MkQAccWsToAc2wsRel :: forall {a :: Type} {c :: Type} {w :: Type} {s :: Type} {u :: a} {c1 :: c} {c2 :: c} {z :: w} {zs :: s}. QAccWsToAc2wsRel a c w s (MkTriQuad u c1 c2 (MkTriPair z zs)) (MkTriTriple (MkTriPair u c2) z zs)

data QAccWsToAwccRel (a :: Type) (c :: Type) (w :: Type) (s :: Type) (q :: TriQuad a c c (TriPair w s)) (t :: TriTriple (TriPair a w) c c) where
    MkQAccWsToAwccRel :: forall {a :: Type} {c :: Type} {w :: Type} {s :: Type} {u :: a} {c1 :: c} {c2 :: c} {z :: w} {zs :: s}. QAccWsToAwccRel a c w s (MkTriQuad u c1 c2 (MkTriPair z zs)) (MkTriTriple (MkTriPair u z) c1 c2)

data QAccWsToAc1wRel (a :: Type) (c :: Type) (w :: Type) (s :: Type) (q :: TriQuad a c c (TriPair w s)) (p :: TriPair (TriPair a c) w) where
    MkQAccWsToAc1wRel :: forall {a :: Type} {c :: Type} {w :: Type} {s :: Type} {u :: a} {c1 :: c} {c2 :: c} {z :: w} {zs :: s}. QAccWsToAc1wRel a c w s (MkTriQuad u c1 c2 (MkTriPair z zs)) (MkTriPair (MkTriPair u c1) z)

data QAccWsToAc2wRel (a :: Type) (c :: Type) (w :: Type) (s :: Type) (q :: TriQuad a c c (TriPair w s)) (p :: TriPair (TriPair a c) w) where
    MkQAccWsToAc2wRel :: forall {a :: Type} {c :: Type} {w :: Type} {s :: Type} {u :: a} {c1 :: c} {c2 :: c} {z :: w} {zs :: s}. QAccWsToAc2wRel a c w s (MkTriQuad u c1 c2 (MkTriPair z zs)) (MkTriPair (MkTriPair u c2) z)

data QAcWbsToAcwRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad a c w (TriPair b s)) (p :: TriPair (TriPair a c) w) where
    MkQAcWbsToAcwRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. QAcWbsToAcwRel a c w b s (MkTriQuad u v z (MkTriPair zb zs)) (MkTriPair (MkTriPair u v) z)

data QAcWbsToWbsRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad a c w (TriPair b s)) (p :: TriPair w (TriPair b s)) where
    MkQAcWbsToWbsRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. QAcWbsToWbsRel a c w b s (MkTriQuad u v z (MkTriPair zb zs)) (MkTriPair z (MkTriPair zb zs))

data QAcWbsToAbsRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad a c w (TriPair b s)) (t :: TriTriple a b s) where
    MkQAcWbsToAbsRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. QAcWbsToAbsRel a c w b s (MkTriQuad u v z (MkTriPair zb zs)) (MkTriTriple u zb zs)

data AWbsToAbsRel (a :: Type) (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple a w (TriPair b s)) (q :: TriTriple a b s) where
    MkAWbsToAbsRel :: forall {a :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {z :: w} {zb :: b} {zs :: s}. AWbsToAbsRel a w b s (MkTriTriple u z (MkTriPair zb zs)) (MkTriTriple u zb zs)

data AWbsToAwbRel (a :: Type) (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple a w (TriPair b s)) (q :: TriPair (TriPair a w) b) where
    MkAWbsToAwbRel :: forall {a :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {z :: w} {zb :: b} {zs :: s}. AWbsToAwbRel a w b s (MkTriTriple u z (MkTriPair zb zs)) (MkTriPair (MkTriPair u z) zb)

data AWbsToAwRel (a :: Type) (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple a w (TriPair b s)) (q :: TriPair a w) where
    MkAWbsToAwRel :: forall {a :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {z :: w} {zb :: b} {zs :: s}. AWbsToAwRel a w b s (MkTriTriple u z (MkTriPair zb zs)) (MkTriPair u z)

data QAcWbsToAwcRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad a c w (TriPair b s)) (p :: TriPair (TriPair a w) c) where
    MkQAcWbsToAwcRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. QAcWbsToAwcRel a c w b s (MkTriQuad u v z (MkTriPair zb zs)) (MkTriPair (MkTriPair u z) v)

data QAcWbsToAcwsRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad a c w (TriPair b s)) (t :: TriTriple (TriPair a c) w s) where
    MkQAcWbsToAcwsRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. QAcWbsToAcwsRel a c w b s (MkTriQuad u v z (MkTriPair zb zs)) (MkTriTriple (MkTriPair u v) z zs)

data QAcWbsToAcsRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad a c w (TriPair b s)) (p :: TriPair (TriPair a c) s) where
    MkQAcWbsToAcsRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. QAcWbsToAcsRel a c w b s (MkTriQuad u v z (MkTriPair zb zs)) (MkTriPair (MkTriPair u v) zs)

data QAcWbsToAWbsRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad a c w (TriPair b s)) (t :: TriTriple a w (TriPair b s)) where
    MkQAcWbsToAWbsRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {u :: a} {v :: c} {z :: w} {zb :: b} {zs :: s}. QAcWbsToAWbsRel a c w b s (MkTriQuad u v z (MkTriPair zb zs)) (MkTriTriple u z (MkTriPair zb zs))

-- | Pullback diagonal plus @q(w, b)@ entails @f(a, b)@.
triPbDiagQToF ::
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
        {dPb :: TPred prop (TriPair a w)}
        {dPb12 :: TPred prop (TriTriple a w b)}
        {q23 :: TPred prop (TriTriple a w b)}
        {mDQ :: TPred prop (TriTriple a w b)}
        {f13 :: TPred prop (TriTriple a w b)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sx sy relSnd ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB relFst relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB relSnd relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    reidxR (TriPair a w) (TriPair (TriPair a w) (TriPair a w)) (PairOk a w okA okW) (PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) (DiagRel (TriPair a w)) eqPb dPb ->
    reidxR (TriTriple a w b) (TriPair a w) (TripleOk a w b okA okW okB) (PairOk a w okA okW) (AwbToAwRel a w b) dPb dPb12 ->
    reidxR (TriTriple a w b) (TriPair w b) (TripleOk a w b okA okW okB) (PairOk w b okW okB) (Proj23Rel a w b) relQ q23 ->
    meetR (TriTriple a w b) (TripleOk a w b okA okW okB) dPb12 q23 mDQ ->
    reidxR (TriTriple a w b) (TriPair a b) (TripleOk a w b okA okW okB) (PairOk a b okA okB) (Proj13Rel a w b) relF f13 ->
    ent (TriTriple a w b) (TripleOk a w b okA okW okB) mDQ f13
triPbDiagQToF tp morF morQ prodAW fstAW sndAW spFFst spQSnd eqSp rDPb rDPb12 rQ23 mrDQ rF13 =
    let hpAWB = trFiber tp @(TriPair (TriPair a w) b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB)
        hpT = trFiber tp @(TriTriple a w b) @(TripleOk a w b okA okW okB)
        hpQ = trFiber tp @(TriQuad a w b b) @(QuadOk a w b b okA okW okB okB)
        hpWBB = trFiber tp @(TriTriple w b b) @(TripleOk w b b okW okB okB)
        hpABB = trFiber tp @(TriTriple a b b) @(TripleOk a b b okA okB okB)
        awAb = awBToAbSetFun @a @w @b @okA @okW @okB
        awWb = awBToWbSetFun @a @w @b @okA @okW @okB
        fstAWB = fstSetFun @(TriPair a w) @b @(PairOk a w okA okW) @okB
        awbAw :: SetFun (TriTriple a w b) (TriPair a w) (TripleOk a w b okA okW okB) (PairOk a w okA okW) (AwbToAwRel a w b)
        awbAw = MkSetFun (\(MkTripleOk oa ow _) -> MkSomeRelOut (MkPairOk oa ow) MkAwbToAwRel) (\_ MkAwbToAwRel MkAwbToAwRel -> Refl) (\(MkTripleOk oa ow _) MkAwbToAwRel -> MkPairOk oa ow)
        q123 = q123SetFun @a @w @b @b @okA @okW @okB @okB
        qAwB :: SetFun (TriQuad a w b b) (TriPair (TriPair a w) b) (QuadOk a w b b okA okW okB okB) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (AwbToAwBRel a w b)
        qAwB = MkSetFun (\(MkQuadOk oa ow _ ob2) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) ob2) MkAwbToAwBRel) (\_ MkAwbToAwBRel MkAwbToAwBRel -> Refl) (\(MkQuadOk oa ow _ ob2) MkAwbToAwBRel -> MkPairOk (MkPairOk oa ow) ob2)
        qWbb :: SetFun (TriQuad a w b b) (TriTriple w b b) (QuadOk a w b b okA okW okB okB) (TripleOk w b b okW okB okB) (AwbToWbbRel a w b)
        qWbb = MkSetFun (\(MkQuadOk _ ow ob1 ob2) -> MkSomeRelOut (MkTripleOk ow ob2 ob1) MkAwbToWbbRel) (\_ MkAwbToWbbRel MkAwbToWbbRel -> Refl) (\(MkQuadOk _ ow ob1 ob2) MkAwbToWbbRel -> MkTripleOk ow ob2 ob1)
        qAbb :: SetFun (TriQuad a w b b) (TriTriple a b b) (QuadOk a w b b okA okW okB okB) (TripleOk a b b okA okB okB) (AwbToAbbRel a w b)
        qAbb = MkSetFun (\(MkQuadOk oa _ ob1 ob2) -> MkSomeRelOut (MkTripleOk oa ob2 ob1) MkAwbToAbbRel) (\_ MkAwbToAbbRel MkAwbToAbbRel -> Refl) (\(MkQuadOk oa _ ob1 ob2) MkAwbToAbbRel -> MkTripleOk oa ob2 ob1)
        pbEx :: SetPullback (TriPair (TriPair a w) b) (TriTriple a w b) (TriPair a w) (TriQuad a w b b) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (TripleOk a w b okA okW okB) (PairOk a w okA okW) (QuadOk a w b b okA okW okB okB) (FstRel (TriPair a w) b) (AwbToAwRel a w b) (AwbToAwBRel a w b) (Q123Rel a w b b)
        pbEx = MkSetPullback fstAWB awbAw qAwB q123 (\_ MkAwbToAwBRel MkQ123Rel MkFstRel MkAwbToAwRel -> Refl) (\(MkPairOk (MkPairOk oa ow) ob2) (MkTripleOk _ _ ob1) MkFstRel MkAwbToAwRel -> MkSomePbWitness (MkQuadOk oa ow ob1 ob2) MkAwbToAwBRel MkQ123Rel)
        p23T = proj23SetFun @a @w @b @okA @okW @okB
        p13T = proj13SetFun @a @w @b @okA @okW @okB
        p12W = proj12SetFun @w @b @b @okW @okB @okB
        p13W = proj13SetFun @w @b @b @okW @okB @okB
        p23W = proj23SetFun @w @b @b @okW @okB @okB
        p12A = proj12SetFun @a @b @b @okA @okB @okB
        p23A = proj23SetFun @a @b @b @okA @okB @okB
        p13A = proj13SetFun @a @b @b @okA @okB @okB
     in case (trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair a b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a b okA okB) @(AwBToAbRel a w b) @relF awAb, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair w b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk w b okW okB) @(AwBToWbRel a w b) @relQ awWb) of
            (MkSomeTriposPred @fAb rFAb, MkSomeTriposPred @qWb rQWb) ->
                case hpMeet hpAWB (allOk @fAb) (allOk @qWb) of
                    MkSomeMeet @fqM _ mrFQ _ ->
                        case trExistsTot tp @(TriPair (TriPair a w) b) @(TriPair a w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a w okA okW) @(FstRel (TriPair a w) b) @fqM fstAWB of
                            MkSomeTriposPred @exFQ eFQ ->
                                case (trReidxTot tp @(TriTriple a w b) @(TriPair a w) @(TripleOk a w b okA okW okB) @(PairOk a w okA okW) @(AwbToAwRel a w b) @exFQ awbAw, trReidxTot tp @(TriQuad a w b b) @(TriPair (TriPair a w) b) @(QuadOk a w b b okA okW okB okB) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(AwbToAwBRel a w b) @fqM qAwB, trReidxTot tp @(TriQuad a w b b) @(TriTriple a w b) @(QuadOk a w b b okA okW okB okB) @(TripleOk a w b okA okW okB) @(Q123Rel a w b b) @q23 q123, trReidxTot tp @(TriQuad a w b b) @(TriTriple a w b) @(QuadOk a w b b okA okW okB okB) @(TripleOk a w b okA okW okB) @(Q123Rel a w b b) @f13 q123) of
                                    (MkSomeTriposPred rExFQ12, MkSomeTriposPred @qFQ rQFQ, MkSomeTriposPred @qQ23 rQQ23, MkSomeTriposPred rQF13) ->
                                        case (trExistsTot tp @(TriQuad a w b b) @(TriTriple a w b) @(QuadOk a w b b okA okW okB okB) @(TripleOk a w b okA okW okB) @(Q123Rel a w b b) @qFQ q123, hpMeet hpQ (allOk @qQ23) (allOk @qFQ)) of
                                            (MkSomeTriposPred @exQFQ eQFQ, MkSomeMeet @mQ _ mrQ _) ->
                                                case (hpMeet hpT (allOk @q23) (allOk @exQFQ), trExistsTot tp @(TriQuad a w b b) @(TriTriple a w b) @(QuadOk a w b b okA okW okB okB) @(TripleOk a w b okA okW okB) @(Q123Rel a w b b) @mQ q123, trReidxTot tp @(TriQuad a w b b) @(TriPair (TriPair a w) b) @(QuadOk a w b b okA okW okB okB) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(AwbToAwBRel a w b) @fAb qAwB, trReidxTot tp @(TriQuad a w b b) @(TriPair (TriPair a w) b) @(QuadOk a w b b okA okW okB okB) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(AwbToAwBRel a w b) @qWb qAwB) of
                                                    (MkSomeMeet _ mrT _, MkSomeTriposPred eMQ, MkSomeTriposPred @qfAb rQFAb, MkSomeTriposPred @qqWb rQQWb) ->
                                                        case (hpMeet hpQ (allOk @qfAb) (allOk @qqWb), trReidxTot tp @(TriTriple w b b) @(TriPair w b) @(TripleOk w b b okW okB okB) @(PairOk w b okW okB) @(Proj12Rel w b b) @relQ p12W, trReidxTot tp @(TriTriple w b b) @(TriPair w b) @(TripleOk w b b okW okB okB) @(PairOk w b okW okB) @(Proj13Rel w b b) @relQ p13W, trReidxTot tp @(TriTriple w b b) @(TriPair b b) @(TripleOk w b b okW okB okB) @(PairOk b b okB okB) @(Proj23Rel w b b) @eqB p23W, trReidxTot tp @(TriTriple a b b) @(TriPair a b) @(TripleOk a b b okA okB okB) @(PairOk a b okA okB) @(Proj12Rel a b b) @relF p12A, trReidxTot tp @(TriTriple a b b) @(TriPair b b) @(TripleOk a b b okA okB okB) @(PairOk b b okB okB) @(Proj23Rel a b b) @eqB p23A, trReidxTot tp @(TriTriple a b b) @(TriPair a b) @(TripleOk a b b okA okB okB) @(PairOk a b okA okB) @(Proj13Rel a b b) @relF p13A) of
                                                            (MkSomeMeet _ mrQFQ _, MkSomeTriposPred @w12 rW12, MkSomeTriposPred @w13 rW13, MkSomeTriposPred @w23 rW23, MkSomeTriposPred @a12 rA12, MkSomeTriposPred @a23 rA23, MkSomeTriposPred @a13 rA13) ->
                                                                case (hpMeet hpWBB (allOk @w12) (allOk @w13), hpMeet hpABB (allOk @a12) (allOk @a23)) of
                                                                    (MkSomeMeet @mWBB _ mrWBB _, MkSomeMeet @mABB _ mrABB _) ->
                                                                        case (trReidxTot tp @(TriQuad a w b b) @(TriTriple w b b) @(QuadOk a w b b okA okW okB okB) @(TripleOk w b b okW okB okB) @(AwbToWbbRel a w b) @w12 qWbb, trReidxTot tp @(TriQuad a w b b) @(TriTriple w b b) @(QuadOk a w b b okA okW okB okB) @(TripleOk w b b okW okB okB) @(AwbToWbbRel a w b) @w13 qWbb, trReidxTot tp @(TriQuad a w b b) @(TriTriple w b b) @(QuadOk a w b b okA okW okB okB) @(TripleOk w b b okW okB okB) @(AwbToWbbRel a w b) @w23 qWbb, trReidxTot tp @(TriQuad a w b b) @(TriTriple w b b) @(QuadOk a w b b okA okW okB okB) @(TripleOk w b b okW okB okB) @(AwbToWbbRel a w b) @mWBB qWbb, trReidxTot tp @(TriQuad a w b b) @(TriTriple a b b) @(QuadOk a w b b okA okW okB okB) @(TripleOk a b b okA okB okB) @(AwbToAbbRel a w b) @a12 qAbb, trReidxTot tp @(TriQuad a w b b) @(TriTriple a b b) @(QuadOk a w b b okA okW okB okB) @(TripleOk a b b okA okB okB) @(AwbToAbbRel a w b) @a23 qAbb, trReidxTot tp @(TriQuad a w b b) @(TriTriple a b b) @(QuadOk a w b b okA okW okB okB) @(TripleOk a b b okA okB okB) @(AwbToAbbRel a w b) @a13 qAbb, trReidxTot tp @(TriQuad a w b b) @(TriTriple a b b) @(QuadOk a w b b okA okW okB okB) @(TripleOk a b b okA okB okB) @(AwbToAbbRel a w b) @mABB qAbb) of
                                                                            (MkSomeTriposPred @qw12 rQW12, MkSomeTriposPred @qw13 rQW13, MkSomeTriposPred rQW23, MkSomeTriposPred rQMW, MkSomeTriposPred @qa12 rQA12, MkSomeTriposPred @qa23 rQA23, MkSomeTriposPred rQA13, MkSomeTriposPred rQMA) ->
                                                                                case (hpMeet hpQ (allOk @qw12) (allOk @qw13), hpMeet hpQ (allOk @qa12) (allOk @qa23)) of
                                                                                    (MkSomeMeet _ mrQW _, MkSomeMeet _ mrQA _) ->
                                                                                        let diagEq = triPbDiagEquiv tp morF morQ prodAW fstAW sndAW spFFst spQSnd eqSp rDPb rFAb rQWb mrFQ eFQ
                                                                                            toExQ = hpTrans hpT (triMeetL tp mrDQ) (hpTrans hpT (trReidxMono tp awbAw rDPb12 rExFQ12 (preFwd diagEq)) (preBwd (trBCExists tp pbEx rQFQ eQFQ eFQ rExFQ12)))
                                                                                            toFrob = hpTrans hpT (triMeetIntro tp mrT (triMeetR tp mrDQ) toExQ) (preBwd (triposFrobenius tp q123 rQQ23 (hpMeetSpec hpQ mrQ) eMQ eQFQ (hpMeetSpec hpT mrT)))
                                                                                            spQFQ = hpTrans hpQ (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp qAwB mrFQ rQFAb rQQWb rQFQ mrQFQ))
                                                                                            toQW12 = hpTrans hpQ spQFQ (hpTrans hpQ (triMeetR tp mrQFQ) (preFwd (triReidxSquare tp qAwB awWb qWbb p12W (MkSetFunExtEq (\_ (MkTriCompRel MkAwbToAwBRel MkAwBToWbRel) -> MkTriCompRel MkAwbToWbbRel MkProj12Rel) (\_ (MkTriCompRel MkAwbToWbbRel MkProj12Rel) -> MkTriCompRel MkAwbToAwBRel MkAwBToWbRel)) rQWb rQQWb rW12 rQW12)))
                                                                                            toQW13 = hpTrans hpQ (triMeetL tp mrQ) (preFwd (triReidxSquare tp q123 p23T qWbb p13W (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkAwbToWbbRel MkProj13Rel) (\_ (MkTriCompRel MkAwbToWbbRel MkProj13Rel) -> MkTriCompRel MkQ123Rel MkProj23Rel)) rQ23 rQQ23 rW13 rQW13))
                                                                                            toQA23 = hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrQW toQW12 toQW13) (preBwd (triReidxMeetEq tp qWbb mrWBB rQW12 rQW13 rQMW mrQW))) (hpTrans hpQ (trReidxMono tp qWbb rQMW rQW23 (tmSingleVal morQ rW12 rW13 rW23 mrWBB)) (preFwd (triReidxSquare tp qWbb p23W qAbb p23A (MkSetFunExtEq (\_ (MkTriCompRel MkAwbToWbbRel MkProj23Rel) -> MkTriCompRel MkAwbToAbbRel MkProj23Rel) (\_ (MkTriCompRel MkAwbToAbbRel MkProj23Rel) -> MkTriCompRel MkAwbToWbbRel MkProj23Rel)) rW23 rQW23 rA23 rQA23)))
                                                                                            toQA12 = hpTrans hpQ spQFQ (hpTrans hpQ (triMeetL tp mrQFQ) (preFwd (triReidxSquare tp qAwB awAb qAbb p12A (MkSetFunExtEq (\_ (MkTriCompRel MkAwbToAwBRel MkAwBToAbRel) -> MkTriCompRel MkAwbToAbbRel MkProj12Rel) (\_ (MkTriCompRel MkAwbToAbbRel MkProj12Rel) -> MkTriCompRel MkAwbToAwBRel MkAwBToAbRel)) rFAb rQFAb rA12 rQA12)))
                                                                                            stepQ = hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrQA toQA12 toQA23) (preBwd (triReidxMeetEq tp qAbb mrABB rQA12 rQA23 rQMA mrQA))) (hpTrans hpQ (trReidxMono tp qAbb rQMA rQA13 (tmExtR morF rA12 rA23 rA13 mrABB)) (preFwd (triReidxSquare tp qAbb p13A q123 p13T (MkSetFunExtEq (\_ (MkTriCompRel MkAwbToAbbRel MkProj13Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel) (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkAwbToAbbRel MkProj13Rel)) rA13 rQA13 rF13 rQF13)))
                                                                                         in hpTrans hpT toFrob (trExistsAdjBwd tp q123 eMQ rQF13 stepQ)

-- | Any slice morphism @h : f*(W, q) -> (C, p)@ over @A@ satisfies @h((a, w), c) |- p(c, a)@.
triSliceHToP ::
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
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {relP :: TPred prop (TriPair c a)}
        {eA :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fx :: TPred prop (TriPair (TriPair a w) a)}
        {fy :: TPred prop (TriPair (TriPair a w) a)}
        {relFst :: TPred prop (TriPair (TriPair a w) a)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1 :: TPred prop (TriPair (TriPair a w) a)}
        {relH :: TPred prop (TriPair (TriPair a w) c)}
        {pCA :: TPred prop (TriPair (TriPair a w) c)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eA eW eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fx fy relFst ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb relFst p1a p1b p1m p1 ->
    TriSliceMor prop ent meetR reidxR exR a okA eqA (TriPair a w) (PairOk a w okA okW) eqPb p1 c okC eqC relP relH ->
    reidxR (TriPair (TriPair a w) c) (TriPair c a) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk c a okC okA) (AwCToCaRel a w c) relP pCA ->
    ent (TriPair (TriPair a w) c) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) relH pCA
triSliceHToP tp morP prodAW fstAW eqSp spP1 slH rPCA =
    let objA = tmCod morP
        morH = tsmMor slH
        hpAWC = trFiber tp @(TriPair (TriPair a w) c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC)
        hpT = trFiber tp @(TriTriple (TriPair a w) c a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA)
        hpCAA = trFiber tp @(TriTriple c a a) @(TripleOk c a a okC okA okA)
        dsAWC = diagSndSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
        sndAWC = sndSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
        diagC = diagSetFun @c @okC
        fstCA = fstSetFun @c @a @okC @okA
        p12T = proj12SetFun @(TriPair a w) @c @a @(PairOk a w okA okW) @okC @okA
        p23T = proj23SetFun @(TriPair a w) @c @a @(PairOk a w okA okW) @okC @okA
        p13T = proj13SetFun @(TriPair a w) @c @a @(PairOk a w okA okW) @okC @okA
        pFx = pFstXSetFun @a @w @okA @okW
        swAA = swapSetFun @a @a @okA @okA
        p12C = proj12SetFun @c @a @a @okC @okA @okA
        p23C = proj23SetFun @c @a @a @okC @okA @okA
        p13C = proj13SetFun @c @a @a @okC @okA @okA
        toCAA :: SetFun (TriTriple (TriPair a w) c a) (TriTriple c a a) (TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) (TripleOk c a a okC okA okA) (AwCAtoCAARel a w c)
        toCAA = MkSetFun (\(MkTripleOk (MkPairOk oa _) oc oa') -> MkSomeRelOut (MkTripleOk oc oa' oa) MkAwCAtoCAARel) (\_ MkAwCAtoCAARel MkAwCAtoCAARel -> Refl) (\(MkTripleOk (MkPairOk oa _) oc oa') MkAwCAtoCAARel -> MkTripleOk oc oa' oa)
        toAA :: SetFun (TriTriple (TriPair a w) c a) (TriPair a a) (TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) (PairOk a a okA okA) (AwCAtoAARel a w c)
        toAA = MkSetFun (\(MkTripleOk (MkPairOk oa _) _ oa') -> MkSomeRelOut (MkPairOk oa oa') MkAwCAtoAARel) (\_ MkAwCAtoAARel MkAwCAtoAARel -> Refl) (\(MkTripleOk (MkPairOk oa _) _ oa') MkAwCAtoAARel -> MkPairOk oa oa')
        awcCa :: SetFun (TriPair (TriPair a w) c) (TriPair c a) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk c a okC okA) (AwCToCaRel a w c)
        awcCa = MkSetFun (\(MkPairOk (MkPairOk oa _) oc) -> MkSomeRelOut (MkPairOk oc oa) MkAwCToCaRel) (\_ MkAwCToCaRel MkAwCToCaRel -> Refl) (\(MkPairOk (MkPairOk oa _) oc) MkAwCToCaRel -> MkPairOk oc oa)
        pbTot :: SetPullback (TriPair c a) (TriPair (TriPair a w) c) c (TriTriple (TriPair a w) c a) (PairOk c a okC okA) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) okC (TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) (FstRel c a) (SndRel (TriPair a w) c) (Proj23Rel (TriPair a w) c a) (Proj12Rel (TriPair a w) c a)
        pbTot = MkSetPullback fstCA sndAWC p23T p12T (\_ MkProj23Rel MkProj12Rel MkFstRel MkSndRel -> Refl) (\(MkPairOk oc oa') (MkPairOk oaw _) MkFstRel MkSndRel -> MkSomePbWitness (MkTripleOk oaw oc oa') MkProj23Rel MkProj12Rel)
     in case triCompTot tp @(TriPair a w) @c @a @(PairOk a w okA okW) @okC @okA @relH @relP of
            MkSome4 @_ @_ @_ @ph spPH@(MkTriCompSpec rH12 rP23 mrHP ePH) ->
                case (trReidxTot tp @c @(TriPair c c) @okC @(PairOk c c okC okC) @(DiagRel c) @eqC diagC, trExistsTot tp @(TriPair c a) @c @(PairOk c a okC okA) @okC @(FstRel c a) @relP fstCA, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair c c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk c c okC okC) @(DiagSndRel (TriPair a w) c) @eqC dsAWC, trExistsTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj12Rel (TriPair a w) c a) @_ p12T) of
                    (MkSomeTriposPred @dC rDC, MkSomeTriposPred @exP eExP, MkSomeTriposPred rDsC, MkSomeTriposPred @exP23 eExP23) ->
                        case (trReidxTot tp @(TriPair (TriPair a w) c) @c @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @okC @(SndRel (TriPair a w) c) @dC sndAWC, trReidxTot tp @(TriPair (TriPair a w) c) @c @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @okC @(SndRel (TriPair a w) c) @exP sndAWC, hpMeet hpAWC (allOk @relH) (allOk @exP23), trExistsTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj12Rel (TriPair a w) c a) @_ p12T, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj12Rel (TriPair a w) c a) @pCA p12T, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) c a) @ph p13T, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) c a) @p1 p13T, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) c a) @fx p13T) of
                            (MkSomeTriposPred rSndDC, MkSomeTriposPred rSndExP, MkSomeMeet _ mrHEx _, MkSomeTriposPred eMHP, MkSomeTriposPred rP12PCA, MkSomeTriposPred rP13PH, MkSomeTriposPred rP13P1, MkSomeTriposPred rP13Fx) ->
                                case (trReidxTot tp @(TriPair a a) @(TriPair a a) @(PairOk a a okA okA) @(PairOk a a okA okA) @(SwapRel a a) @eqA swAA, trReidxTot tp @(TriTriple c a a) @(TriPair c a) @(TripleOk c a a okC okA okA) @(PairOk c a okC okA) @(Proj12Rel c a a) @relP p12C, trReidxTot tp @(TriTriple c a a) @(TriPair a a) @(TripleOk c a a okC okA okA) @(PairOk a a okA okA) @(Proj23Rel c a a) @eqA p23C, trReidxTot tp @(TriTriple c a a) @(TriPair c a) @(TripleOk c a a okC okA okA) @(PairOk c a okC okA) @(Proj13Rel c a a) @relP p13C) of
                                    (MkSomeTriposPred @swA rSwA, MkSomeTriposPred @c12 rC12, MkSomeTriposPred @c23 rC23, MkSomeTriposPred @c13 rC13) ->
                                        case hpMeet hpCAA (allOk @c12) (allOk @c23) of
                                            MkSomeMeet @mCAA _ mrCAA _ ->
                                                case (trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk a a okA okA) @(AwCAtoAARel a w c) @eqA toAA, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk a a okA okA) @(AwCAtoAARel a w c) @swA toAA, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriTriple c a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(TripleOk c a a okC okA okA) @(AwCAtoCAARel a w c) @c12 toCAA, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriTriple c a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(TripleOk c a a okC okA okA) @(AwCAtoCAARel a w c) @c23 toCAA, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriTriple c a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(TripleOk c a a okC okA okA) @(AwCAtoCAARel a w c) @c13 toCAA, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriTriple c a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(TripleOk c a a okC okA okA) @(AwCAtoCAARel a w c) @mCAA toCAA) of
                                                    (MkSomeTriposPred rTAA, MkSomeTriposPred rTSwA, MkSomeTriposPred @tc12 rTC12, MkSomeTriposPred @tc23 rTC23, MkSomeTriposPred rTC13, MkSomeTriposPred rTM) ->
                                                        case hpMeet hpT (allOk @tc12) (allOk @tc23) of
                                                            MkSomeMeet _ mrTC _ ->
                                                                let toExP23 = hpTrans hpAWC (tmStrictR morH rDsC) (hpTrans hpAWC (preFwd (triReidxCompExt tp sndAWC diagC dsAWC (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagSndRel -> MkTriCompRel MkSndRel MkDiagRel) (\_ (MkTriCompRel MkSndRel MkDiagRel) -> MkDiagSndRel)) rDC rSndDC rDsC)) (hpTrans hpAWC (trReidxMono tp sndAWC rSndDC rSndExP (tmTotal morP rDC eExP)) (preBwd (trBCExists tp pbTot rP23 eExP23 eExP rSndExP))))
                                                                    toFrob = hpTrans hpAWC (triMeetIntro tp mrHEx (hpRefl hpAWC (allOk @relH)) toExP23) (preBwd (triposFrobenius tp p12T rH12 (hpMeetSpec hpT mrHP) eMHP eExP23 (hpMeetSpec hpAWC mrHEx)))
                                                                    toTC12 = hpTrans hpT (triMeetR tp mrHP) (preFwd (triReidxCompExt tp toCAA p12C p23T (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkAwCAtoCAARel MkProj12Rel) (\_ (MkTriCompRel MkAwCAtoCAARel MkProj12Rel) -> MkProj23Rel)) rC12 rTC12 rP23))
                                                                    toTC23 =
                                                                        let toPH = trExistsAdjFwd tp p13T ePH rP13PH (hpRefl (trFiber tp @(TriPair (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA)) (allOk @ph))
                                                                            toFx = hpTrans hpT toPH (hpTrans hpT (trReidxMono tp p13T rP13PH rP13P1 (preFwd (tsmComm slH spPH))) (trReidxMono tp p13T rP13P1 rP13Fx (triPbP1Char tp objA prodAW fstAW eqSp spP1)))
                                                                            toAA' = hpTrans hpT toFx (preBwd (triReidxCompExt tp p13T pFx toAA (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkAwCAtoAARel -> MkTriCompRel MkProj13Rel MkPFstXRel) (\_ (MkTriCompRel MkProj13Rel MkPFstXRel) -> MkAwCAtoAARel)) (case fstAW of MkTriFstSpec rFx _ _ -> rFx) rP13Fx rTAA))
                                                                         in hpTrans hpT toAA' (hpTrans hpT (trReidxMono tp toAA rTAA rTSwA (toSym objA rSwA)) (preFwd (triReidxSquare tp toAA swAA toCAA p23C (MkSetFunExtEq (\_ (MkTriCompRel MkAwCAtoAARel MkSwapRel) -> MkTriCompRel MkAwCAtoCAARel MkProj23Rel) (\_ (MkTriCompRel MkAwCAtoCAARel MkProj23Rel) -> MkTriCompRel MkAwCAtoAARel MkSwapRel)) rSwA rTSwA rC23 rTC23)))
                                                                    stepT = hpTrans hpT (hpTrans hpT (triMeetIntro tp mrTC toTC12 toTC23) (preBwd (triReidxMeetEq tp toCAA mrCAA rTC12 rTC23 rTM mrTC))) (hpTrans hpT (trReidxMono tp toCAA rTM rTC13 (tmExtR morP rC12 rC23 rC13 mrCAA)) (preFwd (triReidxSquare tp toCAA p13C p12T awcCa (MkSetFunExtEq (\_ (MkTriCompRel MkAwCAtoCAARel MkProj13Rel) -> MkTriCompRel MkProj12Rel MkAwCToCaRel) (\_ (MkTriCompRel MkProj12Rel MkAwCToCaRel) -> MkTriCompRel MkAwCAtoCAARel MkProj13Rel)) rC13 rTC13 rPCA rP12PCA)))
                                                                 in hpTrans hpAWC toFrob (trExistsAdjBwd tp p12T eMHP rP12PCA stepT)

-- | Auxiliary relation @((a, w), c) |-> (c, a)@.
data AwCToCaRel (a :: Type) (w :: Type) (c :: Type) (p :: TriPair (TriPair a w) c) (q :: TriPair c a) where
    MkAwCToCaRel :: forall {a :: Type} {w :: Type} {c :: Type} {u :: a} {v :: w} {z :: c}. AwCToCaRel a w c (MkTriPair (MkTriPair u v) z) (MkTriPair z u)

-- | For any slice morphism @k : (W, q) -> (Pi_f(p), pi)@, @fstBP . k <=> q@.
triPiSliceFstEq ::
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
        {relPiProj :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {relK :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {fk12 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) b)}
        {fk23 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) b)}
        {fkm :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) b)}
        {fstK :: TPred prop (TriPair w b)}.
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
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi relPiProj relK ->
    TriCompSpec prop meetR reidxR exR w (TriPair b (TPred prop (TriPair a c))) b okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB relK fstBP fk12 fk23 fkm fstK ->
    TriMorEq prop ent w okW b okB fstK relQ
triPiSliceFstEq tp morF morP prodAC powSp prodBP fstSp secSp subSp spProj slK spFstK =
    let objPow = triPowObj tp powSp
        fstM = triFstMor tp (tmCod morF) objPow prodBP fstSp
        inclM = triPiInclMor tp morF morP prodAC powSp prodBP secSp subSp
     in case (triCompTot tp @w @(TriPair b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @relK @eqPi, triCompTot tp @w @(TriPair b (TPred prop (TriPair a c))) @b @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @okB @relK @relPiProj) of
            (MkSome4 @_ @_ @_ @ik spIK, MkSome4 spProjK) ->
                case triCompTot tp @w @(TriPair b (TPred prop (TriPair a c))) @b @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @okB @ik @fstBP of
                    MkSome4 spFstIK ->
                        triMorEqTrans
                            tp
                            (triCompCong tp spFstK spFstIK (triMorEqSym (triIdLeft tp (tsmMor slK) spIK)) (triMorEqRefl tp))
                            (triMorEqTrans tp (triMorEqSym (triAssoc tp (tsmMor slK) inclM fstM spIK spProj spProjK spFstIK)) (tsmComm slK spProjK))

-- | Curried power-object morphism @lambda_{h_swap} : W -> P(A x C)@ for a morphism @h : f*(W, q) -> C@.
triPullPiLamMor ::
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
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {c :: Type}
        {okC :: c -> Type}
        {eqC :: TPred prop (TriPair c c)}
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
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
        {relH :: TPred prop (TriPair (TriPair a w) c)}
        {relHSwap :: TPred prop (TriPair (TriPair a c) w)}
        {eqWW :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {dom2' :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {eqDomL :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {r12L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {ev13L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {imp12L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {imp21L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {iffL :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {allLam :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {relLam :: TPred prop (TriPair w (TPred prop (TriPair a c)))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    TriObj prop ent meetR reidxR a okA eqA ->
    TriObj prop ent meetR reidxR c okC eqC ->
    TriObj prop ent meetR reidxR w okW eqW ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriMor prop ent meetR reidxR exR (TriPair a w) (PairOk a w okA okW) eqPb c okC eqC relH ->
    reidxR (TriPair (TriPair a c) w) (TriPair (TriPair a w) c) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (ACWRel a c w) relH relHSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a c) w (PairOk a c okA okC) okW eqW domP evTr relHSwap eqWW dom2' eqDomL r12L ev13L imp12L imp21L iffL allLam relLam ->
    TriMor prop ent meetR reidxR exR w okW eqW (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) eqPow relLam
triPullPiLamMor tp pc objA objC objW (MkTriProdEqSpec rEA_AW rEW_AW mrAW) (MkTriEqObjSpec _ _ rEqDom mrPb) prodAC@(MkTriProdEqSpec rEA_AC rEC_AC mrAC) powSp morH rHSwap lamSp =
    let objAC = triProdObj tp objA objC prodAC
        acw = acwSetFun @a @c @w @okA @okC @okW
        hpACW = trFiber tp @(TriPair (TriPair a c) w) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW)
        hpAcAcW = trFiber tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW)
        hpAcWW = trFiber tp @(TriTriple (TriPair a c) w w) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW)
        hpAW2 = trFiber tp @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW))
        hpAwAwC = trFiber tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC)
        hpAwCC = trFiber tp @(TriTriple (TriPair a w) c c) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC)
        dfACW = diagFstSetFun @(TriPair a c) @w @(PairOk a c okA okC) @okW
        dfAWC = diagFstSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
        dsAWC = diagSndSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
        ppFstAC = ppFstSetFun @a @c @okA @okC
        ppSndAC = ppSndSetFun @a @c @okA @okC
        ppFstAW = ppFstSetFun @a @w @okA @okW
        ppSndAW = ppSndSetFun @a @w @okA @okW
        fstAW2 = fstSetFun @(TriPair a w) @(TriPair a w) @(PairOk a w okA okW) @(PairOk a w okA okW)
        p12AwAwC = proj12SetFun @(TriPair a w) @(TriPair a w) @c @(PairOk a w okA okW) @(PairOk a w okA okW) @okC
        p13AwAwC = proj13SetFun @(TriPair a w) @(TriPair a w) @c @(PairOk a w okA okW) @(PairOk a w okA okW) @okC
        p23AwAwC = proj23SetFun @(TriPair a w) @(TriPair a w) @c @(PairOk a w okA okW) @(PairOk a w okA okW) @okC
        p12AwCC = proj12SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
        p23AwCC = proj23SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
        p13AwCC = proj13SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
        p12AcAcW = proj12SetFun @(TriPair a c) @(TriPair a c) @w @(PairOk a c okA okC) @(PairOk a c okA okC) @okW
        p13AcAcW = proj13SetFun @(TriPair a c) @(TriPair a c) @w @(PairOk a c okA okC) @(PairOk a c okA okC) @okW
        p23AcAcW = proj23SetFun @(TriPair a c) @(TriPair a c) @w @(PairOk a c okA okC) @(PairOk a c okA okC) @okW
        p12AcWW = proj12SetFun @(TriPair a c) @w @w @(PairOk a c okA okC) @okW @okW
        p23AcWW = proj23SetFun @(TriPair a c) @w @w @(PairOk a c okA okC) @okW @okW
        p13AcWW = proj13SetFun @(TriPair a c) @w @w @(PairOk a c okA okC) @okW @okW
        awcAa :: SetFun (TriPair (TriPair a w) c) (TriPair a a) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk a a okA okA) (AwCToAaRel a w c)
        awcAa = MkSetFun (\(MkPairOk (MkPairOk oa _) _) -> MkSomeRelOut (MkPairOk oa oa) MkAwCToAaRel) (\_ MkAwCToAaRel MkAwCToAaRel -> Refl) (\(MkPairOk (MkPairOk oa _) _) MkAwCToAaRel -> MkPairOk oa oa)
        toAw1Aw2C :: SetFun (TriTriple (TriPair a c) (TriPair a c) w) (TriTriple (TriPair a w) (TriPair a w) c) (TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) (TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) (AcAcWToAw1Aw2CRel a c w)
        toAw1Aw2C = MkSetFun (\(MkTripleOk (MkPairOk oa1 oc1) (MkPairOk oa2 _) ow) -> MkSomeRelOut (MkTripleOk (MkPairOk oa1 ow) (MkPairOk oa2 ow) oc1) MkAcAcWToAw1Aw2CRel) (\_ MkAcAcWToAw1Aw2CRel MkAcAcWToAw1Aw2CRel -> Refl) (\(MkTripleOk (MkPairOk oa1 oc1) (MkPairOk oa2 _) ow) MkAcAcWToAw1Aw2CRel -> MkTripleOk (MkPairOk oa1 ow) (MkPairOk oa2 ow) oc1)
        toAw2C1C2 :: SetFun (TriTriple (TriPair a c) (TriPair a c) w) (TriTriple (TriPair a w) c c) (TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) (TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) (AcAcWToAw2C1C2Rel a c w)
        toAw2C1C2 = MkSetFun (\(MkTripleOk (MkPairOk _ oc1) (MkPairOk oa2 oc2) ow) -> MkSomeRelOut (MkTripleOk (MkPairOk oa2 ow) oc1 oc2) MkAcAcWToAw2C1C2Rel) (\_ MkAcAcWToAw2C1C2Rel MkAcAcWToAw2C1C2Rel -> Refl) (\(MkTripleOk (MkPairOk _ oc1) (MkPairOk oa2 oc2) ow) MkAcAcWToAw2C1C2Rel -> MkTripleOk (MkPairOk oa2 ow) oc1 oc2)
        toAw1Aw2 :: SetFun (TriTriple (TriPair a c) (TriPair a c) w) (TriPair (TriPair a w) (TriPair a w)) (TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) (PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) (AcAcWToAw1Aw2Rel a c w)
        toAw1Aw2 = MkSetFun (\(MkTripleOk (MkPairOk oa1 _) (MkPairOk oa2 _) ow) -> MkSomeRelOut (MkPairOk (MkPairOk oa1 ow) (MkPairOk oa2 ow)) MkAcAcWToAw1Aw2Rel) (\_ MkAcAcWToAw1Aw2Rel MkAcAcWToAw1Aw2Rel -> Refl) (\(MkTripleOk (MkPairOk oa1 _) (MkPairOk oa2 _) ow) MkAcAcWToAw1Aw2Rel -> MkPairOk (MkPairOk oa1 ow) (MkPairOk oa2 ow))
        toAw1Diag :: SetFun (TriTriple (TriPair a c) (TriPair a c) w) (TriPair (TriPair a w) (TriPair a w)) (TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) (PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) (AcAcWToAw1DiagRel a c w)
        toAw1Diag = MkSetFun (\(MkTripleOk (MkPairOk oa1 _) (MkPairOk _ _) ow) -> MkSomeRelOut (MkPairOk (MkPairOk oa1 ow) (MkPairOk oa1 ow)) MkAcAcWToAw1DiagRel) (\_ MkAcAcWToAw1DiagRel MkAcAcWToAw1DiagRel -> Refl) (\(MkTripleOk (MkPairOk oa1 _) _ ow) MkAcAcWToAw1DiagRel -> MkPairOk (MkPairOk oa1 ow) (MkPairOk oa1 ow))
        toW_Aw1Aw2C :: SetFun (TriTriple (TriPair a c) w w) (TriTriple (TriPair a w) (TriPair a w) c) (TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) (TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) (AcWWToAw1Aw2CRel a c w)
        toW_Aw1Aw2C = MkSetFun (\(MkTripleOk (MkPairOk oa oc) ow1 ow2) -> MkSomeRelOut (MkTripleOk (MkPairOk oa ow1) (MkPairOk oa ow2) oc) MkAcWWToAw1Aw2CRel) (\_ MkAcWWToAw1Aw2CRel MkAcWWToAw1Aw2CRel -> Refl) (\(MkTripleOk (MkPairOk oa oc) ow1 ow2) MkAcWWToAw1Aw2CRel -> MkTripleOk (MkPairOk oa ow1) (MkPairOk oa ow2) oc)
        toW_Aw1Diag :: SetFun (TriTriple (TriPair a c) w w) (TriPair (TriPair a w) (TriPair a w)) (TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) (PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) (AcWWToAw1DiagRel a c w)
        toW_Aw1Diag = MkSetFun (\(MkTripleOk (MkPairOk oa _) ow1 _) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow1) (MkPairOk oa ow1)) MkAcWWToAw1DiagRel) (\_ MkAcWWToAw1DiagRel MkAcWWToAw1DiagRel -> Refl) (\(MkTripleOk (MkPairOk oa _) ow1 _) MkAcWWToAw1DiagRel -> MkPairOk (MkPairOk oa ow1) (MkPairOk oa ow1))
        toW_Aw1Aw2 :: SetFun (TriTriple (TriPair a c) w w) (TriPair (TriPair a w) (TriPair a w)) (TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) (PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) (AcWWToAw1Aw2Rel a c w)
        toW_Aw1Aw2 = MkSetFun (\(MkTripleOk (MkPairOk oa _) ow1 ow2) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow1) (MkPairOk oa ow2)) MkAcWWToAw1Aw2Rel) (\_ MkAcWWToAw1Aw2Rel MkAcWWToAw1Aw2Rel -> Refl) (\(MkTripleOk (MkPairOk oa _) ow1 ow2) MkAcWWToAw1Aw2Rel -> MkPairOk (MkPairOk oa ow1) (MkPairOk oa ow2))
        acwAwDiag :: SetFun (TriPair (TriPair a c) w) (TriPair (TriPair a w) (TriPair a w)) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) (AcwToAwDiagRel a c w)
        acwAwDiag = MkSetFun (\(MkPairOk (MkPairOk oa _) ow) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) (MkPairOk oa ow)) MkAcwToAwDiagRel) (\_ MkAcwToAwDiagRel MkAcwToAwDiagRel -> Refl) (\(MkPairOk (MkPairOk oa _) ow) MkAcwToAwDiagRel -> MkPairOk (MkPairOk oa ow) (MkPairOk oa ow))
     in triLamMor
            tp
            pc
            objAC
            objW
            powSp
            lamSp
            ( \rDfAC ->
                case (trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a c) (TriPair a c)) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(DiagFstRel (TriPair a c) w) @eAC1 dfACW, trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a c) (TriPair a c)) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(DiagFstRel (TriPair a c) w) @eAC2 dfACW, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) c) @eqPb dfAWC, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) c) @eAW1 dfAWC, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair a a) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk a a okA okA) @(AwCToAaRel a w c) @eqA awcAa, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair c c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk c c okC okC) @(DiagSndRel (TriPair a w) c) @eqC dsAWC) of
                    (MkSomeTriposPred @d1 rD1, MkSomeTriposPred @d2 rD2, MkSomeTriposPred rDfPb, MkSomeTriposPred rDfEA, MkSomeTriposPred @wAa rWAa, MkSomeTriposPred @dsC rDsC) ->
                        case (hpMeet hpACW (allOk @d1) (allOk @d2), trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a w) c) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(ACWRel a c w) @wAa acw, trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a w) c) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(ACWRel a c w) @dsC acw) of
                            (MkSomeMeet _ mrD _, MkSomeTriposPred rAcwA, MkSomeTriposPred rAcwC) ->
                                let hToWAa = hpTrans (trFiber tp @(TriPair (TriPair a w) c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC)) (tmStrictL morH rDfPb) (hpTrans (trFiber tp @(TriPair (TriPair a w) c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC)) (trReidxMono tp dfAWC rDfPb rDfEA (hpTrans hpAW2 (triMeetL tp mrPb) (triMeetL tp mrAW))) (preBwd (triReidxCompExt tp dfAWC ppFstAW awcAa (MkSetFunExtEq (\_ MkAwCToAaRel -> MkTriCompRel MkDiagFstRel MkPPFstRel) (\_ (MkTriCompRel MkDiagFstRel MkPPFstRel) -> MkAwCToAaRel)) rEA_AW rDfEA rWAa)))
                                    gD1 = hpTrans hpACW (trReidxMono tp acw rHSwap rAcwA hToWAa) (preFwd (triReidxSquare tp acw awcAa dfACW ppFstAC (MkSetFunExtEq (\_ (MkTriCompRel MkACWRel MkAwCToAaRel) -> MkTriCompRel MkDiagFstRel MkPPFstRel) (\_ (MkTriCompRel MkDiagFstRel MkPPFstRel) -> MkTriCompRel MkACWRel MkAwCToAaRel)) rWAa rAcwA rEA_AC rD1))
                                    gD2 = hpTrans hpACW (trReidxMono tp acw rHSwap rAcwC (tmStrictR morH rDsC)) (preFwd (triReidxSquare tp acw dsAWC dfACW ppSndAC (MkSetFunExtEq (\_ (MkTriCompRel MkACWRel MkDiagSndRel) -> MkTriCompRel MkDiagFstRel MkPPSndRel) (\_ (MkTriCompRel MkDiagFstRel MkPPSndRel) -> MkTriCompRel MkACWRel MkDiagSndRel)) rDsC rAcwC rEC_AC rD2))
                                 in hpTrans hpACW (triMeetIntro tp mrD gD1 gD2) (preBwd (triReidxMeetEq tp dfACW mrAC rD1 rD2 rDfAC mrD))
            )
            ( \rAC12 rH1 rH2 mrAC_H ->
                case (trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a c) (TriPair a c)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(Proj12Rel (TriPair a c) (TriPair a c) w) @eAC1 p12AcAcW, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a c) (TriPair a c)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(Proj12Rel (TriPair a c) (TriPair a c) w) @eAC2 p12AcAcW, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) c) @eqPb dfAWC, trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcwToAwDiagRel a c w) @eqPb acwAwDiag) of
                    (MkSomeTriposPred @acA12 rA12, MkSomeTriposPred @acC12 rC12, MkSomeTriposPred @dfPb rDfPb, MkSomeTriposPred @adPb rADPb) ->
                        case (hpMeet hpAcAcW (allOk @acA12) (allOk @acC12), trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcAcWToAw1DiagRel a c w) @eqPb toAw1Diag, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcAcWToAw1DiagRel a c w) @eAW2 toAw1Diag, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcAcWToAw1DiagRel a c w) @eqDom toAw1Diag, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcAcWToAw1Aw2Rel a c w) @eAW1 toAw1Aw2, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcAcWToAw1Aw2Rel a c w) @eAW2 toAw1Aw2, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcAcWToAw1Aw2Rel a c w) @eqAW toAw1Aw2, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcAcWToAw1Aw2Rel a c w) @eqDom toAw1Aw2, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcAcWToAw1Aw2Rel a c w) @eqPb toAw1Aw2) of
                            (MkSomeMeet _ mrAC12 _, MkSomeTriposPred rDiagPb, MkSomeTriposPred rDiagEW, MkSomeTriposPred rDiagDom, MkSomeTriposPred @ta12 rTA12, MkSomeTriposPred @tw12 rTW12, MkSomeTriposPred @tAW rTAW, MkSomeTriposPred @tDom rTDom, MkSomeTriposPred rTPb) ->
                                case (hpMeet hpAcAcW (allOk @ta12) (allOk @tw12), hpMeet hpAcAcW (allOk @tAW) (allOk @tDom), trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a w) c) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(ACWRel a c w) @dfPb acw, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(Proj12Rel (TriPair a w) (TriPair a w) c) @eqPb p12AwAwC, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj13Rel (TriPair a w) (TriPair a w) c) @relH p13AwAwC, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj23Rel (TriPair a w) (TriPair a w) c) @relH p23AwAwC, trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj12Rel (TriPair a w) c c) @relH p12AwCC, trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair c c) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk c c okC okC) @(Proj23Rel (TriPair a w) c c) @eqC p23AwCC, trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj13Rel (TriPair a w) c c) @relH p13AwCC) of
                                    (MkSomeMeet _ mrTAW _, MkSomeMeet _ mrTPb _, MkSomeTriposPred rAcwDfPb, MkSomeTriposPred @xPb12 rXPb12, MkSomeTriposPred @xH13 rXH13, MkSomeTriposPred @xH23 rXH23, MkSomeTriposPred @yH12 rYH12, MkSomeTriposPred @yC23 rYC23, MkSomeTriposPred @yH13 rYH13) ->
                                        case (hpMeet hpAwAwC (allOk @xPb12) (allOk @xH13), hpMeet hpAwCC (allOk @yH12) (allOk @yC23), trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Proj13Rel (TriPair a c) (TriPair a c) w) @adPb p13AcAcW) of
                                            (MkSomeMeet @mExtL _ mrExtL _, MkSomeMeet @mExtR _ mrExtR _, MkSomeTriposPred rP13ADPb) ->
                                                case (trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(AcAcWToAw1Aw2CRel a c w) @xPb12 toAw1Aw2C, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(AcAcWToAw1Aw2CRel a c w) @xH13 toAw1Aw2C, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(AcAcWToAw1Aw2CRel a c w) @xH23 toAw1Aw2C, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(AcAcWToAw1Aw2CRel a c w) @mExtL toAw1Aw2C, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriTriple (TriPair a w) c c) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(AcAcWToAw2C1C2Rel a c w) @yH12 toAw2C1C2, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriTriple (TriPair a w) c c) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(AcAcWToAw2C1C2Rel a c w) @yC23 toAw2C1C2, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriTriple (TriPair a w) c c) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(AcAcWToAw2C1C2Rel a c w) @yH13 toAw2C1C2, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) w) @(TriTriple (TriPair a w) c c) @(TripleOk (TriPair a c) (TriPair a c) w (PairOk a c okA okC) (PairOk a c okA okC) okW) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(AcAcWToAw2C1C2Rel a c w) @mExtR toAw2C1C2) of
                                                    (MkSomeTriposPred @lxPb rLXPb, MkSomeTriposPred @lxH1 rLXH1, MkSomeTriposPred rLXH2, MkSomeTriposPred rLXM, MkSomeTriposPred @ryH1 rRYH1, MkSomeTriposPred @ryC rRYC, MkSomeTriposPred rRYH2, MkSomeTriposPred rRYM) ->
                                                        case (hpMeet hpAcAcW (allOk @lxPb) (allOk @lxH1), hpMeet hpAcAcW (allOk @ryH1) (allOk @ryC)) of
                                                            (MkSomeMeet _ mrLX _, MkSomeMeet _ mrRY _) ->
                                                                let hSwapToADPb = hpTrans hpACW (trReidxMono tp acw rHSwap rAcwDfPb (tmStrictL morH rDfPb)) (preBwd (triReidxCompExt tp acw dfAWC acwAwDiag (MkSetFunExtEq (\_ MkAcwToAwDiagRel -> MkTriCompRel MkACWRel MkDiagFstRel) (\_ (MkTriCompRel MkACWRel MkDiagFstRel) -> MkAcwToAwDiagRel)) rDfPb rAcwDfPb rADPb))
                                                                    toDiagPb = hpTrans hpAcAcW (triMeetR tp mrAC_H) (hpTrans hpAcAcW (trReidxMono tp p13AcAcW rH1 rP13ADPb hSwapToADPb) (preBwd (triReidxCompExt tp p13AcAcW acwAwDiag toAw1Diag (MkSetFunExtEq (\_ MkAcAcWToAw1DiagRel -> MkTriCompRel MkProj13Rel MkAcwToAwDiagRel) (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj13Rel MkAcwToAwDiagRel) -> MkAcAcWToAw1DiagRel)) rADPb rP13ADPb rDiagPb)))
                                                                    spAC12 = hpTrans hpAcAcW (triMeetL tp mrAC_H) (preFwd (triReidxMeetEq tp p12AcAcW mrAC rA12 rC12 rAC12 mrAC12))
                                                                    toTA12 = hpTrans hpAcAcW spAC12 (hpTrans hpAcAcW (triMeetL tp mrAC12) (preFwd (triReidxSquare tp p12AcAcW ppFstAC toAw1Aw2 ppFstAW (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPPFstRel) -> MkTriCompRel MkAcAcWToAw1Aw2Rel MkPPFstRel) (\_ (MkTriCompRel MkAcAcWToAw1Aw2Rel MkPPFstRel) -> MkTriCompRel MkProj12Rel MkPPFstRel)) rEA_AC rA12 rEA_AW rTA12)))
                                                                    toTW12 = hpTrans hpAcAcW toDiagPb (hpTrans hpAcAcW (trReidxMono tp toAw1Diag rDiagPb rDiagEW (hpTrans hpAW2 (triMeetL tp mrPb) (triMeetR tp mrAW))) (preFwd (triReidxSquare tp toAw1Diag ppSndAW toAw1Aw2 ppSndAW (MkSetFunExtEq (\_ (MkTriCompRel MkAcAcWToAw1DiagRel MkPPSndRel) -> MkTriCompRel MkAcAcWToAw1Aw2Rel MkPPSndRel) (\_ (MkTriCompRel MkAcAcWToAw1Aw2Rel MkPPSndRel) -> MkTriCompRel MkAcAcWToAw1DiagRel MkPPSndRel)) rEW_AW rDiagEW rEW_AW rTW12)))
                                                                    toTAW = hpTrans hpAcAcW (triMeetIntro tp mrTAW toTA12 toTW12) (preBwd (triReidxMeetEq tp toAw1Aw2 mrAW rTA12 rTW12 rTAW mrTAW))
                                                                    toTDom = hpTrans hpAcAcW toDiagPb (hpTrans hpAcAcW (trReidxMono tp toAw1Diag rDiagPb rDiagDom (triMeetR tp mrPb)) (preFwd (triReidxSquare tp toAw1Diag fstAW2 toAw1Aw2 fstAW2 (MkSetFunExtEq (\_ (MkTriCompRel MkAcAcWToAw1DiagRel MkFstRel) -> MkTriCompRel MkAcAcWToAw1Aw2Rel MkFstRel) (\_ (MkTriCompRel MkAcAcWToAw1Aw2Rel MkFstRel) -> MkTriCompRel MkAcAcWToAw1DiagRel MkFstRel)) rEqDom rDiagDom rEqDom rTDom)))
                                                                    toLXPb = hpTrans hpAcAcW (hpTrans hpAcAcW (triMeetIntro tp mrTPb toTAW toTDom) (preBwd (triReidxMeetEq tp toAw1Aw2 mrPb rTAW rTDom rTPb mrTPb))) (preFwd (triReidxCompExt tp toAw1Aw2C p12AwAwC toAw1Aw2 (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) MkAcAcWToAw1Aw2Rel -> MkTriCompRel MkAcAcWToAw1Aw2CRel MkProj12Rel) (\_ (MkTriCompRel MkAcAcWToAw1Aw2CRel MkProj12Rel) -> MkAcAcWToAw1Aw2Rel)) rXPb12 rLXPb rTPb))
                                                                    toLXH1 = hpTrans hpAcAcW (triMeetR tp mrAC_H) (preFwd (triReidxSquare tp p13AcAcW acw toAw1Aw2C p13AwAwC (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj13Rel MkACWRel) -> MkTriCompRel MkAcAcWToAw1Aw2CRel MkProj13Rel) (\_ (MkTriCompRel MkAcAcWToAw1Aw2CRel MkProj13Rel) -> MkTriCompRel MkProj13Rel MkACWRel)) rHSwap rH1 rXH13 rLXH1))
                                                                    toRYH1 = hpTrans hpAcAcW (hpTrans hpAcAcW (triMeetIntro tp mrLX toLXPb toLXH1) (preBwd (triReidxMeetEq tp toAw1Aw2C mrExtL rLXPb rLXH1 rLXM mrLX))) (hpTrans hpAcAcW (trReidxMono tp toAw1Aw2C rLXM rLXH2 (tmExtL morH rXPb12 rXH13 rXH23 mrExtL)) (preFwd (triReidxSquare tp toAw1Aw2C p23AwAwC toAw2C1C2 p12AwCC (MkSetFunExtEq (\_ (MkTriCompRel MkAcAcWToAw1Aw2CRel MkProj23Rel) -> MkTriCompRel MkAcAcWToAw2C1C2Rel MkProj12Rel) (\_ (MkTriCompRel MkAcAcWToAw2C1C2Rel MkProj12Rel) -> MkTriCompRel MkAcAcWToAw1Aw2CRel MkProj23Rel)) rXH23 rLXH2 rYH12 rRYH1)))
                                                                    toRYC = hpTrans hpAcAcW spAC12 (hpTrans hpAcAcW (triMeetR tp mrAC12) (preFwd (triReidxSquare tp p12AcAcW ppSndAC toAw2C1C2 p23AwCC (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPPSndRel) -> MkTriCompRel MkAcAcWToAw2C1C2Rel MkProj23Rel) (\_ (MkTriCompRel MkAcAcWToAw2C1C2Rel MkProj23Rel) -> MkTriCompRel MkProj12Rel MkPPSndRel)) rEC_AC rC12 rYC23 rRYC)))
                                                                 in hpTrans hpAcAcW (hpTrans hpAcAcW (triMeetIntro tp mrRY toRYH1 toRYC) (preBwd (triReidxMeetEq tp toAw2C1C2 mrExtR rRYH1 rRYC rRYM mrRY))) (hpTrans hpAcAcW (trReidxMono tp toAw2C1C2 rRYM rRYH2 (tmExtR morH rYH12 rYC23 rYH13 mrExtR)) (preFwd (triReidxSquare tp toAw2C1C2 p13AwCC p23AcAcW acw (MkSetFunExtEq (\_ (MkTriCompRel MkAcAcWToAw2C1C2Rel MkProj13Rel) -> MkTriCompRel MkProj23Rel MkACWRel) (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) (MkTriCompRel MkProj23Rel MkACWRel) -> MkTriCompRel MkAcAcWToAw2C1C2Rel MkProj13Rel)) rYH13 rRYH2 rHSwap rH2)))
            )
            ( \rH1 rW23 rH2 mrHW ->
                case (trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) c) @eqPb dfAWC, trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcwToAwDiagRel a c w) @eqPb acwAwDiag) of
                    (MkSomeTriposPred @dfPb rDfPb, MkSomeTriposPred @adPb rADPb) ->
                        case (trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a w) c) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(ACWRel a c w) @dfPb acw, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Proj12Rel (TriPair a c) w w) @adPb p12AcWW, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcWWToAw1DiagRel a c w) @eqPb toW_Aw1Diag, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcWWToAw1DiagRel a c w) @eAW1 toW_Aw1Diag, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcWWToAw1DiagRel a c w) @eqDom toW_Aw1Diag, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcWWToAw1Aw2Rel a c w) @eAW1 toW_Aw1Aw2, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcWWToAw1Aw2Rel a c w) @eAW2 toW_Aw1Aw2, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcWWToAw1Aw2Rel a c w) @eqAW toW_Aw1Aw2, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcWWToAw1Aw2Rel a c w) @eqDom toW_Aw1Aw2, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(AcWWToAw1Aw2Rel a c w) @eqPb toW_Aw1Aw2) of
                            (MkSomeTriposPred rAcwDfPb, MkSomeTriposPred rP12ADPb, MkSomeTriposPred rDiagPb, MkSomeTriposPred rDiagEA, MkSomeTriposPred rDiagDom, MkSomeTriposPred @ta12 rTA12, MkSomeTriposPred @tw12 rTW12, MkSomeTriposPred @tAW rTAW, MkSomeTriposPred @tDom rTDom, MkSomeTriposPred rTPb) ->
                                case (hpMeet hpAcWW (allOk @ta12) (allOk @tw12), hpMeet hpAcWW (allOk @tAW) (allOk @tDom), trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(Proj12Rel (TriPair a w) (TriPair a w) c) @eqPb p12AwAwC, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj13Rel (TriPair a w) (TriPair a w) c) @relH p13AwAwC, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj23Rel (TriPair a w) (TriPair a w) c) @relH p23AwAwC) of
                                    (MkSomeMeet _ mrTAW _, MkSomeMeet _ mrTPb _, MkSomeTriposPred @xPb12 rXPb12, MkSomeTriposPred @xH13 rXH13, MkSomeTriposPred @xH23 rXH23) ->
                                        case hpMeet hpAwAwC (allOk @xPb12) (allOk @xH13) of
                                            MkSomeMeet @mExtL _ mrExtL _ ->
                                                case (trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(AcWWToAw1Aw2CRel a c w) @xPb12 toW_Aw1Aw2C, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(AcWWToAw1Aw2CRel a c w) @xH13 toW_Aw1Aw2C, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(AcWWToAw1Aw2CRel a c w) @xH23 toW_Aw1Aw2C, trReidxTot tp @(TriTriple (TriPair a c) w w) @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a c) w w (PairOk a c okA okC) okW okW) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(AcWWToAw1Aw2CRel a c w) @mExtL toW_Aw1Aw2C) of
                                                    (MkSomeTriposPred @lxPb rLXPb, MkSomeTriposPred @lxH1 rLXH1, MkSomeTriposPred rLXH2, MkSomeTriposPred rLXM) ->
                                                        case hpMeet hpAcWW (allOk @lxPb) (allOk @lxH1) of
                                                            MkSomeMeet _ mrLX _ ->
                                                                let hSwapToADPb = hpTrans hpACW (trReidxMono tp acw rHSwap rAcwDfPb (tmStrictL morH rDfPb)) (preBwd (triReidxCompExt tp acw dfAWC acwAwDiag (MkSetFunExtEq (\_ MkAcwToAwDiagRel -> MkTriCompRel MkACWRel MkDiagFstRel) (\_ (MkTriCompRel MkACWRel MkDiagFstRel) -> MkAcwToAwDiagRel)) rDfPb rAcwDfPb rADPb))
                                                                    toDiagPb = hpTrans hpAcWW (triMeetL tp mrHW) (hpTrans hpAcWW (trReidxMono tp p12AcWW rH1 rP12ADPb hSwapToADPb) (preBwd (triReidxCompExt tp p12AcWW acwAwDiag toW_Aw1Diag (MkSetFunExtEq (\_ MkAcWWToAw1DiagRel -> MkTriCompRel MkProj12Rel MkAcwToAwDiagRel) (\_ (MkTriCompRel MkProj12Rel MkAcwToAwDiagRel) -> MkAcWWToAw1DiagRel)) rADPb rP12ADPb rDiagPb)))
                                                                    toTA12 = hpTrans hpAcWW toDiagPb (hpTrans hpAcWW (trReidxMono tp toW_Aw1Diag rDiagPb rDiagEA (hpTrans hpAW2 (triMeetL tp mrPb) (triMeetL tp mrAW))) (preFwd (triReidxSquare tp toW_Aw1Diag ppFstAW toW_Aw1Aw2 ppFstAW (MkSetFunExtEq (\_ (MkTriCompRel MkAcWWToAw1DiagRel MkPPFstRel) -> MkTriCompRel MkAcWWToAw1Aw2Rel MkPPFstRel) (\_ (MkTriCompRel MkAcWWToAw1Aw2Rel MkPPFstRel) -> MkTriCompRel MkAcWWToAw1DiagRel MkPPFstRel)) rEA_AW rDiagEA rEA_AW rTA12)))
                                                                    toTW12 = hpTrans hpAcWW (triMeetR tp mrHW) (preFwd (triReidxCompExt tp toW_Aw1Aw2 ppSndAW p23AcWW (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkAcWWToAw1Aw2Rel MkPPSndRel) (\_ (MkTriCompRel MkAcWWToAw1Aw2Rel MkPPSndRel) -> MkProj23Rel)) rEW_AW rTW12 rW23))
                                                                    toTAW = hpTrans hpAcWW (triMeetIntro tp mrTAW toTA12 toTW12) (preBwd (triReidxMeetEq tp toW_Aw1Aw2 mrAW rTA12 rTW12 rTAW mrTAW))
                                                                    toTDom = hpTrans hpAcWW toDiagPb (hpTrans hpAcWW (trReidxMono tp toW_Aw1Diag rDiagPb rDiagDom (triMeetR tp mrPb)) (preFwd (triReidxSquare tp toW_Aw1Diag fstAW2 toW_Aw1Aw2 fstAW2 (MkSetFunExtEq (\_ (MkTriCompRel MkAcWWToAw1DiagRel MkFstRel) -> MkTriCompRel MkAcWWToAw1Aw2Rel MkFstRel) (\_ (MkTriCompRel MkAcWWToAw1Aw2Rel MkFstRel) -> MkTriCompRel MkAcWWToAw1DiagRel MkFstRel)) rEqDom rDiagDom rEqDom rTDom)))
                                                                    toLXPb = hpTrans hpAcWW (hpTrans hpAcWW (triMeetIntro tp mrTPb toTAW toTDom) (preBwd (triReidxMeetEq tp toW_Aw1Aw2 mrPb rTAW rTDom rTPb mrTPb))) (preFwd (triReidxCompExt tp toW_Aw1Aw2C p12AwAwC toW_Aw1Aw2 (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkAcWWToAw1Aw2Rel -> MkTriCompRel MkAcWWToAw1Aw2CRel MkProj12Rel) (\_ (MkTriCompRel MkAcWWToAw1Aw2CRel MkProj12Rel) -> MkAcWWToAw1Aw2Rel)) rXPb12 rLXPb rTPb))
                                                                    toLXH1 = hpTrans hpAcWW (triMeetL tp mrHW) (preFwd (triReidxSquare tp p12AcWW acw toW_Aw1Aw2C p13AwAwC (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkACWRel) -> MkTriCompRel MkAcWWToAw1Aw2CRel MkProj13Rel) (\_ (MkTriCompRel MkAcWWToAw1Aw2CRel MkProj13Rel) -> MkTriCompRel MkProj12Rel MkACWRel)) rHSwap rH1 rXH13 rLXH1))
                                                                 in hpTrans hpAcWW (hpTrans hpAcWW (triMeetIntro tp mrLX toLXPb toLXH1) (preBwd (triReidxMeetEq tp toW_Aw1Aw2C mrExtL rLXPb rLXH1 rLXM mrLX))) (hpTrans hpAcWW (trReidxMono tp toW_Aw1Aw2C rLXM rLXH2 (tmExtL morH rXPb12 rXH13 rXH23 mrExtL)) (preFwd (triReidxSquare tp toW_Aw1Aw2C p23AwAwC p13AcWW acw (MkSetFunExtEq (\_ (MkTriCompRel MkAcWWToAw1Aw2CRel MkProj23Rel) -> MkTriCompRel MkProj13Rel MkACWRel) (\_ (MkTriCompRel MkProj13Rel MkACWRel) -> MkTriCompRel MkAcWWToAw1Aw2CRel MkProj23Rel)) rXH23 rLXH2 rHSwap rH2)))
            )

-- | Forward transpose of @f* -| Pi_f@: from @h : f*(W, q) -> (C, p)@ over @A@ to @h^ : (W, q) -> (Pi_f(p), pi)@ over @B@.
triPullPiFwd ::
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
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fxW :: TPred prop (TriPair (TriPair a w) a)}
        {fyW :: TPred prop (TriPair (TriPair a w) a)}
        {fstAW :: TPred prop (TriPair (TriPair a w) a)}
        {sxW :: TPred prop (TriPair (TriPair a w) w)}
        {syW :: TPred prop (TriPair (TriPair a w) w)}
        {sndAW :: TPred prop (TriPair (TriPair a w) w)}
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
        {relPiProj :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {relH :: TPred prop (TriPair (TriPair a w) c)}
        {relHSwap :: TPred prop (TriPair (TriPair a c) w)}
        {eqWW :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {dom2' :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {eqDomL :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {r12L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {ev13L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {imp12L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {imp21L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {iffL :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {allLam :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {relLam :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {pq :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {plam :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {relPair :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fxW fyW fstAW ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sxW syW sndAW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB fstAW relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB sndAW relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb fstAW p1a p1b p1m p1 ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriFstSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow fb1 fb2 fstBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
    TriCompSpec prop meetR reidxR exR (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB eqPi fstBP pr12 pr23 prm relPiProj ->
    TriSliceMor prop ent meetR reidxR exR a okA eqA (TriPair a w) (PairOk a w okA okW) eqPb p1 c okC eqC relP relH ->
    reidxR (TriPair (TriPair a c) w) (TriPair (TriPair a w) c) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (ACWRel a c w) relH relHSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a c) w (PairOk a c okA okC) okW eqW domP evTr relHSwap eqWW dom2' eqDomL r12L ev13L imp12L imp21L iffL allLam relLam ->
    TriPairMorSpec prop meetR reidxR w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c))) relQ relLam pq plam relPair ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi relPiProj relPair
triPullPiFwd tp pc morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp spP1 prodAC powSp prodBP fstSp secSp@(MkTriPiSecSpec (MkTriPiFibSpec rFAb rPCa mrFP rEv13 irFib aFib) (MkTriPiSglSpec rEv1 rEv2 mrEv12 rEqC23 irSgl aSgl rSecSgl) (MkTriPiTotSpec eExC rF12 rEx13 irTot aTot) mrFibSgl mrIsSec) subSp spProj slH rHSwap lamSp@(MkTriLamSpec _ _ _ rR12L rEv13L iffL aAllLam mrLam) pairSp@(MkTriPairMorSpec rPQ rPLam mrPair) =
    let morH = tsmMor slH
        objPi = triPiObj tp morF morP prodAC powSp prodBP secSp subSp
        inclM = triPiInclMor tp morF morP prodAC powSp prodBP secSp subSp
        fstM = triFstMor tp (tmCod morF) (triPowObj tp powSp) prodBP fstSp
        acw = acwSetFun @a @c @w @okA @okC @okW
        hpWBS = trFiber tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))
        hpWS = trFiber tp @(TriPair w (TPred prop (TriPair a c))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))
        hpACWBS = trFiber tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))
        hpAWB3 = trFiber tp @(TriTriple a w b) @(TripleOk a w b okA okW okB)
        hpQWS = trFiber tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))))
        hpAWBS = trFiber tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))
        hpQAcWbs = trFiber tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))
        hpAWB = trFiber tp @(TriPair (TriPair a w) b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB)
        hpAW = trFiber tp @(TriPair a w) @(PairOk a w okA okW)
        hpAwCC = trFiber tp @(TriTriple (TriPair a w) c c) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC)
        dfAWC = diagFstSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
        p12AwCC = proj12SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
        p23AwCC = proj23SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
        p13AwCC = proj13SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
        -- 1. Build morLam : W -> P(A x C) via triPullPiLamMor
        morLam = triPullPiLamMor tp pc (tmDom morF) (tmDom morP) (tmDom morQ) prodAW eqSp prodAC powSp morH rHSwap lamSp
        -- 2. Pair <q, lamH> : W -> B x P(A x C)
        morPair = triPairMor tp morQ morLam prodBP pairSp
        -- 3. Factor morPair into sub-PER Pi_f(p) by proving relPair |- snd*(isSec)
        sndWBS = sndSetFun @w @(TriPair b (TPred prop (TriPair a c))) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        sndBS = sndSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        sndWS = sndSetFun @w @(TPred prop (TriPair a c)) @okW @(AllOk (TPred prop (TriPair a c)))
        pairF = pairFSetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        pairG = pairGSetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        p23ACB = proj23SetFun @(TriPair a c) @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okB @(AllOk (TPred prop (TriPair a c)))
        p13ACB = proj13SetFun @(TriPair a c) @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okB @(AllOk (TPred prop (TriPair a c)))
        p23ACWBS = proj23SetFun @(TriPair a c) @w @(TriPair b (TPred prop (TriPair a c))) @(PairOk a c okA okC) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        p23ACWS = proj23SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p12ACWS = proj12SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p13ACWS = proj13SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        acbAb = acbToAbSetFun @a @c @b @(TPred prop (TriPair a c)) @okA @okC @okB @(AllOk (TPred prop (TriPair a c)))
        acbCa = acbToCaSetFun @a @c @b @(TPred prop (TriPair a c)) @okA @okC @okB @(AllOk (TPred prop (TriPair a c)))
        acWbsAcbs :: SetFun (TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (AcWbsToAcbsRel a c w b (TPred prop (TriPair a c)))
        acWbsAcbs = MkSetFun (\(MkTripleOk (MkPairOk oa oc) _ (MkPairOk ob os)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc) ob os) MkAcWbsToAcbsRel) (\_ MkAcWbsToAcbsRel MkAcWbsToAcbsRel -> Refl) (\(MkTripleOk oac _ (MkPairOk ob os)) MkAcWbsToAcbsRel -> MkTripleOk oac ob os)
        acWbsAcws :: SetFun (TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (AcWbsToAcwsRel a c w b (TPred prop (TriPair a c)))
        acWbsAcws = MkSetFun (\(MkTripleOk (MkPairOk oa oc) ow (MkPairOk _ os)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc) ow os) MkAcWbsToAcwsRel) (\_ MkAcWbsToAcwsRel MkAcWbsToAcwsRel -> Refl) (\(MkTripleOk oac ow (MkPairOk _ os)) MkAcWbsToAcwsRel -> MkTripleOk oac ow os)
        acWbsAwb :: SetFun (TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) (TriTriple a w b) (TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk a w b okA okW okB) (AcWbsToAwbRel a c w b (TPred prop (TriPair a c)))
        acWbsAwb = MkSetFun (\(MkTripleOk (MkPairOk oa _) ow (MkPairOk ob _)) -> MkSomeRelOut (MkTripleOk oa ow ob) MkAcWbsToAwbRel) (\_ MkAcWbsToAwbRel MkAcWbsToAwbRel -> Refl) (\(MkTripleOk (MkPairOk oa _) ow (MkPairOk ob _)) MkAcWbsToAwbRel -> MkTripleOk oa ow ob)
        acWbsAwc :: SetFun (TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) (TriPair (TriPair a w) c) (TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (AcWbsToAwcRel a c w b (TPred prop (TriPair a c)))
        acWbsAwc = MkSetFun (\(MkTripleOk (MkPairOk oa oc) ow (MkPairOk _ _)) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) oc) MkAcWbsToAwcRel) (\_ MkAcWbsToAwcRel MkAcWbsToAwcRel -> Refl) (\(MkTripleOk (MkPairOk oa oc) ow _) MkAcWbsToAwcRel -> MkPairOk (MkPairOk oa ow) oc)
        acWbsAcw :: SetFun (TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) (TriPair (TriPair a c) w) (TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AcWbsToAcwRel a c w b (TPred prop (TriPair a c)))
        acWbsAcw = MkSetFun (\(MkTripleOk (MkPairOk oa oc) ow (MkPairOk _ _)) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc) ow) MkAcWbsToAcwRel) (\_ MkAcWbsToAcwRel MkAcWbsToAcwRel -> Refl) (\(MkTripleOk (MkPairOk oa oc) ow _) MkAcWbsToAcwRel -> MkPairOk (MkPairOk oa oc) ow)
        pbFibW :: SetPullback (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (TriPair w (TriPair b (TPred prop (TriPair a c)))) (TriPair b (TPred prop (TriPair a c))) (TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (Proj23Rel (TriPair a c) b (TPred prop (TriPair a c))) (SndRel w (TriPair b (TPred prop (TriPair a c)))) (AcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) (Proj23Rel (TriPair a c) w (TriPair b (TPred prop (TriPair a c))))
        pbFibW = MkSetPullback p23ACB sndWBS acWbsAcbs p23ACWBS (\_ MkAcWbsToAcbsRel MkProj23Rel MkProj23Rel MkSndRel -> Refl) (\(MkTripleOk (MkPairOk oa oc) _ _) (MkPairOk ow (MkPairOk ob os)) MkProj23Rel MkSndRel -> MkSomePbWitness (MkTripleOk (MkPairOk oa oc) ow (MkPairOk ob os)) MkAcWbsToAcbsRel MkProj23Rel)
        q4S = q4SetFun @a @c @c @(TPred prop (TriPair a c)) @okA @okC @okC @(AllOk (TPred prop (TriPair a c)))
        q4WS = q4SetFun @a @c @c @(TriPair w (TPred prop (TriPair a c))) @okA @okC @okC @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))
        qWsS :: SetFun (TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) (TriQuad a c c (TPred prop (TriPair a c))) (QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (QAccWsToSRel a c w (TPred prop (TriPair a c)))
        qWsS = MkSetFun (\(MkQuadOk oa oc1 oc2 (MkPairOk _ os)) -> MkSomeRelOut (MkQuadOk oa oc1 oc2 os) MkQAccWsToSRel) (\_ MkQAccWsToSRel MkQAccWsToSRel -> Refl) (\(MkQuadOk oa oc1 oc2 (MkPairOk _ os)) MkQAccWsToSRel -> MkQuadOk oa oc1 oc2 os)
        qWs1 :: SetFun (TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (QAccWsToAc1wsRel a c w (TPred prop (TriPair a c)))
        qWs1 = MkSetFun (\(MkQuadOk oa oc1 _ (MkPairOk ow os)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc1) ow os) MkQAccWsToAc1wsRel) (\_ MkQAccWsToAc1wsRel MkQAccWsToAc1wsRel -> Refl) (\(MkQuadOk oa oc1 _ (MkPairOk ow os)) MkQAccWsToAc1wsRel -> MkTripleOk (MkPairOk oa oc1) ow os)
        qWs2 :: SetFun (TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (QAccWsToAc2wsRel a c w (TPred prop (TriPair a c)))
        qWs2 = MkSetFun (\(MkQuadOk oa _ oc2 (MkPairOk ow os)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc2) ow os) MkQAccWsToAc2wsRel) (\_ MkQAccWsToAc2wsRel MkQAccWsToAc2wsRel -> Refl) (\(MkQuadOk oa _ oc2 (MkPairOk ow os)) MkQAccWsToAc2wsRel -> MkTripleOk (MkPairOk oa oc2) ow os)
        qWsAwcc :: SetFun (TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) (TriTriple (TriPair a w) c c) (QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) (QAccWsToAwccRel a c w (TPred prop (TriPair a c)))
        qWsAwcc = MkSetFun (\(MkQuadOk oa oc1 oc2 (MkPairOk ow _)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa ow) oc1 oc2) MkQAccWsToAwccRel) (\_ MkQAccWsToAwccRel MkQAccWsToAwccRel -> Refl) (\(MkQuadOk oa oc1 oc2 (MkPairOk ow _)) MkQAccWsToAwccRel -> MkTripleOk (MkPairOk oa ow) oc1 oc2)
        pbSglW :: SetPullback (TriQuad a c c (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) (QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) (Q4Rel a c c (TPred prop (TriPair a c))) (SndRel w (TPred prop (TriPair a c))) (QAccWsToSRel a c w (TPred prop (TriPair a c))) (Q4Rel a c c (TriPair w (TPred prop (TriPair a c))))
        pbSglW = MkSetPullback q4S sndWS qWsS q4WS (\_ MkQAccWsToSRel MkQ4Rel MkQ4Rel MkSndRel -> Refl) (\(MkQuadOk oa oc1 oc2 _) (MkPairOk ow os) MkQ4Rel MkSndRel -> MkSomePbWitness (MkQuadOk oa oc1 oc2 (MkPairOk ow os)) MkQAccWsToSRel MkQ4Rel)
        p23ABS = proj23SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))
        p12ABS = proj12SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))
        p13ABS = proj13SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))
        p23AWBS = proj23SetFun @a @w @(TriPair b (TPred prop (TriPair a c))) @okA @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        awbsAbs :: SetFun (TriTriple a w (TriPair b (TPred prop (TriPair a c)))) (TriTriple a b (TPred prop (TriPair a c))) (TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) (AWbsToAbsRel a w b (TPred prop (TriPair a c)))
        awbsAbs = MkSetFun (\(MkTripleOk oa _ (MkPairOk ob os)) -> MkSomeRelOut (MkTripleOk oa ob os) MkAWbsToAbsRel) (\_ MkAWbsToAbsRel MkAWbsToAbsRel -> Refl) (\(MkTripleOk oa _ (MkPairOk ob os)) MkAWbsToAbsRel -> MkTripleOk oa ob os)
        awbsAwb :: SetFun (TriTriple a w (TriPair b (TPred prop (TriPair a c)))) (TriPair (TriPair a w) b) (TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (AWbsToAwbRel a w b (TPred prop (TriPair a c)))
        awbsAwb = MkSetFun (\(MkTripleOk oa ow (MkPairOk ob _)) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) ob) MkAWbsToAwbRel) (\_ MkAWbsToAwbRel MkAWbsToAwbRel -> Refl) (\(MkTripleOk oa ow (MkPairOk ob _)) MkAWbsToAwbRel -> MkPairOk (MkPairOk oa ow) ob)
        awbsAw :: SetFun (TriTriple a w (TriPair b (TPred prop (TriPair a c)))) (TriPair a w) (TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk a w okA okW) (AWbsToAwRel a w b (TPred prop (TriPair a c)))
        awbsAw = MkSetFun (\(MkTripleOk oa ow (MkPairOk _ _)) -> MkSomeRelOut (MkPairOk oa ow) MkAWbsToAwRel) (\_ MkAWbsToAwRel MkAWbsToAwRel -> Refl) (\(MkTripleOk oa ow _) MkAWbsToAwRel -> MkPairOk oa ow)
        pbTotW :: SetPullback (TriTriple a b (TPred prop (TriPair a c))) (TriPair w (TriPair b (TPred prop (TriPair a c)))) (TriPair b (TPred prop (TriPair a c))) (TriTriple a w (TriPair b (TPred prop (TriPair a c)))) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) (PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (Proj23Rel a b (TPred prop (TriPair a c))) (SndRel w (TriPair b (TPred prop (TriPair a c)))) (AWbsToAbsRel a w b (TPred prop (TriPair a c))) (Proj23Rel a w (TriPair b (TPred prop (TriPair a c))))
        pbTotW = MkSetPullback p23ABS sndWBS awbsAbs p23AWBS (\_ MkAWbsToAbsRel MkProj23Rel MkProj23Rel MkSndRel -> Refl) (\(MkTripleOk oa _ _) (MkPairOk ow (MkPairOk ob os)) MkProj23Rel MkSndRel -> MkSomePbWitness (MkTripleOk oa ow (MkPairOk ob os)) MkAWbsToAbsRel MkProj23Rel)
        qAwc :: SetFun (TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) (TriPair (TriPair a w) c) (QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (QAcWbsToAwcRel a c w b (TPred prop (TriPair a c)))
        qAwc = MkSetFun (\(MkQuadOk oa oc ow (MkPairOk _ _)) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) oc) MkQAcWbsToAwcRel) (\_ MkQAcWbsToAwcRel MkQAcWbsToAwcRel -> Refl) (\(MkQuadOk oa oc ow _) MkQAcWbsToAwcRel -> MkPairOk (MkPairOk oa ow) oc)
        qAcws :: SetFun (TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (QAcWbsToAcwsRel a c w b (TPred prop (TriPair a c)))
        qAcws = MkSetFun (\(MkQuadOk oa oc ow (MkPairOk _ os)) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc) ow os) MkQAcWbsToAcwsRel) (\_ MkQAcWbsToAcwsRel MkQAcWbsToAcwsRel -> Refl) (\(MkQuadOk oa oc ow (MkPairOk _ os)) MkQAcWbsToAcwsRel -> MkTripleOk (MkPairOk oa oc) ow os)
        qAcs :: SetFun (TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (QAcWbsToAcsRel a c w b (TPred prop (TriPair a c)))
        qAcs = MkSetFun (\(MkQuadOk oa oc _ (MkPairOk _ os)) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc) os) MkQAcWbsToAcsRel) (\_ MkQAcWbsToAcsRel MkQAcWbsToAcsRel -> Refl) (\(MkQuadOk oa oc _ (MkPairOk _ os)) MkQAcWbsToAcsRel -> MkPairOk (MkPairOk oa oc) os)
        qAWbs :: SetFun (TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) (TriTriple a w (TriPair b (TPred prop (TriPair a c)))) (QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (QAcWbsToAWbsRel a c w b (TPred prop (TriPair a c)))
        qAWbs = MkSetFun (\(MkQuadOk oa _ ow (MkPairOk ob os)) -> MkSomeRelOut (MkTripleOk oa ow (MkPairOk ob os)) MkQAcWbsToAWbsRel) (\_ MkQAcWbsToAWbsRel MkQAcWbsToAWbsRel -> Refl) (\(MkQuadOk oa _ ow obs) MkQAcWbsToAWbsRel -> MkTripleOk oa ow obs)
        fstAWC = fstSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
        pbTotC :: SetPullback (TriPair (TriPair a w) c) (TriTriple a w (TriPair b (TPred prop (TriPair a c)))) (TriPair a w) (TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk a w okA okW) (QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (FstRel (TriPair a w) c) (AWbsToAwRel a w b (TPred prop (TriPair a c))) (QAcWbsToAwcRel a c w b (TPred prop (TriPair a c))) (QAcWbsToAWbsRel a c w b (TPred prop (TriPair a c)))
        pbTotC = MkSetPullback fstAWC awbsAw qAwc qAWbs (\_ MkQAcWbsToAwcRel MkQAcWbsToAWbsRel MkFstRel MkAWbsToAwRel -> Refl) (\(MkPairOk (MkPairOk oa ow) oc) (MkTripleOk _ _ (MkPairOk ob os)) MkFstRel MkAWbsToAwRel -> MkSomePbWitness (MkQuadOk oa oc ow (MkPairOk ob os)) MkQAcWbsToAwcRel MkQAcWbsToAWbsRel)
        diagAW = diagSetFun @(TriPair a w) @(PairOk a w okA okW)
        awbAw :: SetFun (TriTriple a w b) (TriPair a w) (TripleOk a w b okA okW okB) (PairOk a w okA okW) (AwbToAwRel a w b)
        awbAw = MkSetFun (\(MkTripleOk oa ow _) -> MkSomeRelOut (MkPairOk oa ow) MkAwbToAwRel) (\_ MkAwbToAwRel MkAwbToAwRel -> Refl) (\(MkTripleOk oa ow _) MkAwbToAwRel -> MkPairOk oa ow)
        p23AWB3 = proj23SetFun @a @w @b @okA @okW @okB
        p13AWB3 = proj13SetFun @a @w @b @okA @okW @okB
        awcCa :: SetFun (TriPair (TriPair a w) c) (TriPair c a) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk c a okC okA) (AwCToCaRel a w c)
        awcCa = MkSetFun (\(MkPairOk (MkPairOk oa _) oc) -> MkSomeRelOut (MkPairOk oc oa) MkAwCToCaRel) (\_ MkAwCToCaRel MkAwCToCaRel -> Refl) (\(MkPairOk (MkPairOk oa _) oc) MkAwCToCaRel -> MkPairOk oc oa)
        awAb = awBToAbSetFun @a @w @b @okA @okW @okB
        awWb = awBToWbSetFun @a @w @b @okA @okW @okB
        fstAWB = fstSetFun @(TriPair a w) @b @(PairOk a w okA okW) @okB
        acSFst = acSFstSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))
        morHat =
            case (trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel w (TriPair b (TPred prop (TriPair a c)))) @isSec sndWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel w (TriPair b (TPred prop (TriPair a c)))) @mFibSgl sndWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel w (TriPair b (TPred prop (TriPair a c)))) @secFib sndWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel w (TriPair b (TPred prop (TriPair a c)))) @secSgl sndWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel w (TriPair b (TPred prop (TriPair a c)))) @secTot sndWBS, trReidxTot tp @(TriPair a w) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk a w okA okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagRel (TriPair a w)) @eqPb diagAW) of
                (MkSomeTriposPred rSndIsSec, MkSomeTriposPred @wFS rWFS, MkSomeTriposPred @wSF rWSF, MkSomeTriposPred @wSS rWSS, MkSomeTriposPred @wST rWST, MkSomeTriposPred @dPb rDPb) ->
                    case (hpMeet hpWBS (allOk @wSF) (allOk @wSS), hpMeet hpWBS (allOk @wFS) (allOk @wST)) of
                        (MkSomeMeet _ mrWFS _, MkSomeMeet _ mrWSec _) ->
                            let
                                -- 3a. relPair |- snd*(secFib)
                                toW_SF =
                                    case (trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(AcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @fibImp acWbsAcbs, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @relPair p23ACWBS, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(AcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @ev13 acWbsAcbs, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(AcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @mFP acWbsAcbs, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(AcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @fAb acWbsAcbs, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(AcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @pCa acWbsAcbs) of
                                        (MkSomeTriposPred @rFImp rRFImp, MkSomeTriposPred @p23P rP23P, MkSomeTriposPred @rFEv rRFEv, MkSomeTriposPred @rFMFP rRFMFP, MkSomeTriposPred @rFFAb rRFFAb, MkSomeTriposPred @rFPCa rRFPCa) ->
                                            case (trForallTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @rFImp p23ACWBS, hpImp hpACWBS (allOk @rFEv) (allOk @rFMFP), hpMeet hpACWBS (allOk @p23P) (allOk @rFEv), hpMeet hpACWBS (allOk @rFFAb) (allOk @rFPCa), trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) @allLam p23ACWS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TPred prop (TriPair a c))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(PairGRel w b (TPred prop (TriPair a c))) @allLam pairG) of
                                                (MkSomeTriposPred aRFib, MkSomeImp _ irRFib, MkSomeMeet _ mrPEv _, MkSomeMeet _ mrFFP _, MkSomeTriposPred @p23AL rP23AL, MkSomeTriposPred @pgAL rPGAL) ->
                                                    case (trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @pgAL p23ACWBS, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(AcWbsToAcwsRel a c w b (TPred prop (TriPair a c))) @p23AL acWbsAcws, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(AcWbsToAcwsRel a c w b (TPred prop (TriPair a c))) @iffL acWbsAcws, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(AcWbsToAcwsRel a c w b (TPred prop (TriPair a c))) @r12L acWbsAcws, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(AcWbsToAcwsRel a c w b (TPred prop (TriPair a c))) @ev13L acWbsAcws, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(AcWbsToAwcRel a c w b (TPred prop (TriPair a c))) @relH acWbsAwc) of
                                                        (MkSomeTriposPred rP23PGAL, MkSomeTriposPred rAcwsAL, MkSomeTriposPred rAcwsIff, MkSomeTriposPred @fa1 rFA1, MkSomeTriposPred @fa2 rFA2, MkSomeTriposPred rFAwcH) ->
                                                            case (triIffTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @fa1 @fa2, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) c) @eqPb dfAWC, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair a w) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk a w okA okW) @(FstRel (TriPair a w) c) @dPb fstAWC, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair c a) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk c a okC okA) @(AwCToCaRel a w c) @relP awcCa, trReidxTot tp @(TriTriple a w b) @(TriPair a w) @(TripleOk a w b okA okW okB) @(PairOk a w okA okW) @(AwbToAwRel a w b) @dPb awbAw, trReidxTot tp @(TriTriple a w b) @(TriPair w b) @(TripleOk a w b okA okW okB) @(PairOk w b okW okB) @(Proj23Rel a w b) @relQ p23AWB3, trReidxTot tp @(TriTriple a w b) @(TriPair a b) @(TripleOk a w b okA okW okB) @(PairOk a b okA okB) @(Proj13Rel a w b) @relF p13AWB3) of
                                                                (MkSome3 iffF, MkSomeTriposPred rDfPb, MkSomeTriposPred @fstDPb rFstDPb, MkSomeTriposPred @awcP rAwcP, MkSomeTriposPred @d12 rD12, MkSomeTriposPred @q23 rQ23, MkSomeTriposPred @f13 rF13) ->
                                                                    case (hpMeet hpAWB3 (allOk @d12) (allOk @q23), trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(AcWbsToAwcRel a c w b (TPred prop (TriPair a c))) @fstDPb acWbsAwc, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(AcWbsToAwcRel a c w b (TPred prop (TriPair a c))) @awcP acWbsAwc, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @pq p23ACWBS) of
                                                                        (MkSomeMeet @mDQ _ mrDQ _, MkSomeTriposPred rFAwcDPb, MkSomeTriposPred rFAwcP, MkSomeTriposPred rFP23PQ) ->
                                                                            case (trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a w b) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a w b okA okW okB) @(AcWbsToAwbRel a c w b (TPred prop (TriPair a c))) @d12 acWbsAwb, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a w b) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a w b okA okW okB) @(AcWbsToAwbRel a c w b (TPred prop (TriPair a c))) @q23 acWbsAwb, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a w b) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a w b okA okW okB) @(AcWbsToAwbRel a c w b (TPred prop (TriPair a c))) @f13 acWbsAwb, trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a w b) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a w b okA okW okB) @(AcWbsToAwbRel a c w b (TPred prop (TriPair a c))) @mDQ acWbsAwb) of
                                                                                (MkSomeTriposPred @fd12 rFD12, MkSomeTriposPred @fq23 rFQ23, MkSomeTriposPred rFF13, MkSomeTriposPred rFM) ->
                                                                                    case (hpMeet hpACWBS (allOk @fd12) (allOk @fq23), trReidxTot tp @(TriTriple (TriPair a c) w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a c) w (TriPair b (TPred prop (TriPair a c))) (PairOk a c okA okC) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AcWbsToAcwRel a c w b (TPred prop (TriPair a c))) @relHSwap acWbsAcw) of
                                                                                        (MkSomeMeet _ mrFM _, MkSomeTriposPred rFAcwHS) ->
                                                                                            let toIff = hpTrans hpACWBS (triMeetL tp mrPEv) (hpTrans hpACWBS (trReidxMono tp p23ACWBS rP23P rP23PGAL (hpTrans hpWBS (triMeetR tp mrPair) (trReidxMono tp pairG rPLam rPGAL (triMeetR tp mrLam)))) (hpTrans hpACWBS (preFwd (triReidxSquare tp p23ACWBS pairG acWbsAcws p23ACWS (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPairGRel) -> MkTriCompRel MkAcWbsToAcwsRel MkProj23Rel) (\_ (MkTriCompRel MkAcWbsToAcwsRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPairGRel)) rPGAL rP23PGAL rP23AL rAcwsAL)) (hpTrans hpACWBS (trReidxMono tp acWbsAcws rAcwsAL rAcwsIff (trForallAdjFwd tp p23ACWS aAllLam rP23AL (hpRefl hpWS (allOk @allLam)))) (preFwd (triIffReidx tp acWbsAcws iffL rFA1 rFA2 rAcwsIff iffF)))))
                                                                                                toFA2 = hpTrans hpACWBS (triMeetR tp mrPEv) (preFwd (triReidxSquare tp acWbsAcbs p13ACB acWbsAcws p13ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkAcWbsToAcbsRel MkProj13Rel) -> MkTriCompRel MkAcWbsToAcwsRel MkProj13Rel) (\_ (MkTriCompRel MkAcWbsToAcwsRel MkProj13Rel) -> MkTriCompRel MkAcWbsToAcbsRel MkProj13Rel)) rEv13 rRFEv rEv13L rFA2))
                                                                                                toRelH = hpTrans hpACWBS (triIffElimR tp iffF toIff toFA2) (hpTrans hpACWBS (preBwd (triReidxCompExt tp acWbsAcws p12ACWS acWbsAcw (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ (MkPairOk _ _)) MkAcWbsToAcwRel -> MkTriCompRel MkAcWbsToAcwsRel MkProj12Rel) (\_ (MkTriCompRel MkAcWbsToAcwsRel MkProj12Rel) -> MkAcWbsToAcwRel)) rR12L rFA1 rFAcwHS)) (preBwd (triReidxCompExt tp acWbsAcw acw acWbsAwc (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ (MkPairOk _ _)) MkAcWbsToAwcRel -> MkTriCompRel MkAcWbsToAcwRel MkACWRel) (\_ (MkTriCompRel MkAcWbsToAcwRel MkACWRel) -> MkAcWbsToAwcRel)) rHSwap rFAcwHS rFAwcH)))
                                                                                                hToFstDPb = hpTrans (trFiber tp @(TriPair (TriPair a w) c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC)) (tmStrictL morH rDfPb) (preFwd (triReidxCompExt tp fstAWC diagAW dfAWC (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagFstRel -> MkTriCompRel MkFstRel MkDiagRel) (\_ (MkTriCompRel MkFstRel MkDiagRel) -> MkDiagFstRel)) rDPb rFstDPb rDfPb))
                                                                                                toFD12 = hpTrans hpACWBS toRelH (hpTrans hpACWBS (trReidxMono tp acWbsAwc rFAwcH rFAwcDPb hToFstDPb) (preFwd (triReidxSquare tp acWbsAwc fstAWC acWbsAwb awbAw (MkSetFunExtEq (\_ (MkTriCompRel MkAcWbsToAwcRel MkFstRel) -> MkTriCompRel MkAcWbsToAwbRel MkAwbToAwRel) (\_ (MkTriCompRel MkAcWbsToAwbRel MkAwbToAwRel) -> MkTriCompRel MkAcWbsToAwcRel MkFstRel)) rFstDPb rFAwcDPb rD12 rFD12)))
                                                                                                toFQ23 = hpTrans hpACWBS (triMeetL tp mrPEv) (hpTrans hpACWBS (trReidxMono tp p23ACWBS rP23P rFP23PQ (triMeetL tp mrPair)) (preFwd (triReidxSquare tp p23ACWBS pairF acWbsAwb p23AWB3 (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPairFRel) -> MkTriCompRel MkAcWbsToAwbRel MkProj23Rel) (\_ (MkTriCompRel MkAcWbsToAwbRel MkProj23Rel) -> MkTriCompRel MkProj23Rel MkPairFRel)) rPQ rFP23PQ rQ23 rFQ23)))
                                                                                                toFFAb = hpTrans hpACWBS (hpTrans hpACWBS (triMeetIntro tp mrFM toFD12 toFQ23) (preBwd (triReidxMeetEq tp acWbsAwb mrDQ rFD12 rFQ23 rFM mrFM))) (hpTrans hpACWBS (trReidxMono tp acWbsAwb rFM rFF13 (triPbDiagQToF tp morF morQ prodAW fstAW sndAW spFFst spQSnd eqSp rDPb rD12 rQ23 mrDQ rF13)) (preFwd (triReidxSquare tp acWbsAwb p13AWB3 acWbsAcbs acbAb (MkSetFunExtEq (\_ (MkTriCompRel MkAcWbsToAwbRel MkProj13Rel) -> MkTriCompRel MkAcWbsToAcbsRel MkAcbToAbRel) (\_ (MkTriCompRel MkAcWbsToAcbsRel MkAcbToAbRel) -> MkTriCompRel MkAcWbsToAwbRel MkProj13Rel)) rF13 rFF13 rFAb rRFFAb)))
                                                                                                toFPCa = hpTrans hpACWBS toRelH (hpTrans hpACWBS (trReidxMono tp acWbsAwc rFAwcH rFAwcP (triSliceHToP tp morP prodAW fstAW eqSp spP1 slH rAwcP)) (preFwd (triReidxSquare tp acWbsAwc awcCa acWbsAcbs acbCa (MkSetFunExtEq (\_ (MkTriCompRel MkAcWbsToAwcRel MkAwCToCaRel) -> MkTriCompRel MkAcWbsToAcbsRel MkAcbToCaRel) (\_ (MkTriCompRel MkAcWbsToAcbsRel MkAcbToCaRel) -> MkTriCompRel MkAcWbsToAwcRel MkAwCToCaRel)) rAwcP rFAwcP rPCa rRFPCa)))
                                                                                                toRFMFP = hpTrans hpACWBS (triMeetIntro tp mrFFP toFFAb toFPCa) (preBwd (triReidxMeetEq tp acWbsAcbs mrFP rRFFAb rRFPCa rRFMFP mrFFP))
                                                                                                toRFImp = hpTrans hpACWBS (triImpIntro tp irRFib mrPEv toRFMFP) (preBwd (triReidxImpEq tp acWbsAcbs irFib rRFEv rRFMFP rRFImp irRFib))
                                                                                             in hpTrans hpWBS (trForallAdjBwd tp p23ACWBS aRFib rP23P toRFImp) (preBwd (trBCForall tp pbFibW rRFImp aRFib aFib rWSF))
                                -- 3b. relPair |- snd*(secSgl)
                                toW_SS =
                                    case (trReidxTot tp @(TriPair w (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(SndRel w (TPred prop (TriPair a c))) @secSglS sndWS, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QAccWsToSRel a c w (TPred prop (TriPair a c))) @sglImp qWsS, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Q4Rel a c c (TriPair w (TPred prop (TriPair a c)))) @relLam q4WS, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QAccWsToSRel a c w (TPred prop (TriPair a c))) @mEv12 qWsS, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QAccWsToSRel a c w (TPred prop (TriPair a c))) @eqC23 qWsS, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QAccWsToSRel a c w (TPred prop (TriPair a c))) @ev1 qWsS, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QAccWsToSRel a c w (TPred prop (TriPair a c))) @ev2 qWsS) of
                                        (MkSomeTriposPred @wsSgl rWSSgl, MkSomeTriposPred @qsImp rQSImp, MkSomeTriposPred @qLam rQLam, MkSomeTriposPred @qsM rQSM, MkSomeTriposPred @qsEq rQSEq, MkSomeTriposPred @qsE1 rQSE1, MkSomeTriposPred @qsE2 rQSE2) ->
                                            case (trForallTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Q4Rel a c c (TriPair w (TPred prop (TriPair a c)))) @qsImp q4WS, hpImp hpQWS (allOk @qsM) (allOk @qsEq), hpMeet hpQWS (allOk @qLam) (allOk @qsM), hpMeet hpQWS (allOk @qsE1) (allOk @qsE2), trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TPred prop (TriPair a c))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(PairGRel w b (TPred prop (TriPair a c))) @wsSgl pairG, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Q4Rel a c c (TriPair w (TPred prop (TriPair a c)))) @allLam q4WS, trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) @allLam p23ACWS) of
                                                (MkSomeTriposPred aQSgl, MkSomeImp _ irQSgl, MkSomeMeet _ mrQLM _, MkSomeMeet _ mrQE _, MkSomeTriposPred rPGSgl, MkSomeTriposPred rQAL, MkSomeTriposPred @p23AL rP23AL) ->
                                                    case (trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAccWsToAc1wsRel a c w (TPred prop (TriPair a c))) @p23AL qWs1, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAccWsToAc1wsRel a c w (TPred prop (TriPair a c))) @iffL qWs1, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAccWsToAc1wsRel a c w (TPred prop (TriPair a c))) @r12L qWs1, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAccWsToAc1wsRel a c w (TPred prop (TriPair a c))) @ev13L qWs1, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAccWsToAc2wsRel a c w (TPred prop (TriPair a c))) @p23AL qWs2, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAccWsToAc2wsRel a c w (TPred prop (TriPair a c))) @iffL qWs2, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAccWsToAc2wsRel a c w (TPred prop (TriPair a c))) @r12L qWs2, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAccWsToAc2wsRel a c w (TPred prop (TriPair a c))) @ev13L qWs2) of
                                                        (MkSomeTriposPred rQ1AL, MkSomeTriposPred rQ1Iff, MkSomeTriposPred @q1r rQ1R, MkSomeTriposPred @q1e rQ1E, MkSomeTriposPred rQ2AL, MkSomeTriposPred rQ2Iff, MkSomeTriposPred @q2r rQ2R, MkSomeTriposPred @q2e rQ2E) ->
                                                            case (triIffTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @q1r @q1e, triIffTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @q2r @q2e, trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj12Rel (TriPair a w) c c) @relH p12AwCC, trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair (TriPair a w) c) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(Proj13Rel (TriPair a w) c c) @relH p13AwCC, trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair c c) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk c c okC okC) @(Proj23Rel (TriPair a w) c c) @eqC p23AwCC) of
                                                                (MkSome3 iff1, MkSome3 iff2, MkSomeTriposPred @sh1 rSH1, MkSomeTriposPred @sh2 rSH2, MkSomeTriposPred @sc23 rSC23) ->
                                                                    case hpMeet hpAwCC (allOk @sh1) (allOk @sh2) of
                                                                        MkSomeMeet @mSH _ mrSH _ ->
                                                                            case (trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a w) c c) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(QAccWsToAwccRel a c w (TPred prop (TriPair a c))) @sh1 qWsAwcc, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a w) c c) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(QAccWsToAwccRel a c w (TPred prop (TriPair a c))) @sh2 qWsAwcc, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a w) c c) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(QAccWsToAwccRel a c w (TPred prop (TriPair a c))) @sc23 qWsAwcc, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriTriple (TriPair a w) c c) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(QAccWsToAwccRel a c w (TPred prop (TriPair a c))) @mSH qWsAwcc) of
                                                                                (MkSomeTriposPred @qh1 rQH1, MkSomeTriposPred @qh2 rQH2, MkSomeTriposPred rQSC, MkSomeTriposPred rQMSH) ->
                                                                                    case hpMeet hpQWS (allOk @qh1) (allOk @qh2) of
                                                                                        MkSomeMeet _ mrQH _ ->
                                                                                            let qWsAc1w :: SetFun (TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) (TriPair (TriPair a c) w) (QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (QAccWsToAc1wRel a c w (TPred prop (TriPair a c)))
                                                                                                qWsAc1w = MkSetFun (\(MkQuadOk oa oc1 _ (MkPairOk ow _)) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc1) ow) MkQAccWsToAc1wRel) (\_ MkQAccWsToAc1wRel MkQAccWsToAc1wRel -> Refl) (\(MkQuadOk oa oc1 _ (MkPairOk ow _)) MkQAccWsToAc1wRel -> MkPairOk (MkPairOk oa oc1) ow)
                                                                                                qWsAc2w :: SetFun (TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) (TriPair (TriPair a c) w) (QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (QAccWsToAc2wRel a c w (TPred prop (TriPair a c)))
                                                                                                qWsAc2w = MkSetFun (\(MkQuadOk oa _ oc2 (MkPairOk ow _)) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc2) ow) MkQAccWsToAc2wRel) (\_ MkQAccWsToAc2wRel MkQAccWsToAc2wRel -> Refl) (\(MkQuadOk oa _ oc2 (MkPairOk ow _)) MkQAccWsToAc2wRel -> MkPairOk (MkPairOk oa oc2) ow)
                                                                                             in case (trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriPair (TriPair a c) w) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(QAccWsToAc1wRel a c w (TPred prop (TriPair a c))) @relHSwap qWsAc1w, trReidxTot tp @(TriQuad a c c (TriPair w (TPred prop (TriPair a c)))) @(TriPair (TriPair a c) w) @(QuadOk a c c (TriPair w (TPred prop (TriPair a c))) okA okC okC (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(QAccWsToAc2wRel a c w (TPred prop (TriPair a c))) @relHSwap qWsAc2w) of
                                                                                                    (MkSomeTriposPred rQHS1, MkSomeTriposPred rQHS2) ->
                                                                                                        let toAL = hpTrans hpQWS (triMeetL tp mrQLM) (trReidxMono tp q4WS rQLam rQAL (triMeetR tp mrLam))
                                                                                                            toIff1 = hpTrans hpQWS toAL (hpTrans hpQWS (preFwd (triReidxCompExt tp qWs1 p23ACWS q4WS (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQ4Rel -> MkTriCompRel MkQAccWsToAc1wsRel MkProj23Rel) (\_ (MkTriCompRel MkQAccWsToAc1wsRel MkProj23Rel) -> MkQ4Rel)) rP23AL rQ1AL rQAL)) (hpTrans hpQWS (trReidxMono tp qWs1 rQ1AL rQ1Iff (trForallAdjFwd tp p23ACWS aAllLam rP23AL (hpRefl hpWS (allOk @allLam)))) (preFwd (triIffReidx tp qWs1 iffL rQ1R rQ1E rQ1Iff iff1))))
                                                                                                            toIff2 = hpTrans hpQWS toAL (hpTrans hpQWS (preFwd (triReidxCompExt tp qWs2 p23ACWS q4WS (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQ4Rel -> MkTriCompRel MkQAccWsToAc2wsRel MkProj23Rel) (\_ (MkTriCompRel MkQAccWsToAc2wsRel MkProj23Rel) -> MkQ4Rel)) rP23AL rQ2AL rQAL)) (hpTrans hpQWS (trReidxMono tp qWs2 rQ2AL rQ2Iff (trForallAdjFwd tp p23ACWS aAllLam rP23AL (hpRefl hpWS (allOk @allLam)))) (preFwd (triIffReidx tp qWs2 iffL rQ2R rQ2E rQ2Iff iff2))))
                                                                                                            spQE = hpTrans hpQWS (triMeetR tp mrQLM) (preFwd (triReidxMeetEq tp qWsS mrEv12 rQSE1 rQSE2 rQSM mrQE))
                                                                                                            toQH1 = hpTrans hpQWS (triIffElimR tp iff1 toIff1 (hpTrans hpQWS spQE (hpTrans hpQWS (triMeetL tp mrQE) (preFwd (triReidxSquare tp qWsS (qAc1SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))) qWs1 p13ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkQAccWsToSRel MkQAc1SRel) -> MkTriCompRel MkQAccWsToAc1wsRel MkProj13Rel) (\_ (MkTriCompRel MkQAccWsToAc1wsRel MkProj13Rel) -> MkTriCompRel MkQAccWsToSRel MkQAc1SRel)) rEv1 rQSE1 rEv13L rQ1E))))) (hpTrans hpQWS (preBwd (triReidxCompExt tp qWs1 p12ACWS qWsAc1w (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQAccWsToAc1wRel -> MkTriCompRel MkQAccWsToAc1wsRel MkProj12Rel) (\_ (MkTriCompRel MkQAccWsToAc1wsRel MkProj12Rel) -> MkQAccWsToAc1wRel)) rR12L rQ1R rQHS1)) (preFwd (triReidxSquare tp qWsAc1w acw qWsAwcc p12AwCC (MkSetFunExtEq (\_ (MkTriCompRel MkQAccWsToAc1wRel MkACWRel) -> MkTriCompRel MkQAccWsToAwccRel MkProj12Rel) (\_ (MkTriCompRel MkQAccWsToAwccRel MkProj12Rel) -> MkTriCompRel MkQAccWsToAc1wRel MkACWRel)) rHSwap rQHS1 rSH1 rQH1)))
                                                                                                            toQH2 = hpTrans hpQWS (triIffElimR tp iff2 toIff2 (hpTrans hpQWS spQE (hpTrans hpQWS (triMeetR tp mrQE) (preFwd (triReidxSquare tp qWsS (qAc2SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))) qWs2 p13ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkQAccWsToSRel MkQAc2SRel) -> MkTriCompRel MkQAccWsToAc2wsRel MkProj13Rel) (\_ (MkTriCompRel MkQAccWsToAc2wsRel MkProj13Rel) -> MkTriCompRel MkQAccWsToSRel MkQAc2SRel)) rEv2 rQSE2 rEv13L rQ2E))))) (hpTrans hpQWS (preBwd (triReidxCompExt tp qWs2 p12ACWS qWsAc2w (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQAccWsToAc2wRel -> MkTriCompRel MkQAccWsToAc2wsRel MkProj12Rel) (\_ (MkTriCompRel MkQAccWsToAc2wsRel MkProj12Rel) -> MkQAccWsToAc2wRel)) rR12L rQ2R rQHS2)) (preFwd (triReidxSquare tp qWsAc2w acw qWsAwcc p13AwCC (MkSetFunExtEq (\_ (MkTriCompRel MkQAccWsToAc2wRel MkACWRel) -> MkTriCompRel MkQAccWsToAwccRel MkProj13Rel) (\_ (MkTriCompRel MkQAccWsToAwccRel MkProj13Rel) -> MkTriCompRel MkQAccWsToAc2wRel MkACWRel)) rHSwap rQHS2 rSH2 rQH2)))
                                                                                                            toQEq = hpTrans hpQWS (hpTrans hpQWS (triMeetIntro tp mrQH toQH1 toQH2) (preBwd (triReidxMeetEq tp qWsAwcc mrSH rQH1 rQH2 rQMSH mrQH))) (hpTrans hpQWS (trReidxMono tp qWsAwcc rQMSH rQSC (tmSingleVal morH rSH1 rSH2 rSC23 mrSH)) (preFwd (triReidxSquare tp qWsAwcc p23AwCC qWsS (q23SetFun @a @c @c @(TPred prop (TriPair a c)) @okA @okC @okC @(AllOk (TPred prop (TriPair a c)))) (MkSetFunExtEq (\_ (MkTriCompRel MkQAccWsToAwccRel MkProj23Rel) -> MkTriCompRel MkQAccWsToSRel MkQ23Rel) (\_ (MkTriCompRel MkQAccWsToSRel MkQ23Rel) -> MkTriCompRel MkQAccWsToAwccRel MkProj23Rel)) rSC23 rQSC rEqC23 rQSEq)))
                                                                                                            lamToWSSgl = hpTrans hpWS (trForallAdjBwd tp q4WS aQSgl rQLam (hpTrans hpQWS (triImpIntro tp irQSgl mrQLM toQEq) (preBwd (triReidxImpEq tp qWsS irSgl rQSM rQSEq rQSImp irQSgl)))) (preBwd (trBCForall tp pbSglW rQSImp aQSgl aSgl rWSSgl))
                                                                                                         in hpTrans hpWBS (triMeetR tp mrPair) (hpTrans hpWBS (trReidxMono tp pairG rPLam rPGSgl lamToWSSgl) (preFwd (triReidxSquare tp pairG sndWS sndWBS sndBS (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) (MkTriCompRel MkPairGRel MkSndRel) -> MkTriCompRel MkSndRel MkSndRel) (\(MkPairOk _ (MkPairOk _ _)) (MkTriCompRel MkSndRel MkSndRel) -> MkTriCompRel MkPairGRel MkSndRel)) rWSSgl rPGSgl rSecSgl rWSS)))
                                -- 3c. relPair |- snd*(secTot)
                                toW_ST =
                                    let qAcw :: SetFun (TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) (TriPair (TriPair a c) w) (QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (QAcWbsToAcwRel a c w b (TPred prop (TriPair a c)))
                                        qAcw = MkSetFun (\(MkQuadOk oa oc ow (MkPairOk _ _)) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc) ow) MkQAcWbsToAcwRel) (\_ MkQAcWbsToAcwRel MkQAcWbsToAcwRel -> Refl) (\(MkQuadOk oa oc ow _) MkQAcWbsToAcwRel -> MkPairOk (MkPairOk oa oc) ow)
                                        qWbs :: SetFun (TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) (TriPair w (TriPair b (TPred prop (TriPair a c)))) (QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (QAcWbsToWbsRel a c w b (TPred prop (TriPair a c)))
                                        qWbs = MkSetFun (\(MkQuadOk _ _ ow (MkPairOk ob os)) -> MkSomeRelOut (MkPairOk ow (MkPairOk ob os)) MkQAcWbsToWbsRel) (\_ MkQAcWbsToWbsRel MkQAcWbsToWbsRel -> Refl) (\(MkQuadOk _ _ ow obs) MkQAcWbsToWbsRel -> MkPairOk ow obs)
                                        qAbs :: SetFun (TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) (TriTriple a b (TPred prop (TriPair a c))) (QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) (QAcWbsToAbsRel a c w b (TPred prop (TriPair a c)))
                                        qAbs = MkSetFun (\(MkQuadOk oa _ _ (MkPairOk ob os)) -> MkSomeRelOut (MkTripleOk oa ob os) MkQAcWbsToAbsRel) (\_ MkQAcWbsToAbsRel MkQAcWbsToAbsRel -> Refl) (\(MkQuadOk oa _ _ (MkPairOk ob os)) MkQAcWbsToAbsRel -> MkTripleOk oa ob os)
                                     in case (trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(AWbsToAbsRel a w b (TPred prop (TriPair a c))) @totImp awbsAbs, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel a w (TriPair b (TPred prop (TriPair a c)))) @relPair p23AWBS, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(AWbsToAbsRel a w b (TPred prop (TriPair a c))) @f12 awbsAbs, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(AWbsToAbsRel a w b (TPred prop (TriPair a c))) @ex13 awbsAbs, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair a b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a b okA okB) @(AwBToAbRel a w b) @relF awAb, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair w b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk w b okW okB) @(AwBToWbRel a w b) @relQ awWb) of
                                            (MkSomeTriposPred @rtImp rRTImp, MkSomeTriposPred @p23P rP23P, MkSomeTriposPred @rtF rRTF, MkSomeTriposPred @rtEx rRTEx, MkSomeTriposPred @fAbW rFAbW, MkSomeTriposPred @qWbW rQWbW) ->
                                                case (trForallTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel a w (TriPair b (TPred prop (TriPair a c)))) @rtImp p23AWBS, hpImp hpAWBS (allOk @rtF) (allOk @rtEx), hpMeet hpAWBS (allOk @p23P) (allOk @rtF), hpMeet hpAWB (allOk @fAbW) (allOk @qWbW), trExistsTot tp @(TriPair (TriPair a w) c) @(TriPair a w) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk a w okA okW) @(FstRel (TriPair a w) c) @relH fstAWC) of
                                                    (MkSomeTriposPred aRTot, MkSomeImp _ irRTot, MkSomeMeet _ mrPF _, MkSomeMeet @fqM _ mrFQ _, MkSomeTriposPred @exH eExH) ->
                                                        case trExistsTot tp @(TriPair (TriPair a w) b) @(TriPair a w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a w okA okW) @(FstRel (TriPair a w) b) @fqM fstAWB of
                                                            MkSomeTriposPred @exFQ eFQ ->
                                                                case (trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair a w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a w okA okW) @(FstRel (TriPair a w) b) @exFQ fstAWB, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a w) b) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(AWbsToAwbRel a w b (TPred prop (TriPair a c))) @fAbW awbsAwb, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a w) b) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(AWbsToAwbRel a w b (TPred prop (TriPair a c))) @qWbW awbsAwb, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a w) b) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(AWbsToAwbRel a w b (TPred prop (TriPair a c))) @fqM awbsAwb, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair a w) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk a w okA okW) @(AWbsToAwRel a w b (TPred prop (TriPair a c))) @exFQ awbsAw, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair a w) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk a w okA okW) @(AWbsToAwRel a w b (TPred prop (TriPair a c))) @dPb awbsAw, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair a w) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk a w okA okW) @(AWbsToAwRel a w b (TPred prop (TriPair a c))) @exH awbsAw, trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel a w (TriPair b (TPred prop (TriPair a c)))) @pq p23AWBS) of
                                                                    (MkSomeTriposPred @fstExFQ rFstExFQ, MkSomeTriposPred @tFAb rTFAb, MkSomeTriposPred @tQWb rTQWb, MkSomeTriposPred rTFQM, MkSomeTriposPred rTExFQ, MkSomeTriposPred rTDPb, MkSomeTriposPred rTExH, MkSomeTriposPred rTPQ) ->
                                                                        case (hpMeet hpAWBS (allOk @tFAb) (allOk @tQWb), trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a w) b) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(AWbsToAwbRel a w b (TPred prop (TriPair a c))) @fstExFQ awbsAwb, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a w) c) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(QAcWbsToAwcRel a c w b (TPred prop (TriPair a c))) @relH qAwc, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(QAcWbsToAWbsRel a c w b (TPred prop (TriPair a c))) @p23P qAWbs, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(QAcWbsToAWbsRel a c w b (TPred prop (TriPair a c))) @rtEx qAWbs) of
                                                                            (MkSomeMeet _ mrTFQ _, MkSomeTriposPred rTFstEx, MkSomeTriposPred @qH rQH, MkSomeTriposPred @qP rQP, MkSomeTriposPred rQEx) ->
                                                                                case (trExistsTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(QAcWbsToAWbsRel a c w b (TPred prop (TriPair a c))) @qH qAWbs, hpMeet hpQAcWbs (allOk @qP) (allOk @qH)) of
                                                                                    (MkSomeTriposPred @exQH eQH, MkSomeMeet @mQH _ mrQH _) ->
                                                                                        case (hpMeet hpAWBS (allOk @p23P) (allOk @exQH), trExistsTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(QAcWbsToAWbsRel a c w b (TPred prop (TriPair a c))) @mQH qAWbs, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TPred prop (TriPair a c))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(PairGRel w b (TPred prop (TriPair a c))) @allLam pairG, trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) @allLam p23ACWS, trReidxTot tp @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(TriPair a (TPred prop (TriPair a c))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) @(AcSFstRel a c (TPred prop (TriPair a c))) @exC acSFst) of
                                                                                            (MkSomeMeet _ mrPExH _, MkSomeTriposPred eMQH, MkSomeTriposPred @pgAL rPGAL, MkSomeTriposPred @p23AL rP23AL, MkSomeTriposPred @acExC rAcExC) ->
                                                                                                case (trReidxTot tp @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj23Rel a w (TriPair b (TPred prop (TriPair a c)))) @pgAL p23AWBS, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcwsRel a c w b (TPred prop (TriPair a c))) @p23AL qAcws, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcwsRel a c w b (TPred prop (TriPair a c))) @iffL qAcws, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcwsRel a c w b (TPred prop (TriPair a c))) @r12L qAcws, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcwsRel a c w b (TPred prop (TriPair a c))) @ev13L qAcws, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a c) w) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(QAcWbsToAcwRel a c w b (TPred prop (TriPair a c))) @relHSwap qAcw, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcsRel a c w b (TPred prop (TriPair a c))) @evTr qAcs, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcsRel a c w b (TPred prop (TriPair a c))) @acExC qAcs) of
                                                                                                    (MkSomeTriposPred @p23PGAL rP23PGAL, MkSomeTriposPred rQAL, MkSomeTriposPred rQIff, MkSomeTriposPred @qr1 rQR1, MkSomeTriposPred @qr2 rQR2, MkSomeTriposPred rQHS, MkSomeTriposPred rQEv, MkSomeTriposPred rQAcEx) ->
                                                                                                        case (triIffTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @qr1 @qr2, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a w (TriPair b (TPred prop (TriPair a c)))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a w (TriPair b (TPred prop (TriPair a c))) okA okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(QAcWbsToAWbsRel a c w b (TPred prop (TriPair a c))) @p23PGAL qAWbs, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(QAcWbsToWbsRel a c w b (TPred prop (TriPair a c))) @pgAL qWbs, trReidxTot tp @(TriQuad a c w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple a b (TPred prop (TriPair a c))) @(QuadOk a c w (TriPair b (TPred prop (TriPair a c))) okA okC okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAbsRel a c w b (TPred prop (TriPair a c))) @ex13 qAbs) of
                                                                                                            (MkSome3 iffQ, MkSomeTriposPred rQPGAL, MkSomeTriposPred rQWbsPGAL, MkSomeTriposPred rQAbsEx) ->
                                                                                                                let diagEq = triPbDiagEquiv tp morF morQ prodAW fstAW sndAW spFFst spQSnd eqSp rDPb rFAbW rQWbW mrFQ eFQ
                                                                                                                    toTFAb = hpTrans hpAWBS (triMeetR tp mrPF) (preFwd (triReidxSquare tp awbsAbs p12ABS awbsAwb awAb (MkSetFunExtEq (\_ (MkTriCompRel MkAWbsToAbsRel MkProj12Rel) -> MkTriCompRel MkAWbsToAwbRel MkAwBToAbRel) (\_ (MkTriCompRel MkAWbsToAwbRel MkAwBToAbRel) -> MkTriCompRel MkAWbsToAbsRel MkProj12Rel)) rF12 rRTF rFAbW rTFAb))
                                                                                                                    toTQWb = hpTrans hpAWBS (triMeetL tp mrPF) (hpTrans hpAWBS (trReidxMono tp p23AWBS rP23P rTPQ (triMeetL tp mrPair)) (preFwd (triReidxSquare tp p23AWBS pairF awbsAwb awWb (MkSetFunExtEq (\(MkTripleOk _ _ (MkPairOk _ _)) (MkTriCompRel MkProj23Rel MkPairFRel) -> MkTriCompRel MkAWbsToAwbRel MkAwBToWbRel) (\_ (MkTriCompRel MkAWbsToAwbRel MkAwBToWbRel) -> MkTriCompRel MkProj23Rel MkPairFRel)) rPQ rTPQ rQWbW rTQWb)))
                                                                                                                    toExQH = hpTrans hpAWBS (hpTrans hpAWBS (triMeetIntro tp mrTFQ toTFAb toTQWb) (preBwd (triReidxMeetEq tp awbsAwb mrFQ rTFAb rTQWb rTFQM mrTFQ))) (hpTrans hpAWBS (trReidxMono tp awbsAwb rTFQM rTFstEx (trExistsAdjFwd tp fstAWB eFQ rFstExFQ (hpRefl hpAW (allOk @exFQ)))) (hpTrans hpAWBS (preBwd (triReidxCompExt tp awbsAwb fstAWB awbsAw (MkSetFunExtEq (\(MkTripleOk _ _ (MkPairOk _ _)) MkAWbsToAwRel -> MkTriCompRel MkAWbsToAwbRel MkFstRel) (\_ (MkTriCompRel MkAWbsToAwbRel MkFstRel) -> MkAWbsToAwRel)) rFstExFQ rTFstEx rTExFQ)) (hpTrans hpAWBS (trReidxMono tp awbsAw rTExFQ rTDPb (preBwd diagEq)) (hpTrans hpAWBS (trReidxMono tp awbsAw rTDPb rTExH (tmTotal morH rDPb eExH)) (preBwd (trBCExists tp pbTotC rQH eQH eExH rTExH))))))
                                                                                                                    toFrob = hpTrans hpAWBS (triMeetIntro tp mrPExH (triMeetL tp mrPF) toExQH) (preBwd (triposFrobenius tp qAWbs rQP (hpMeetSpec hpQAcWbs mrQH) eMQH eQH (hpMeetSpec hpAWBS mrPExH)))
                                                                                                                    toQIff = hpTrans hpQAcWbs (triMeetL tp mrQH) (hpTrans hpQAcWbs (trReidxMono tp qAWbs rQP rQPGAL (trReidxMono tp p23AWBS rP23P rP23PGAL (hpTrans hpWBS (triMeetR tp mrPair) (trReidxMono tp pairG rPLam rPGAL (triMeetR tp mrLam))))) (hpTrans hpQAcWbs (preBwd (triReidxCompExt tp qAWbs p23AWBS qWbs (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQAcWbsToWbsRel -> MkTriCompRel MkQAcWbsToAWbsRel MkProj23Rel) (\_ (MkTriCompRel MkQAcWbsToAWbsRel MkProj23Rel) -> MkQAcWbsToWbsRel)) rP23PGAL rQPGAL rQWbsPGAL)) (hpTrans hpQAcWbs (preFwd (triReidxSquare tp qWbs pairG qAcws p23ACWS (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) (MkTriCompRel MkQAcWbsToWbsRel MkPairGRel) -> MkTriCompRel MkQAcWbsToAcwsRel MkProj23Rel) (\_ (MkTriCompRel MkQAcWbsToAcwsRel MkProj23Rel) -> MkTriCompRel MkQAcWbsToWbsRel MkPairGRel)) rPGAL rQWbsPGAL rP23AL rQAL)) (hpTrans hpQAcWbs (trReidxMono tp qAcws rQAL rQIff (trForallAdjFwd tp p23ACWS aAllLam rP23AL (hpRefl hpWS (allOk @allLam)))) (preFwd (triIffReidx tp qAcws iffL rQR1 rQR2 rQIff iffQ))))))
                                                                                                                    toQR1 = hpTrans hpQAcWbs (triMeetR tp mrQH) (hpTrans hpQAcWbs (preFwd (triReidxCompExt tp qAcw acw qAwc (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQAcWbsToAwcRel -> MkTriCompRel MkQAcWbsToAcwRel MkACWRel) (\_ (MkTriCompRel MkQAcWbsToAcwRel MkACWRel) -> MkQAcWbsToAwcRel)) rHSwap rQHS rQH)) (preFwd (triReidxCompExt tp qAcws p12ACWS qAcw (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQAcWbsToAcwRel -> MkTriCompRel MkQAcWbsToAcwsRel MkProj12Rel) (\_ (MkTriCompRel MkQAcWbsToAcwsRel MkProj12Rel) -> MkQAcWbsToAcwRel)) rR12L rQR1 rQHS)))
                                                                                                                    stepQ = hpTrans hpQAcWbs (triIffElimL tp iffQ toQIff toQR1) (hpTrans hpQAcWbs (preBwd (triReidxCompExt tp qAcws p13ACWS qAcs (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQAcWbsToAcsRel -> MkTriCompRel MkQAcWbsToAcwsRel MkProj13Rel) (\_ (MkTriCompRel MkQAcWbsToAcwsRel MkProj13Rel) -> MkQAcWbsToAcsRel)) rEv13L rQR2 rQEv)) (hpTrans hpQAcWbs (trReidxMono tp qAcs rQEv rQAcEx (trExistsAdjFwd tp acSFst eExC rAcExC (hpRefl (trFiber tp @(TriPair a (TPred prop (TriPair a c))) @(PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c))))) (allOk @exC)))) (hpTrans hpQAcWbs (preFwd (triReidxSquare tp qAcs acSFst qAbs p13ABS (MkSetFunExtEq (\_ (MkTriCompRel MkQAcWbsToAcsRel MkAcSFstRel) -> MkTriCompRel MkQAcWbsToAbsRel MkProj13Rel) (\_ (MkTriCompRel MkQAcWbsToAbsRel MkProj13Rel) -> MkTriCompRel MkQAcWbsToAcsRel MkAcSFstRel)) rAcExC rQAcEx rEx13 rQAbsEx)) (preFwd (triReidxCompExt tp qAWbs awbsAbs qAbs (MkSetFunExtEq (\(MkQuadOk _ _ _ (MkPairOk _ _)) MkQAcWbsToAbsRel -> MkTriCompRel MkQAcWbsToAWbsRel MkAWbsToAbsRel) (\_ (MkTriCompRel MkQAcWbsToAWbsRel MkAWbsToAbsRel) -> MkQAcWbsToAbsRel)) rRTEx rQEx rQAbsEx)))))
                                                                                                                    toRTEx = hpTrans hpAWBS toFrob (trExistsAdjBwd tp qAWbs eMQH rQEx stepQ)
                                                                                                                    toRTImp = hpTrans hpAWBS (triImpIntro tp irRTot mrPF toRTEx) (preBwd (triReidxImpEq tp awbsAbs irTot rRTF rRTEx rRTImp irRTot))
                                                                                                                 in hpTrans hpWBS (trForallAdjBwd tp p23AWBS aRTot rP23P toRTImp) (preBwd (trBCForall tp pbTotW rRTImp aRTot aTot rWST))
                                toW_FS = hpTrans hpWBS (triMeetIntro tp mrWFS toW_SF toW_SS) (preBwd (triReidxMeetEq tp sndWBS mrFibSgl rWSF rWSS rWFS mrWFS))
                             in
                                triSubFactorMor tp subSp objPi morPair rSndIsSec (hpTrans hpWBS (triMeetIntro tp mrWSec toW_FS toW_ST) (preBwd (triReidxMeetEq tp sndWBS mrIsSec rWFS rWST rSndIsSec mrWSec)))
     in MkTriSliceMor
            { tsmMor = morHat
            , tsmComm = \spProjHat ->
                case (triCompTot tp @w @(TriPair b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @relPair @eqPi, triCompTot tp @w @(TriPair b (TPred prop (TriPair a c))) @b @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @okB @relPair @fstBP) of
                    (MkSome4 @_ @_ @_ @ih spIH, MkSome4 spFstPair) ->
                        case triCompTot tp @w @(TriPair b (TPred prop (TriPair a c))) @b @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @okB @ih @fstBP of
                            MkSome4 spFstIH ->
                                triMorEqTrans
                                    tp
                                    (triAssoc tp morHat inclM fstM spIH spProj spProjHat spFstIH)
                                    (triMorEqTrans tp (triCompCong tp spFstIH spFstPair (triIdLeft tp morHat spIH) (triMorEqRefl tp)) (triProdBeta1 tp morQ morLam prodBP fstSp pairSp spFstPair))
            }

-- | Equivalent input graphs give equivalent forward transposes for fixed
-- pullback, power object and dependent product choices. The two pairing specs
-- index the actual output graphs of 'triPullPiFwd'. Restriction to the
-- subobject of sections preserves each graph.
triPullPiFwdCong ::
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
        {w :: Type}
        {b :: Type}
        {okA :: a -> Type}
        {okC :: c -> Type}
        {okW :: w -> Type}
        {okB :: b -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {domP :: TPred prop (TPred prop (TriPair a c))}
        {evTr :: TPred prop (TriPair (TriPair a c) (TPred prop (TriPair a c)))}
        {relQ :: TPred prop (TriPair w b)}
        {h :: TPred prop (TriPair (TriPair a w) c)}
        {h' :: TPred prop (TriPair (TriPair a w) c)}
        {hs :: TPred prop (TriPair (TriPair a c) w)}
        {hs' :: TPred prop (TriPair (TriPair a c) w)}
        {w0} {d0} {wd} {r12} {ev13} {im1} {im2} {iff} {aLam} {lam}
        {w0'} {d0'} {wd'} {r12'} {ev13'} {im1'} {im2'} {iff'} {aLam'} {lam'}
        {qLeg} {sLeg} {paired} {qLeg'} {sLeg'} {paired'}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    reidxR (TriPair (TriPair a c) w) (TriPair (TriPair a w) c) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (ACWRel a c w) h hs ->
    reidxR (TriPair (TriPair a c) w) (TriPair (TriPair a w) c) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (ACWRel a c w) h' hs' ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a c) w (PairOk a c okA okC) okW eqW domP evTr hs w0 d0 wd r12 ev13 im1 im2 iff aLam lam ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a c) w (PairOk a c okA okC) okW eqW domP evTr hs' w0' d0' wd' r12' ev13' im1' im2' iff' aLam' lam' ->
    TriPairMorSpec prop meetR reidxR w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c))) relQ lam qLeg sLeg paired ->
    TriPairMorSpec prop meetR reidxR w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c))) relQ lam' qLeg' sLeg' paired' ->
    TriMorEq prop ent (TriPair a w) (PairOk a w okA okW) c okC h h' ->
    TriMorEq prop ent w okW (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) paired paired'
triPullPiFwdCong tp rH rH' (MkTriLamSpec rW rD wd rR rEv iff allL lam) (MkTriLamSpec rW' rD' wd' rR' rEv' iff' allL' lam') pair pair' eqH =
    let acw = acwSetFun @a @c @w @okA @okC @okW
        p12 = proj12SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p13 = proj13SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p23 = proj23SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        diagW = diagFstSetFun @w @(TPred prop (TriPair a c)) @okW @(AllOk (TPred prop (TriPair a c)))
        sndS = sndSetFun @w @(TPred prop (TriPair a c)) @okW @(AllOk (TPred prop (TriPair a c)))
        reflW = hpRefl (trFiber tp @(TriPair w w) @(PairOk w w okW okW)) (allOk @eqW)
        reflEv = hpRefl (trFiber tp @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))))) (allOk @evTr)
        reflD = hpRefl (trFiber tp @(TPred prop (TriPair a c)) @(AllOk (TPred prop (TriPair a c)))) (allOk @domP)
        rToR' = trReidxMono tp p12 rR rR' (trReidxMono tp acw rH rH' (preFwd eqH))
        r'ToR = trReidxMono tp p12 rR' rR (trReidxMono tp acw rH' rH (preBwd eqH))
        evToEv' = trReidxMono tp p13 rEv rEv' reflEv
        ev'ToEv = trReidxMono tp p13 rEv' rEv reflEv
        wdToWd' = triMeetCong tp wd wd' (trReidxMono tp diagW rW rW' reflW) (trReidxMono tp sndS rD rD' reflD)
        wd'ToWd = triMeetCong tp wd' wd (trReidxMono tp diagW rW' rW reflW) (trReidxMono tp sndS rD' rD reflD)
        allToAll' = triposForallMono tp p23 allL allL' (transportIff tp iff iff' rToR' r'ToR evToEv' ev'ToEv)
        all'ToAll = triposForallMono tp p23 allL' allL (transportIff tp iff' iff r'ToR rToR' ev'ToEv evToEv')
     in triSigmaPullFwdCong tp pair pair'
            (MkPreEquiv (triMeetCong tp lam lam' wdToWd' allToAll') (triMeetCong tp lam' lam wd'ToWd all'ToAll))

-- | Transport both implications along changes to their two predicates.
transportIff ::
    forall
        {prop :: Type}
        {ent :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> Type}
        {meetR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {impR :: forall (i :: Type) -> (i -> Type) -> TPred prop i -> TPred prop i -> TPred prop i -> Type}
        {reidxR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop j -> TPred prop i -> Type}
        {exR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {allR :: forall (i :: Type) (j :: Type) -> (i -> Type) -> (j -> Type) -> (i -> j -> Type) -> TPred prop i -> TPred prop j -> Type}
        {tr :: TPred prop prop}
        {i :: Type}
        {okI :: i -> Type}
        {p} {q} {p'} {q'} {pq} {qp} {pq'} {qp'} {iff} {iff'}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriIffSpec prop meetR impR i okI p q pq qp iff ->
    TriIffSpec prop meetR impR i okI p' q' pq' qp' iff' ->
    ent i okI p p' ->
    ent i okI p' p ->
    ent i okI q q' ->
    ent i okI q' q ->
    ent i okI iff iff'
transportIff tp from to pp' p'p qq' q'q =
    let hp = trFiber tp @i @okI
     in case (hpMeet hp (allOk @iff) (allOk @p'), hpMeet hp (allOk @iff) (allOk @q')) of
            (MkSomeMeet _ mp _, MkSomeMeet _ mq _) ->
                let p = hpTrans hp (triMeetR tp mp) p'p
                    q = hpTrans hp (triMeetR tp mq) q'q
                 in triIffIntro
                        tp
                        to
                        mp
                        (hpTrans hp (triIffElimL tp from (triMeetL tp mp) p) qq')
                        mq
                        (hpTrans hp (triIffElimR tp from (triMeetL tp mq) q) pp')

-- Auxiliary projections for triPullPiBwd (plain Type parameters for strict positivity).
data PiKToQSecRel (w :: Type) (b :: Type) (s :: Type) (p :: TriPair w (TriPair b s)) (t :: TriTriple w (TriPair b s) b) where
    MkPiKToQSecRel :: forall {w :: Type} {b :: Type} {s :: Type} {vw :: w} {vb :: b} {vs :: s}. PiKToQSecRel w b s (MkTriPair vw (MkTriPair vb vs)) (MkTriTriple vw (MkTriPair vb vs) vb)

data PiKToQ23Rel (w :: Type) (b :: Type) (s :: Type) (p :: TriPair w (TriPair b s)) (q :: TriPair (TriPair b s) b) where
    MkPiKToQ23Rel :: forall {w :: Type} {b :: Type} {s :: Type} {vw :: w} {vb :: b} {vs :: s}. PiKToQ23Rel w b s (MkTriPair vw (MkTriPair vb vs)) (MkTriPair (MkTriPair vb vs) vb)

data K2ToPiPairRel (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple w (TriPair b s) s) (p :: TriPair (TriPair b s) (TriPair b s)) where
    MkK2ToPiPairRel :: forall {w :: Type} {b :: Type} {s :: Type} {vw :: w} {vb :: b} {s1 :: s} {s2 :: s}. K2ToPiPairRel w b s (MkTriTriple vw (MkTriPair vb s1) s2) (MkTriPair (MkTriPair vb s1) (MkTriPair vb s2))

data K2ToWbsRel (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple w (TriPair b s) s) (u :: TriTriple w b s) where
    MkK2ToWbsRel :: forall {w :: Type} {b :: Type} {s :: Type} {vw :: w} {vb :: b} {s1 :: s} {s2 :: s}. K2ToWbsRel w b s (MkTriTriple vw (MkTriPair vb s1) s2) (MkTriTriple vw vb s2)

data K2ToBsRel (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple w (TriPair b s) s) (p :: TriPair b s) where
    MkK2ToBsRel :: forall {w :: Type} {b :: Type} {s :: Type} {vw :: w} {vb :: b} {s1 :: s} {s2 :: s}. K2ToBsRel w b s (MkTriTriple vw (MkTriPair vb s1) s2) (MkTriPair vb s2)

data K2ToPiPairSwapRel (w :: Type) (b :: Type) (s :: Type) (t :: TriTriple w (TriPair b s) s) (p :: TriPair (TriPair b s) (TriPair b s)) where
    MkK2ToPiPairSwapRel :: forall {w :: Type} {b :: Type} {s :: Type} {vw :: w} {vb :: b} {s1 :: s} {s2 :: s}. K2ToPiPairSwapRel w b s (MkTriTriple vw (MkTriPair vb s1) s2) (MkTriPair (MkTriPair vb s2) (MkTriPair vb s1))

data AcwToAwRel (a :: Type) (c :: Type) (w :: Type) (p :: TriPair (TriPair a c) w) (q :: TriPair a w) where
    MkAcwToAwRel :: forall {a :: Type} {c :: Type} {w :: Type} {va :: a} {vc :: c} {vw :: w}. AcwToAwRel a c w (MkTriPair (MkTriPair va vc) vw) (MkTriPair va vw)

data AcwToCaRel (a :: Type) (c :: Type) (w :: Type) (p :: TriPair (TriPair a c) w) (q :: TriPair c a) where
    MkAcwToCaRel :: forall {a :: Type} {c :: Type} {w :: Type} {va :: a} {vc :: c} {vw :: w}. AcwToCaRel a c w (MkTriPair (MkTriPair va vc) vw) (MkTriPair vc va)

data QAcWbsToAcbsRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad (TriPair a c) w b s) (t :: TriTriple (TriPair a c) b s) where
    MkQAcWbsToAcbsRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {va :: a} {vc :: c} {vw :: w} {vb :: b} {vs :: s}. QAcWbsToAcbsRel a c w b s (MkTriQuad (MkTriPair va vc) vw vb vs) (MkTriTriple (MkTriPair va vc) vb vs)

data QAcWbsToAwbRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad (TriPair a c) w b s) (p :: TriPair (TriPair a w) b) where
    MkQAcWbsToAwbRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {va :: a} {vc :: c} {vw :: w} {vb :: b} {vs :: s}. QAcWbsToAwbRel a c w b s (MkTriQuad (MkTriPair va vc) vw vb vs) (MkTriPair (MkTriPair va vw) vb)

data QAcWbsToAwRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad (TriPair a c) w b s) (p :: TriPair a w) where
    MkQAcWbsToAwRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {va :: a} {vc :: c} {vw :: w} {vb :: b} {vs :: s}. QAcWbsToAwRel a c w b s (MkTriQuad (MkTriPair va vc) vw vb vs) (MkTriPair va vw)

data QAcWbsToCaRel (a :: Type) (c :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad (TriPair a c) w b s) (p :: TriPair c a) where
    MkQAcWbsToCaRel :: forall {a :: Type} {c :: Type} {w :: Type} {b :: Type} {s :: Type} {va :: a} {vc :: c} {vw :: w} {vb :: b} {vs :: s}. QAcWbsToCaRel a c w b s (MkTriQuad (MkTriPair va vc) vw vb vs) (MkTriPair vc va)

data AwAwCToAc1w1Rel (a :: Type) (w :: Type) (c :: Type) (t :: TriTriple (TriPair a w) (TriPair a w) c) (p :: TriPair (TriPair a c) w) where
    MkAwAwCToAc1w1Rel :: forall {a :: Type} {w :: Type} {c :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c}. AwAwCToAc1w1Rel a w c (MkTriTriple (MkTriPair a1 w1) (MkTriPair a2 w2) vc) (MkTriPair (MkTriPair a1 vc) w1)

data AwAwCToAc2w2Rel (a :: Type) (w :: Type) (c :: Type) (t :: TriTriple (TriPair a w) (TriPair a w) c) (p :: TriPair (TriPair a c) w) where
    MkAwAwCToAc2w2Rel :: forall {a :: Type} {w :: Type} {c :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c}. AwAwCToAc2w2Rel a w c (MkTriTriple (MkTriPair a1 w1) (MkTriPair a2 w2) vc) (MkTriPair (MkTriPair a2 vc) w2)

data QExtLToAc1w1sRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) (TriPair a w) c s) (t :: TriTriple (TriPair a c) w s) where
    MkQExtLToAc1w1sRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c} {vs :: s}. QExtLToAc1w1sRel a w c s (MkTriQuad (MkTriPair a1 w1) (MkTriPair a2 w2) vc vs) (MkTriTriple (MkTriPair a1 vc) w1 vs)

data QExtLToAc2w2sRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) (TriPair a w) c s) (t :: TriTriple (TriPair a c) w s) where
    MkQExtLToAc2w2sRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c} {vs :: s}. QExtLToAc2w2sRel a w c s (MkTriQuad (MkTriPair a1 w1) (MkTriPair a2 w2) vc vs) (MkTriTriple (MkTriPair a2 vc) w2 vs)

data QExtLToW12sRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) (TriPair a w) c s) (t :: TriTriple w w s) where
    MkQExtLToW12sRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c} {vs :: s}. QExtLToW12sRel a w c s (MkTriQuad (MkTriPair a1 w1) (MkTriPair a2 w2) vc vs) (MkTriTriple w1 w2 vs)

data QExtLToAc1Ac2sRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) (TriPair a w) c s) (t :: TriTriple (TriPair a c) (TriPair a c) s) where
    MkQExtLToAc1Ac2sRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c} {vs :: s}. QExtLToAc1Ac2sRel a w c s (MkTriQuad (MkTriPair a1 w1) (MkTriPair a2 w2) vc vs) (MkTriTriple (MkTriPair a1 vc) (MkTriPair a2 vc) vs)

data QExtLToAc1sRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) (TriPair a w) c s) (p :: TriPair (TriPair a c) s) where
    MkQExtLToAc1sRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c} {vs :: s}. QExtLToAc1sRel a w c s (MkTriQuad (MkTriPair a1 w1) (MkTriPair a2 w2) vc vs) (MkTriPair (MkTriPair a1 vc) vs)

data QExtLToW1sRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) (TriPair a w) c s) (p :: TriPair w s) where
    MkQExtLToW1sRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c} {vs :: s}. QExtLToW1sRel a w c s (MkTriQuad (MkTriPair a1 w1) (MkTriPair a2 w2) vc vs) (MkTriPair w1 vs)

data QExtLToAc1Ac2Rel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) (TriPair a w) c s) (p :: TriPair (TriPair a c) (TriPair a c)) where
    MkQExtLToAc1Ac2Rel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c} {vs :: s}. QExtLToAc1Ac2Rel a w c s (MkTriQuad (MkTriPair a1 w1) (MkTriPair a2 w2) vc vs) (MkTriPair (MkTriPair a1 vc) (MkTriPair a2 vc))

data QExtLToAc1Ac1Rel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) (TriPair a w) c s) (p :: TriPair (TriPair a c) (TriPair a c)) where
    MkQExtLToAc1Ac1Rel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c} {vs :: s}. QExtLToAc1Ac1Rel a w c s (MkTriQuad (MkTriPair a1 w1) (MkTriPair a2 w2) vc vs) (MkTriPair (MkTriPair a1 vc) (MkTriPair a1 vc))

data QExtLToSRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) (TriPair a w) c s) (r :: s) where
    MkQExtLToSRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {a1 :: a} {w1 :: w} {a2 :: a} {w2 :: w} {vc :: c} {vs :: s}. QExtLToSRel a w c s (MkTriQuad (MkTriPair a1 w1) (MkTriPair a2 w2) vc vs) vs

data AwCCToAc1wRel (a :: Type) (w :: Type) (c :: Type) (t :: TriTriple (TriPair a w) c c) (p :: TriPair (TriPair a c) w) where
    MkAwCCToAc1wRel :: forall {a :: Type} {w :: Type} {c :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c}. AwCCToAc1wRel a w c (MkTriTriple (MkTriPair va vw) c1 c2) (MkTriPair (MkTriPair va c1) vw)

data AwCCToAc2wRel (a :: Type) (w :: Type) (c :: Type) (t :: TriTriple (TriPair a w) c c) (p :: TriPair (TriPair a c) w) where
    MkAwCCToAc2wRel :: forall {a :: Type} {w :: Type} {c :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c}. AwCCToAc2wRel a w c (MkTriTriple (MkTriPair va vw) c1 c2) (MkTriPair (MkTriPair va c2) vw)

data QExtRToAc1wsRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) c c s) (t :: TriTriple (TriPair a c) w s) where
    MkQExtRToAc1wsRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c} {vs :: s}. QExtRToAc1wsRel a w c s (MkTriQuad (MkTriPair va vw) c1 c2 vs) (MkTriTriple (MkTriPair va c1) vw vs)

data QExtRToAc2wsRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) c c s) (t :: TriTriple (TriPair a c) w s) where
    MkQExtRToAc2wsRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c} {vs :: s}. QExtRToAc2wsRel a w c s (MkTriQuad (MkTriPair va vw) c1 c2 vs) (MkTriTriple (MkTriPair va c2) vw vs)

data QExtRToAc1Ac2sRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) c c s) (t :: TriTriple (TriPair a c) (TriPair a c) s) where
    MkQExtRToAc1Ac2sRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c} {vs :: s}. QExtRToAc1Ac2sRel a w c s (MkTriQuad (MkTriPair va vw) c1 c2 vs) (MkTriTriple (MkTriPair va c1) (MkTriPair va c2) vs)

data QExtRToAc1sRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) c c s) (p :: TriPair (TriPair a c) s) where
    MkQExtRToAc1sRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c} {vs :: s}. QExtRToAc1sRel a w c s (MkTriQuad (MkTriPair va vw) c1 c2 vs) (MkTriPair (MkTriPair va c1) vs)

data QExtRToWsRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) c c s) (p :: TriPair w s) where
    MkQExtRToWsRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c} {vs :: s}. QExtRToWsRel a w c s (MkTriQuad (MkTriPair va vw) c1 c2 vs) (MkTriPair vw vs)

data QExtRToAc1Ac2Rel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) c c s) (p :: TriPair (TriPair a c) (TriPair a c)) where
    MkQExtRToAc1Ac2Rel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c} {vs :: s}. QExtRToAc1Ac2Rel a w c s (MkTriQuad (MkTriPair va vw) c1 c2 vs) (MkTriPair (MkTriPair va c1) (MkTriPair va c2))

data QExtRToAc1Ac1Rel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) c c s) (p :: TriPair (TriPair a c) (TriPair a c)) where
    MkQExtRToAc1Ac1Rel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c} {vs :: s}. QExtRToAc1Ac1Rel a w c s (MkTriQuad (MkTriPair va vw) c1 c2 vs) (MkTriPair (MkTriPair va c1) (MkTriPair va c1))

data QExtRToSRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) c c s) (r :: s) where
    MkQExtRToSRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c} {vs :: s}. QExtRToSRel a w c s (MkTriQuad (MkTriPair va vw) c1 c2 vs) vs

data QExtRToAccSRel (a :: Type) (w :: Type) (c :: Type) (s :: Type) (q :: TriQuad (TriPair a w) c c s) (r :: TriQuad a c c s) where
    MkQExtRToAccSRel :: forall {a :: Type} {w :: Type} {c :: Type} {s :: Type} {va :: a} {vw :: w} {c1 :: c} {c2 :: c} {vs :: s}. QExtRToAccSRel a w c s (MkTriQuad (MkTriPair va vw) c1 c2 vs) (MkTriQuad va c1 c2 vs)

data AwbsToAsRel (a :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad a w b s) (p :: TriPair a s) where
    MkAwbsToAsRel :: forall {a :: Type} {w :: Type} {b :: Type} {s :: Type} {va :: a} {vw :: w} {vb :: b} {vs :: s}. AwbsToAsRel a w b s (MkTriQuad va vw vb vs) (MkTriPair va vs)

data TotQCToAcsRel (a :: Type) (w :: Type) (b :: Type) (s :: Type) (c :: Type) (p :: TriPair (TriQuad a w b s) c) (r :: TriPair (TriPair a c) s) where
    MkTotQCToAcsRel :: forall {a :: Type} {w :: Type} {b :: Type} {s :: Type} {c :: Type} {va :: a} {vw :: w} {vb :: b} {vs :: s} {vc :: c}. TotQCToAcsRel a w b s c (MkTriPair (MkTriQuad va vw vb vs) vc) (MkTriPair (MkTriPair va vc) vs)

data TotQCToAcwsRel (a :: Type) (w :: Type) (b :: Type) (s :: Type) (c :: Type) (p :: TriPair (TriQuad a w b s) c) (t :: TriTriple (TriPair a c) w s) where
    MkTotQCToAcwsRel :: forall {a :: Type} {w :: Type} {b :: Type} {s :: Type} {c :: Type} {va :: a} {vw :: w} {vb :: b} {vs :: s} {vc :: c}. TotQCToAcwsRel a w b s c (MkTriPair (MkTriQuad va vw vb vs) vc) (MkTriTriple (MkTriPair va vc) vw vs)

data TotQCToAwcRel (a :: Type) (w :: Type) (b :: Type) (s :: Type) (c :: Type) (p :: TriPair (TriQuad a w b s) c) (r :: TriPair (TriPair a w) c) where
    MkTotQCToAwcRel :: forall {a :: Type} {w :: Type} {b :: Type} {s :: Type} {c :: Type} {va :: a} {vw :: w} {vb :: b} {vs :: s} {vc :: c}. TotQCToAwcRel a w b s c (MkTriPair (MkTriQuad va vw vb vs) vc) (MkTriPair (MkTriPair va vw) vc)

data AwbsToWsRel (a :: Type) (w :: Type) (b :: Type) (s :: Type) (q :: TriQuad a w b s) (p :: TriPair w s) where
    MkAwbsToWsRel :: forall {a :: Type} {w :: Type} {b :: Type} {s :: Type} {va :: a} {vw :: w} {vb :: b} {vs :: s}. AwbsToWsRel a w b s (MkTriQuad va vw vb vs) (MkTriPair vw vs)

data TotQCToWsRel (a :: Type) (w :: Type) (b :: Type) (s :: Type) (c :: Type) (p :: TriPair (TriQuad a w b s) c) (r :: TriPair w s) where
    MkTotQCToWsRel :: forall {a :: Type} {w :: Type} {b :: Type} {s :: Type} {c :: Type} {va :: a} {vw :: w} {vb :: b} {vs :: s} {vc :: c}. TotQCToWsRel a w b s c (MkTriPair (MkTriQuad va vw vb vs) vc) (MkTriPair vw vs)

data PbP1SecRel (a :: Type) (w :: Type) (p :: TriPair (TriPair a w) a) (t :: TriTriple (TriPair a w) (TriPair a w) a) where
    MkPbP1SecRel :: forall {a :: Type} {w :: Type} {va :: a} {vw :: w} {va' :: a}. PbP1SecRel a w (MkTriPair (MkTriPair va vw) va') (MkTriTriple (MkTriPair va vw) (MkTriPair va vw) va')

data AwCAToCaaRel (a :: Type) (w :: Type) (c :: Type) (t :: TriTriple (TriPair a w) c a) (u :: TriTriple c a a) where
    MkAwCAToCaaRel :: forall {a :: Type} {w :: Type} {c :: Type} {va :: a} {vw :: w} {vc :: c} {va' :: a}. AwCAToCaaRel a w c (MkTriTriple (MkTriPair va vw) vc va') (MkTriTriple vc va va')

data AwCAToAcwRel (a :: Type) (w :: Type) (c :: Type) (t :: TriTriple (TriPair a w) c a) (p :: TriPair (TriPair a c) w) where
    MkAwCAToAcwRel :: forall {a :: Type} {w :: Type} {c :: Type} {va :: a} {vw :: w} {vc :: c} {va' :: a}. AwCAToAcwRel a w c (MkTriTriple (MkTriPair va vw) vc va') (MkTriPair (MkTriPair va vc) vw)

-- | A slice morphism @k : (W, q) -> (Pi_f(p), pi)@ satisfies @k(w, (b, s)) |- q(w, b)@.
triPiKToQ ::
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
        {relPiProj :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {relK :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {pfQ :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}.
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
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi relPiProj relK ->
    reidxR (TriPair w (TriPair b (TPred prop (TriPair a c)))) (TriPair w b) (PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk w b okW okB) (PairFRel w b (TPred prop (TriPair a c))) relQ pfQ ->
    ent (TriPair w (TriPair b (TPred prop (TriPair a c)))) (PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) relK pfQ
triPiKToQ tp morF morP prodAC powSp prodBP@(MkTriProdEqSpec rEBP1 rEBP2 mrBP) fstSp@(MkTriFstSpec rFB1 rFB2 mrFst) secSp subSp@(MkTriSubObjSpec _ mrSub) spProj slK rPFQ =
    let hpWBS = trFiber tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))
        hpWB = trFiber tp @(TriPair w b) @(PairOk w b okW okB)
        dsWBS = diagSndSetFun @w @(TriPair b (TPred prop (TriPair a c))) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        idWBS = idSetFun @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))
        pairF = pairFSetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        ppFst = ppFstSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        ppSnd = ppSndSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        pFstX = pFstXSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        pFstY = pFstYSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        p12F = proj12SetFun @w @(TriPair b (TPred prop (TriPair a c))) @b @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @okB
        p23F = proj23SetFun @w @(TriPair b (TPred prop (TriPair a c))) @b @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @okB
        p13F = proj13SetFun @w @(TriPair b (TPred prop (TriPair a c))) @b @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @okB
        secF :: SetFun (TriPair w (TriPair b (TPred prop (TriPair a c)))) (TriTriple w (TriPair b (TPred prop (TriPair a c))) b) (PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (TripleOk w (TriPair b (TPred prop (TriPair a c))) b okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) (PiKToQSecRel w b (TPred prop (TriPair a c)))
        secF = MkSetFun (\(MkPairOk ow (MkPairOk ob os)) -> MkSomeRelOut (MkTripleOk ow (MkPairOk ob os) ob) MkPiKToQSecRel) (\_ MkPiKToQSecRel MkPiKToQSecRel -> Refl) (\(MkPairOk ow (MkPairOk ob os)) MkPiKToQSecRel -> MkTripleOk ow (MkPairOk ob os) ob)
        sec23 :: SetFun (TriPair w (TriPair b (TPred prop (TriPair a c)))) (TriPair (TriPair b (TPred prop (TriPair a c))) b) (PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (PairOk (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) (PiKToQ23Rel w b (TPred prop (TriPair a c)))
        sec23 = MkSetFun (\(MkPairOk _ (MkPairOk ob os)) -> MkSomeRelOut (MkPairOk (MkPairOk ob os) ob) MkPiKToQ23Rel) (\_ MkPiKToQ23Rel MkPiKToQ23Rel -> Refl) (\(MkPairOk _ (MkPairOk ob os)) MkPiKToQ23Rel -> MkPairOk (MkPairOk ob os) ob)
     in case triCompTot tp @w @(TriPair b (TPred prop (TriPair a c))) @b @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @okB @relK @fstBP of
            MkSome4 @fk12 @fk23 @fkm @fstK spFstK@(MkTriCompSpec rK12 rF23 mrFK eFK) ->
                case (trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(DiagSndRel w (TriPair b (TPred prop (TriPair a c)))) @eqPi dsWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(DiagSndRel w (TriPair b (TPred prop (TriPair a c)))) @eqBP dsWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(DiagSndRel w (TriPair b (TPred prop (TriPair a c)))) @eBP1 dsWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(DiagSndRel w (TriPair b (TPred prop (TriPair a c)))) @eBP2 dsWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(IdRel (TriPair w (TriPair b (TPred prop (TriPair a c))))) @relK idWBS) of
                    (MkSomeTriposPred rDsPi, MkSomeTriposPred rDsBP, MkSomeTriposPred @d1 rD1, MkSomeTriposPred @d2 rD2, MkSomeTriposPred rIdK) ->
                        case (hpMeet hpWBS (allOk @d1) (allOk @d2), trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple w (TriPair b (TPred prop (TriPair a c))) b) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) b okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) @(PiKToQSecRel w b (TPred prop (TriPair a c))) @fk12 secF, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple w (TriPair b (TPred prop (TriPair a c))) b) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) b okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) @(PiKToQSecRel w b (TPred prop (TriPair a c))) @fk23 secF, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple w (TriPair b (TPred prop (TriPair a c))) b) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) b okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) @(PiKToQSecRel w b (TPred prop (TriPair a c))) @fkm secF, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) b) @(TriPair w b) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) b okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) @(PairOk w b okW okB) @(Proj13Rel w (TriPair b (TPred prop (TriPair a c))) b) @fstK p13F, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w b) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w b okW okB) @(PairFRel w b (TPred prop (TriPair a c))) @fstK pairF) of
                            (MkSomeMeet _ mrD _, MkSomeTriposPred @sf12 rSF12, MkSomeTriposPred @sf23 rSF23, MkSomeTriposPred rSFM, MkSomeTriposPred @p13FK rP13FK, MkSomeTriposPred rPFstK) ->
                                case (hpMeet hpWBS (allOk @sf12) (allOk @sf23), trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriTriple w (TriPair b (TPred prop (TriPair a c))) b) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) b okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) @(PiKToQSecRel w b (TPred prop (TriPair a c))) @p13FK secF, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) b) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) @(PiKToQ23Rel w b (TPred prop (TriPair a c))) @fb1 sec23, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) b) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) @(PiKToQ23Rel w b (TPred prop (TriPair a c))) @fb2 sec23, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) b) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB) @(PiKToQ23Rel w b (TPred prop (TriPair a c))) @fstBP sec23) of
                                    (MkSomeMeet _ mrSF _, MkSomeTriposPred rSecP13, MkSomeTriposPred @u1 rU1, MkSomeTriposPred @u2 rU2, MkSomeTriposPred rUFst) ->
                                        case hpMeet hpWBS (allOk @u1) (allOk @u2) of
                                            MkSomeMeet _ mrU _ ->
                                                let eqFstQ = triPiSliceFstEq tp morF morP prodAC powSp prodBP fstSp secSp subSp spProj slK spFstK
                                                    getBP = hpTrans hpWBS (tmStrictR (tsmMor slK) rDsPi) (hpTrans hpWBS (trReidxMono tp dsWBS rDsPi rDsBP (triMeetL tp mrSub)) (preFwd (triReidxMeetEq tp dsWBS mrBP rD1 rD2 rDsBP mrD)))
                                                    to12 = hpTrans hpWBS (preBwd (trReidxId tp rIdK)) (preFwd (triReidxCompExt tp secF p12F idWBS (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkIdRel -> MkTriCompRel MkPiKToQSecRel MkProj12Rel) (\_ (MkTriCompRel MkPiKToQSecRel MkProj12Rel) -> MkIdRel)) rK12 rSF12 rIdK))
                                                    toU1 = hpTrans hpWBS getBP (hpTrans hpWBS (triMeetL tp mrD) (preFwd (triReidxSquare tp dsWBS ppFst sec23 pFstX (MkSetFunExtEq (\_ (MkTriCompRel MkDiagSndRel MkPPFstRel) -> MkTriCompRel MkPiKToQ23Rel MkPFstXRel) (\_ (MkTriCompRel MkPiKToQ23Rel MkPFstXRel) -> MkTriCompRel MkDiagSndRel MkPPFstRel)) rEBP1 rD1 rFB1 rU1)))
                                                    toU2 = hpTrans hpWBS getBP (hpTrans hpWBS (triMeetR tp mrD) (preFwd (triReidxSquare tp dsWBS ppSnd sec23 pFstY (MkSetFunExtEq (\_ (MkTriCompRel MkDiagSndRel MkPPSndRel) -> MkTriCompRel MkPiKToQ23Rel MkPFstYRel) (\_ (MkTriCompRel MkPiKToQ23Rel MkPFstYRel) -> MkTriCompRel MkDiagSndRel MkPPSndRel)) rEBP2 rD2 rFB2 rU2)))
                                                    to23 = hpTrans hpWBS (hpTrans hpWBS (triMeetIntro tp mrU toU1 toU2) (preBwd (triReidxMeetEq tp sec23 mrFst rU1 rU2 rUFst mrU))) (preFwd (triReidxCompExt tp secF p23F sec23 (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkPiKToQ23Rel -> MkTriCompRel MkPiKToQSecRel MkProj23Rel) (\_ (MkTriCompRel MkPiKToQSecRel MkProj23Rel) -> MkPiKToQ23Rel)) rF23 rSF23 rUFst))
                                                    toFM = hpTrans hpWBS (triMeetIntro tp mrSF to12 to23) (preBwd (triReidxMeetEq tp secF mrFK rSF12 rSF23 rSFM mrSF))
                                                    toP13 = trReidxMono tp secF rSFM rSecP13 (trExistsAdjFwd tp p13F eFK rP13FK (hpRefl hpWB (allOk @fstK)))
                                                    toFstK = preBwd (triReidxCompExt tp secF p13F pairF (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkPairFRel -> MkTriCompRel MkPiKToQSecRel MkProj13Rel) (\_ (MkTriCompRel MkPiKToQSecRel MkProj13Rel) -> MkPairFRel)) rP13FK rSecP13 rPFstK)
                                                 in hpTrans hpWBS toFM (hpTrans hpWBS toP13 (hpTrans hpWBS toFstK (trReidxMono tp pairF rPFstK rPFQ (preFwd eqFstQ))))

-- | For @k : (W, q) -> (Pi_f(p), pi)@ and @k2 = snd . k@, @k2(w, s) |- exists b. q(w, b) /\ isSec(b, s)@.
triPiK2ToQSec ::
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
        {sb1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sb2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sndBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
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
        {relPiProj :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {relK :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {k212 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k223 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k2m :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {relK2 :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {q12 :: TPred prop (TriTriple w b (TPred prop (TriPair a c)))}
        {sec23 :: TPred prop (TriTriple w b (TPred prop (TriPair a c)))}
        {mQSec :: TPred prop (TriTriple w b (TPred prop (TriPair a c)))}
        {exQSec :: TPred prop (TriPair w (TPred prop (TriPair a c)))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriFstSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow fb1 fb2 fstBP ->
    TriSndSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow sb1 sb2 sndBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
    TriCompSpec prop meetR reidxR exR (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB eqPi fstBP pr12 pr23 prm relPiProj ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi relPiProj relK ->
    TriCompSpec prop meetR reidxR exR w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) relK sndBP k212 k223 k2m relK2 ->
    reidxR (TriTriple w b (TPred prop (TriPair a c))) (TriPair w b) (TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk w b okW okB) (Proj12Rel w b (TPred prop (TriPair a c))) relQ q12 ->
    reidxR (TriTriple w b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (Proj23Rel w b (TPred prop (TriPair a c))) isSec sec23 ->
    meetR (TriTriple w b (TPred prop (TriPair a c))) (TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) q12 sec23 mQSec ->
    exR (TriTriple w b (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (Proj13Rel w b (TPred prop (TriPair a c))) mQSec exQSec ->
    ent (TriPair w (TPred prop (TriPair a c))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) relK2 exQSec
triPiK2ToQSec tp morF morP prodAC powSp prodBP@(MkTriProdEqSpec rEBP1 rEBP2 mrBP) fstSp (MkTriSndSpec rSB1 rSB2 mrSnd) secSp subSp@(MkTriSubObjSpec rIsSec1 mrSub) spProj slK (MkTriCompSpec rK12 rS23 mrK2 eK2) rQ12 rSec23 mrQSec eQSec =
    let objPi = triPiObj tp morF morP prodAC powSp prodBP secSp subSp
        hpT = trFiber tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))))
        hpWS = trFiber tp @(TriPair w (TPred prop (TriPair a c))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))
        p12T = proj12SetFun @w @(TriPair b (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c)))
        p23T = proj23SetFun @w @(TriPair b (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c)))
        p13T = proj13SetFun @w @(TriPair b (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c)))
        p12WBS = proj12SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        p23WBS = proj23SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        p13WBS = proj13SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        pairF = pairFSetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        dsWBS = diagSndSetFun @w @(TriPair b (TPred prop (TriPair a c))) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        sndWBS = sndSetFun @w @(TriPair b (TPred prop (TriPair a c))) @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        fstPi2 = fstSetFun @(TriPair b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        swPi = swapSetFun @(TriPair b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        ppFst = ppFstSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        ppSnd = ppSndSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        pSndX = pSndXSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        pSndY = pSndYSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
        toPiPair :: SetFun (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (K2ToPiPairRel w b (TPred prop (TriPair a c)))
        toPiPair = MkSetFun (\(MkTripleOk _ (MkPairOk ob os1) os2) -> MkSomeRelOut (MkPairOk (MkPairOk ob os1) (MkPairOk ob os2)) MkK2ToPiPairRel) (\_ MkK2ToPiPairRel MkK2ToPiPairRel -> Refl) (\(MkTripleOk _ (MkPairOk ob os1) os2) MkK2ToPiPairRel -> MkPairOk (MkPairOk ob os1) (MkPairOk ob os2))
        toPiSw :: SetFun (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) (TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) (TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) (K2ToPiPairSwapRel w b (TPred prop (TriPair a c)))
        toPiSw = MkSetFun (\(MkTripleOk _ (MkPairOk ob os1) os2) -> MkSomeRelOut (MkPairOk (MkPairOk ob os2) (MkPairOk ob os1)) MkK2ToPiPairSwapRel) (\_ MkK2ToPiPairSwapRel MkK2ToPiPairSwapRel -> Refl) (\(MkTripleOk _ (MkPairOk ob os1) os2) MkK2ToPiPairSwapRel -> MkPairOk (MkPairOk ob os2) (MkPairOk ob os1))
        toWbs :: SetFun (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) (TriTriple w b (TPred prop (TriPair a c))) (TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) (TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) (K2ToWbsRel w b (TPred prop (TriPair a c)))
        toWbs = MkSetFun (\(MkTripleOk ow (MkPairOk ob _) os2) -> MkSomeRelOut (MkTripleOk ow ob os2) MkK2ToWbsRel) (\_ MkK2ToWbsRel MkK2ToWbsRel -> Refl) (\(MkTripleOk ow (MkPairOk ob _) os2) MkK2ToWbsRel -> MkTripleOk ow ob os2)
        toBs :: SetFun (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (K2ToBsRel w b (TPred prop (TriPair a c)))
        toBs = MkSetFun (\(MkTripleOk _ (MkPairOk ob _) os2) -> MkSomeRelOut (MkPairOk ob os2) MkK2ToBsRel) (\_ MkK2ToBsRel MkK2ToBsRel -> Refl) (\(MkTripleOk _ (MkPairOk ob _) os2) MkK2ToBsRel -> MkPairOk ob os2)
     in case (trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair w b) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk w b okW okB) @(PairFRel w b (TPred prop (TriPair a c))) @relQ pairF, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(DiagSndRel w (TriPair b (TPred prop (TriPair a c)))) @eqPi dsWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(DiagSndRel w (TriPair b (TPred prop (TriPair a c)))) @isSec1 dsWBS, trReidxTot tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TriPair b (TPred prop (TriPair a c))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(SndRel w (TriPair b (TPred prop (TriPair a c)))) @isSec sndWBS, trReidxTot tp @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(SwapRel (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @eqPi swPi) of
            (MkSomeTriposPred @pfQ rPFQ, MkSomeTriposPred rDsPi, MkSomeTriposPred rDsSec1, MkSomeTriposPred @sndSec rSndSec, MkSomeTriposPred @swEqPi rSwEqPi) ->
                case (trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj12Rel w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @pfQ p12T, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(Proj12Rel w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @sndSec p12T, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @sb1 p23T, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @sb2 p23T, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @exQSec p13T) of
                    (MkSomeTriposPred rP12Q, MkSomeTriposPred rP12Sec, MkSomeTriposPred @p23S1 rP23S1, MkSomeTriposPred @p23S2 rP23S2, MkSomeTriposPred rP13Ex) ->
                        case (hpMeet hpT (allOk @p23S1) (allOk @p23S2), trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(K2ToPiPairRel w b (TPred prop (TriPair a c))) @eBP1 toPiPair, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(K2ToPiPairRel w b (TPred prop (TriPair a c))) @eBP2 toPiPair, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(K2ToPiPairRel w b (TPred prop (TriPair a c))) @eqBP toPiPair, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(K2ToPiPairRel w b (TPred prop (TriPair a c))) @isSec1 toPiPair, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(K2ToPiPairRel w b (TPred prop (TriPair a c))) @eqPi toPiPair, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(K2ToPiPairRel w b (TPred prop (TriPair a c))) @swEqPi toPiPair) of
                            (MkSomeMeet _ mrS _, MkSomeTriposPred @tp1 rTP1, MkSomeTriposPred @tp2 rTP2, MkSomeTriposPred @tpBP rTPBP, MkSomeTriposPred @tpSec1 rTPSec1, MkSomeTriposPred rTPPi, MkSomeTriposPred rTPSw) ->
                                case (hpMeet hpT (allOk @tp1) (allOk @tp2), hpMeet hpT (allOk @tpBP) (allOk @tpSec1), trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(K2ToPiPairSwapRel w b (TPred prop (TriPair a c))) @eqPi toPiSw, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c)))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))) @(K2ToPiPairSwapRel w b (TPred prop (TriPair a c))) @isSec1 toPiSw, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(K2ToBsRel w b (TPred prop (TriPair a c))) @isSec toBs, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(K2ToWbsRel w b (TPred prop (TriPair a c))) @q12 toWbs, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(K2ToWbsRel w b (TPred prop (TriPair a c))) @sec23 toWbs, trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(K2ToWbsRel w b (TPred prop (TriPair a c))) @mQSec toWbs, trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel w b (TPred prop (TriPair a c))) @exQSec p13WBS) of
                                    (MkSomeMeet _ mrTP _, MkSomeMeet _ mrTPPi _, MkSomeTriposPred rSwPi, MkSomeTriposPred rSwSec1, MkSomeTriposPred rBsSec, MkSomeTriposPred @wq12 rWQ12, MkSomeTriposPred @ws23 rWS23, MkSomeTriposPred rWM, MkSomeTriposPred @p13WEx rP13WEx) ->
                                        case (hpMeet hpT (allOk @wq12) (allOk @ws23), trReidxTot tp @(TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(TripleOk w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(K2ToWbsRel w b (TPred prop (TriPair a c))) @p13WEx toWbs) of
                                            (MkSomeMeet _ mrW _, MkSomeTriposPred rWEx) ->
                                                let kToSec = hpTrans (trFiber tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))) (tmStrictR (tsmMor slK) rDsPi) (hpTrans (trFiber tp @(TriPair w (TriPair b (TPred prop (TriPair a c)))) @(PairOk w (TriPair b (TPred prop (TriPair a c))) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))))) (trReidxMono tp dsWBS rDsPi rDsSec1 (triMeetR tp mrSub)) (preBwd (triReidxCompExt tp dsWBS fstPi2 sndWBS (MkSetFunExtEq (\(MkPairOk _ (MkPairOk _ _)) MkSndRel -> MkTriCompRel MkDiagSndRel MkFstRel) (\_ (MkTriCompRel MkDiagSndRel MkFstRel) -> MkSndRel)) rIsSec1 rDsSec1 rSndSec)))
                                                    spS = hpTrans hpT (triMeetR tp mrK2) (preFwd (triReidxMeetEq tp p23T mrSnd rP23S1 rP23S2 rS23 mrS))
                                                    toTP1 = hpTrans hpT spS (hpTrans hpT (triMeetL tp mrS) (preFwd (triReidxSquare tp p23T pSndX toPiPair ppFst (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkPSndXRel) -> MkTriCompRel MkK2ToPiPairRel MkPPFstRel) (\_ (MkTriCompRel MkK2ToPiPairRel MkPPFstRel) -> MkTriCompRel MkProj23Rel MkPSndXRel)) rSB1 rP23S1 rEBP1 rTP1)))
                                                    toTP2 = hpTrans hpT spS (hpTrans hpT (triMeetR tp mrS) (preFwd (triReidxSquare tp p23T pSndY toPiPair ppSnd (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkPSndYRel) -> MkTriCompRel MkK2ToPiPairRel MkPPSndRel) (\_ (MkTriCompRel MkK2ToPiPairRel MkPPSndRel) -> MkTriCompRel MkProj23Rel MkPSndYRel)) rSB2 rP23S2 rEBP2 rTP2)))
                                                    toTPBP = hpTrans hpT (triMeetIntro tp mrTP toTP1 toTP2) (preBwd (triReidxMeetEq tp toPiPair mrBP rTP1 rTP2 rTPBP mrTP))
                                                    toTPSec1 = hpTrans hpT (triMeetL tp mrK2) (hpTrans hpT (trReidxMono tp p12T rK12 rP12Sec kToSec) (preFwd (triReidxSquare tp p12T sndWBS toPiPair fstPi2 (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) _) (MkTriCompRel MkProj12Rel MkSndRel) -> MkTriCompRel MkK2ToPiPairRel MkFstRel) (\_ (MkTriCompRel MkK2ToPiPairRel MkFstRel) -> MkTriCompRel MkProj12Rel MkSndRel)) rSndSec rP12Sec rIsSec1 rTPSec1)))
                                                    toTPPi = hpTrans hpT (triMeetIntro tp mrTPPi toTPBP toTPSec1) (preBwd (triReidxMeetEq tp toPiPair mrSub rTPBP rTPSec1 rTPPi mrTPPi))
                                                    toWS23 = hpTrans hpT toTPPi (hpTrans hpT (trReidxMono tp toPiPair rTPPi rTPSw (toSym objPi rSwEqPi)) (hpTrans hpT (preBwd (triReidxCompExt tp toPiPair swPi toPiSw (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) _) MkK2ToPiPairSwapRel -> MkTriCompRel MkK2ToPiPairRel MkSwapRel) (\_ (MkTriCompRel MkK2ToPiPairRel MkSwapRel) -> MkK2ToPiPairSwapRel)) rSwEqPi rTPSw rSwPi)) (hpTrans hpT (trReidxMono tp toPiSw rSwPi rSwSec1 (triMeetR tp mrSub)) (hpTrans hpT (preBwd (triReidxCompExt tp toPiSw fstPi2 toBs (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) _) MkK2ToBsRel -> MkTriCompRel MkK2ToPiPairSwapRel MkFstRel) (\_ (MkTriCompRel MkK2ToPiPairSwapRel MkFstRel) -> MkK2ToBsRel)) rIsSec1 rSwSec1 rBsSec)) (preFwd (triReidxCompExt tp toWbs p23WBS toBs (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) _) MkK2ToBsRel -> MkTriCompRel MkK2ToWbsRel MkProj23Rel) (\_ (MkTriCompRel MkK2ToWbsRel MkProj23Rel) -> MkK2ToBsRel)) rSec23 rWS23 rBsSec))))))
                                                    toWQ12 = hpTrans hpT (triMeetL tp mrK2) (hpTrans hpT (trReidxMono tp p12T rK12 rP12Q (triPiKToQ tp morF morP prodAC powSp prodBP fstSp secSp subSp spProj slK rPFQ)) (preFwd (triReidxSquare tp p12T pairF toWbs p12WBS (MkSetFunExtEq (\_ (MkTriCompRel MkProj12Rel MkPairFRel) -> MkTriCompRel MkK2ToWbsRel MkProj12Rel) (\_ (MkTriCompRel MkK2ToWbsRel MkProj12Rel) -> MkTriCompRel MkProj12Rel MkPairFRel)) rPFQ rP12Q rQ12 rWQ12)))
                                                    stepT = hpTrans hpT (hpTrans hpT (triMeetIntro tp mrW toWQ12 toWS23) (preBwd (triReidxMeetEq tp toWbs mrQSec rWQ12 rWS23 rWM mrW))) (hpTrans hpT (trReidxMono tp toWbs rWM rWEx (trExistsAdjFwd tp p13WBS eQSec rP13WEx (hpRefl hpWS (allOk @exQSec)))) (preBwd (triReidxCompExt tp toWbs p13WBS p13T (MkSetFunExtEq (\(MkTripleOk _ (MkPairOk _ _) _) MkProj13Rel -> MkTriCompRel MkK2ToWbsRel MkProj13Rel) (\_ (MkTriCompRel MkK2ToWbsRel MkProj13Rel) -> MkProj13Rel)) rP13WEx rWEx rP13Ex)))
                                                 in trExistsAdjBwd tp p13T eK2 rP13Ex stepT

-- | For @k : (W, q) -> (Pi_f(p), pi)@, @exKEv((a, c), w) = exists s. k2(w, s) /\ evTr((a, c), s)@ entails @dPb(a, w) /\ p(c, a)@.
triPiK2EvToFib ::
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
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fxW :: TPred prop (TriPair (TriPair a w) a)}
        {fyW :: TPred prop (TriPair (TriPair a w) a)}
        {fstAW :: TPred prop (TriPair (TriPair a w) a)}
        {sxW :: TPred prop (TriPair (TriPair a w) w)}
        {syW :: TPred prop (TriPair (TriPair a w) w)}
        {sndAW :: TPred prop (TriPair (TriPair a w) w)}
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
        {sb1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sb2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sndBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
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
        {relPiProj :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {relK :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {k212 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k223 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k2m :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {relK2 :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {k23 :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {ev13' :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {mKEv :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {exKEv :: TPred prop (TriPair (TriPair a c) w)}
        {dPb :: TPred prop (TriPair a w)}
        {acwDPb :: TPred prop (TriPair (TriPair a c) w)}
        {acwP :: TPred prop (TriPair (TriPair a c) w)}
        {mFib :: TPred prop (TriPair (TriPair a c) w)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fxW fyW fstAW ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sxW syW sndAW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB fstAW relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB sndAW relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriFstSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow fb1 fb2 fstBP ->
    TriSndSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow sb1 sb2 sndBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
    TriCompSpec prop meetR reidxR exR (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB eqPi fstBP pr12 pr23 prm relPiProj ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi relPiProj relK ->
    TriCompSpec prop meetR reidxR exR w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) relK sndBP k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) relK2 k23 ->
    reidxR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (Proj13Rel (TriPair a c) w (TPred prop (TriPair a c))) evTr ev13' ->
    meetR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) k23 ev13' mKEv ->
    exR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) w) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) mKEv exKEv ->
    reidxR (TriPair a w) (TriPair (TriPair a w) (TriPair a w)) (PairOk a w okA okW) (PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) (DiagRel (TriPair a w)) eqPb dPb ->
    reidxR (TriPair (TriPair a c) w) (TriPair a w) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk a w okA okW) (AcwToAwRel a c w) dPb acwDPb ->
    reidxR (TriPair (TriPair a c) w) (TriPair c a) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk c a okC okA) (AcwToCaRel a c w) relP acwP ->
    meetR (TriPair (TriPair a c) w) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) acwDPb acwP mFib ->
    ent (TriPair (TriPair a c) w) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) exKEv mFib
triPiK2EvToFib tp morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp prodAC powSp prodBP fstSp sndSp secSp@(MkTriPiSecSpec (MkTriPiFibSpec rFAb rPCa mrFP rEv13 irFib aFib) _ _ mrFibSgl mrIsSec) subSp spProj slK spK2 rK23 rEv13' mrKEv eKEv rDPb rAcwDPb rAcwP mrFib =
    let hpT = trFiber tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))))
        hpWBS = trFiber tp @(TriTriple w b (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c))))
        hpQ = trFiber tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c))))
        hpBS = trFiber tp @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
        hpAWB = trFiber tp @(TriPair (TriPair a w) b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB)
        hpAW = trFiber tp @(TriPair a w) @(PairOk a w okA okW)
        p12ACWS = proj12SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p23ACWS = proj23SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p13ACWS = proj13SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p12WBS = proj12SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        p23WBS = proj23SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        p13WBS = proj13SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        p23ACB = proj23SetFun @(TriPair a c) @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okB @(AllOk (TPred prop (TriPair a c)))
        p13ACB = proj13SetFun @(TriPair a c) @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okB @(AllOk (TPred prop (TriPair a c)))
        acbAb = acbToAbSetFun @a @c @b @(TPred prop (TriPair a c)) @okA @okC @okB @(AllOk (TPred prop (TriPair a c)))
        acbCa = acbToCaSetFun @a @c @b @(TPred prop (TriPair a c)) @okA @okC @okB @(AllOk (TPred prop (TriPair a c)))
        awAb = awBToAbSetFun @a @w @b @okA @okW @okB
        awWb = awBToWbSetFun @a @w @b @okA @okW @okB
        fstAWB = fstSetFun @(TriPair a w) @b @(PairOk a w okA okW) @okB
        q124 = q124SetFun @(TriPair a c) @w @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        q234 = q234SetFun @(TriPair a c) @w @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        q12 = q12SetFun @(TriPair a c) @w @b @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @okB @(AllOk (TPred prop (TriPair a c)))
        acwAw :: SetFun (TriPair (TriPair a c) w) (TriPair a w) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk a w okA okW) (AcwToAwRel a c w)
        acwAw = MkSetFun (\(MkPairOk (MkPairOk oa _) ow) -> MkSomeRelOut (MkPairOk oa ow) MkAcwToAwRel) (\_ MkAcwToAwRel MkAcwToAwRel -> Refl) (\(MkPairOk (MkPairOk oa _) ow) MkAcwToAwRel -> MkPairOk oa ow)
        acwCa :: SetFun (TriPair (TriPair a c) w) (TriPair c a) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk c a okC okA) (AcwToCaRel a c w)
        acwCa = MkSetFun (\(MkPairOk (MkPairOk oa oc) _) -> MkSomeRelOut (MkPairOk oc oa) MkAcwToCaRel) (\_ MkAcwToCaRel MkAcwToCaRel -> Refl) (\(MkPairOk (MkPairOk oa oc) _) MkAcwToCaRel -> MkPairOk oc oa)
        qAcbs :: SetFun (TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) (TriTriple (TriPair a c) b (TPred prop (TriPair a c))) (QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) (QAcWbsToAcbsRel a c w b (TPred prop (TriPair a c)))
        qAcbs = MkSetFun (\(MkQuadOk (MkPairOk oa oc) _ ob os) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc) ob os) MkQAcWbsToAcbsRel) (\_ MkQAcWbsToAcbsRel MkQAcWbsToAcbsRel -> Refl) (\(MkQuadOk oac _ ob os) MkQAcWbsToAcbsRel -> MkTripleOk oac ob os)
        qAwb :: SetFun (TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) (TriPair (TriPair a w) b) (QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a w) b (PairOk a w okA okW) okB) (QAcWbsToAwbRel a c w b (TPred prop (TriPair a c)))
        qAwb = MkSetFun (\(MkQuadOk (MkPairOk oa _) ow ob _) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) ob) MkQAcWbsToAwbRel) (\_ MkQAcWbsToAwbRel MkQAcWbsToAwbRel -> Refl) (\(MkQuadOk (MkPairOk oa _) ow ob _) MkQAcWbsToAwbRel -> MkPairOk (MkPairOk oa ow) ob)
        qAw :: SetFun (TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) (TriPair a w) (QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk a w okA okW) (QAcWbsToAwRel a c w b (TPred prop (TriPair a c)))
        qAw = MkSetFun (\(MkQuadOk (MkPairOk oa _) ow _ _) -> MkSomeRelOut (MkPairOk oa ow) MkQAcWbsToAwRel) (\_ MkQAcWbsToAwRel MkQAcWbsToAwRel -> Refl) (\(MkQuadOk (MkPairOk oa _) ow _ _) MkQAcWbsToAwRel -> MkPairOk oa ow)
        qCa :: SetFun (TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) (TriPair c a) (QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk c a okC okA) (QAcWbsToCaRel a c w b (TPred prop (TriPair a c)))
        qCa = MkSetFun (\(MkQuadOk (MkPairOk oa oc) _ _ _) -> MkSomeRelOut (MkPairOk oc oa) MkQAcWbsToCaRel) (\_ MkQAcWbsToCaRel MkQAcWbsToCaRel -> Refl) (\(MkQuadOk (MkPairOk oa oc) _ _ _) MkQAcWbsToCaRel -> MkPairOk oc oa)
        pbB :: SetPullback (TriTriple w b (TPred prop (TriPair a c))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) (TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) (Proj13Rel w b (TPred prop (TriPair a c))) (Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) (Q234Rel (TriPair a c) w b (TPred prop (TriPair a c))) (Q124Rel (TriPair a c) w b (TPred prop (TriPair a c)))
        pbB = MkSetPullback p13WBS p23ACWS q234 q124 (\_ MkQ234Rel MkQ124Rel MkProj13Rel MkProj23Rel -> Refl) (\(MkTripleOk ow ob os) (MkTripleOk oac _ _) MkProj13Rel MkProj23Rel -> MkSomePbWitness (MkQuadOk oac ow ob os) MkQ234Rel MkQ124Rel)
     in case (trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair w b) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk w b okW okB) @(Proj12Rel w b (TPred prop (TriPair a c))) @relQ p12WBS, trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w b (TPred prop (TriPair a c))) @isSec p23WBS, trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) @mFib p12ACWS) of
            (MkSomeTriposPred @q12 rQ12, MkSomeTriposPred @sec23 rSec23, MkSomeTriposPred @p12Fib rP12Fib) ->
                case hpMeet hpWBS (allOk @q12) (allOk @sec23) of
                    MkSomeMeet @mQSec _ mrQSec _ ->
                        case trExistsTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel w b (TPred prop (TriPair a c))) @mQSec p13WBS of
                            MkSomeTriposPred @exQSec eQSec ->
                                case (trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) @exQSec p23ACWS, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(Q234Rel (TriPair a c) w b (TPred prop (TriPair a c))) @mQSec q234, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel (TriPair a c) w b (TPred prop (TriPair a c))) @ev13' q124, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel (TriPair a c) w b (TPred prop (TriPair a c))) @p12Fib q124) of
                                    (MkSomeTriposPred rP23Ex, MkSomeTriposPred @qM rQM, MkSomeTriposPred @qEv rQEv, MkSomeTriposPred rQFib) ->
                                        case (trExistsTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel (TriPair a c) w b (TPred prop (TriPair a c))) @qM q124, hpMeet hpQ (allOk @qEv) (allOk @qM)) of
                                            (MkSomeTriposPred @exQM eQM, MkSomeMeet @mQE _ mrQE _) ->
                                                case (hpMeet hpT (allOk @ev13') (allOk @exQM), trExistsTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel (TriPair a c) w b (TPred prop (TriPair a c))) @mQE q124, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair a b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a b okA okB) @(AwBToAbRel a w b) @relF awAb, trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair w b) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk w b okW okB) @(AwBToWbRel a w b) @relQ awWb) of
                                                    (MkSomeMeet _ mrEvEx _, MkSomeTriposPred eMQE, MkSomeTriposPred @fAbW rFAbW, MkSomeTriposPred @qWbW rQWbW) ->
                                                        case hpMeet hpAWB (allOk @fAbW) (allOk @qWbW) of
                                                            MkSomeMeet @fqM _ mrFQ _ ->
                                                                case trExistsTot tp @(TriPair (TriPair a w) b) @(TriPair a w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a w okA okW) @(FstRel (TriPair a w) b) @fqM fstAWB of
                                                                    MkSomeTriposPred @exFQ eFQ ->
                                                                        case (trReidxTot tp @(TriPair (TriPair a w) b) @(TriPair a w) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(PairOk a w okA okW) @(FstRel (TriPair a w) b) @exFQ fstAWB, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(Q234Rel (TriPair a c) w b (TPred prop (TriPair a c))) @q12 q234, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(Q234Rel (TriPair a c) w b (TPred prop (TriPair a c))) @sec23 q234, trReidxTot tp @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) b (TPred prop (TriPair a c))) @secFib p23ACB) of
                                                                            (MkSomeTriposPred @fstExFQ rFstExFQ, MkSomeTriposPred @qq12 rQQ12, MkSomeTriposPred @qqs23 rQS23, MkSomeTriposPred @p23Fib rP23Fib) ->
                                                                                case (hpMeet hpQ (allOk @qq12) (allOk @qqs23), trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @p23Fib qAcbs, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @fibImp qAcbs, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @ev13 qAcbs, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @mFP qAcbs, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @fAb qAcbs, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) b (TPred prop (TriPair a c)) (PairOk a c okA okC) okB (AllOk (TPred prop (TriPair a c)))) @(QAcWbsToAcbsRel a c w b (TPred prop (TriPair a c))) @pCa qAcbs, trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w b (TPred prop (TriPair a c))) @secFib p23WBS) of
                                                                                    (MkSomeMeet _ mrQQS _, MkSomeTriposPred rQP23Fib, MkSomeTriposPred rQFImp, MkSomeTriposPred @qEvB rQEvB, MkSomeTriposPred @qMFP rQMFP, MkSomeTriposPred @qFAb rQFAb, MkSomeTriposPred @qPCa rQPCa, MkSomeTriposPred @wbsFib rWBSFib) ->
                                                                                        case (hpImp hpQ (allOk @qEvB) (allOk @qMFP), hpMeet hpQ (allOk @qFAb) (allOk @qPCa), trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(Q234Rel (TriPair a c) w b (TPred prop (TriPair a c))) @wbsFib q234, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair (TriPair a w) b) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(QAcWbsToAwbRel a c w b (TPred prop (TriPair a c))) @fAbW qAwb, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair (TriPair a w) b) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(QAcWbsToAwbRel a c w b (TPred prop (TriPair a c))) @qWbW qAwb, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair (TriPair a w) b) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(QAcWbsToAwbRel a c w b (TPred prop (TriPair a c))) @fqM qAwb, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair (TriPair a w) b) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a w) b (PairOk a w okA okW) okB) @(QAcWbsToAwbRel a c w b (TPred prop (TriPair a c))) @fstExFQ qAwb) of
                                                                                            (MkSomeImp _ irQF, MkSomeMeet _ mrQFP _, MkSomeTriposPred rQWbsFib, MkSomeTriposPred @qaF rQAF, MkSomeTriposPred @qaQ rQAQ, MkSomeTriposPred rQAFM, MkSomeTriposPred rQAFstEx) ->
                                                                                                case (hpMeet hpQ (allOk @qaF) (allOk @qaQ), trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair a w) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk a w okA okW) @(QAcWbsToAwRel a c w b (TPred prop (TriPair a c))) @exFQ qAw, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair a w) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk a w okA okW) @(QAcWbsToAwRel a c w b (TPred prop (TriPair a c))) @dPb qAw, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair c a) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk c a okC okA) @(QAcWbsToCaRel a c w b (TPred prop (TriPair a c))) @relP qCa, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair (TriPair a c) w) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Q12Rel (TriPair a c) w b (TPred prop (TriPair a c))) @acwDPb q12, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair (TriPair a c) w) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Q12Rel (TriPair a c) w b (TPred prop (TriPair a c))) @acwP q12, trReidxTot tp @(TriQuad (TriPair a c) w b (TPred prop (TriPair a c))) @(TriPair (TriPair a c) w) @(QuadOk (TriPair a c) w b (TPred prop (TriPair a c)) (PairOk a c okA okC) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Q12Rel (TriPair a c) w b (TPred prop (TriPair a c))) @mFib q12) of
                                                                                                    (MkSomeMeet _ mrQAFQ _, MkSomeTriposPred rQAwEx, MkSomeTriposPred rQAwDPb, MkSomeTriposPred rQCaP, MkSomeTriposPred @q12DPb rQ12DPb, MkSomeTriposPred @q12P rQ12P, MkSomeTriposPred rQ12Fib) ->
                                                                                                        case hpMeet hpQ (allOk @q12DPb) (allOk @q12P) of
                                                                                                            MkSomeMeet _ mrQ12Fib _ ->
                                                                                                                let diagEq = triPbDiagEquiv tp morF morQ prodAW fstAW sndAW spFFst spQSnd eqSp rDPb rFAbW rQWbW mrFQ eFQ
                                                                                                                    toExQM = hpTrans hpT (triMeetL tp mrKEv) (hpTrans hpT (trReidxMono tp p23ACWS rK23 rP23Ex (triPiK2ToQSec tp morF morP prodAC powSp prodBP fstSp sndSp secSp subSp spProj slK spK2 rQ12 rSec23 mrQSec eQSec)) (preBwd (trBCExists tp pbB rQM eQM eQSec rP23Ex)))
                                                                                                                    toFrob = hpTrans hpT (triMeetIntro tp mrEvEx (triMeetR tp mrKEv) toExQM) (preBwd (triposFrobenius tp q124 rQEv (hpMeetSpec hpQ mrQE) eMQE eQM (hpMeetSpec hpT mrEvEx)))
                                                                                                                    spQM = hpTrans hpQ (triMeetR tp mrQE) (preFwd (triReidxMeetEq tp q234 mrQSec rQQ12 rQS23 rQM mrQQS))
                                                                                                                    toImp = hpTrans hpQ spQM (hpTrans hpQ (triMeetR tp mrQQS) (hpTrans hpQ (trReidxMono tp q234 rQS23 rQWbsFib (trReidxMono tp p23WBS rSec23 rWBSFib (hpTrans hpBS (triMeetL tp mrIsSec) (triMeetL tp mrFibSgl)))) (hpTrans hpQ (preFwd (triReidxSquare tp q234 p23WBS qAcbs p23ACB (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkTriCompRel MkQAcWbsToAcbsRel MkProj23Rel) (\_ (MkTriCompRel MkQAcWbsToAcbsRel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj23Rel)) rWBSFib rQWbsFib rP23Fib rQP23Fib)) (hpTrans hpQ (trReidxMono tp qAcbs rQP23Fib rQFImp (trForallAdjFwd tp p23ACB aFib rP23Fib (hpRefl hpBS (allOk @secFib)))) (preFwd (triReidxImpEq tp qAcbs irFib rQEvB rQMFP rQFImp irQF))))))
                                                                                                                    toEvB = hpTrans hpQ (triMeetL tp mrQE) (preFwd (triReidxSquare tp q124 p13ACWS qAcbs p13ACB (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQAcWbsToAcbsRel MkProj13Rel) (\_ (MkTriCompRel MkQAcWbsToAcbsRel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel)) rEv13' rQEv rEv13 rQEvB))
                                                                                                                    spFP = hpTrans hpQ (triImpElim tp irQF toImp toEvB) (preFwd (triReidxMeetEq tp qAcbs mrFP rQFAb rQPCa rQMFP mrQFP))
                                                                                                                    toQAF = hpTrans hpQ spFP (hpTrans hpQ (triMeetL tp mrQFP) (preFwd (triReidxSquare tp qAcbs acbAb qAwb awAb (MkSetFunExtEq (\_ (MkTriCompRel MkQAcWbsToAcbsRel MkAcbToAbRel) -> MkTriCompRel MkQAcWbsToAwbRel MkAwBToAbRel) (\_ (MkTriCompRel MkQAcWbsToAwbRel MkAwBToAbRel) -> MkTriCompRel MkQAcWbsToAcbsRel MkAcbToAbRel)) rFAb rQFAb rFAbW rQAF)))
                                                                                                                    toQAQ = hpTrans hpQ spQM (hpTrans hpQ (triMeetL tp mrQQS) (preFwd (triReidxSquare tp q234 p12WBS qAwb awWb (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkTriCompRel MkQAcWbsToAwbRel MkAwBToWbRel) (\_ (MkTriCompRel MkQAcWbsToAwbRel MkAwBToWbRel) -> MkTriCompRel MkQ234Rel MkProj12Rel)) rQ12 rQQ12 rQWbW rQAQ)))
                                                                                                                    toQ12DPb = hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrQAFQ toQAF toQAQ) (preBwd (triReidxMeetEq tp qAwb mrFQ rQAF rQAQ rQAFM mrQAFQ))) (hpTrans hpQ (trReidxMono tp qAwb rQAFM rQAFstEx (trExistsAdjFwd tp fstAWB eFQ rFstExFQ (hpRefl hpAW (allOk @exFQ)))) (hpTrans hpQ (preBwd (triReidxCompExt tp qAwb fstAWB qAw (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQAcWbsToAwRel -> MkTriCompRel MkQAcWbsToAwbRel MkFstRel) (\_ (MkTriCompRel MkQAcWbsToAwbRel MkFstRel) -> MkQAcWbsToAwRel)) rFstExFQ rQAFstEx rQAwEx)) (hpTrans hpQ (trReidxMono tp qAw rQAwEx rQAwDPb (preBwd diagEq)) (preFwd (triReidxCompExt tp q12 acwAw qAw (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQAcWbsToAwRel -> MkTriCompRel MkQ12Rel MkAcwToAwRel) (\_ (MkTriCompRel MkQ12Rel MkAcwToAwRel) -> MkQAcWbsToAwRel)) rAcwDPb rQ12DPb rQAwDPb)))))
                                                                                                                    toQ12P = hpTrans hpQ spFP (hpTrans hpQ (triMeetR tp mrQFP) (hpTrans hpQ (preBwd (triReidxCompExt tp qAcbs acbCa qCa (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQAcWbsToCaRel -> MkTriCompRel MkQAcWbsToAcbsRel MkAcbToCaRel) (\_ (MkTriCompRel MkQAcWbsToAcbsRel MkAcbToCaRel) -> MkQAcWbsToCaRel)) rPCa rQPCa rQCaP)) (preFwd (triReidxCompExt tp q12 acwCa qCa (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQAcWbsToCaRel -> MkTriCompRel MkQ12Rel MkAcwToCaRel) (\_ (MkTriCompRel MkQ12Rel MkAcwToCaRel) -> MkQAcWbsToCaRel)) rAcwP rQ12P rQCaP))))
                                                                                                                    stepQ = hpTrans hpQ (hpTrans hpQ (triMeetIntro tp mrQ12Fib toQ12DPb toQ12P) (preBwd (triReidxMeetEq tp q12 mrFib rQ12DPb rQ12P rQ12Fib mrQ12Fib))) (preFwd (triReidxCompExt tp q124 p12ACWS q12 (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQ12Rel -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkQ12Rel)) rP12Fib rQFib rQ12Fib))
                                                                                                                 in trExistsAdjBwd tp p12ACWS eKEv rP12Fib (hpTrans hpT toFrob (trExistsAdjBwd tp q124 eMQE rQFib stepQ))

-- | Pullback first-projection introduction: @dPb(a, w) /\ eqA(a, a') |- p1((a, w), a')@.
triPbDPbEqAToP1 ::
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
        {w :: Type}
        {okW :: w -> Type}
        {eqW :: TPred prop (TriPair w w)}
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fxW :: TPred prop (TriPair (TriPair a w) a)}
        {fyW :: TPred prop (TriPair (TriPair a w) a)}
        {fstAW :: TPred prop (TriPair (TriPair a w) a)}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {p1a :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1b :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1m :: TPred prop (TriTriple (TriPair a w) (TriPair a w) a)}
        {p1 :: TPred prop (TriPair (TriPair a w) a)}
        {dfPb :: TPred prop (TriPair (TriPair a w) a)}
        {mDA :: TPred prop (TriPair (TriPair a w) a)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fxW fyW fstAW ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb fstAW p1a p1b p1m p1 ->
    reidxR (TriPair (TriPair a w) a) (TriPair (TriPair a w) (TriPair a w)) (PairOk (TriPair a w) a (PairOk a w okA okW) okA) (PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) (DiagFstRel (TriPair a w) a) eqPb dfPb ->
    meetR (TriPair (TriPair a w) a) (PairOk (TriPair a w) a (PairOk a w okA okW) okA) dfPb fxW mDA ->
    ent (TriPair (TriPair a w) a) (PairOk (TriPair a w) a (PairOk a w okA okW) okA) mDA p1
triPbDPbEqAToP1 tp (MkTriProdEqSpec _ rEW_AW mrAW) (MkTriFstSpec _ rFY mrFst) (MkTriEqObjSpec _ _ _ mrPb) (MkTriCompSpec rP1a rP1b mrP1 eP1) rDfPb mrDA =
    let hp = trFiber tp @(TriPair (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA)
        hpAW2 = trFiber tp @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW))
        dfAWA = diagFstSetFun @(TriPair a w) @a @(PairOk a w okA okW) @okA
        idAWA = idSetFun @(TriPair (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA)
        ppSndAW = ppSndSetFun @a @w @okA @okW
        pFstY = pFstYSetFun @a @w @okA @okW
        p12 = proj12SetFun @(TriPair a w) @(TriPair a w) @a @(PairOk a w okA okW) @(PairOk a w okA okW) @okA
        p23 = proj23SetFun @(TriPair a w) @(TriPair a w) @a @(PairOk a w okA okW) @(PairOk a w okA okW) @okA
        p13 = proj13SetFun @(TriPair a w) @(TriPair a w) @a @(PairOk a w okA okW) @(PairOk a w okA okW) @okA
        sec :: SetFun (TriPair (TriPair a w) a) (TriTriple (TriPair a w) (TriPair a w) a) (PairOk (TriPair a w) a (PairOk a w okA okW) okA) (TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) (PbP1SecRel a w)
        sec = MkSetFun (\(MkPairOk (MkPairOk oa ow) oa') -> MkSomeRelOut (MkTripleOk (MkPairOk oa ow) (MkPairOk oa ow) oa') MkPbP1SecRel) (\_ MkPbP1SecRel MkPbP1SecRel -> Refl) (\(MkPairOk oaw oa') MkPbP1SecRel -> MkTripleOk oaw oaw oa')
     in case (trReidxTot tp @(TriPair (TriPair a w) a) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) a) @eAW2 dfAWA, trReidxTot tp @(TriPair (TriPair a w) a) @(TriTriple (TriPair a w) (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(PbP1SecRel a w) @p1a sec, trReidxTot tp @(TriPair (TriPair a w) a) @(TriTriple (TriPair a w) (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(PbP1SecRel a w) @p1b sec, trReidxTot tp @(TriPair (TriPair a w) a) @(TriTriple (TriPair a w) (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(PbP1SecRel a w) @p1m sec, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) (TriPair a w) a) @p1 p13, trReidxTot tp @(TriPair (TriPair a w) a) @(TriPair (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(IdRel (TriPair (TriPair a w) a)) @fstAW idAWA, trReidxTot tp @(TriPair (TriPair a w) a) @(TriPair (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(IdRel (TriPair (TriPair a w) a)) @p1 idAWA) of
            (MkSomeTriposPred rDfEW, MkSomeTriposPred @s12 rS12, MkSomeTriposPred @s23 rS23, MkSomeTriposPred rSM, MkSomeTriposPred @p13P1 rP13P1, MkSomeTriposPred rIdFst, MkSomeTriposPred rIdP1) ->
                case (hpMeet hp (allOk @s12) (allOk @s23), trReidxTot tp @(TriPair (TriPair a w) a) @(TriTriple (TriPair a w) (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(TripleOk (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA) @(PbP1SecRel a w) @p13P1 sec) of
                    (MkSomeMeet _ mrS _, MkSomeTriposPred rSecP13) ->
                        let toFY = hpTrans hp (triMeetL tp mrDA) (hpTrans hp (trReidxMono tp dfAWA rDfPb rDfEW (hpTrans hpAW2 (triMeetL tp mrPb) (triMeetR tp mrAW))) (preBwd (triReidxCompExt tp dfAWA ppSndAW pFstY (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkPFstYRel -> MkTriCompRel MkDiagFstRel MkPPSndRel) (\_ (MkTriCompRel MkDiagFstRel MkPPSndRel) -> MkPFstYRel)) rEW_AW rDfEW rFY)))
                            toFst = triMeetIntro tp mrFst (triMeetR tp mrDA) toFY
                            toS12 = hpTrans hp (triMeetL tp mrDA) (preFwd (triReidxCompExt tp sec p12 dfAWA (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagFstRel -> MkTriCompRel MkPbP1SecRel MkProj12Rel) (\_ (MkTriCompRel MkPbP1SecRel MkProj12Rel) -> MkDiagFstRel)) rP1a rS12 rDfPb))
                            toS23 = hpTrans hp toFst (hpTrans hp (preBwd (trReidxId tp rIdFst)) (preFwd (triReidxCompExt tp sec p23 idAWA (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkIdRel -> MkTriCompRel MkPbP1SecRel MkProj23Rel) (\_ (MkTriCompRel MkPbP1SecRel MkProj23Rel) -> MkIdRel)) rP1b rS23 rIdFst)))
                            toSM = hpTrans hp (triMeetIntro tp mrS toS12 toS23) (preBwd (triReidxMeetEq tp sec mrP1 rS12 rS23 rSM mrS))
                         in hpTrans hp toSM (hpTrans hp (trReidxMono tp sec rSM rSecP13 (trExistsAdjFwd tp p13 eP1 rP13P1 (hpRefl hp (allOk @p1)))) (hpTrans hp (preBwd (triReidxCompExt tp sec p13 idAWA (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkIdRel -> MkTriCompRel MkPbP1SecRel MkProj13Rel) (\_ (MkTriCompRel MkPbP1SecRel MkProj13Rel) -> MkIdRel)) rP13P1 rSecP13 rIdP1)) (preFwd (trReidxId tp rIdP1))))

-- | Backward transpose of @f* -| Pi_f@: from @k : (W, q) -> (Pi_f(p), pi)@ over @B@ to @k_ : f*(W, q) -> (C, p)@ over @A@.
triPullPiBwd ::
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
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fxW :: TPred prop (TriPair (TriPair a w) a)}
        {fyW :: TPred prop (TriPair (TriPair a w) a)}
        {fstAW :: TPred prop (TriPair (TriPair a w) a)}
        {sxW :: TPred prop (TriPair (TriPair a w) w)}
        {syW :: TPred prop (TriPair (TriPair a w) w)}
        {sndAW :: TPred prop (TriPair (TriPair a w) w)}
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
        {sb1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sb2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sndBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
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
        {relPiProj :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {relK :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {k212 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k223 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k2m :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {relK2 :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {k23 :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {ev13' :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {mKEv :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {exKEv :: TPred prop (TriPair (TriPair a c) w)}
        {relUn :: TPred prop (TriPair (TriPair a w) c)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fxW fyW fstAW ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sxW syW sndAW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB fstAW relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB sndAW relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb fstAW p1a p1b p1m p1 ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriFstSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow fb1 fb2 fstBP ->
    TriSndSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow sb1 sb2 sndBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
    TriCompSpec prop meetR reidxR exR (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB eqPi fstBP pr12 pr23 prm relPiProj ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi relPiProj relK ->
    TriCompSpec prop meetR reidxR exR w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) relK sndBP k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) relK2 k23 ->
    reidxR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (Proj13Rel (TriPair a c) w (TPred prop (TriPair a c))) evTr ev13' ->
    meetR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) k23 ev13' mKEv ->
    exR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) w) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) mKEv exKEv ->
    reidxR (TriPair (TriPair a w) c) (TriPair (TriPair a c) w) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AWCRel a w c) exKEv relUn ->
    TriSliceMor prop ent meetR reidxR exR a okA eqA (TriPair a w) (PairOk a w okA okW) eqPb p1 c okC eqC relP relUn
triPullPiBwd tp morF morP morQ prodAW@(MkTriProdEqSpec rEA_AW rEW_AW mrAW) fstAW sndAW spFFst spQSnd eqSp@(MkTriEqObjSpec _ _ _ mrPb) spP1 prodAC@(MkTriProdEqSpec rEA_AC rEC_AC mrAC) powSp@(MkTriPowEqSpec _ (MkTriPowStrictSpec rEqXX irStrict aStrict) (MkTriPowExtSpec rEq12P rEv13P rEv23P mrEqEvP irExt aExt) mrDom rPE12 rPE13 iffP aAllIff rDom1 _ mrDom12 mrEqPow) prodBP fstSp sndSp secSp@(MkTriPiSecSpec _ (MkTriPiSglSpec rEv1 rEv2 mrEv12 rEqC23 irSgl aSgl rSecSgl) (MkTriPiTotSpec eExC rF12 rEx13 irTot aTot) mrFibSgl mrIsSec) subSp spProj slK spK2 rK23 rEv13' mrKEv eKEv rUn =
    let objPb = triPbObj tp morF morQ prodAW fstAW sndAW spFFst spQSnd eqSp
        objPow = triPowObj tp powSp
        objBP = triProdObj tp (tmCod morF) objPow prodBP
        sndM = triSndMor tp (tmCod morF) objPow prodBP sndSp
        morK2 = compTriMor tp sndM (triSubLiftCod tp objBP subSp (tsmMor slK)) spK2
        p1M = triPbP1Mor tp morF morQ prodAW fstAW sndAW spFFst spQSnd eqSp spP1
        awc = awcSetFun @a @w @c @okA @okW @okC
        acSFst = acSFstSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))
        hpAWC = trFiber tp @(TriPair (TriPair a w) c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC)
        hpACW = trFiber tp @(TriPair (TriPair a c) w) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW)
        hpAW = trFiber tp @(TriPair a w) @(PairOk a w okA okW)
        hpAW2 = trFiber tp @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW))
        hpWS = trFiber tp @(TriPair w (TPred prop (TriPair a c))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))))
        hpS = trFiber tp @(TPred prop (TriPair a c)) @(AllOk (TPred prop (TriPair a c)))
        hpPP = trFiber tp @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))
        hpACWS = trFiber tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))))
        hpAwAwC = trFiber tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC)
        hpAwCC = trFiber tp @(TriTriple (TriPair a w) c c) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC)
        hpQL = trFiber tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c))))
        hpQR = trFiber tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c))))
        hpWSS = trFiber tp @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))
        hpWWS = trFiber tp @(TriTriple w w (TPred prop (TriPair a c))) @(TripleOk w w (TPred prop (TriPair a c)) okW okW (AllOk (TPred prop (TriPair a c))))
        hpQSS = trFiber tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c))))
        diagAW = diagSetFun @(TriPair a w) @(PairOk a w okA okW)
        dfAWC = diagFstSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
        dsAWC = diagSndSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
        dfCA = diagFstSetFun @c @a @okC @okA
        dsWS = diagSndSetFun @w @(TPred prop (TriPair a c)) @okW @(AllOk (TPred prop (TriPair a c)))
        sndWS = sndSetFun @w @(TPred prop (TriPair a c)) @okW @(AllOk (TPred prop (TriPair a c)))
        fstPP = fstSetFun @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
        sndACS = sndSetFun @(TriPair a c) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c)))
        dfACS = diagFstSetFun @(TriPair a c) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c)))
        p3XXP = proj3SetFun @(TriPair a c) @(TriPair a c) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c)))
        p12XXP = proj12SetFun @(TriPair a c) @(TriPair a c) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c)))
        p13XXP = proj13SetFun @(TriPair a c) @(TriPair a c) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c)))
        p23XXP = proj23SetFun @(TriPair a c) @(TriPair a c) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c)))
        p12ACWS = proj12SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p23ACWS = proj23SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p13ACWS = proj13SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        ppFstAC = ppFstSetFun @a @c @okA @okC
        ppSndAC = ppSndSetFun @a @c @okA @okC
        ppFstAW = ppFstSetFun @a @w @okA @okW
        ppSndAW = ppSndSetFun @a @w @okA @okW
        acwAw :: SetFun (TriPair (TriPair a c) w) (TriPair a w) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk a w okA okW) (AcwToAwRel a c w)
        acwAw = MkSetFun (\(MkPairOk (MkPairOk oa _) ow) -> MkSomeRelOut (MkPairOk oa ow) MkAcwToAwRel) (\_ MkAcwToAwRel MkAcwToAwRel -> Refl) (\(MkPairOk (MkPairOk oa _) ow) MkAcwToAwRel -> MkPairOk oa ow)
        acwCa :: SetFun (TriPair (TriPair a c) w) (TriPair c a) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk c a okC okA) (AcwToCaRel a c w)
        acwCa = MkSetFun (\(MkPairOk (MkPairOk oa oc) _) -> MkSomeRelOut (MkPairOk oc oa) MkAcwToCaRel) (\_ MkAcwToCaRel MkAcwToCaRel -> Refl) (\(MkPairOk (MkPairOk oa oc) _) MkAcwToCaRel -> MkPairOk oc oa)
        -- Helper: k2(w, s) |- sndWS*(domP(s))
        k2ToDomP ::
            forall (wsDom :: TPred prop (TriPair w (TPred prop (TriPair a c)))).
            reidxR (TriPair w (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) (SndRel w (TPred prop (TriPair a c))) domP wsDom ->
            ent (TriPair w (TPred prop (TriPair a c))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) relK2 wsDom
        k2ToDomP rWSDom =
            case (trReidxTot tp @(TriPair w (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(DiagSndRel w (TPred prop (TriPair a c))) @eqPow dsWS, trReidxTot tp @(TriPair w (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(DiagSndRel w (TPred prop (TriPair a c))) @dom12 dsWS, trReidxTot tp @(TriPair w (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(DiagSndRel w (TPred prop (TriPair a c))) @dom1 dsWS) of
                (MkSomeTriposPred rDsP, MkSomeTriposPred rDsD12, MkSomeTriposPred rDsD1) ->
                    hpTrans hpWS (tmStrictR morK2 rDsP) (hpTrans hpWS (trReidxMono tp dsWS rDsP rDsD12 (triMeetL tp mrEqPow)) (hpTrans hpWS (trReidxMono tp dsWS rDsD12 rDsD1 (triMeetL tp mrDom12)) (preBwd (triReidxCompExt tp dsWS fstPP sndWS (MkSetFunExtEq (\(MkPairOk _ _) MkSndRel -> MkTriCompRel MkDiagSndRel MkFstRel) (\_ (MkTriCompRel MkDiagSndRel MkFstRel) -> MkSndRel)) rDom1 rDsD1 rWSDom))))
        -- Helper: k2(w, s) |- sndWS*(secSglS(s))
        k2ToSglS ::
            forall (wsSgl :: TPred prop (TriPair w (TPred prop (TriPair a c)))).
            reidxR (TriPair w (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) (SndRel w (TPred prop (TriPair a c))) secSglS wsSgl ->
            ent (TriPair w (TPred prop (TriPair a c))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) relK2 wsSgl
        k2ToSglS rWSSgl =
            let p12WBS = proj12SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
                p23WBS = proj23SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
                p13WBS = proj13SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
                sndBS = sndSetFun @b @(TPred prop (TriPair a c)) @okB @(AllOk (TPred prop (TriPair a c)))
                hpWBS = trFiber tp @(TriTriple w b (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c))))
                hpBS = trFiber tp @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
             in case (trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair w b) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk w b okW okB) @(Proj12Rel w b (TPred prop (TriPair a c))) @relQ p12WBS, trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w b (TPred prop (TriPair a c))) @isSec p23WBS, trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w b (TPred prop (TriPair a c))) @secSgl p23WBS, trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel w b (TPred prop (TriPair a c))) @wsSgl p13WBS) of
                    (MkSomeTriposPred @q12 rQ12, MkSomeTriposPred @sec23 rSec23, MkSomeTriposPred rP23Sgl, MkSomeTriposPred rP13Sgl) ->
                        case hpMeet hpWBS (allOk @q12) (allOk @sec23) of
                            MkSomeMeet @mQSec _ mrQSec _ ->
                                case trExistsTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel w b (TPred prop (TriPair a c))) @mQSec p13WBS of
                                    MkSomeTriposPred eQSec ->
                                        let stepWBS = hpTrans hpWBS (triMeetR tp mrQSec) (hpTrans hpWBS (trReidxMono tp p23WBS rSec23 rP23Sgl (hpTrans hpBS (triMeetL tp mrIsSec) (triMeetR tp mrFibSgl))) (preFwd (triReidxSquare tp p23WBS sndBS p13WBS sndWS (MkSetFunExtEq (\_ (MkTriCompRel MkProj23Rel MkSndRel) -> MkTriCompRel MkProj13Rel MkSndRel) (\_ (MkTriCompRel MkProj13Rel MkSndRel) -> MkTriCompRel MkProj23Rel MkSndRel)) rSecSgl rP23Sgl rWSSgl rP13Sgl)))
                                         in hpTrans hpWS (triPiK2ToQSec tp morF morP prodAC powSp prodBP fstSp sndSp secSp subSp spProj slK spK2 rQ12 rSec23 mrQSec eQSec) (trExistsAdjBwd tp p13WBS eQSec rP13Sgl stepWBS)
        -- Helper: k2(w, s) /\ exKEv((a, c), w) |- evTr((a, c), s)
        k2UnToEv ::
            forall (p12Ex :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))) (mKEx :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))).
            reidxR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) w) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) exKEv p12Ex ->
            meetR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) k23 p12Ex mKEx ->
            ent (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) mKEx ev13'
        k2UnToEv rP12Ex mrKEx =
            let q123 = q123SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                q124 = q124SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                q134 = q134SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                q234 = q234SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                p12WSS = proj12SetFun @w @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @okW @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                p13WSS = proj13SetFun @w @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @okW @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                p23WSS = proj23SetFun @w @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @okW @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                p12XPP = proj12SetFun @(TriPair a c) @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                p13XPP = proj13SetFun @(TriPair a c) @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                p23XPP = proj23SetFun @(TriPair a c) @(TPred prop (TriPair a c)) @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @(AllOk (TPred prop (TriPair a c))) @(AllOk (TPred prop (TriPair a c)))
                pbF :: SetPullback (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) w) (TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) (Q124Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) (Q123Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)))
                pbF = MkSetPullback p12ACWS p12ACWS q124 q123 (\_ MkQ124Rel MkQ123Rel MkProj12Rel MkProj12Rel -> Refl) (\(MkTripleOk ox ow _) (MkTripleOk _ _ _) MkProj12Rel MkProj12Rel -> MkSomePbWitness (MkQuadOk ox ow MkAllOk MkAllOk) MkQ124Rel MkQ123Rel)
             in case (trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @mKEv q124, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q123Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @k23 q123, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q123Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @ev13' q123) of
                    (MkSomeTriposPred @qKEv rQKEv, MkSomeTriposPred @qK1 rQK1, MkSomeTriposPred rQEv1) ->
                        case (trExistsTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q123Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @qKEv q123, hpMeet hpQSS (allOk @qK1) (allOk @qKEv)) of
                            (MkSomeTriposPred @exQKEv eQKEv, MkSomeMeet @mQ _ mrQ _) ->
                                case (hpMeet hpACWS (allOk @k23) (allOk @exQKEv), trExistsTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q123Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @mQ q123, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @k23 q124, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @ev13' q124) of
                                    (MkSomeMeet _ mrKF _, MkSomeTriposPred eMQ, MkSomeTriposPred @qK2 rQK2, MkSomeTriposPred @qEv2 rQEv2) ->
                                        case (hpMeet hpQSS (allOk @qK2) (allOk @qEv2), trReidxTot tp @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj12Rel w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @relK2 p12WSS, trReidxTot tp @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @relK2 p13WSS, trReidxTot tp @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @eqPow p23WSS, trReidxTot tp @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @allIff p23WSS, trReidxTot tp @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriPair (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @allIff p23XPP) of
                                            (MkSomeMeet _ mrQK2 _, MkSomeTriposPred @zk1 rZK1, MkSomeTriposPred @zk2 rZK2, MkSomeTriposPred @zEqP rZEqP, MkSomeTriposPred @zAll rZAll, MkSomeTriposPred @p23All rP23All) ->
                                                case hpMeet hpWSS (allOk @zk1) (allOk @zk2) of
                                                    MkSomeMeet @mZK _ mrZK _ ->
                                                        case (trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q234Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @zk1 q234, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q234Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @zk2 q234, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q234Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @mZK q234, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q234Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @zEqP q234, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q234Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @zAll q234, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q134Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @p23All q134, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q134Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @pIff q134, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q134Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @pe12 q134, trReidxTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @(Q134Rel (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @pe13 q134) of
                                                            (MkSomeTriposPred @qa1 rQA1, MkSomeTriposPred @qa2 rQA2, MkSomeTriposPred rQAM, MkSomeTriposPred rQAE, MkSomeTriposPred rQZAll, MkSomeTriposPred rQAll, MkSomeTriposPred rQIff, MkSomeTriposPred @qp1 rQP1, MkSomeTriposPred @qp2 rQP2) ->
                                                                case (hpMeet hpQSS (allOk @qa1) (allOk @qa2), triIffTot tp @(TriQuad (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c))) @(QuadOk (TriPair a c) w (TPred prop (TriPair a c)) (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))) (AllOk (TPred prop (TriPair a c)))) @qp1 @qp2) of
                                                                    (MkSomeMeet _ mrQA _, MkSome3 iffQ) ->
                                                                        let toExQ = hpTrans hpACWS (triMeetR tp mrKEx) (preBwd (trBCExists tp pbF rQKEv eQKEv eKEv rP12Ex))
                                                                            toFrob = hpTrans hpACWS (triMeetIntro tp mrKF (triMeetL tp mrKEx) toExQ) (preBwd (triposFrobenius tp q123 rQK1 (hpMeetSpec hpQSS mrQ) eMQ eQKEv (hpMeetSpec hpACWS mrKF)))
                                                                            spQ2 = hpTrans hpQSS (triMeetR tp mrQ) (preFwd (triReidxMeetEq tp q124 mrKEv rQK2 rQEv2 rQKEv mrQK2))
                                                                            toQA1 = hpTrans hpQSS (triMeetL tp mrQ) (preFwd (triReidxSquare tp q123 p23ACWS q234 p12WSS (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj12Rel) (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj23Rel)) rK23 rQK1 rZK1 rQA1))
                                                                            toQA2 = hpTrans hpQSS spQ2 (hpTrans hpQSS (triMeetL tp mrQK2) (preFwd (triReidxSquare tp q124 p23ACWS q234 p13WSS (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj13Rel) (\_ (MkTriCompRel MkQ234Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj23Rel)) rK23 rQK2 rZK2 rQA2)))
                                                                            toQIff = hpTrans hpQSS (hpTrans hpQSS (triMeetIntro tp mrQA toQA1 toQA2) (preBwd (triReidxMeetEq tp q234 mrZK rQA1 rQA2 rQAM mrQA))) (hpTrans hpQSS (trReidxMono tp q234 rQAM rQAE (tmSingleVal morK2 rZK1 rZK2 rZEqP mrZK)) (hpTrans hpQSS (trReidxMono tp q234 rQAE rQZAll (trReidxMono tp p23WSS rZEqP rZAll (triMeetR tp mrEqPow))) (hpTrans hpQSS (preFwd (triReidxSquare tp q234 p23WSS q134 p23XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj23Rel)) rZAll rQZAll rP23All rQAll)) (hpTrans hpQSS (trReidxMono tp q134 rQAll rQIff (trForallAdjFwd tp p23XPP aAllIff rP23All (hpRefl hpPP (allOk @allIff)))) (preFwd (triIffReidx tp q134 iffP rQP1 rQP2 rQIff iffQ))))))
                                                                            toQP2 = hpTrans hpQSS spQ2 (hpTrans hpQSS (triMeetR tp mrQK2) (preFwd (triReidxSquare tp q124 p13ACWS q134 p13XPP (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj13Rel) (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkTriCompRel MkQ124Rel MkProj13Rel)) rEv13' rQEv2 rPE13 rQP2)))
                                                                            stepQ = hpTrans hpQSS (triIffElimR tp iffQ toQIff toQP2) (preFwd (triReidxSquare tp q134 p12XPP q123 p13ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel) (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj12Rel)) rPE12 rQP1 rEv13' rQEv1))
                                                                         in hpTrans hpACWS toFrob (trExistsAdjBwd tp q123 eMQ rQEv1 stepQ)
        morUn =
            MkTriMor
                { tmDom = objPb
                , tmCod = tmDom morP
                , tmStrictL = \rDfPb ->
                    let fstAWC = fstSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
                     in case (trReidxTot tp @(TriPair a w) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk a w okA okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagRel (TriPair a w)) @eqPb diagAW) of
                            MkSomeTriposPred @dPb rDPb ->
                                case (trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair a w) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk a w okA okW) @(AcwToAwRel a c w) @dPb acwAw, trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair c a) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk c a okC okA) @(AcwToCaRel a c w) @relP acwCa, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair a w) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk a w okA okW) @(FstRel (TriPair a w) c) @dPb fstAWC) of
                                    (MkSomeTriposPred @acwDPb rAcwDPb, MkSomeTriposPred @acwP rAcwP, MkSomeTriposPred rFstDPb) ->
                                        case (hpMeet hpACW (allOk @acwDPb) (allOk @acwP), trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a c) w) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AWCRel a w c) @acwDPb awc) of
                                            (MkSomeMeet _ mrFib _, MkSomeTriposPred rAwcDPb) ->
                                                let exToDPb = hpTrans hpACW (triPiK2EvToFib tp morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp prodAC powSp prodBP fstSp sndSp secSp subSp spProj slK spK2 rK23 rEv13' mrKEv eKEv rDPb rAcwDPb rAcwP mrFib) (triMeetL tp mrFib)
                                                 in hpTrans hpAWC (trReidxMono tp awc rUn rAwcDPb exToDPb) (hpTrans hpAWC (preBwd (triReidxCompExt tp awc acwAw fstAWC (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkFstRel -> MkTriCompRel MkAWCRel MkAcwToAwRel) (\_ (MkTriCompRel MkAWCRel MkAcwToAwRel) -> MkFstRel)) rAcwDPb rAwcDPb rFstDPb)) (preBwd (triReidxCompExt tp fstAWC diagAW dfAWC (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagFstRel -> MkTriCompRel MkFstRel MkDiagRel) (\_ (MkTriCompRel MkFstRel MkDiagRel) -> MkDiagFstRel)) rDPb rFstDPb rDfPb)))
                , tmStrictR = \rDsC ->
                    let awcCa :: SetFun (TriPair (TriPair a w) c) (TriPair c a) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk c a okC okA) (AwCToCaRel a w c)
                        awcCa = MkSetFun (\(MkPairOk (MkPairOk oa _) oc) -> MkSomeRelOut (MkPairOk oc oa) MkAwCToCaRel) (\_ MkAwCToCaRel MkAwCToCaRel -> Refl) (\(MkPairOk (MkPairOk oa _) oc) MkAwCToCaRel -> MkPairOk oc oa)
                     in case (trReidxTot tp @(TriPair a w) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk a w okA okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagRel (TriPair a w)) @eqPb diagAW, trReidxTot tp @(TriPair c a) @(TriPair c c) @(PairOk c a okC okA) @(PairOk c c okC okC) @(DiagFstRel c a) @eqC dfCA) of
                            (MkSomeTriposPred @dPb rDPb, MkSomeTriposPred @dfC rDfC) ->
                                case (trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair a w) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk a w okA okW) @(AcwToAwRel a c w) @dPb acwAw, trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair c a) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk c a okC okA) @(AcwToCaRel a c w) @relP acwCa, trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair c a) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk c a okC okA) @(AcwToCaRel a c w) @dfC acwCa, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair c a) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk c a okC okA) @(AwCToCaRel a w c) @dfC awcCa) of
                                    (MkSomeTriposPred @acwDPb rAcwDPb, MkSomeTriposPred @acwP rAcwP, MkSomeTriposPred @acwDfC rAcwDfC, MkSomeTriposPred rAwcCaDfC) ->
                                        case (hpMeet hpACW (allOk @acwDPb) (allOk @acwP), trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a c) w) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AWCRel a w c) @acwDfC awc) of
                                            (MkSomeMeet _ mrFib _, MkSomeTriposPred rAwcDfC) ->
                                                let exToDfC = hpTrans hpACW (hpTrans hpACW (triPiK2EvToFib tp morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp prodAC powSp prodBP fstSp sndSp secSp subSp spProj slK spK2 rK23 rEv13' mrKEv eKEv rDPb rAcwDPb rAcwP mrFib) (triMeetR tp mrFib)) (trReidxMono tp acwCa rAcwP rAcwDfC (tmStrictL morP rDfC))
                                                 in hpTrans hpAWC (trReidxMono tp awc rUn rAwcDfC exToDfC) (hpTrans hpAWC (preBwd (triReidxCompExt tp awc acwCa awcCa (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkAwCToCaRel -> MkTriCompRel MkAWCRel MkAcwToCaRel) (\_ (MkTriCompRel MkAWCRel MkAcwToCaRel) -> MkAwCToCaRel)) rAcwDfC rAwcDfC rAwcCaDfC)) (preBwd (triReidxCompExt tp awcCa dfCA dsAWC (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagSndRel -> MkTriCompRel MkAwCToCaRel MkDiagFstRel) (\_ (MkTriCompRel MkAwCToCaRel MkDiagFstRel) -> MkDiagSndRel)) rDfC rAwcCaDfC rDsC)))
                , tmExtL = \rPb12 rU13 rU23 mrL ->
                    let p12AwAwC = proj12SetFun @(TriPair a w) @(TriPair a w) @c @(PairOk a w okA okW) @(PairOk a w okA okW) @okC
                        p13AwAwC = proj13SetFun @(TriPair a w) @(TriPair a w) @c @(PairOk a w okA okW) @(PairOk a w okA okW) @okC
                        p23AwAwC = proj23SetFun @(TriPair a w) @(TriPair a w) @c @(PairOk a w okA okW) @(PairOk a w okA okW) @okC
                        p12WWS = proj12SetFun @w @w @(TPred prop (TriPair a c)) @okW @okW @(AllOk (TPred prop (TriPair a c)))
                        p13WWS = proj13SetFun @w @w @(TPred prop (TriPair a c)) @okW @okW @(AllOk (TPred prop (TriPair a c)))
                        p23WWS = proj23SetFun @w @w @(TPred prop (TriPair a c)) @okW @okW @(AllOk (TPred prop (TriPair a c)))
                        awAwCAc1w1 :: SetFun (TriTriple (TriPair a w) (TriPair a w) c) (TriPair (TriPair a c) w) (TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AwAwCToAc1w1Rel a w c)
                        awAwCAc1w1 = MkSetFun (\(MkTripleOk (MkPairOk oa1 ow1) (MkPairOk _ _) oc) -> MkSomeRelOut (MkPairOk (MkPairOk oa1 oc) ow1) MkAwAwCToAc1w1Rel) (\_ MkAwAwCToAc1w1Rel MkAwAwCToAc1w1Rel -> Refl) (\(MkTripleOk (MkPairOk oa1 ow1) _ oc) MkAwAwCToAc1w1Rel -> MkPairOk (MkPairOk oa1 oc) ow1)
                        awAwCAc2w2 :: SetFun (TriTriple (TriPair a w) (TriPair a w) c) (TriPair (TriPair a c) w) (TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AwAwCToAc2w2Rel a w c)
                        awAwCAc2w2 = MkSetFun (\(MkTripleOk (MkPairOk _ _) (MkPairOk oa2 ow2) oc) -> MkSomeRelOut (MkPairOk (MkPairOk oa2 oc) ow2) MkAwAwCToAc2w2Rel) (\_ MkAwAwCToAc2w2Rel MkAwAwCToAc2w2Rel -> Refl) (\(MkTripleOk _ (MkPairOk oa2 ow2) oc) MkAwAwCToAc2w2Rel -> MkPairOk (MkPairOk oa2 oc) ow2)
                        q123L = q123SetFun @(TriPair a w) @(TriPair a w) @c @(TPred prop (TriPair a c)) @(PairOk a w okA okW) @(PairOk a w okA okW) @okC @(AllOk (TPred prop (TriPair a c)))
                        q12L = q12SetFun @(TriPair a w) @(TriPair a w) @c @(TPred prop (TriPair a c)) @(PairOk a w okA okW) @(PairOk a w okA okW) @okC @(AllOk (TPred prop (TriPair a c)))
                        qAc1w1s :: SetFun (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (QExtLToAc1w1sRel a w c (TPred prop (TriPair a c)))
                        qAc1w1s = MkSetFun (\(MkQuadOk (MkPairOk oa1 ow1) (MkPairOk _ _) oc os) -> MkSomeRelOut (MkTripleOk (MkPairOk oa1 oc) ow1 os) MkQExtLToAc1w1sRel) (\_ MkQExtLToAc1w1sRel MkQExtLToAc1w1sRel -> Refl) (\(MkQuadOk (MkPairOk oa1 ow1) _ oc os) MkQExtLToAc1w1sRel -> MkTripleOk (MkPairOk oa1 oc) ow1 os)
                        qAc2w2s :: SetFun (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (QExtLToAc2w2sRel a w c (TPred prop (TriPair a c)))
                        qAc2w2s = MkSetFun (\(MkQuadOk (MkPairOk _ _) (MkPairOk oa2 ow2) oc os) -> MkSomeRelOut (MkTripleOk (MkPairOk oa2 oc) ow2 os) MkQExtLToAc2w2sRel) (\_ MkQExtLToAc2w2sRel MkQExtLToAc2w2sRel -> Refl) (\(MkQuadOk _ (MkPairOk oa2 ow2) oc os) MkQExtLToAc2w2sRel -> MkTripleOk (MkPairOk oa2 oc) ow2 os)
                        qW12s :: SetFun (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TriTriple w w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (TripleOk w w (TPred prop (TriPair a c)) okW okW (AllOk (TPred prop (TriPair a c)))) (QExtLToW12sRel a w c (TPred prop (TriPair a c)))
                        qW12s = MkSetFun (\(MkQuadOk (MkPairOk _ ow1) (MkPairOk _ ow2) _ os) -> MkSomeRelOut (MkTripleOk ow1 ow2 os) MkQExtLToW12sRel) (\_ MkQExtLToW12sRel MkQExtLToW12sRel -> Refl) (\(MkQuadOk (MkPairOk _ ow1) (MkPairOk _ ow2) _ os) MkQExtLToW12sRel -> MkTripleOk ow1 ow2 os)
                        qAc1Ac2s :: SetFun (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (QExtLToAc1Ac2sRel a w c (TPred prop (TriPair a c)))
                        qAc1Ac2s = MkSetFun (\(MkQuadOk (MkPairOk oa1 _) (MkPairOk oa2 _) oc os) -> MkSomeRelOut (MkTripleOk (MkPairOk oa1 oc) (MkPairOk oa2 oc) os) MkQExtLToAc1Ac2sRel) (\_ MkQExtLToAc1Ac2sRel MkQExtLToAc1Ac2sRel -> Refl) (\(MkQuadOk (MkPairOk oa1 _) (MkPairOk oa2 _) oc os) MkQExtLToAc1Ac2sRel -> MkTripleOk (MkPairOk oa1 oc) (MkPairOk oa2 oc) os)
                        qAc1s :: SetFun (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (QExtLToAc1sRel a w c (TPred prop (TriPair a c)))
                        qAc1s = MkSetFun (\(MkQuadOk (MkPairOk oa1 _) (MkPairOk _ _) oc os) -> MkSomeRelOut (MkPairOk (MkPairOk oa1 oc) os) MkQExtLToAc1sRel) (\_ MkQExtLToAc1sRel MkQExtLToAc1sRel -> Refl) (\(MkQuadOk (MkPairOk oa1 _) _ oc os) MkQExtLToAc1sRel -> MkPairOk (MkPairOk oa1 oc) os)
                        qW1s :: SetFun (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (QExtLToW1sRel a w c (TPred prop (TriPair a c)))
                        qW1s = MkSetFun (\(MkQuadOk (MkPairOk _ ow1) (MkPairOk _ _) _ os) -> MkSomeRelOut (MkPairOk ow1 os) MkQExtLToW1sRel) (\_ MkQExtLToW1sRel MkQExtLToW1sRel -> Refl) (\(MkQuadOk (MkPairOk _ ow1) _ _ os) MkQExtLToW1sRel -> MkPairOk ow1 os)
                        qAc1Ac2 :: SetFun (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TriPair a c)) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) (QExtLToAc1Ac2Rel a w c (TPred prop (TriPair a c)))
                        qAc1Ac2 = MkSetFun (\(MkQuadOk (MkPairOk oa1 _) (MkPairOk oa2 _) oc _) -> MkSomeRelOut (MkPairOk (MkPairOk oa1 oc) (MkPairOk oa2 oc)) MkQExtLToAc1Ac2Rel) (\_ MkQExtLToAc1Ac2Rel MkQExtLToAc1Ac2Rel -> Refl) (\(MkQuadOk (MkPairOk oa1 _) (MkPairOk oa2 _) oc _) MkQExtLToAc1Ac2Rel -> MkPairOk (MkPairOk oa1 oc) (MkPairOk oa2 oc))
                        qAc1Ac1 :: SetFun (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TriPair a c)) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) (QExtLToAc1Ac1Rel a w c (TPred prop (TriPair a c)))
                        qAc1Ac1 = MkSetFun (\(MkQuadOk (MkPairOk oa1 _) (MkPairOk _ _) oc _) -> MkSomeRelOut (MkPairOk (MkPairOk oa1 oc) (MkPairOk oa1 oc)) MkQExtLToAc1Ac1Rel) (\_ MkQExtLToAc1Ac1Rel MkQExtLToAc1Ac1Rel -> Refl) (\(MkQuadOk (MkPairOk oa1 _) _ oc _) MkQExtLToAc1Ac1Rel -> MkPairOk (MkPairOk oa1 oc) (MkPairOk oa1 oc))
                        qS :: SetFun (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) (QExtLToSRel a w c (TPred prop (TriPair a c)))
                        qS = MkSetFun (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ os) -> MkSomeRelOut os MkQExtLToSRel) (\_ MkQExtLToSRel MkQExtLToSRel -> Refl) (\(MkQuadOk _ _ _ os) MkQExtLToSRel -> os)
                        pbL :: SetPullback (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriTriple (TriPair a w) (TriPair a w) c) (TriPair (TriPair a c) w) (TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) (AwAwCToAc1w1Rel a w c) (QExtLToAc1w1sRel a w c (TPred prop (TriPair a c))) (Q123Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)))
                        pbL = MkSetPullback p12ACWS awAwCAc1w1 qAc1w1s q123L (\_ MkQExtLToAc1w1sRel MkQ123Rel MkProj12Rel MkAwAwCToAc1w1Rel -> Refl) (\(MkTripleOk (MkPairOk oa1 oc) ow1 os) (MkTripleOk _ oaw2 _) MkProj12Rel MkAwAwCToAc1w1Rel -> MkSomePbWitness (MkQuadOk (MkPairOk oa1 ow1) oaw2 oc os) MkQExtLToAc1w1sRel MkQ123Rel)
                     in case (trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwAwCToAc1w1Rel a w c) @exKEv awAwCAc1w1, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwAwCToAc2w2Rel a w c) @exKEv awAwCAc2w2, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1w1sRel a w c (TPred prop (TriPair a c))) @mKEv qAc1w1s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) (TriPair a w) c) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(Q123Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @_ q123L, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) (TriPair a w) c) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(Q123Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @_ q123L) of
                            (MkSomeTriposPred rAwEx1, MkSomeTriposPred @awEx2 rAwEx2, MkSomeTriposPred @qM1 rQM1, MkSomeTriposPred @qPb12 rQPb12, MkSomeTriposPred rQU23) ->
                                case (trExistsTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) (TriPair a w) c) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(Q123Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @qM1 q123L, hpMeet hpQL (allOk @qPb12) (allOk @qM1)) of
                                    (MkSomeTriposPred @exQM1 eQM1, MkSomeMeet @mQL _ mrQL _) ->
                                        case (hpMeet hpAwAwC (allOk @_) (allOk @exQM1), trExistsTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) (TriPair a w) c) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(Q123Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @mQL q123L, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1w1sRel a w c (TPred prop (TriPair a c))) @k23 qAc1w1s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1w1sRel a w c (TPred prop (TriPair a c))) @ev13' qAc1w1s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc2w2sRel a w c (TPred prop (TriPair a c))) @k23 qAc2w2s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc2w2sRel a w c (TPred prop (TriPair a c))) @ev13' qAc2w2s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc2w2sRel a w c (TPred prop (TriPair a c))) @mKEv qAc2w2s, trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) @exKEv p12ACWS) of
                                            (MkSomeMeet _ mrPbEx _, MkSomeTriposPred eMQL, MkSomeTriposPred @qk1 rQK1, MkSomeTriposPred @qe1 rQE1, MkSomeTriposPred @qk2 rQK2, MkSomeTriposPred @qe2 rQE2, MkSomeTriposPred rQM2, MkSomeTriposPred @p12ExK rP12ExK) ->
                                                case (hpMeet hpQL (allOk @qk1) (allOk @qe1), hpMeet hpQL (allOk @qk2) (allOk @qe2), trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc2w2sRel a w c (TPred prop (TriPair a c))) @p12ExK qAc2w2s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) (TriPair a w) c) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(Q123Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @awEx2 q123L, trReidxTot tp @(TriTriple w w (TPred prop (TriPair a c))) @(TriPair w w) @(TripleOk w w (TPred prop (TriPair a c)) okW okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w w okW okW) @(Proj12Rel w w (TPred prop (TriPair a c))) @eqW p12WWS, trReidxTot tp @(TriTriple w w (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w w (TPred prop (TriPair a c)) okW okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel w w (TPred prop (TriPair a c))) @relK2 p13WWS, trReidxTot tp @(TriTriple w w (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w w (TPred prop (TriPair a c)) okW okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w w (TPred prop (TriPair a c))) @relK2 p23WWS, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(Proj12Rel (TriPair a w) (TriPair a w) c) @eAW1 p12AwAwC, trReidxTot tp @(TriTriple (TriPair a w) (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(Proj12Rel (TriPair a w) (TriPair a w) c) @eAW2 p12AwAwC) of
                                                    (MkSomeMeet _ mrQK1 _, MkSomeMeet _ mrQK2 _, MkSomeTriposPred rQ2ExK, MkSomeTriposPred rQ123Ex2, MkSomeTriposPred @wwE rWWE, MkSomeTriposPred @wwK1 rWWK1, MkSomeTriposPred @wwK2 rWWK2, MkSomeTriposPred @p12EA rP12EA, MkSomeTriposPred @p12EW rP12EW) ->
                                                        case (hpMeet hpWWS (allOk @wwE) (allOk @wwK1), trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) (TriPair a w) c) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(Q123Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @p12EA q123L, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) (TriPair a w) c) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) (TriPair a w) c (PairOk a w okA okW) (PairOk a w okA okW) okC) @(Q123Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @p12EW q123L, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple w w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk w w (TPred prop (TriPair a c)) okW okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToW12sRel a w c (TPred prop (TriPair a c))) @wwE qW12s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple w w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk w w (TPred prop (TriPair a c)) okW okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToW12sRel a w c (TPred prop (TriPair a c))) @wwK1 qW12s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple w w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk w w (TPred prop (TriPair a c)) okW okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToW12sRel a w c (TPred prop (TriPair a c))) @wwK2 qW12s) of
                                                            (MkSomeMeet @mWWS _ mrWWS _, MkSomeTriposPred rQ123EA, MkSomeTriposPred rQ123EW, MkSomeTriposPred @qwE rQWE, MkSomeTriposPred @qwK1 rQWK1, MkSomeTriposPred rQWK2) ->
                                                                case (hpMeet hpQL (allOk @qwE) (allOk @qwK1), trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple w w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk w w (TPred prop (TriPair a c)) okW okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToW12sRel a w c (TPred prop (TriPair a c))) @mWWS qW12s, trReidxTot tp @(TriPair w (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(SndRel w (TPred prop (TriPair a c))) @domP sndWS, trReidxTot tp @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(SndRel (TriPair a c) (TPred prop (TriPair a c))) @strictP sndACS, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(Proj3Rel (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @extP p3XXP) of
                                                                    (MkSomeMeet _ mrQW _, MkSomeTriposPred rQWM, MkSomeTriposPred @wsDom rWSDom, MkSomeTriposPred @acsSt rACSSt, MkSomeTriposPred @p3Ext rP3Ext) ->
                                                                        case (trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToW1sRel a w c (TPred prop (TriPair a c))) @relK2 qW1s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(QExtLToW1sRel a w c (TPred prop (TriPair a c))) @wsDom qW1s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(QExtLToSRel a w c (TPred prop (TriPair a c))) @domP qS, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(QExtLToSRel a w c (TPred prop (TriPair a c))) @strictP qS, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(QExtLToSRel a w c (TPred prop (TriPair a c))) @extP qS, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1sRel a w c (TPred prop (TriPair a c))) @acsSt qAc1s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1sRel a w c (TPred prop (TriPair a c))) @strictImp qAc1s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1sRel a w c (TPred prop (TriPair a c))) @evTr qAc1s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1sRel a w c (TPred prop (TriPair a c))) @eqXX qAc1s, trReidxTot tp @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(DiagFstRel (TriPair a c) (TPred prop (TriPair a c))) @eAC2 dfACS) of
                                                                            (MkSomeTriposPred rQW1K, MkSomeTriposPred rQW1Dom, MkSomeTriposPred rQSDom, MkSomeTriposPred rQSSt, MkSomeTriposPred rQSExt, MkSomeTriposPred rQ1St, MkSomeTriposPred rQ1StImp, MkSomeTriposPred @q1Ev rQ1Ev, MkSomeTriposPred @q1XX rQ1XX, MkSomeTriposPred @acsC2 rACSC2) ->
                                                                                case (hpImp hpQL (allOk @q1Ev) (allOk @q1XX), trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1sRel a w c (TPred prop (TriPair a c))) @acsC2 qAc1s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(QExtLToAc1Ac2Rel a w c (TPred prop (TriPair a c))) @eAC1 qAc1Ac2, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(QExtLToAc1Ac2Rel a w c (TPred prop (TriPair a c))) @eAC2 qAc1Ac2, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(QExtLToAc1Ac2Rel a w c (TPred prop (TriPair a c))) @eqAC qAc1Ac2, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @p3Ext qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @extImp qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @eq12 qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @ev13P qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @ev23P qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtLToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @mEqEv qAc1Ac2s) of
                                                                                    (MkSomeImp _ irQSt, MkSomeTriposPred rQ1C2, MkSomeTriposPred @qa1 rQA1, MkSomeTriposPred @qa2 rQA2, MkSomeTriposPred rQA, MkSomeTriposPred rQP3Ext, MkSomeTriposPred rQExtImp, MkSomeTriposPred @qxEq rQXEq, MkSomeTriposPred @qxEv1 rQXEv1, MkSomeTriposPred @qxEv2 rQXEv2, MkSomeTriposPred @qxM rQXM) ->
                                                                                        case (hpMeet hpQL (allOk @qa1) (allOk @qa2), hpMeet hpQL (allOk @qxEq) (allOk @qxEv1), hpImp hpQL (allOk @qxM) (allOk @qxEv2), trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a w) (TriPair a w)) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(Q12Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @eAW2 q12L, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a w) (TriPair a w)) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(Q12Rel (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @eAW1 q12L, trReidxTot tp @(TriQuad (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(QuadOk (TriPair a w) (TriPair a w) c (TPred prop (TriPair a c)) (PairOk a w okA okW) (PairOk a w okA okW) okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(QExtLToAc1Ac1Rel a w c (TPred prop (TriPair a c))) @eAC2 qAc1Ac1) of
                                                                                            (MkSomeMeet _ mrQA _, MkSomeMeet _ mrQXM _, MkSomeImp _ irQExt, MkSomeTriposPred rQ12EW, MkSomeTriposPred rQ12EA, MkSomeTriposPred rQ11C2) ->
                                                                                                let toExQM1 = hpTrans hpAwAwC (triMeetR tp mrL) (hpTrans hpAwAwC (preBwd (triReidxCompExt tp p13AwAwC awc awAwCAc1w1 (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) MkAwAwCToAc1w1Rel -> MkTriCompRel MkProj13Rel MkAWCRel) (\(MkTripleOk _ (MkPairOk _ _) _) (MkTriCompRel MkProj13Rel MkAWCRel) -> MkAwAwCToAc1w1Rel)) rUn rU13 rAwEx1)) (preBwd (trBCExists tp pbL rQM1 eQM1 eKEv rAwEx1)))
                                                                                                    toFrob = hpTrans hpAwAwC (triMeetIntro tp mrPbEx (triMeetL tp mrL) toExQM1) (preBwd (triposFrobenius tp q123L rQPb12 (hpMeetSpec hpQL mrQL) eMQL eQM1 (hpMeetSpec hpAwAwC mrPbEx)))
                                                                                                    spM1 = hpTrans hpQL (triMeetR tp mrQL) (preFwd (triReidxMeetEq tp qAc1w1s mrKEv rQK1 rQE1 rQM1 mrQK1))
                                                                                                    toQ123EW = hpTrans hpQL (triMeetL tp mrQL) (trReidxMono tp q123L rQPb12 rQ123EW (trReidxMono tp p12AwAwC rPb12 rP12EW (hpTrans hpAW2 (triMeetL tp mrPb) (triMeetR tp mrAW))))
                                                                                                    toQ123EA = hpTrans hpQL (triMeetL tp mrQL) (trReidxMono tp q123L rQPb12 rQ123EA (trReidxMono tp p12AwAwC rPb12 rP12EA (hpTrans hpAW2 (triMeetL tp mrPb) (triMeetL tp mrAW))))
                                                                                                    toQWE = hpTrans hpQL toQ123EW (hpTrans hpQL (preBwd (triReidxCompExt tp q123L p12AwAwC q12L (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQ12Rel -> MkTriCompRel MkQ123Rel MkProj12Rel) (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkQ12Rel)) rP12EW rQ123EW rQ12EW)) (preFwd (triReidxSquare tp q12L ppSndAW qW12s p12WWS (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) (MkTriCompRel MkQ12Rel MkPPSndRel) -> MkTriCompRel MkQExtLToW12sRel MkProj12Rel) (\_ (MkTriCompRel MkQExtLToW12sRel MkProj12Rel) -> MkTriCompRel MkQ12Rel MkPPSndRel)) rEW_AW rQ12EW rWWE rQWE)))
                                                                                                    toQWK1 = hpTrans hpQL spM1 (hpTrans hpQL (triMeetL tp mrQK1) (preFwd (triReidxSquare tp qAc1w1s p23ACWS qW12s p13WWS (MkSetFunExtEq (\_ (MkTriCompRel MkQExtLToAc1w1sRel MkProj23Rel) -> MkTriCompRel MkQExtLToW12sRel MkProj13Rel) (\_ (MkTriCompRel MkQExtLToW12sRel MkProj13Rel) -> MkTriCompRel MkQExtLToAc1w1sRel MkProj23Rel)) rK23 rQK1 rWWK1 rQWK1)))
                                                                                                    toQK2 = hpTrans hpQL (hpTrans hpQL (triMeetIntro tp mrQW toQWE toQWK1) (preBwd (triReidxMeetEq tp qW12s mrWWS rQWE rQWK1 rQWM mrQW))) (hpTrans hpQL (trReidxMono tp qW12s rQWM rQWK2 (tmExtL morK2 rWWE rWWK1 rWWK2 mrWWS)) (preFwd (triReidxSquare tp qW12s p23WWS qAc2w2s p23ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkQExtLToW12sRel MkProj23Rel) -> MkTriCompRel MkQExtLToAc2w2sRel MkProj23Rel) (\_ (MkTriCompRel MkQExtLToAc2w2sRel MkProj23Rel) -> MkTriCompRel MkQExtLToW12sRel MkProj23Rel)) rWWK2 rQWK2 rK23 rQK2)))
                                                                                                    toQSDom = hpTrans hpQL spM1 (hpTrans hpQL (triMeetL tp mrQK1) (hpTrans hpQL (preBwd (triReidxCompExt tp qAc1w1s p23ACWS qW1s (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQExtLToW1sRel -> MkTriCompRel MkQExtLToAc1w1sRel MkProj23Rel) (\_ (MkTriCompRel MkQExtLToAc1w1sRel MkProj23Rel) -> MkQExtLToW1sRel)) rK23 rQK1 rQW1K)) (hpTrans hpQL (trReidxMono tp qW1s rQW1K rQW1Dom (k2ToDomP rWSDom)) (preBwd (triReidxCompExt tp qW1s sndWS qS (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQExtLToSRel -> MkTriCompRel MkQExtLToW1sRel MkSndRel) (\_ (MkTriCompRel MkQExtLToW1sRel MkSndRel) -> MkQExtLToSRel)) rWSDom rQW1Dom rQSDom)))))
                                                                                                    toQA1 = hpTrans hpQL toQ123EA (hpTrans hpQL (preBwd (triReidxCompExt tp q123L p12AwAwC q12L (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQ12Rel -> MkTriCompRel MkQ123Rel MkProj12Rel) (\_ (MkTriCompRel MkQ123Rel MkProj12Rel) -> MkQ12Rel)) rP12EA rQ123EA rQ12EA)) (preFwd (triReidxSquare tp q12L ppFstAW qAc1Ac2 ppFstAC (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) (MkTriCompRel MkQ12Rel MkPPFstRel) -> MkTriCompRel MkQExtLToAc1Ac2Rel MkPPFstRel) (\_ (MkTriCompRel MkQExtLToAc1Ac2Rel MkPPFstRel) -> MkTriCompRel MkQ12Rel MkPPFstRel)) rEA_AW rQ12EA rEA_AC rQA1)))
                                                                                                    toQ1Ev = hpTrans hpQL spM1 (hpTrans hpQL (triMeetR tp mrQK1) (preBwd (triReidxCompExt tp qAc1w1s p13ACWS qAc1s (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQExtLToAc1sRel -> MkTriCompRel MkQExtLToAc1w1sRel MkProj13Rel) (\_ (MkTriCompRel MkQExtLToAc1w1sRel MkProj13Rel) -> MkQExtLToAc1sRel)) rEv13' rQE1 rQ1Ev)))
                                                                                                    toQ1StImp = hpTrans hpQL toQSDom (hpTrans hpQL (trReidxMono tp qS rQSDom rQSSt (triMeetL tp mrDom)) (hpTrans hpQL (preFwd (triReidxCompExt tp qAc1s sndACS qS (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQExtLToSRel -> MkTriCompRel MkQExtLToAc1sRel MkSndRel) (\_ (MkTriCompRel MkQExtLToAc1sRel MkSndRel) -> MkQExtLToSRel)) rACSSt rQ1St rQSSt)) (hpTrans hpQL (trReidxMono tp qAc1s rQ1St rQ1StImp (trForallAdjFwd tp sndACS aStrict rACSSt (hpRefl hpS (allOk @strictP)))) (preFwd (triReidxImpEq tp qAc1s irStrict rQ1Ev rQ1XX rQ1StImp irQSt)))))
                                                                                                    toQA2 = hpTrans hpQL (triImpElim tp irQSt toQ1StImp toQ1Ev) (hpTrans hpQL (trReidxMono tp qAc1s rQ1XX rQ1C2 (trReidxMono tp dfACS rEqXX rACSC2 (triMeetR tp mrAC))) (hpTrans hpQL (preBwd (triReidxCompExt tp qAc1s dfACS qAc1Ac1 (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQExtLToAc1Ac1Rel -> MkTriCompRel MkQExtLToAc1sRel MkDiagFstRel) (\_ (MkTriCompRel MkQExtLToAc1sRel MkDiagFstRel) -> MkQExtLToAc1Ac1Rel)) rACSC2 rQ1C2 rQ11C2)) (preFwd (triReidxSquare tp qAc1Ac1 ppSndAC qAc1Ac2 ppSndAC (MkSetFunExtEq (\_ (MkTriCompRel MkQExtLToAc1Ac1Rel MkPPSndRel) -> MkTriCompRel MkQExtLToAc1Ac2Rel MkPPSndRel) (\_ (MkTriCompRel MkQExtLToAc1Ac2Rel MkPPSndRel) -> MkTriCompRel MkQExtLToAc1Ac1Rel MkPPSndRel)) rEC_AC rQ11C2 rEC_AC rQA2))))
                                                                                                    toQXEq = hpTrans hpQL (hpTrans hpQL (triMeetIntro tp mrQA toQA1 toQA2) (preBwd (triReidxMeetEq tp qAc1Ac2 mrAC rQA1 rQA2 rQA mrQA))) (preFwd (triReidxCompExt tp qAc1Ac2s p12XXP qAc1Ac2 (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQExtLToAc1Ac2Rel -> MkTriCompRel MkQExtLToAc1Ac2sRel MkProj12Rel) (\_ (MkTriCompRel MkQExtLToAc1Ac2sRel MkProj12Rel) -> MkQExtLToAc1Ac2Rel)) rEq12P rQXEq rQA))
                                                                                                    toQXEv1 = hpTrans hpQL toQ1Ev (preFwd (triReidxCompExt tp qAc1Ac2s p13XXP qAc1s (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQExtLToAc1sRel -> MkTriCompRel MkQExtLToAc1Ac2sRel MkProj13Rel) (\_ (MkTriCompRel MkQExtLToAc1Ac2sRel MkProj13Rel) -> MkQExtLToAc1sRel)) rEv13P rQXEv1 rQ1Ev))
                                                                                                    toQExtImp = hpTrans hpQL toQSDom (hpTrans hpQL (trReidxMono tp qS rQSDom rQSExt (triMeetR tp mrDom)) (hpTrans hpQL (preFwd (triReidxCompExt tp qAc1Ac2s p3XXP qS (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) (MkPairOk _ _) _ _) MkQExtLToSRel -> MkTriCompRel MkQExtLToAc1Ac2sRel MkProj3Rel) (\_ (MkTriCompRel MkQExtLToAc1Ac2sRel MkProj3Rel) -> MkQExtLToSRel)) rP3Ext rQP3Ext rQSExt)) (hpTrans hpQL (trReidxMono tp qAc1Ac2s rQP3Ext rQExtImp (trForallAdjFwd tp p3XXP aExt rP3Ext (hpRefl hpS (allOk @extP)))) (preFwd (triReidxImpEq tp qAc1Ac2s irExt rQXM rQXEv2 rQExtImp irQExt)))))
                                                                                                    toQE2 = hpTrans hpQL (triImpElim tp irQExt toQExtImp (hpTrans hpQL (triMeetIntro tp mrQXM toQXEq toQXEv1) (preBwd (triReidxMeetEq tp qAc1Ac2s mrEqEvP rQXEq rQXEv1 rQXM mrQXM)))) (preFwd (triReidxSquare tp qAc1Ac2s p23XXP qAc2w2s p13ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkQExtLToAc1Ac2sRel MkProj23Rel) -> MkTriCompRel MkQExtLToAc2w2sRel MkProj13Rel) (\_ (MkTriCompRel MkQExtLToAc2w2sRel MkProj13Rel) -> MkTriCompRel MkQExtLToAc1Ac2sRel MkProj23Rel)) rEv23P rQXEv2 rEv13' rQE2))
                                                                                                    stepQ = hpTrans hpQL (hpTrans hpQL (triMeetIntro tp mrQK2 toQK2 toQE2) (preBwd (triReidxMeetEq tp qAc2w2s mrKEv rQK2 rQE2 rQM2 mrQK2))) (hpTrans hpQL (trReidxMono tp qAc2w2s rQM2 rQ2ExK (trExistsAdjFwd tp p12ACWS eKEv rP12ExK (hpRefl hpACW (allOk @exKEv)))) (hpTrans hpQL (preFwd (triReidxSquare tp qAc2w2s p12ACWS q123L awAwCAc2w2 (MkSetFunExtEq (\_ (MkTriCompRel MkQExtLToAc2w2sRel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkAwAwCToAc2w2Rel) (\_ (MkTriCompRel MkQ123Rel MkAwAwCToAc2w2Rel) -> MkTriCompRel MkQExtLToAc2w2sRel MkProj12Rel)) rP12ExK rQ2ExK rAwEx2 rQ123Ex2)) (trReidxMono tp q123L rQ123Ex2 rQU23 (preFwd (triReidxCompExt tp p23AwAwC awc awAwCAc2w2 (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) (MkPairOk _ _) _) MkAwAwCToAc2w2Rel -> MkTriCompRel MkProj23Rel MkAWCRel) (\(MkTripleOk (MkPairOk _ _) _ _) (MkTriCompRel MkProj23Rel MkAWCRel) -> MkAwAwCToAc2w2Rel)) rUn rU23 rAwEx2)))))
                                                                                                 in hpTrans hpAwAwC toFrob (trExistsAdjBwd tp q123L eMQL rQU23 stepQ)
                , tmExtR = \rU12 rC23 rU13 mrR ->
                    let p12AwCC = proj12SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
                        p13AwCC = proj13SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
                        p23AwCC = proj23SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
                        awccAc1w :: SetFun (TriTriple (TriPair a w) c c) (TriPair (TriPair a c) w) (TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AwCCToAc1wRel a w c)
                        awccAc1w = MkSetFun (\(MkTripleOk (MkPairOk oa ow) oc1 _) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc1) ow) MkAwCCToAc1wRel) (\_ MkAwCCToAc1wRel MkAwCCToAc1wRel -> Refl) (\(MkTripleOk (MkPairOk oa ow) oc1 _) MkAwCCToAc1wRel -> MkPairOk (MkPairOk oa oc1) ow)
                        awccAc2w :: SetFun (TriTriple (TriPair a w) c c) (TriPair (TriPair a c) w) (TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AwCCToAc2wRel a w c)
                        awccAc2w = MkSetFun (\(MkTripleOk (MkPairOk oa ow) _ oc2) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc2) ow) MkAwCCToAc2wRel) (\_ MkAwCCToAc2wRel MkAwCCToAc2wRel -> Refl) (\(MkTripleOk (MkPairOk oa ow) _ oc2) MkAwCCToAc2wRel -> MkPairOk (MkPairOk oa oc2) ow)
                        q123R = q123SetFun @(TriPair a w) @c @c @(TPred prop (TriPair a c)) @(PairOk a w okA okW) @okC @okC @(AllOk (TPred prop (TriPair a c)))
                        qAc1ws :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (QExtRToAc1wsRel a w c (TPred prop (TriPair a c)))
                        qAc1ws = MkSetFun (\(MkQuadOk (MkPairOk oa ow) oc1 _ os) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc1) ow os) MkQExtRToAc1wsRel) (\_ MkQExtRToAc1wsRel MkQExtRToAc1wsRel -> Refl) (\(MkQuadOk (MkPairOk oa ow) oc1 _ os) MkQExtRToAc1wsRel -> MkTripleOk (MkPairOk oa oc1) ow os)
                        qAc2ws :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (QExtRToAc2wsRel a w c (TPred prop (TriPair a c)))
                        qAc2ws = MkSetFun (\(MkQuadOk (MkPairOk oa ow) _ oc2 os) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc2) ow os) MkQExtRToAc2wsRel) (\_ MkQExtRToAc2wsRel MkQExtRToAc2wsRel -> Refl) (\(MkQuadOk (MkPairOk oa ow) _ oc2 os) MkQExtRToAc2wsRel -> MkTripleOk (MkPairOk oa oc2) ow os)
                        qAc1Ac2s :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (QExtRToAc1Ac2sRel a w c (TPred prop (TriPair a c)))
                        qAc1Ac2s = MkSetFun (\(MkQuadOk (MkPairOk oa _) oc1 oc2 os) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc1) (MkPairOk oa oc2) os) MkQExtRToAc1Ac2sRel) (\_ MkQExtRToAc1Ac2sRel MkQExtRToAc1Ac2sRel -> Refl) (\(MkQuadOk (MkPairOk oa _) oc1 oc2 os) MkQExtRToAc1Ac2sRel -> MkTripleOk (MkPairOk oa oc1) (MkPairOk oa oc2) os)
                        qAc1s :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (QExtRToAc1sRel a w c (TPred prop (TriPair a c)))
                        qAc1s = MkSetFun (\(MkQuadOk (MkPairOk oa _) oc1 _ os) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc1) os) MkQExtRToAc1sRel) (\_ MkQExtRToAc1sRel MkQExtRToAc1sRel -> Refl) (\(MkQuadOk (MkPairOk oa _) oc1 _ os) MkQExtRToAc1sRel -> MkPairOk (MkPairOk oa oc1) os)
                        qWs :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (QExtRToWsRel a w c (TPred prop (TriPair a c)))
                        qWs = MkSetFun (\(MkQuadOk (MkPairOk _ ow) _ _ os) -> MkSomeRelOut (MkPairOk ow os) MkQExtRToWsRel) (\_ MkQExtRToWsRel MkQExtRToWsRel -> Refl) (\(MkQuadOk (MkPairOk _ ow) _ _ os) MkQExtRToWsRel -> MkPairOk ow os)
                        qAc1Ac2 :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TriPair a c)) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) (QExtRToAc1Ac2Rel a w c (TPred prop (TriPair a c)))
                        qAc1Ac2 = MkSetFun (\(MkQuadOk (MkPairOk oa _) oc1 oc2 _) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc1) (MkPairOk oa oc2)) MkQExtRToAc1Ac2Rel) (\_ MkQExtRToAc1Ac2Rel MkQExtRToAc1Ac2Rel -> Refl) (\(MkQuadOk (MkPairOk oa _) oc1 oc2 _) MkQExtRToAc1Ac2Rel -> MkPairOk (MkPairOk oa oc1) (MkPairOk oa oc2))
                        qAc1Ac1 :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TriPair a c)) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) (QExtRToAc1Ac1Rel a w c (TPred prop (TriPair a c)))
                        qAc1Ac1 = MkSetFun (\(MkQuadOk (MkPairOk oa _) oc1 _ _) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc1) (MkPairOk oa oc1)) MkQExtRToAc1Ac1Rel) (\_ MkQExtRToAc1Ac1Rel MkQExtRToAc1Ac1Rel -> Refl) (\(MkQuadOk (MkPairOk oa _) oc1 _ _) MkQExtRToAc1Ac1Rel -> MkPairOk (MkPairOk oa oc1) (MkPairOk oa oc1))
                        qS :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) (QExtRToSRel a w c (TPred prop (TriPair a c)))
                        qS = MkSetFun (\(MkQuadOk (MkPairOk _ _) _ _ os) -> MkSomeRelOut os MkQExtRToSRel) (\_ MkQExtRToSRel MkQExtRToSRel -> Refl) (\(MkQuadOk _ _ _ os) MkQExtRToSRel -> os)
                        pbR :: SetPullback (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriTriple (TriPair a w) c c) (TriPair (TriPair a c) w) (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) (AwCCToAc1wRel a w c) (QExtRToAc1wsRel a w c (TPred prop (TriPair a c))) (Q123Rel (TriPair a w) c c (TPred prop (TriPair a c)))
                        pbR = MkSetPullback p12ACWS awccAc1w qAc1ws q123R (\_ MkQExtRToAc1wsRel MkQ123Rel MkProj12Rel MkAwCCToAc1wRel -> Refl) (\(MkTripleOk (MkPairOk oa oc1) ow os) (MkTripleOk _ _ oc2) MkProj12Rel MkAwCCToAc1wRel -> MkSomePbWitness (MkQuadOk (MkPairOk oa ow) oc1 oc2 os) MkQExtRToAc1wsRel MkQ123Rel)
                     in case (trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwCCToAc1wRel a w c) @exKEv awccAc1w, trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwCCToAc2wRel a w c) @exKEv awccAc2w, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1wsRel a w c (TPred prop (TriPair a c))) @mKEv qAc1ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @_ q123R, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @_ q123R) of
                            (MkSomeTriposPred rAwEx1, MkSomeTriposPred @awEx2 rAwEx2, MkSomeTriposPred @qM1 rQM1, MkSomeTriposPred @qC23 rQC23, MkSomeTriposPred rQU13) ->
                                case (trExistsTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @qM1 q123R, hpMeet hpQR (allOk @qC23) (allOk @qM1)) of
                                    (MkSomeTriposPred @exQM1 eQM1, MkSomeMeet @mQR _ mrQR _) ->
                                        case (hpMeet hpAwCC (allOk @_) (allOk @exQM1), trExistsTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @mQR q123R, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1wsRel a w c (TPred prop (TriPair a c))) @k23 qAc1ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1wsRel a w c (TPred prop (TriPair a c))) @ev13' qAc1ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc2wsRel a w c (TPred prop (TriPair a c))) @k23 qAc2ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc2wsRel a w c (TPred prop (TriPair a c))) @ev13' qAc2ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc2wsRel a w c (TPred prop (TriPair a c))) @mKEv qAc2ws, trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) @exKEv p12ACWS) of
                                            (MkSomeMeet _ mrCEx _, MkSomeTriposPred eMQR, MkSomeTriposPred @qk1 rQK1, MkSomeTriposPred @qe1 rQE1, MkSomeTriposPred @qk2 rQK2, MkSomeTriposPred @qe2 rQE2, MkSomeTriposPred rQM2, MkSomeTriposPred @p12ExK rP12ExK) ->
                                                case (hpMeet hpQR (allOk @qk1) (allOk @qe1), hpMeet hpQR (allOk @qk2) (allOk @qe2), trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc2wsRel a w c (TPred prop (TriPair a c))) @p12ExK qAc2ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @awEx2 q123R, trReidxTot tp @(TriPair w (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(SndRel w (TPred prop (TriPair a c))) @domP sndWS, trReidxTot tp @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(SndRel (TriPair a c) (TPred prop (TriPair a c))) @strictP sndACS, trReidxTot tp @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(Proj3Rel (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @extP p3XXP) of
                                                    (MkSomeMeet _ mrQK1 _, MkSomeMeet _ mrQK2 _, MkSomeTriposPred rQ2ExK, MkSomeTriposPred rQ123Ex2, MkSomeTriposPred @wsDom rWSDom, MkSomeTriposPred @acsSt rACSSt, MkSomeTriposPred @p3Ext rP3Ext) ->
                                                        case (trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToWsRel a w c (TPred prop (TriPair a c))) @relK2 qWs, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToWsRel a w c (TPred prop (TriPair a c))) @wsDom qWs, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(QExtRToSRel a w c (TPred prop (TriPair a c))) @domP qS, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(QExtRToSRel a w c (TPred prop (TriPair a c))) @strictP qS, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(QExtRToSRel a w c (TPred prop (TriPair a c))) @extP qS, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1sRel a w c (TPred prop (TriPair a c))) @acsSt qAc1s, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1sRel a w c (TPred prop (TriPair a c))) @strictImp qAc1s, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1sRel a w c (TPred prop (TriPair a c))) @evTr qAc1s, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1sRel a w c (TPred prop (TriPair a c))) @eqXX qAc1s, trReidxTot tp @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(DiagFstRel (TriPair a c) (TPred prop (TriPair a c))) @eAC1 dfACS) of
                                                            (MkSomeTriposPred rQWsK, MkSomeTriposPred rQWsDom, MkSomeTriposPred rQSDom, MkSomeTriposPred rQSSt, MkSomeTriposPred rQSExt, MkSomeTriposPred rQ1St, MkSomeTriposPred rQ1StImp, MkSomeTriposPred @q1Ev rQ1Ev, MkSomeTriposPred @q1XX rQ1XX, MkSomeTriposPred @acsA1 rACSA1) ->
                                                                case (hpImp hpQR (allOk @q1Ev) (allOk @q1XX), trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1sRel a w c (TPred prop (TriPair a c))) @acsA1 qAc1s, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(QExtRToAc1Ac2Rel a w c (TPred prop (TriPair a c))) @eAC1 qAc1Ac2, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(QExtRToAc1Ac2Rel a w c (TPred prop (TriPair a c))) @eAC2 qAc1Ac2, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(QExtRToAc1Ac2Rel a w c (TPred prop (TriPair a c))) @eqAC qAc1Ac2, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @p3Ext qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @extImp qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @eq12 qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @ev13P qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @ev23P qAc1Ac2s, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) (TriPair a c) (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1Ac2sRel a w c (TPred prop (TriPair a c))) @mEqEv qAc1Ac2s) of
                                                                    (MkSomeImp _ irQSt, MkSomeTriposPred rQ1A1, MkSomeTriposPred @qa1 rQA1, MkSomeTriposPred @qa2 rQA2, MkSomeTriposPred rQA, MkSomeTriposPred rQP3Ext, MkSomeTriposPred rQExtImp, MkSomeTriposPred @qxEq rQXEq, MkSomeTriposPred @qxEv1 rQXEv1, MkSomeTriposPred @qxEv2 rQXEv2, MkSomeTriposPred @qxM rQXM) ->
                                                                        case (hpMeet hpQR (allOk @qa1) (allOk @qa2), hpMeet hpQR (allOk @qxEq) (allOk @qxEv1), hpImp hpQR (allOk @qxM) (allOk @qxEv2), trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair (TriPair a c) (TriPair a c)) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) (TriPair a c) (PairOk a c okA okC) (PairOk a c okA okC)) @(QExtRToAc1Ac1Rel a w c (TPred prop (TriPair a c))) @eAC1 qAc1Ac1) of
                                                                            (MkSomeMeet _ mrQA _, MkSomeMeet _ mrQXM _, MkSomeImp _ irQExt, MkSomeTriposPred rQ11A1) ->
                                                                                let toExQM1 = hpTrans hpAwCC (triMeetL tp mrR) (hpTrans hpAwCC (preBwd (triReidxCompExt tp p12AwCC awc awccAc1w (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkAwCCToAc1wRel -> MkTriCompRel MkProj12Rel MkAWCRel) (\_ (MkTriCompRel MkProj12Rel MkAWCRel) -> MkAwCCToAc1wRel)) rUn rU12 rAwEx1)) (preBwd (trBCExists tp pbR rQM1 eQM1 eKEv rAwEx1)))
                                                                                    toFrob = hpTrans hpAwCC (triMeetIntro tp mrCEx (triMeetR tp mrR) toExQM1) (preBwd (triposFrobenius tp q123R rQC23 (hpMeetSpec hpQR mrQR) eMQR eQM1 (hpMeetSpec hpAwCC mrCEx)))
                                                                                    spM1 = hpTrans hpQR (triMeetR tp mrQR) (preFwd (triReidxMeetEq tp qAc1ws mrKEv rQK1 rQE1 rQM1 mrQK1))
                                                                                    toQK2 = hpTrans hpQR spM1 (hpTrans hpQR (triMeetL tp mrQK1) (preFwd (triReidxSquare tp qAc1ws p23ACWS qAc2ws p23ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkQExtRToAc1wsRel MkProj23Rel) -> MkTriCompRel MkQExtRToAc2wsRel MkProj23Rel) (\_ (MkTriCompRel MkQExtRToAc2wsRel MkProj23Rel) -> MkTriCompRel MkQExtRToAc1wsRel MkProj23Rel)) rK23 rQK1 rK23 rQK2)))
                                                                                    toQSDom = hpTrans hpQR spM1 (hpTrans hpQR (triMeetL tp mrQK1) (hpTrans hpQR (preBwd (triReidxCompExt tp qAc1ws p23ACWS qWs (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToWsRel -> MkTriCompRel MkQExtRToAc1wsRel MkProj23Rel) (\_ (MkTriCompRel MkQExtRToAc1wsRel MkProj23Rel) -> MkQExtRToWsRel)) rK23 rQK1 rQWsK)) (hpTrans hpQR (trReidxMono tp qWs rQWsK rQWsDom (k2ToDomP rWSDom)) (preBwd (triReidxCompExt tp qWs sndWS qS (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToSRel -> MkTriCompRel MkQExtRToWsRel MkSndRel) (\_ (MkTriCompRel MkQExtRToWsRel MkSndRel) -> MkQExtRToSRel)) rWSDom rQWsDom rQSDom)))))
                                                                                    toQ1Ev = hpTrans hpQR spM1 (hpTrans hpQR (triMeetR tp mrQK1) (preBwd (triReidxCompExt tp qAc1ws p13ACWS qAc1s (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToAc1sRel -> MkTriCompRel MkQExtRToAc1wsRel MkProj13Rel) (\_ (MkTriCompRel MkQExtRToAc1wsRel MkProj13Rel) -> MkQExtRToAc1sRel)) rEv13' rQE1 rQ1Ev)))
                                                                                    toQ1StImp = hpTrans hpQR toQSDom (hpTrans hpQR (trReidxMono tp qS rQSDom rQSSt (triMeetL tp mrDom)) (hpTrans hpQR (preFwd (triReidxCompExt tp qAc1s sndACS qS (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToSRel -> MkTriCompRel MkQExtRToAc1sRel MkSndRel) (\_ (MkTriCompRel MkQExtRToAc1sRel MkSndRel) -> MkQExtRToSRel)) rACSSt rQ1St rQSSt)) (hpTrans hpQR (trReidxMono tp qAc1s rQ1St rQ1StImp (trForallAdjFwd tp sndACS aStrict rACSSt (hpRefl hpS (allOk @strictP)))) (preFwd (triReidxImpEq tp qAc1s irStrict rQ1Ev rQ1XX rQ1StImp irQSt)))))
                                                                                    toQA1 = hpTrans hpQR (triImpElim tp irQSt toQ1StImp toQ1Ev) (hpTrans hpQR (trReidxMono tp qAc1s rQ1XX rQ1A1 (trReidxMono tp dfACS rEqXX rACSA1 (triMeetL tp mrAC))) (hpTrans hpQR (preBwd (triReidxCompExt tp qAc1s dfACS qAc1Ac1 (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToAc1Ac1Rel -> MkTriCompRel MkQExtRToAc1sRel MkDiagFstRel) (\_ (MkTriCompRel MkQExtRToAc1sRel MkDiagFstRel) -> MkQExtRToAc1Ac1Rel)) rACSA1 rQ1A1 rQ11A1)) (preFwd (triReidxSquare tp qAc1Ac1 ppFstAC qAc1Ac2 ppFstAC (MkSetFunExtEq (\_ (MkTriCompRel MkQExtRToAc1Ac1Rel MkPPFstRel) -> MkTriCompRel MkQExtRToAc1Ac2Rel MkPPFstRel) (\_ (MkTriCompRel MkQExtRToAc1Ac2Rel MkPPFstRel) -> MkTriCompRel MkQExtRToAc1Ac1Rel MkPPFstRel)) rEA_AC rQ11A1 rEA_AC rQA1))))
                                                                                    toQA2 = hpTrans hpQR (triMeetL tp mrQR) (preFwd (triReidxSquare tp q123R p23AwCC qAc1Ac2 ppSndAC (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkQExtRToAc1Ac2Rel MkPPSndRel) (\_ (MkTriCompRel MkQExtRToAc1Ac2Rel MkPPSndRel) -> MkTriCompRel MkQ123Rel MkProj23Rel)) rC23 rQC23 rEC_AC rQA2))
                                                                                    toQXEq = hpTrans hpQR (hpTrans hpQR (triMeetIntro tp mrQA toQA1 toQA2) (preBwd (triReidxMeetEq tp qAc1Ac2 mrAC rQA1 rQA2 rQA mrQA))) (preFwd (triReidxCompExt tp qAc1Ac2s p12XXP qAc1Ac2 (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToAc1Ac2Rel -> MkTriCompRel MkQExtRToAc1Ac2sRel MkProj12Rel) (\_ (MkTriCompRel MkQExtRToAc1Ac2sRel MkProj12Rel) -> MkQExtRToAc1Ac2Rel)) rEq12P rQXEq rQA))
                                                                                    toQXEv1 = hpTrans hpQR toQ1Ev (preFwd (triReidxCompExt tp qAc1Ac2s p13XXP qAc1s (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToAc1sRel -> MkTriCompRel MkQExtRToAc1Ac2sRel MkProj13Rel) (\_ (MkTriCompRel MkQExtRToAc1Ac2sRel MkProj13Rel) -> MkQExtRToAc1sRel)) rEv13P rQXEv1 rQ1Ev))
                                                                                    toQExtImp = hpTrans hpQR toQSDom (hpTrans hpQR (trReidxMono tp qS rQSDom rQSExt (triMeetR tp mrDom)) (hpTrans hpQR (preFwd (triReidxCompExt tp qAc1Ac2s p3XXP qS (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToSRel -> MkTriCompRel MkQExtRToAc1Ac2sRel MkProj3Rel) (\_ (MkTriCompRel MkQExtRToAc1Ac2sRel MkProj3Rel) -> MkQExtRToSRel)) rP3Ext rQP3Ext rQSExt)) (hpTrans hpQR (trReidxMono tp qAc1Ac2s rQP3Ext rQExtImp (trForallAdjFwd tp p3XXP aExt rP3Ext (hpRefl hpS (allOk @extP)))) (preFwd (triReidxImpEq tp qAc1Ac2s irExt rQXM rQXEv2 rQExtImp irQExt)))))
                                                                                    toQE2 = hpTrans hpQR (triImpElim tp irQExt toQExtImp (hpTrans hpQR (triMeetIntro tp mrQXM toQXEq toQXEv1) (preBwd (triReidxMeetEq tp qAc1Ac2s mrEqEvP rQXEq rQXEv1 rQXM mrQXM)))) (preFwd (triReidxSquare tp qAc1Ac2s p23XXP qAc2ws p13ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkQExtRToAc1Ac2sRel MkProj23Rel) -> MkTriCompRel MkQExtRToAc2wsRel MkProj13Rel) (\_ (MkTriCompRel MkQExtRToAc2wsRel MkProj13Rel) -> MkTriCompRel MkQExtRToAc1Ac2sRel MkProj23Rel)) rEv23P rQXEv2 rEv13' rQE2))
                                                                                    stepQ = hpTrans hpQR (hpTrans hpQR (triMeetIntro tp mrQK2 toQK2 toQE2) (preBwd (triReidxMeetEq tp qAc2ws mrKEv rQK2 rQE2 rQM2 mrQK2))) (hpTrans hpQR (trReidxMono tp qAc2ws rQM2 rQ2ExK (trExistsAdjFwd tp p12ACWS eKEv rP12ExK (hpRefl hpACW (allOk @exKEv)))) (hpTrans hpQR (preFwd (triReidxSquare tp qAc2ws p12ACWS q123R awccAc2w (MkSetFunExtEq (\_ (MkTriCompRel MkQExtRToAc2wsRel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkAwCCToAc2wRel) (\_ (MkTriCompRel MkQ123Rel MkAwCCToAc2wRel) -> MkTriCompRel MkQExtRToAc2wsRel MkProj12Rel)) rP12ExK rQ2ExK rAwEx2 rQ123Ex2)) (trReidxMono tp q123R rQ123Ex2 rQU13 (preFwd (triReidxCompExt tp p13AwCC awc awccAc2w (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkAwCCToAc2wRel -> MkTriCompRel MkProj13Rel MkAWCRel) (\_ (MkTriCompRel MkProj13Rel MkAWCRel) -> MkAwCCToAc2wRel)) rUn rU13 rAwEx2)))))
                                                                                 in hpTrans hpAwCC toFrob (trExistsAdjBwd tp q123R eMQR rQU13 stepQ)
                , tmSingleVal = \rU12 rU13 rC23 mrSV ->
                    let p12AwCC = proj12SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
                        p13AwCC = proj13SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
                        p23AwCC = proj23SetFun @(TriPair a w) @c @c @(PairOk a w okA okW) @okC @okC
                        q4S = q4SetFun @a @c @c @(TPred prop (TriPair a c)) @okA @okC @okC @(AllOk (TPred prop (TriPair a c)))
                        qAc1S = qAc1SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))
                        qAc2S = qAc2SSetFun @a @c @(TPred prop (TriPair a c)) @okA @okC @(AllOk (TPred prop (TriPair a c)))
                        q23S = q23SetFun @a @c @c @(TPred prop (TriPair a c)) @okA @okC @okC @(AllOk (TPred prop (TriPair a c)))
                        awccAc1w :: SetFun (TriTriple (TriPair a w) c c) (TriPair (TriPair a c) w) (TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AwCCToAc1wRel a w c)
                        awccAc1w = MkSetFun (\(MkTripleOk (MkPairOk oa ow) oc1 _) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc1) ow) MkAwCCToAc1wRel) (\_ MkAwCCToAc1wRel MkAwCCToAc1wRel -> Refl) (\(MkTripleOk (MkPairOk oa ow) oc1 _) MkAwCCToAc1wRel -> MkPairOk (MkPairOk oa oc1) ow)
                        awccAc2w :: SetFun (TriTriple (TriPair a w) c c) (TriPair (TriPair a c) w) (TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AwCCToAc2wRel a w c)
                        awccAc2w = MkSetFun (\(MkTripleOk (MkPairOk oa ow) _ oc2) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc2) ow) MkAwCCToAc2wRel) (\_ MkAwCCToAc2wRel MkAwCCToAc2wRel -> Refl) (\(MkTripleOk (MkPairOk oa ow) _ oc2) MkAwCCToAc2wRel -> MkPairOk (MkPairOk oa oc2) ow)
                        q123R = q123SetFun @(TriPair a w) @c @c @(TPred prop (TriPair a c)) @(PairOk a w okA okW) @okC @okC @(AllOk (TPred prop (TriPair a c)))
                        qAc1ws :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (QExtRToAc1wsRel a w c (TPred prop (TriPair a c)))
                        qAc1ws = MkSetFun (\(MkQuadOk (MkPairOk oa ow) oc1 _ os) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc1) ow os) MkQExtRToAc1wsRel) (\_ MkQExtRToAc1wsRel MkQExtRToAc1wsRel -> Refl) (\(MkQuadOk (MkPairOk oa ow) oc1 _ os) MkQExtRToAc1wsRel -> MkTripleOk (MkPairOk oa oc1) ow os)
                        qAc2ws :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (QExtRToAc2wsRel a w c (TPred prop (TriPair a c)))
                        qAc2ws = MkSetFun (\(MkQuadOk (MkPairOk oa ow) _ oc2 os) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc2) ow os) MkQExtRToAc2wsRel) (\_ MkQExtRToAc2wsRel MkQExtRToAc2wsRel -> Refl) (\(MkQuadOk (MkPairOk oa ow) _ oc2 os) MkQExtRToAc2wsRel -> MkTripleOk (MkPairOk oa oc2) ow os)
                        qWs :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (QExtRToWsRel a w c (TPred prop (TriPair a c)))
                        qWs = MkSetFun (\(MkQuadOk (MkPairOk _ ow) _ _ os) -> MkSomeRelOut (MkPairOk ow os) MkQExtRToWsRel) (\_ MkQExtRToWsRel MkQExtRToWsRel -> Refl) (\(MkQuadOk (MkPairOk _ ow) _ _ os) MkQExtRToWsRel -> MkPairOk ow os)
                        qS :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) (QExtRToSRel a w c (TPred prop (TriPair a c)))
                        qS = MkSetFun (\(MkQuadOk (MkPairOk _ _) _ _ os) -> MkSomeRelOut os MkQExtRToSRel) (\_ MkQExtRToSRel MkQExtRToSRel -> Refl) (\(MkQuadOk _ _ _ os) MkQExtRToSRel -> os)
                        qAccS :: SetFun (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TriQuad a c c (TPred prop (TriPair a c))) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) (QExtRToAccSRel a w c (TPred prop (TriPair a c)))
                        qAccS = MkSetFun (\(MkQuadOk (MkPairOk oa _) oc1 oc2 os) -> MkSomeRelOut (MkQuadOk oa oc1 oc2 os) MkQExtRToAccSRel) (\_ MkQExtRToAccSRel MkQExtRToAccSRel -> Refl) (\(MkQuadOk (MkPairOk oa _) oc1 oc2 os) MkQExtRToAccSRel -> MkQuadOk oa oc1 oc2 os)
                        pbS :: SetPullback (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriTriple (TriPair a w) c c) (TriPair (TriPair a c) w) (TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) (AwCCToAc1wRel a w c) (QExtRToAc1wsRel a w c (TPred prop (TriPair a c))) (Q123Rel (TriPair a w) c c (TPred prop (TriPair a c)))
                        pbS = MkSetPullback p12ACWS awccAc1w qAc1ws q123R (\_ MkQExtRToAc1wsRel MkQ123Rel MkProj12Rel MkAwCCToAc1wRel -> Refl) (\(MkTripleOk (MkPairOk oa oc1) ow os) (MkTripleOk _ _ oc2) MkProj12Rel MkAwCCToAc1wRel -> MkSomePbWitness (MkQuadOk (MkPairOk oa ow) oc1 oc2 os) MkQExtRToAc1wsRel MkQ123Rel)
                     in case (trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwCCToAc1wRel a w c) @exKEv awccAc1w, trReidxTot tp @(TriTriple (TriPair a w) c c) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwCCToAc2wRel a w c) @exKEv awccAc2w, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1wsRel a w c (TPred prop (TriPair a c))) @mKEv qAc1ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @_ q123R, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @_ q123R) of
                            (MkSomeTriposPred rAwEx1, MkSomeTriposPred @awEx2 rAwEx2, MkSomeTriposPred @qM1 rQM1, MkSomeTriposPred @qU2 rQU2, MkSomeTriposPred rQC23) ->
                                case (trExistsTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @qM1 q123R, hpMeet hpQR (allOk @qU2) (allOk @qM1)) of
                                    (MkSomeTriposPred @exQM1 eQM1, MkSomeMeet @mQR _ mrQR _) ->
                                        case (hpMeet hpAwCC (allOk @_) (allOk @exQM1), trExistsTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @mQR q123R, trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) @exKEv p12ACWS) of
                                            (MkSomeMeet _ mrUEx _, MkSomeTriposPred eMQR, MkSomeTriposPred @p12ExK rP12ExK) ->
                                                case (hpMeet hpACWS (allOk @k23) (allOk @p12ExK), trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1wsRel a w c (TPred prop (TriPair a c))) @k23 qAc1ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc1wsRel a w c (TPred prop (TriPair a c))) @ev13' qAc1ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc2wsRel a w c (TPred prop (TriPair a c))) @k23 qAc2ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc2wsRel a w c (TPred prop (TriPair a c))) @p12ExK qAc2ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc2wsRel a w c (TPred prop (TriPair a c))) @ev13' qAc2ws, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a w) c c) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a w) c c (PairOk a w okA okW) okC okC) @(Q123Rel (TriPair a w) c c (TPred prop (TriPair a c))) @awEx2 q123R) of
                                                    (MkSomeMeet @mKEx _ mrKEx _, MkSomeTriposPred @qk1 rQK1, MkSomeTriposPred @qe1 rQE1, MkSomeTriposPred @qk2 rQK2, MkSomeTriposPred @q2Ex rQ2Ex, MkSomeTriposPred rQE2, MkSomeTriposPred rQ123Ex2) ->
                                                        case (hpMeet hpQR (allOk @qk1) (allOk @qe1), hpMeet hpQR (allOk @qk2) (allOk @q2Ex), trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToAc2wsRel a w c (TPred prop (TriPair a c))) @mKEx qAc2ws, trReidxTot tp @(TriPair w (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(SndRel w (TPred prop (TriPair a c))) @secSglS sndWS, trReidxTot tp @(TriQuad a c c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(Q4Rel a c c (TPred prop (TriPair a c))) @secSglS q4S) of
                                                            (MkSomeMeet _ mrQK1 _, MkSomeMeet _ mrQ2KEx _, MkSomeTriposPred rQ2MKEx, MkSomeTriposPred @wsSgl rWSSgl, MkSomeTriposPred @q4Sgl rQ4Sgl) ->
                                                                case (trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToWsRel a w c (TPred prop (TriPair a c))) @relK2 qWs, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(QExtRToWsRel a w c (TPred prop (TriPair a c))) @wsSgl qWs, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TPred prop (TriPair a c)) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(AllOk (TPred prop (TriPair a c))) @(QExtRToSRel a w c (TPred prop (TriPair a c))) @secSglS qS, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QExtRToAccSRel a w c (TPred prop (TriPair a c))) @q4Sgl qAccS, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QExtRToAccSRel a w c (TPred prop (TriPair a c))) @sglImp qAccS, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QExtRToAccSRel a w c (TPred prop (TriPair a c))) @ev1 qAccS, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QExtRToAccSRel a w c (TPred prop (TriPair a c))) @ev2 qAccS, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QExtRToAccSRel a w c (TPred prop (TriPair a c))) @mEv12 qAccS, trReidxTot tp @(TriQuad (TriPair a w) c c (TPred prop (TriPair a c))) @(TriQuad a c c (TPred prop (TriPair a c))) @(QuadOk (TriPair a w) c c (TPred prop (TriPair a c)) (PairOk a w okA okW) okC okC (AllOk (TPred prop (TriPair a c)))) @(QuadOk a c c (TPred prop (TriPair a c)) okA okC okC (AllOk (TPred prop (TriPair a c)))) @(QExtRToAccSRel a w c (TPred prop (TriPair a c))) @eqC23 qAccS) of
                                                                    (MkSomeTriposPred rQWsK, MkSomeTriposPred rQWsSgl, MkSomeTriposPred rQSSgl, MkSomeTriposPred rQAccSgl, MkSomeTriposPred rQAccImp, MkSomeTriposPred @qaE1 rQAE1, MkSomeTriposPred @qaE2 rQAE2, MkSomeTriposPred @qaM rQAM, MkSomeTriposPred @qaEq rQAEq) ->
                                                                        case (hpMeet hpQR (allOk @qaE1) (allOk @qaE2), hpImp hpQR (allOk @qaM) (allOk @qaEq)) of
                                                                            (MkSomeMeet _ mrQAE _, MkSomeImp _ irQA) ->
                                                                                let toExQM1 = hpTrans hpAwCC (triMeetL tp mrSV) (hpTrans hpAwCC (preBwd (triReidxCompExt tp p12AwCC awc awccAc1w (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkAwCCToAc1wRel -> MkTriCompRel MkProj12Rel MkAWCRel) (\_ (MkTriCompRel MkProj12Rel MkAWCRel) -> MkAwCCToAc1wRel)) rUn rU12 rAwEx1)) (preBwd (trBCExists tp pbS rQM1 eQM1 eKEv rAwEx1)))
                                                                                    toFrob = hpTrans hpAwCC (triMeetIntro tp mrUEx (triMeetR tp mrSV) toExQM1) (preBwd (triposFrobenius tp q123R rQU2 (hpMeetSpec hpQR mrQR) eMQR eQM1 (hpMeetSpec hpAwCC mrUEx)))
                                                                                    spM1 = hpTrans hpQR (triMeetR tp mrQR) (preFwd (triReidxMeetEq tp qAc1ws mrKEv rQK1 rQE1 rQM1 mrQK1))
                                                                                    toQK2 = hpTrans hpQR spM1 (hpTrans hpQR (triMeetL tp mrQK1) (preFwd (triReidxSquare tp qAc1ws p23ACWS qAc2ws p23ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkQExtRToAc1wsRel MkProj23Rel) -> MkTriCompRel MkQExtRToAc2wsRel MkProj23Rel) (\_ (MkTriCompRel MkQExtRToAc2wsRel MkProj23Rel) -> MkTriCompRel MkQExtRToAc1wsRel MkProj23Rel)) rK23 rQK1 rK23 rQK2)))
                                                                                    toQ2Ex = hpTrans hpQR (triMeetL tp mrQR) (hpTrans hpQR (trReidxMono tp q123R rQU2 rQ123Ex2 (preBwd (triReidxCompExt tp p13AwCC awc awccAc2w (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkAwCCToAc2wRel -> MkTriCompRel MkProj13Rel MkAWCRel) (\_ (MkTriCompRel MkProj13Rel MkAWCRel) -> MkAwCCToAc2wRel)) rUn rU13 rAwEx2))) (preFwd (triReidxSquare tp q123R awccAc2w qAc2ws p12ACWS (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkAwCCToAc2wRel) -> MkTriCompRel MkQExtRToAc2wsRel MkProj12Rel) (\_ (MkTriCompRel MkQExtRToAc2wsRel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkAwCCToAc2wRel)) rAwEx2 rQ123Ex2 rP12ExK rQ2Ex)))
                                                                                    toQAE2 = hpTrans hpQR (hpTrans hpQR (triMeetIntro tp mrQ2KEx toQK2 toQ2Ex) (preBwd (triReidxMeetEq tp qAc2ws mrKEx rQK2 rQ2Ex rQ2MKEx mrQ2KEx))) (hpTrans hpQR (trReidxMono tp qAc2ws rQ2MKEx rQE2 (k2UnToEv rP12ExK mrKEx)) (preFwd (triReidxSquare tp qAc2ws p13ACWS qAccS qAc2S (MkSetFunExtEq (\_ (MkTriCompRel MkQExtRToAc2wsRel MkProj13Rel) -> MkTriCompRel MkQExtRToAccSRel MkQAc2SRel) (\_ (MkTriCompRel MkQExtRToAccSRel MkQAc2SRel) -> MkTriCompRel MkQExtRToAc2wsRel MkProj13Rel)) rEv13' rQE2 rEv2 rQAE2)))
                                                                                    toQAE1 = hpTrans hpQR spM1 (hpTrans hpQR (triMeetR tp mrQK1) (preFwd (triReidxSquare tp qAc1ws p13ACWS qAccS qAc1S (MkSetFunExtEq (\_ (MkTriCompRel MkQExtRToAc1wsRel MkProj13Rel) -> MkTriCompRel MkQExtRToAccSRel MkQAc1SRel) (\_ (MkTriCompRel MkQExtRToAccSRel MkQAc1SRel) -> MkTriCompRel MkQExtRToAc1wsRel MkProj13Rel)) rEv13' rQE1 rEv1 rQAE1)))
                                                                                    toQImp = hpTrans hpQR spM1 (hpTrans hpQR (triMeetL tp mrQK1) (hpTrans hpQR (preBwd (triReidxCompExt tp qAc1ws p23ACWS qWs (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToWsRel -> MkTriCompRel MkQExtRToAc1wsRel MkProj23Rel) (\_ (MkTriCompRel MkQExtRToAc1wsRel MkProj23Rel) -> MkQExtRToWsRel)) rK23 rQK1 rQWsK)) (hpTrans hpQR (trReidxMono tp qWs rQWsK rQWsSgl (k2ToSglS rWSSgl)) (hpTrans hpQR (preBwd (triReidxCompExt tp qWs sndWS qS (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToSRel -> MkTriCompRel MkQExtRToWsRel MkSndRel) (\_ (MkTriCompRel MkQExtRToWsRel MkSndRel) -> MkQExtRToSRel)) rWSSgl rQWsSgl rQSSgl)) (hpTrans hpQR (preFwd (triReidxCompExt tp qAccS q4S qS (MkSetFunExtEq (\(MkQuadOk (MkPairOk _ _) _ _ _) MkQExtRToSRel -> MkTriCompRel MkQExtRToAccSRel MkQ4Rel) (\_ (MkTriCompRel MkQExtRToAccSRel MkQ4Rel) -> MkQExtRToSRel)) rQ4Sgl rQAccSgl rQSSgl)) (hpTrans hpQR (trReidxMono tp qAccS rQAccSgl rQAccImp (trForallAdjFwd tp q4S aSgl rQ4Sgl (hpRefl hpS (allOk @secSglS)))) (preFwd (triReidxImpEq tp qAccS irSgl rQAM rQAEq rQAccImp irQA))))))))
                                                                                    stepQ = hpTrans hpQR (triImpElim tp irQA toQImp (hpTrans hpQR (triMeetIntro tp mrQAE toQAE1 toQAE2) (preBwd (triReidxMeetEq tp qAccS mrEv12 rQAE1 rQAE2 rQAM mrQAE)))) (preFwd (triReidxSquare tp qAccS q23S q123R p23AwCC (MkSetFunExtEq (\_ (MkTriCompRel MkQExtRToAccSRel MkQ23Rel) -> MkTriCompRel MkQ123Rel MkProj23Rel) (\(MkQuadOk (MkPairOk _ _) _ _ _) (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkQExtRToAccSRel MkQ23Rel)) rEqC23 rQAEq rC23 rQC23))
                                                                                 in hpTrans hpAwCC toFrob (trExistsAdjBwd tp q123R eMQR rQC23 stepQ)
                , tmTotal = \rDPb eUn ->
                    let hpAWS = trFiber tp @(TriTriple a w (TPred prop (TriPair a c))) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c))))
                        hpWBS = trFiber tp @(TriTriple w b (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c))))
                        hpAWB3 = trFiber tp @(TriTriple a w b) @(TripleOk a w b okA okW okB)
                        hpAWBS = trFiber tp @(TriQuad a w b (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c))))
                        hpQC = trFiber tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC)
                        hpBS = trFiber tp @(TriPair b (TPred prop (TriPair a c))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))))
                        diagW = diagSetFun @w @okW
                        sndAW' = sndSetFun @a @w @okA @okW
                        fstWS = fstSetFun @w @(TPred prop (TriPair a c)) @okW @(AllOk (TPred prop (TriPair a c)))
                        fstAWC = fstSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
                        p12AWS = proj12SetFun @a @w @(TPred prop (TriPair a c)) @okA @okW @(AllOk (TPred prop (TriPair a c)))
                        p23AWS = proj23SetFun @a @w @(TPred prop (TriPair a c)) @okA @okW @(AllOk (TPred prop (TriPair a c)))
                        p12WBS = proj12SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
                        p23WBS = proj23SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
                        p13WBS = proj13SetFun @w @b @(TPred prop (TriPair a c)) @okW @okB @(AllOk (TPred prop (TriPair a c)))
                        p23ABS = proj23SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))
                        p12ABS = proj12SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))
                        p13ABS = proj13SetFun @a @b @(TPred prop (TriPair a c)) @okA @okB @(AllOk (TPred prop (TriPair a c)))
                        awbAw :: SetFun (TriTriple a w b) (TriPair a w) (TripleOk a w b okA okW okB) (PairOk a w okA okW) (AwbToAwRel a w b)
                        awbAw = MkSetFun (\(MkTripleOk oa ow _) -> MkSomeRelOut (MkPairOk oa ow) MkAwbToAwRel) (\_ MkAwbToAwRel MkAwbToAwRel -> Refl) (\(MkTripleOk oa ow _) MkAwbToAwRel -> MkPairOk oa ow)
                        p23AWB3 = proj23SetFun @a @w @b @okA @okW @okB
                        p13AWB3 = proj13SetFun @a @w @b @okA @okW @okB
                        q123 = q123SetFun @a @w @b @(TPred prop (TriPair a c)) @okA @okW @okB @(AllOk (TPred prop (TriPair a c)))
                        q124 = q124SetFun @a @w @b @(TPred prop (TriPair a c)) @okA @okW @okB @(AllOk (TPred prop (TriPair a c)))
                        q134 = q134SetFun @a @w @b @(TPred prop (TriPair a c)) @okA @okW @okB @(AllOk (TPred prop (TriPair a c)))
                        q234 = q234SetFun @a @w @b @(TPred prop (TriPair a c)) @okA @okW @okB @(AllOk (TPred prop (TriPair a c)))
                        qAs :: SetFun (TriQuad a w b (TPred prop (TriPair a c))) (TriPair a (TPred prop (TriPair a c))) (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) (AwbsToAsRel a w b (TPred prop (TriPair a c)))
                        qAs = MkSetFun (\(MkQuadOk oa _ _ os) -> MkSomeRelOut (MkPairOk oa os) MkAwbsToAsRel) (\_ MkAwbsToAsRel MkAwbsToAsRel -> Refl) (\(MkQuadOk oa _ _ os) MkAwbsToAsRel -> MkPairOk oa os)
                        qAw :: SetFun (TriQuad a w b (TPred prop (TriPair a c))) (TriPair a w) (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk a w okA okW) (Q12Rel a w b (TPred prop (TriPair a c)))
                        qAw = q12SetFun @a @w @b @(TPred prop (TriPair a c)) @okA @okW @okB @(AllOk (TPred prop (TriPair a c)))
                        qWs :: SetFun (TriQuad a w b (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (AwbsToWsRel a w b (TPred prop (TriPair a c)))
                        qWs = MkSetFun (\(MkQuadOk _ ow _ os) -> MkSomeRelOut (MkPairOk ow os) MkAwbsToWsRel) (\_ MkAwbsToWsRel MkAwbsToWsRel -> Refl) (\(MkQuadOk _ ow _ os) MkAwbsToWsRel -> MkPairOk ow os)
                        fstQC = fstSetFun @(TriQuad a w b (TPred prop (TriPair a c))) @c @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @okC
                        qcWs :: SetFun (TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) (TriPair w (TPred prop (TriPair a c))) (PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (TotQCToWsRel a w b (TPred prop (TriPair a c)) c)
                        qcWs = MkSetFun (\(MkPairOk (MkQuadOk _ ow _ os) _) -> MkSomeRelOut (MkPairOk ow os) MkTotQCToWsRel) (\_ MkTotQCToWsRel MkTotQCToWsRel -> Refl) (\(MkPairOk (MkQuadOk _ ow _ os) _) MkTotQCToWsRel -> MkPairOk ow os)
                        qcAcs :: SetFun (TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (TotQCToAcsRel a w b (TPred prop (TriPair a c)) c)
                        qcAcs = MkSetFun (\(MkPairOk (MkQuadOk oa _ _ os) oc) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc) os) MkTotQCToAcsRel) (\_ MkTotQCToAcsRel MkTotQCToAcsRel -> Refl) (\(MkPairOk (MkQuadOk oa _ _ os) oc) MkTotQCToAcsRel -> MkPairOk (MkPairOk oa oc) os)
                        qcAcws :: SetFun (TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (TotQCToAcwsRel a w b (TPred prop (TriPair a c)) c)
                        qcAcws = MkSetFun (\(MkPairOk (MkQuadOk oa ow _ os) oc) -> MkSomeRelOut (MkTripleOk (MkPairOk oa oc) ow os) MkTotQCToAcwsRel) (\_ MkTotQCToAcwsRel MkTotQCToAcwsRel -> Refl) (\(MkPairOk (MkQuadOk oa ow _ os) oc) MkTotQCToAcwsRel -> MkTripleOk (MkPairOk oa oc) ow os)
                        qcAwc :: SetFun (TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) (TriPair (TriPair a w) c) (PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (TotQCToAwcRel a w b (TPred prop (TriPair a c)) c)
                        qcAwc = MkSetFun (\(MkPairOk (MkQuadOk oa ow _ _) oc) -> MkSomeRelOut (MkPairOk (MkPairOk oa ow) oc) MkTotQCToAwcRel) (\_ MkTotQCToAwcRel MkTotQCToAwcRel -> Refl) (\(MkPairOk (MkQuadOk oa ow _ _) oc) MkTotQCToAwcRel -> MkPairOk (MkPairOk oa ow) oc)
                        pbS :: SetPullback (TriPair w (TPred prop (TriPair a c))) (TriPair a w) w (TriTriple a w (TPred prop (TriPair a c))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (PairOk a w okA okW) okW (TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) (FstRel w (TPred prop (TriPair a c))) (SndRel a w) (Proj23Rel a w (TPred prop (TriPair a c))) (Proj12Rel a w (TPred prop (TriPair a c)))
                        pbS = MkSetPullback fstWS sndAW' p23AWS p12AWS (\_ MkProj23Rel MkProj12Rel MkFstRel MkSndRel -> Refl) (\(MkPairOk ow os) (MkPairOk oa _) MkFstRel MkSndRel -> MkSomePbWitness (MkTripleOk oa ow os) MkProj23Rel MkProj12Rel)
                        pbB :: SetPullback (TriTriple w b (TPred prop (TriPair a c))) (TriTriple a w (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TriQuad a w b (TPred prop (TriPair a c))) (TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) (TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) (Proj13Rel w b (TPred prop (TriPair a c))) (Proj23Rel a w (TPred prop (TriPair a c))) (Q234Rel a w b (TPred prop (TriPair a c))) (Q124Rel a w b (TPred prop (TriPair a c)))
                        pbB = MkSetPullback p13WBS p23AWS q234 q124 (\_ MkQ234Rel MkQ124Rel MkProj13Rel MkProj23Rel -> Refl) (\(MkTripleOk ow ob os) (MkTripleOk oa _ _) MkProj13Rel MkProj23Rel -> MkSomePbWitness (MkQuadOk oa ow ob os) MkQ234Rel MkQ124Rel)
                        pbC :: SetPullback (TriPair (TriPair a c) (TPred prop (TriPair a c))) (TriQuad a w b (TPred prop (TriPair a c))) (TriPair a (TPred prop (TriPair a c))) (TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) (PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) (PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) (AcSFstRel a c (TPred prop (TriPair a c))) (AwbsToAsRel a w b (TPred prop (TriPair a c))) (TotQCToAcsRel a w b (TPred prop (TriPair a c)) c) (FstRel (TriQuad a w b (TPred prop (TriPair a c))) c)
                        pbC = MkSetPullback acSFst qAs qcAcs fstQC (\_ MkTotQCToAcsRel MkFstRel MkAcSFstRel MkAwbsToAsRel -> Refl) (\(MkPairOk (MkPairOk _ oc) _) oq MkAcSFstRel MkAwbsToAsRel -> MkSomePbWitness (MkPairOk oq oc) MkTotQCToAcsRel MkFstRel)
                     in case (trReidxTot tp @w @(TriPair w w) @okW @(PairOk w w okW okW) @(DiagRel w) @eqW diagW, trExistsTot tp @(TriPair w (TPred prop (TriPair a c))) @w @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @okW @(FstRel w (TPred prop (TriPair a c))) @relK2 fstWS, trReidxTot tp @(TriPair a w) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk a w okA okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagRel (TriPair a w)) @eAW2 diagAW, trReidxTot tp @(TriTriple a w (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel a w (TPred prop (TriPair a c))) @relK2 p23AWS, trReidxTot tp @(TriTriple a w (TPred prop (TriPair a c))) @(TriPair a w) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(PairOk a w okA okW) @(Proj12Rel a w (TPred prop (TriPair a c))) @_ p12AWS, trReidxTot tp @(TriTriple a w (TPred prop (TriPair a c))) @(TriPair a w) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(PairOk a w okA okW) @(Proj12Rel a w (TPred prop (TriPair a c))) @_ p12AWS) of
                            (MkSomeTriposPred @dW rDW, MkSomeTriposPred @exK2 eExK2, MkSomeTriposPred rDiagEW, MkSomeTriposPred @awsK2 rAWSK2, MkSomeTriposPred @awsDPb rAWSDPb, MkSomeTriposPred @awsExUn rAWSExUn) ->
                                case (trReidxTot tp @(TriPair a w) @w @(PairOk a w okA okW) @okW @(SndRel a w) @dW sndAW', trReidxTot tp @(TriPair a w) @w @(PairOk a w okA okW) @okW @(SndRel a w) @exK2 sndAW', trExistsTot tp @(TriTriple a w (TPred prop (TriPair a c))) @(TriPair a w) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(PairOk a w okA okW) @(Proj12Rel a w (TPred prop (TriPair a c))) @awsK2 p12AWS, hpMeet hpAWS (allOk @awsDPb) (allOk @awsK2)) of
                                    (MkSomeTriposPred rSndDW, MkSomeTriposPred rSndExK2, MkSomeTriposPred @exP23K2 eP23K2, MkSomeMeet @mDK _ mrDK _) ->
                                        case (hpMeet hpAW (allOk @_) (allOk @exP23K2), trExistsTot tp @(TriTriple a w (TPred prop (TriPair a c))) @(TriPair a w) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(PairOk a w okA okW) @(Proj12Rel a w (TPred prop (TriPair a c))) @mDK p12AWS, trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair w b) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk w b okW okB) @(Proj12Rel w b (TPred prop (TriPair a c))) @relQ p12WBS, trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w b (TPred prop (TriPair a c))) @isSec p23WBS) of
                                            (MkSomeMeet _ mrDExK _, MkSomeTriposPred eMDK, MkSomeTriposPred @q12 rQ12, MkSomeTriposPred @sec23 rSec23) ->
                                                case hpMeet hpWBS (allOk @q12) (allOk @sec23) of
                                                    MkSomeMeet @mQSec _ mrQSec _ ->
                                                        case trExistsTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj13Rel w b (TPred prop (TriPair a c))) @mQSec p13WBS of
                                                            MkSomeTriposPred @exQSec eQSec ->
                                                                case (trReidxTot tp @(TriTriple a w (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel a w (TPred prop (TriPair a c))) @exQSec p23AWS, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(Q234Rel a w b (TPred prop (TriPair a c))) @mQSec q234, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel a w b (TPred prop (TriPair a c))) @mDK q124, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel a w b (TPred prop (TriPair a c))) @awsExUn q124) of
                                                                    (MkSomeTriposPred rP23ExQS, MkSomeTriposPred @qMQS rQMQS, MkSomeTriposPred @qMDK rQMDK, MkSomeTriposPred @qExUn rQExUn) ->
                                                                        case (trExistsTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel a w b (TPred prop (TriPair a c))) @qMQS q124, hpMeet hpAWBS (allOk @qMDK) (allOk @qMQS)) of
                                                                            (MkSomeTriposPred @exQMQS eQMQS, MkSomeMeet @mQB _ mrQB _) ->
                                                                                case (hpMeet hpAWS (allOk @mDK) (allOk @exQMQS), trExistsTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel a w b (TPred prop (TriPair a c))) @mQB q124, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel a w b (TPred prop (TriPair a c))) @awsDPb q124, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w (TPred prop (TriPair a c)) okA okW (AllOk (TPred prop (TriPair a c)))) @(Q124Rel a w b (TPred prop (TriPair a c))) @awsK2 q124, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(Q234Rel a w b (TPred prop (TriPair a c))) @q12 q234, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(Q234Rel a w b (TPred prop (TriPair a c))) @sec23 q234) of
                                                                                    (MkSomeMeet _ mrDKExB _, MkSomeTriposPred eMQB, MkSomeTriposPred @qDPb rQDPb, MkSomeTriposPred @qK2 rQK2, MkSomeTriposPred @qq12 rQQ12, MkSomeTriposPred @qSec rQSec) ->
                                                                                        case (hpMeet hpAWBS (allOk @qDPb) (allOk @qK2), hpMeet hpAWBS (allOk @qq12) (allOk @qSec), trReidxTot tp @(TriTriple a w b) @(TriPair a w) @(TripleOk a w b okA okW okB) @(PairOk a w okA okW) @(AwbToAwRel a w b) @_ awbAw, trReidxTot tp @(TriTriple a w b) @(TriPair w b) @(TripleOk a w b okA okW okB) @(PairOk w b okW okB) @(Proj23Rel a w b) @relQ p23AWB3, trReidxTot tp @(TriTriple a w b) @(TriPair a b) @(TripleOk a w b okA okW okB) @(PairOk a b okA okB) @(Proj13Rel a w b) @relF p13AWB3, trReidxTot tp @(TriTriple w b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel w b (TPred prop (TriPair a c))) @secTot p23WBS, trReidxTot tp @(TriTriple a b (TPred prop (TriPair a c))) @(TriPair b (TPred prop (TriPair a c))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel a b (TPred prop (TriPair a c))) @secTot p23ABS) of
                                                                                            (MkSomeMeet _ mrQDK _, MkSomeMeet _ mrQQS _, MkSomeTriposPred @d12 rD12, MkSomeTriposPred @q23' rQ23', MkSomeTriposPred @f13' rF13', MkSomeTriposPred @wbsTot rWBSTot, MkSomeTriposPred @absTot rABSTot) ->
                                                                                                case (hpMeet hpAWB3 (allOk @d12) (allOk @q23'), trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w b) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w b okA okW okB) @(Q123Rel a w b (TPred prop (TriPair a c))) @d12 q123, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w b) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w b okA okW okB) @(Q123Rel a w b (TPred prop (TriPair a c))) @q23' q123, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w b) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w b okA okW okB) @(Q123Rel a w b (TPred prop (TriPair a c))) @f13' q123, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple w b (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c)))) @(Q234Rel a w b (TPred prop (TriPair a c))) @wbsTot q234, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a b (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(Q134Rel a w b (TPred prop (TriPair a c))) @absTot q134, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a b (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(Q134Rel a w b (TPred prop (TriPair a c))) @totImp q134, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a b (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(Q134Rel a w b (TPred prop (TriPair a c))) @f12 q134, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a b (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a b (TPred prop (TriPair a c)) okA okB (AllOk (TPred prop (TriPair a c)))) @(Q134Rel a w b (TPred prop (TriPair a c))) @ex13 q134) of
                                                                                                    (MkSomeMeet @mDQ _ mrDQ _, MkSomeTriposPred @qd12 rQD12, MkSomeTriposPred @qq23 rQQ23, MkSomeTriposPred rQF13, MkSomeTriposPred rQWbsTot, MkSomeTriposPred rQAbsTot, MkSomeTriposPred rQTotImp, MkSomeTriposPred @qF12 rQF12, MkSomeTriposPred @qEx13 rQEx13) ->
                                                                                                        case (hpMeet hpAWBS (allOk @qd12) (allOk @qq23), hpImp hpAWBS (allOk @qF12) (allOk @qEx13), trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriTriple a w b) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(TripleOk a w b okA okW okB) @(Q123Rel a w b (TPred prop (TriPair a c))) @mDQ q123, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriPair a (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk a (TPred prop (TriPair a c)) okA (AllOk (TPred prop (TriPair a c)))) @(AwbsToAsRel a w b (TPred prop (TriPair a c))) @exC qAs, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriPair (TriPair a c) (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) @(TotQCToAcsRel a w b (TPred prop (TriPair a c)) c) @evTr qcAcs, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriQuad a w b (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(FstRel (TriQuad a w b (TPred prop (TriPair a c))) c) @qK2 fstQC, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriQuad a w b (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(FstRel (TriQuad a w b (TPred prop (TriPair a c))) c) @qExUn fstQC) of
                                                                                                            (MkSomeMeet _ mrQDQ _, MkSomeImp _ irQTot, MkSomeTriposPred rQMDQ, MkSomeTriposPred rQAsExC, MkSomeTriposPred @qcEv rQCEv, MkSomeTriposPred @qcK2 rQCK2, MkSomeTriposPred rQCExUn) ->
                                                                                                                case (trExistsTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriQuad a w b (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(FstRel (TriQuad a w b (TPred prop (TriPair a c))) c) @qcEv fstQC, hpMeet hpQC (allOk @qcK2) (allOk @qcEv)) of
                                                                                                                    (MkSomeTriposPred @exQCEv eQCEv, MkSomeMeet @mQC _ mrQC _) ->
                                                                                                                        case (hpMeet hpAWBS (allOk @qK2) (allOk @exQCEv), trExistsTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriQuad a w b (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(FstRel (TriQuad a w b (TPred prop (TriPair a c))) c) @mQC fstQC, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(TotQCToAcwsRel a w b (TPred prop (TriPair a c)) c) @k23 qcAcws, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(TotQCToAcwsRel a w b (TPred prop (TriPair a c)) c) @ev13' qcAcws, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(TotQCToAcwsRel a w b (TPred prop (TriPair a c)) c) @mKEv qcAcws, trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) @exKEv p12ACWS, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair a w) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk a w okA okW) @(FstRel (TriPair a w) c) @_ fstAWC, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriPair (TriPair a w) c) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(TotQCToAwcRel a w b (TPred prop (TriPair a c)) c) @relUn qcAwc) of
                                                                                                                            (MkSomeMeet _ mrQKExC _, MkSomeTriposPred eMQC, MkSomeTriposPred @qck rQCK, MkSomeTriposPred @qce rQCE, MkSomeTriposPred rQCM, MkSomeTriposPred @p12ExK rP12ExK, MkSomeTriposPred @fstExUn rFstExUn, MkSomeTriposPred rQCAwcUn) ->
                                                                                                                                case (hpMeet hpQC (allOk @qck) (allOk @qce), trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(TotQCToAcwsRel a w b (TPred prop (TriPair a c)) c) @p12ExK qcAcws, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriPair (TriPair a w) c) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(TotQCToAwcRel a w b (TPred prop (TriPair a c)) c) @fstExUn qcAwc, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(AwbsToWsRel a w b (TPred prop (TriPair a c))) @relK2 qWs, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriPair w (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(TotQCToWsRel a w b (TPred prop (TriPair a c)) c) @relK2 qcWs, trReidxTot tp @(TriQuad a w b (TPred prop (TriPair a c))) @(TriPair a w) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(PairOk a w okA okW) @(Q12Rel a w b (TPred prop (TriPair a c))) @_ qAw) of
                                                                                                                                    (MkSomeMeet _ mrQCK _, MkSomeTriposPred rQCExK, MkSomeTriposPred rQCFstExUn, MkSomeTriposPred @qWsK rQWsK, MkSomeTriposPred rQCWsK, MkSomeTriposPred @qAwEx rQAwEx) ->
                                                                                                                                        case (trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriQuad a w b (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(FstRel (TriQuad a w b (TPred prop (TriPair a c))) c) @qWsK fstQC, trReidxTot tp @(TriPair (TriQuad a w b (TPred prop (TriPair a c))) c) @(TriQuad a w b (TPred prop (TriPair a c))) @(PairOk (TriQuad a w b (TPred prop (TriPair a c))) c (QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) okC) @(QuadOk a w b (TPred prop (TriPair a c)) okA okW okB (AllOk (TPred prop (TriPair a c)))) @(FstRel (TriQuad a w b (TPred prop (TriPair a c))) c) @qAwEx fstQC) of
                                                                                                                                            (MkSomeTriposPred rQCFstWsK, MkSomeTriposPred rQCFstAwEx) ->
                                                                                                                                                let toExS = hpTrans hpAW (trReidxMono tp diagAW rDPb rDiagEW (hpTrans hpAW2 (triMeetL tp mrPb) (triMeetR tp mrAW))) (hpTrans hpAW (preFwd (triReidxSquare tp diagAW ppSndAW sndAW' diagW (MkSetFunExtEq (\_ (MkTriCompRel MkDiagRel MkPPSndRel) -> MkTriCompRel MkSndRel MkDiagRel) (\_ (MkTriCompRel MkSndRel MkDiagRel) -> MkTriCompRel MkDiagRel MkPPSndRel)) rEW_AW rDiagEW rDW rSndDW)) (hpTrans hpAW (trReidxMono tp sndAW' rSndDW rSndExK2 (tmTotal morK2 rDW eExK2)) (preBwd (trBCExists tp pbS rAWSK2 eP23K2 eExK2 rSndExK2))))
                                                                                                                                                    toFrobS = hpTrans hpAW (triMeetIntro tp mrDExK (hpRefl hpAW (allOk @_)) toExS) (preBwd (triposFrobenius tp p12AWS rAWSDPb (hpMeetSpec hpAWS mrDK) eMDK eP23K2 (hpMeetSpec hpAW mrDExK)))
                                                                                                                                                    toExB = hpTrans hpAWS (triMeetR tp mrDK) (hpTrans hpAWS (trReidxMono tp p23AWS rAWSK2 rP23ExQS (triPiK2ToQSec tp morF morP prodAC powSp prodBP fstSp sndSp secSp subSp spProj slK spK2 rQ12 rSec23 mrQSec eQSec)) (preBwd (trBCExists tp pbB rQMQS eQMQS eQSec rP23ExQS)))
                                                                                                                                                    toFrobB = hpTrans hpAWS (triMeetIntro tp mrDKExB (hpRefl hpAWS (allOk @mDK)) toExB) (preBwd (triposFrobenius tp q124 rQMDK (hpMeetSpec hpAWBS mrQB) eMQB eQMQS (hpMeetSpec hpAWS mrDKExB)))
                                                                                                                                                    spQDK = hpTrans hpAWBS (triMeetL tp mrQB) (preFwd (triReidxMeetEq tp q124 mrDK rQDPb rQK2 rQMDK mrQDK))
                                                                                                                                                    spQQS = hpTrans hpAWBS (triMeetR tp mrQB) (preFwd (triReidxMeetEq tp q234 mrQSec rQQ12 rQSec rQMQS mrQQS))
                                                                                                                                                    toQD12 = hpTrans hpAWBS spQDK (hpTrans hpAWBS (triMeetL tp mrQDK) (preFwd (triReidxSquare tp q124 p12AWS q123 awbAw (MkSetFunExtEq (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkAwbToAwRel) (\_ (MkTriCompRel MkQ123Rel MkAwbToAwRel) -> MkTriCompRel MkQ124Rel MkProj12Rel)) rAWSDPb rQDPb rD12 rQD12)))
                                                                                                                                                    toQQ23 = hpTrans hpAWBS spQQS (hpTrans hpAWBS (triMeetL tp mrQQS) (preFwd (triReidxSquare tp q234 p12WBS q123 p23AWB3 (MkSetFunExtEq (\_ (MkTriCompRel MkQ234Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj23Rel) (\_ (MkTriCompRel MkQ123Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj12Rel)) rQ12 rQQ12 rQ23' rQQ23)))
                                                                                                                                                    toQF12 = hpTrans hpAWBS (hpTrans hpAWBS (triMeetIntro tp mrQDQ toQD12 toQQ23) (preBwd (triReidxMeetEq tp q123 mrDQ rQD12 rQQ23 rQMDQ mrQDQ))) (hpTrans hpAWBS (trReidxMono tp q123 rQMDQ rQF13 (triPbDiagQToF tp morF morQ prodAW fstAW sndAW spFFst spQSnd eqSp rDPb rD12 rQ23' mrDQ rF13')) (preFwd (triReidxSquare tp q123 p13AWB3 q134 p12ABS (MkSetFunExtEq (\_ (MkTriCompRel MkQ123Rel MkProj13Rel) -> MkTriCompRel MkQ134Rel MkProj12Rel) (\_ (MkTriCompRel MkQ134Rel MkProj12Rel) -> MkTriCompRel MkQ123Rel MkProj13Rel)) rF13' rQF13 rF12 rQF12)))
                                                                                                                                                    toQTotImp = hpTrans hpAWBS spQQS (hpTrans hpAWBS (triMeetR tp mrQQS) (hpTrans hpAWBS (trReidxMono tp q234 rQSec rQWbsTot (trReidxMono tp p23WBS rSec23 rWBSTot (triMeetR tp mrIsSec))) (hpTrans hpAWBS (preFwd (triReidxSquare tp q234 p23WBS q134 p23ABS (MkSetFunExtEq (\_ (MkTriCompRel MkQ234Rel MkProj23Rel) -> MkTriCompRel MkQ134Rel MkProj23Rel) (\_ (MkTriCompRel MkQ134Rel MkProj23Rel) -> MkTriCompRel MkQ234Rel MkProj23Rel)) rWBSTot rQWbsTot rABSTot rQAbsTot)) (hpTrans hpAWBS (trReidxMono tp q134 rQAbsTot rQTotImp (trForallAdjFwd tp p23ABS aTot rABSTot (hpRefl hpBS (allOk @secTot)))) (preFwd (triReidxImpEq tp q134 irTot rQF12 rQEx13 rQTotImp irQTot))))))
                                                                                                                                                    toExC = hpTrans hpAWBS (triImpElim tp irQTot toQTotImp toQF12) (hpTrans hpAWBS (preBwd (triReidxCompExt tp q134 p13ABS qAs (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkAwbsToAsRel -> MkTriCompRel MkQ134Rel MkProj13Rel) (\_ (MkTriCompRel MkQ134Rel MkProj13Rel) -> MkAwbsToAsRel)) rEx13 rQEx13 rQAsExC)) (preBwd (trBCExists tp pbC rQCEv eQCEv eExC rQAsExC)))
                                                                                                                                                    toFrobC = hpTrans hpAWBS (triMeetIntro tp mrQKExC (hpTrans hpAWBS spQDK (triMeetR tp mrQDK)) toExC) (preBwd (triposFrobenius tp fstQC rQCK2 (hpMeetSpec hpQC mrQC) eMQC eQCEv (hpMeetSpec hpAWBS mrQKExC)))
                                                                                                                                                    toQCK = hpTrans hpQC (triMeetL tp mrQC) (hpTrans hpQC (trReidxMono tp fstQC rQCK2 rQCFstWsK (preBwd (triReidxCompExt tp q124 p23AWS qWs (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkAwbsToWsRel -> MkTriCompRel MkQ124Rel MkProj23Rel) (\_ (MkTriCompRel MkQ124Rel MkProj23Rel) -> MkAwbsToWsRel)) rAWSK2 rQK2 rQWsK))) (hpTrans hpQC (preBwd (triReidxCompExt tp fstQC qWs qcWs (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkTotQCToWsRel -> MkTriCompRel MkFstRel MkAwbsToWsRel) (\_ (MkTriCompRel MkFstRel MkAwbsToWsRel) -> MkTotQCToWsRel)) rQWsK rQCFstWsK rQCWsK)) (preFwd (triReidxCompExt tp qcAcws p23ACWS qcWs (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkTotQCToWsRel -> MkTriCompRel MkTotQCToAcwsRel MkProj23Rel) (\_ (MkTriCompRel MkTotQCToAcwsRel MkProj23Rel) -> MkTotQCToWsRel)) rK23 rQCK rQCWsK))))
                                                                                                                                                    toQCE = hpTrans hpQC (triMeetR tp mrQC) (preFwd (triReidxCompExt tp qcAcws p13ACWS qcAcs (MkSetFunExtEq (\(MkPairOk (MkQuadOk _ _ _ _) _) MkTotQCToAcsRel -> MkTriCompRel MkTotQCToAcwsRel MkProj13Rel) (\_ (MkTriCompRel MkTotQCToAcwsRel MkProj13Rel) -> MkTotQCToAcsRel)) rEv13' rQCE rQCEv))
                                                                                                                                                    stepQC = hpTrans hpQC (hpTrans hpQC (triMeetIntro tp mrQCK toQCK toQCE) (preBwd (triReidxMeetEq tp qcAcws mrKEv rQCK rQCE rQCM mrQCK))) (hpTrans hpQC (trReidxMono tp qcAcws rQCM rQCExK (trExistsAdjFwd tp p12ACWS eKEv rP12ExK (hpRefl hpACW (allOk @exKEv)))) (hpTrans hpQC (preFwd (triReidxSquare tp qcAcws p12ACWS qcAwc awc (MkSetFunExtEq (\_ (MkTriCompRel MkTotQCToAcwsRel MkProj12Rel) -> MkTriCompRel MkTotQCToAwcRel MkAWCRel) (\_ (MkTriCompRel MkTotQCToAwcRel MkAWCRel) -> MkTriCompRel MkTotQCToAcwsRel MkProj12Rel)) rP12ExK rQCExK rUn rQCAwcUn)) (hpTrans hpQC (trReidxMono tp qcAwc rQCAwcUn rQCFstExUn (trExistsAdjFwd tp fstAWC eUn rFstExUn (hpRefl hpAW (allOk @_)))) (hpTrans hpQC (preFwd (triReidxSquare tp qcAwc fstAWC fstQC qAw (MkSetFunExtEq (\_ (MkTriCompRel MkTotQCToAwcRel MkFstRel) -> MkTriCompRel MkFstRel MkQ12Rel) (\_ (MkTriCompRel MkFstRel MkQ12Rel) -> MkTriCompRel MkTotQCToAwcRel MkFstRel)) rFstExUn rQCFstExUn rQAwEx rQCFstAwEx)) (trReidxMono tp fstQC rQCFstAwEx rQCExUn (preFwd (triReidxCompExt tp q124 p12AWS qAw (MkSetFunExtEq (\(MkQuadOk _ _ _ _) MkQ12Rel -> MkTriCompRel MkQ124Rel MkProj12Rel) (\_ (MkTriCompRel MkQ124Rel MkProj12Rel) -> MkQ12Rel)) rAWSExUn rQExUn rQAwEx)))))))
                                                                                                                                                    stepB = hpTrans hpAWBS toFrobC (trExistsAdjBwd tp fstQC eMQC rQCExUn stepQC)
                                                                                                                                                    stepS = hpTrans hpAWS toFrobB (trExistsAdjBwd tp q124 eMQB rQExUn stepB)
                                                                                                                                                 in hpTrans hpAW toFrobS (trExistsAdjBwd tp p12AWS eMDK rAWSExUn stepS)
                }
     in MkTriSliceMor
            { tsmMor = morUn
            , tsmComm = \spPUn@(MkTriCompSpec rU12 rP23 mrPU ePU) ->
                let morPUn = compTriMor tp morP morUn spPUn
                    hpT = trFiber tp @(TriTriple (TriPair a w) c a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA)
                    hpCAA = trFiber tp @(TriTriple c a a) @(TripleOk c a a okC okA okA)
                    hpAWA = trFiber tp @(TriPair (TriPair a w) a) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA)
                    p12T = proj12SetFun @(TriPair a w) @c @a @(PairOk a w okA okW) @okC @okA
                    p23T = proj23SetFun @(TriPair a w) @c @a @(PairOk a w okA okW) @okC @okA
                    p13T = proj13SetFun @(TriPair a w) @c @a @(PairOk a w okA okW) @okC @okA
                    p12C = proj12SetFun @c @a @a @okC @okA @okA
                    p13C = proj13SetFun @c @a @a @okC @okA @okA
                    p23C = proj23SetFun @c @a @a @okC @okA @okA
                    dfAWA = diagFstSetFun @(TriPair a w) @a @(PairOk a w okA okW) @okA
                    fstAWA = fstSetFun @(TriPair a w) @a @(PairOk a w okA okW) @okA
                    pFstX = pFstXSetFun @a @w @okA @okW
                    toCaa :: SetFun (TriTriple (TriPair a w) c a) (TriTriple c a a) (TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) (TripleOk c a a okC okA okA) (AwCAToCaaRel a w c)
                    toCaa = MkSetFun (\(MkTripleOk (MkPairOk oa _) oc oa') -> MkSomeRelOut (MkTripleOk oc oa oa') MkAwCAToCaaRel) (\_ MkAwCAToCaaRel MkAwCAToCaaRel -> Refl) (\(MkTripleOk (MkPairOk oa _) oc oa') MkAwCAToCaaRel -> MkTripleOk oc oa oa')
                    toAcw :: SetFun (TriTriple (TriPair a w) c a) (TriPair (TriPair a c) w) (TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AwCAToAcwRel a w c)
                    toAcw = MkSetFun (\(MkTripleOk (MkPairOk oa ow) oc _) -> MkSomeRelOut (MkPairOk (MkPairOk oa oc) ow) MkAwCAToAcwRel) (\_ MkAwCAToAcwRel MkAwCAToAcwRel -> Refl) (\(MkTripleOk (MkPairOk oa ow) oc _) MkAwCAToAcwRel -> MkPairOk (MkPairOk oa oc) ow)
                 in triMorEqFromLeft tp morPUn p1M $
                        case (trReidxTot tp @(TriPair a w) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk a w okA okW) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagRel (TriPair a w)) @eqPb diagAW, trReidxTot tp @(TriPair (TriPair a w) a) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) a) @eqPb dfAWA, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) c a) @p1 p13T) of
                            (MkSomeTriposPred @dPb rDPb, MkSomeTriposPred @dfPb rDfPb, MkSomeTriposPred rP13P1) ->
                                case (hpMeet hpAWA (allOk @dfPb) (allOk @fxW), trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair a w) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk a w okA okW) @(AcwToAwRel a c w) @dPb acwAw, trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair c a) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk c a okC okA) @(AcwToCaRel a c w) @relP acwCa, trReidxTot tp @(TriPair (TriPair a w) a) @(TriPair a w) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(PairOk a w okA okW) @(FstRel (TriPair a w) a) @dPb fstAWA) of
                                    (MkSomeMeet @mDA _ mrDA _, MkSomeTriposPred @acwDPb rAcwDPb, MkSomeTriposPred @acwP rAcwP, MkSomeTriposPred @fstDPb rFstDPb) ->
                                        case (hpMeet hpACW (allOk @acwDPb) (allOk @acwP), trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwCAToAcwRel a w c) @exKEv toAcw, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwCAToAcwRel a w c) @acwDPb toAcw, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwCAToAcwRel a w c) @acwP toAcw, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) c a) @fstDPb p13T, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) c a) @dfPb p13T, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) c a) @fxW p13T, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a w) a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a w) a (PairOk a w okA okW) okA) @(Proj13Rel (TriPair a w) c a) @mDA p13T) of
                                            (MkSomeMeet @mFib _ mrFib _, MkSomeTriposPred rTEx, MkSomeTriposPred @tAcwD rTAcwD, MkSomeTriposPred @tAcwP rTAcwP, MkSomeTriposPred rTFstDPb, MkSomeTriposPred @tDfPb rTDfPb, MkSomeTriposPred @tFx rTFx, MkSomeTriposPred rTMDA) ->
                                                case (hpMeet hpT (allOk @tAcwD) (allOk @tAcwP), hpMeet hpT (allOk @tDfPb) (allOk @tFx), trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AwCAToAcwRel a w c) @mFib toAcw, trReidxTot tp @(TriTriple c a a) @(TriPair c a) @(TripleOk c a a okC okA okA) @(PairOk c a okC okA) @(Proj12Rel c a a) @relP p12C, trReidxTot tp @(TriTriple c a a) @(TriPair c a) @(TripleOk c a a okC okA okA) @(PairOk c a okC okA) @(Proj13Rel c a a) @relP p13C, trReidxTot tp @(TriTriple c a a) @(TriPair a a) @(TripleOk c a a okC okA okA) @(PairOk a a okA okA) @(Proj23Rel c a a) @eqA p23C) of
                                                    (MkSomeMeet _ mrTAcw _, MkSomeMeet _ mrTDA _, MkSomeTriposPred rTFib, MkSomeTriposPred @c12 rC12, MkSomeTriposPred @c13 rC13, MkSomeTriposPred @c23 rC23) ->
                                                        case hpMeet hpCAA (allOk @c12) (allOk @c13) of
                                                            MkSomeMeet @mCAA _ mrCAA _ ->
                                                                case (trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriTriple c a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(TripleOk c a a okC okA okA) @(AwCAToCaaRel a w c) @c12 toCaa, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriTriple c a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(TripleOk c a a okC okA okA) @(AwCAToCaaRel a w c) @c13 toCaa, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriTriple c a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(TripleOk c a a okC okA okA) @(AwCAToCaaRel a w c) @c23 toCaa, trReidxTot tp @(TriTriple (TriPair a w) c a) @(TriTriple c a a) @(TripleOk (TriPair a w) c a (PairOk a w okA okW) okC okA) @(TripleOk c a a okC okA okA) @(AwCAToCaaRel a w c) @mCAA toCaa) of
                                                                    (MkSomeTriposPred @tc12 rTC12, MkSomeTriposPred @tc13 rTC13, MkSomeTriposPred rTC23, MkSomeTriposPred rTMCAA) ->
                                                                        case hpMeet hpT (allOk @tc12) (allOk @tc13) of
                                                                            MkSomeMeet _ mrTC _ ->
                                                                                let spFib = hpTrans hpT (triMeetL tp mrPU) (hpTrans hpT (preBwd (triReidxCompExt tp p12T awc toAcw (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkAwCAToAcwRel -> MkTriCompRel MkProj12Rel MkAWCRel) (\_ (MkTriCompRel MkProj12Rel MkAWCRel) -> MkAwCAToAcwRel)) rUn rU12 rTEx)) (hpTrans hpT (trReidxMono tp toAcw rTEx rTFib (triPiK2EvToFib tp morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp prodAC powSp prodBP fstSp sndSp secSp subSp spProj slK spK2 rK23 rEv13' mrKEv eKEv rDPb rAcwDPb rAcwP mrFib)) (preFwd (triReidxMeetEq tp toAcw mrFib rTAcwD rTAcwP rTFib mrTAcw))))
                                                                                    toTDfPb = hpTrans hpT spFib (hpTrans hpT (triMeetL tp mrTAcw) (hpTrans hpT (preFwd (triReidxSquare tp toAcw acwAw p13T fstAWA (MkSetFunExtEq (\_ (MkTriCompRel MkAwCAToAcwRel MkAcwToAwRel) -> MkTriCompRel MkProj13Rel MkFstRel) (\(MkTripleOk (MkPairOk _ _) _ _) (MkTriCompRel MkProj13Rel MkFstRel) -> MkTriCompRel MkAwCAToAcwRel MkAcwToAwRel)) rAcwDPb rTAcwD rFstDPb rTFstDPb)) (trReidxMono tp p13T rTFstDPb rTDfPb (preBwd (triReidxCompExt tp fstAWA diagAW dfAWA (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagFstRel -> MkTriCompRel MkFstRel MkDiagRel) (\_ (MkTriCompRel MkFstRel MkDiagRel) -> MkDiagFstRel)) rDPb rFstDPb rDfPb)))))
                                                                                    toTC12 = hpTrans hpT spFib (hpTrans hpT (triMeetR tp mrTAcw) (preFwd (triReidxSquare tp toAcw acwCa toCaa p12C (MkSetFunExtEq (\_ (MkTriCompRel MkAwCAToAcwRel MkAcwToCaRel) -> MkTriCompRel MkAwCAToCaaRel MkProj12Rel) (\_ (MkTriCompRel MkAwCAToCaaRel MkProj12Rel) -> MkTriCompRel MkAwCAToAcwRel MkAcwToCaRel)) rAcwP rTAcwP rC12 rTC12)))
                                                                                    toTC13 = hpTrans hpT (triMeetR tp mrPU) (preFwd (triReidxCompExt tp toCaa p13C p23T (MkSetFunExtEq (\(MkTripleOk (MkPairOk _ _) _ _) MkProj23Rel -> MkTriCompRel MkAwCAToCaaRel MkProj13Rel) (\_ (MkTriCompRel MkAwCAToCaaRel MkProj13Rel) -> MkProj23Rel)) rC13 rTC13 rP23))
                                                                                    toTFx = hpTrans hpT (hpTrans hpT (triMeetIntro tp mrTC toTC12 toTC13) (preBwd (triReidxMeetEq tp toCaa mrCAA rTC12 rTC13 rTMCAA mrTC))) (hpTrans hpT (trReidxMono tp toCaa rTMCAA rTC23 (tmSingleVal morP rC12 rC13 rC23 mrCAA)) (preFwd (triReidxSquare tp toCaa p23C p13T pFstX (MkSetFunExtEq (\_ (MkTriCompRel MkAwCAToCaaRel MkProj23Rel) -> MkTriCompRel MkProj13Rel MkPFstXRel) (\_ (MkTriCompRel MkProj13Rel MkPFstXRel) -> MkTriCompRel MkAwCAToCaaRel MkProj23Rel)) rC23 rTC23 (case fstAW of MkTriFstSpec rFx _ _ -> rFx) rTFx)))
                                                                                    stepT = hpTrans hpT (hpTrans hpT (triMeetIntro tp mrTDA toTDfPb toTFx) (preBwd (triReidxMeetEq tp p13T mrDA rTDfPb rTFx rTMDA mrTDA))) (trReidxMono tp p13T rTMDA rP13P1 (triPbDPbEqAToP1 tp prodAW fstAW eqSp spP1 rDfPb mrDA))
                                                                                 in trExistsAdjBwd tp p13T ePU rP13P1 stepT
            }

{- | Equivalent slice arrow graphs give equivalent backward transpose graphs.
Both transposes in 'triPullPiBwd' use the same second projection and
evaluation predicate. Their composition and predicate specifications
determine the two result graphs.
-}
triPullPiBwdCong ::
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
        {b :: Type}
        {c :: Type}
        {w :: Type}
        {okA :: a -> Type}
        {okB :: b -> Type}
        {okC :: c -> Type}
        {okW :: w -> Type}
        {ev13' :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {sndBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {relK :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {relK' :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {k212 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k223 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k2m :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {relK2 :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {k23 :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {mKEv :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {exKEv :: TPred prop (TriPair (TriPair a c) w)}
        {relUn :: TPred prop (TriPair (TriPair a w) c)}
        {k212' :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k223' :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k2m' :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {relK2' :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {k23' :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {mKEv' :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {exKEv' :: TPred prop (TriPair (TriPair a c) w)}
        {relUn' :: TPred prop (TriPair (TriPair a w) c)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriCompSpec prop meetR reidxR exR w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) relK sndBP k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) relK2 k23 ->
    meetR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) k23 ev13' mKEv ->
    exR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) w) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) mKEv exKEv ->
    reidxR (TriPair (TriPair a w) c) (TriPair (TriPair a c) w) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AWCRel a w c) exKEv relUn ->
    TriCompSpec prop meetR reidxR exR w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) relK' sndBP k212' k223' k2m' relK2' ->
    reidxR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) relK2' k23' ->
    meetR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) k23' ev13' mKEv' ->
    exR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) w) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) mKEv' exKEv' ->
    reidxR (TriPair (TriPair a w) c) (TriPair (TriPair a c) w) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AWCRel a w c) exKEv' relUn' ->
    TriMorEq prop ent w okW (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) relK relK' ->
    TriMorEq prop ent (TriPair a w) (PairOk a w okA okW) c okC relUn relUn'
triPullPiBwdCong tp spK2 rK23 mrKEv eKEv rUn spK2' rK23' mrKEv' eKEv' rUn' eqK =
    let awc = awcSetFun @a @w @c @okA @okW @okC
        p12 = proj12SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p23 = proj23SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        hp = trFiber tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))))
        eqK2 = triCompCong tp spK2 spK2' eqK (triMorEqRefl tp)
     in MkPreEquiv
            (trReidxMono tp awc rUn rUn' (triposExistsMono tp p12 eKEv eKEv' (triMeetCong tp mrKEv mrKEv' (trReidxMono tp p23 rK23 rK23' (preFwd eqK2)) (hpRefl hp MkAllOk))))
            (trReidxMono tp awc rUn' rUn (triposExistsMono tp p12 eKEv' eKEv (triMeetCong tp mrKEv' mrKEv (trReidxMono tp p23 rK23' rK23 (preBwd eqK2)) (hpRefl hp MkAllOk))))

-- | Auxiliary projection @((a, w), c) |-> (w, w)@ for 'triPullPiRoundTripL'.
data AwCToWwRel (a :: Type) (w :: Type) (c :: Type) (p :: TriPair (TriPair a w) c) (q :: TriPair w w) where
    MkAwCToWwRel :: forall {a :: Type} {w :: Type} {c :: Type} {va :: a} {vw :: w} {vc :: c}. AwCToWwRel a w c (MkTriPair (MkTriPair va vw) vc) (MkTriPair vw vw)

-- | Left round-trip of @f* -| Pi_f@: @(h^)_ <=> h@.
triPullPiRoundTripL ::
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
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fFst :: TPred prop (TriPair (TriPair a w) b)}
        {qSnd :: TPred prop (TriPair (TriPair a w) b)}
        {fgMeet :: TPred prop (TriPair (TriPair a w) b)}
        {exEq :: TPred prop (TriPair a w)}
        {eqDom :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqPb :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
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
        {sb1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sb2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sndBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {relH :: TPred prop (TriPair (TriPair a w) c)}
        {relHSwap :: TPred prop (TriPair (TriPair a c) w)}
        {eqWW :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {dom2' :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {eqDomL :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {r12L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {ev13L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {imp12L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {imp21L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {iffL :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {allLam :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {relLam :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {pq :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {plam :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {relPair :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {k212 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k223 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k2m :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {relK2 :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {k23 :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {mKEv :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {exKEv :: TPred prop (TriPair (TriPair a c) w)}
        {relUn :: TPred prop (TriPair (TriPair a w) c)}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriSndSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow sb1 sb2 sndBP ->
    TriMor prop ent meetR reidxR exR (TriPair a w) (PairOk a w okA okW) eqPb c okC eqC relH ->
    reidxR (TriPair (TriPair a c) w) (TriPair (TriPair a w) c) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (ACWRel a c w) relH relHSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a c) w (PairOk a c okA okC) okW eqW domP evTr relHSwap eqWW dom2' eqDomL r12L ev13L imp12L imp21L iffL allLam relLam ->
    TriPairMorSpec prop meetR reidxR w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c))) relQ relLam pq plam relPair ->
    TriCompSpec prop meetR reidxR exR w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) relPair sndBP k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) relK2 k23 ->
    meetR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) k23 ev13L mKEv ->
    exR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) w) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) mKEv exKEv ->
    reidxR (TriPair (TriPair a w) c) (TriPair (TriPair a c) w) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AWCRel a w c) exKEv relUn ->
    TriMorEq prop ent (TriPair a w) (PairOk a w okA okW) c okC relUn relH
triPullPiRoundTripL tp pc morF morP morQ prodAW@(MkTriProdEqSpec _ rEW_AW mrAW) eqSp@(MkTriEqObjSpec _ _ _ mrPb) prodAC powSp prodBP sndSp morH rHSwap lamSp pairSp spK2 rK23 mrKEv eKEv rUn =
    let morLam = triPullPiLamMor tp pc (tmDom morF) (tmDom morP) (tmDom morQ) prodAW eqSp prodAC powSp morH rHSwap lamSp
        eqK2Lam = triProdBeta2 tp morQ morLam prodBP sndSp pairSp spK2
        hpACW = trFiber tp @(TriPair (TriPair a c) w) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW)
        hpAWC = trFiber tp @(TriPair (TriPair a w) c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC)
        hpAW2 = trFiber tp @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW))
        hpACWS = trFiber tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c))))
        acw = acwSetFun @a @c @w @okA @okC @okW
        awc = awcSetFun @a @w @c @okA @okW @okC
        idAWC = idSetFun @(TriPair (TriPair a w) c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC)
        p12ACWS = proj12SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        p23ACWS = proj23SetFun @(TriPair a c) @w @(TPred prop (TriPair a c)) @(PairOk a c okA okC) @okW @(AllOk (TPred prop (TriPair a c)))
        dfAWC = diagFstSetFun @(TriPair a w) @c @(PairOk a w okA okW) @okC
        dsACW = diagSndSetFun @(TriPair a c) @w @(PairOk a c okA okC) @okW
        ppSndAW = ppSndSetFun @a @w @okA @okW
        awcWw :: SetFun (TriPair (TriPair a w) c) (TriPair w w) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk w w okW okW) (AwCToWwRel a w c)
        awcWw = MkSetFun (\(MkPairOk (MkPairOk _ ow) _) -> MkSomeRelOut (MkPairOk ow ow) MkAwCToWwRel) (\_ MkAwCToWwRel MkAwCToWwRel -> Refl) (\(MkPairOk (MkPairOk _ ow) _) MkAwCToWwRel -> MkPairOk ow ow)
        strictW ::
            forall (dsW :: TPred prop (TriPair (TriPair a c) w)).
            reidxR (TriPair (TriPair a c) w) (TriPair w w) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk w w okW okW) (DiagSndRel (TriPair a c) w) eqW dsW ->
            ent (TriPair (TriPair a c) w) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) relHSwap dsW
        strictW rDsW =
            case (trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) c) @eqPb dfAWC, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a w) (TriPair a w)) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a w) (TriPair a w) (PairOk a w okA okW) (PairOk a w okA okW)) @(DiagFstRel (TriPair a w) c) @eAW2 dfAWC, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair w w) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk w w okW okW) @(AwCToWwRel a w c) @eqW awcWw) of
                (MkSomeTriposPred rDfPb, MkSomeTriposPred rDfEW, MkSomeTriposPred @wWw rWWw) ->
                    case trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a w) c) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(ACWRel a c w) @wWw acw of
                        MkSomeTriposPred rAcwW ->
                            let hToW = hpTrans hpAWC (tmStrictL morH rDfPb) (hpTrans hpAWC (trReidxMono tp dfAWC rDfPb rDfEW (hpTrans hpAW2 (triMeetL tp mrPb) (triMeetR tp mrAW))) (preBwd (triReidxCompExt tp dfAWC ppSndAW awcWw (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkAwCToWwRel -> MkTriCompRel MkDiagFstRel MkPPSndRel) (\_ (MkTriCompRel MkDiagFstRel MkPPSndRel) -> MkAwCToWwRel)) rEW_AW rDfEW rWWw)))
                             in hpTrans hpACW (trReidxMono tp acw rHSwap rAcwW hToW) (preBwd (triReidxCompExt tp acw awcWw dsACW (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkDiagSndRel -> MkTriCompRel MkACWRel MkAwCToWwRel) (\_ (MkTriCompRel MkACWRel MkAwCToWwRel) -> MkDiagSndRel)) rWWw rAcwW rDsW))
     in case trReidxTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair w (TPred prop (TriPair a c))) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) @(Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) @relLam p23ACWS of
            MkSomeTriposPred @lam23 rLam23 ->
                case hpMeet hpACWS (allOk @lam23) (allOk @ev13L) of
                    MkSomeMeet @mLamEv _ mrLamEv _ ->
                        case (trExistsTot tp @(TriTriple (TriPair a c) w (TPred prop (TriPair a c))) @(TriPair (TriPair a c) w) @(TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) @mLamEv p12ACWS, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a c) w) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(AWCRel a w c) @relHSwap awc, trReidxTot tp @(TriPair (TriPair a w) c) @(TriPair (TriPair a w) c) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(PairOk (TriPair a w) c (PairOk a w okA okW) okC) @(IdRel (TriPair (TriPair a w) c)) @relH idAWC) of
                            (MkSomeTriposPred eLamEv, MkSomeTriposPred rAwcHSwap, MkSomeTriposPred rIdH) ->
                                let eqKExLam =
                                        MkPreEquiv
                                            (triposExistsMono tp p12ACWS eKEv eLamEv (triMeetIntro tp mrLamEv (hpTrans hpACWS (triMeetL tp mrKEv) (trReidxMono tp p23ACWS rK23 rLam23 (preFwd eqK2Lam))) (triMeetR tp mrKEv)))
                                            (triposExistsMono tp p12ACWS eLamEv eKEv (triMeetIntro tp mrKEv (hpTrans hpACWS (triMeetL tp mrLamEv) (trReidxMono tp p23ACWS rLam23 rK23 (preBwd eqK2Lam))) (triMeetR tp mrLamEv)))
                                    eqBeta = triPowBeta tp lamSp morLam strictW rLam23 mrLamEv eLamEv
                                    eqExHSwap = preEquivTrans hpACW eqKExLam eqBeta
                                    eqUnHSwap =
                                        MkPreEquiv
                                            (trReidxMono tp awc rUn rAwcHSwap (preFwd eqExHSwap))
                                            (trReidxMono tp awc rAwcHSwap rUn (preBwd eqExHSwap))
                                    eqSwapId = triReidxCompExt tp awc acw idAWC (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkIdRel -> MkTriCompRel MkAWCRel MkACWRel) (\_ (MkTriCompRel MkAWCRel MkACWRel) -> MkIdRel)) rHSwap rAwcHSwap rIdH
                                 in preEquivTrans hpAWC eqUnHSwap (preEquivTrans hpAWC (preEquivSym eqSwapId) (trReidxId tp rIdH))

-- | Right round-trip of @f* -| Pi_f@: @(k_)^ <=> k@.
triPullPiRoundTripR ::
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
        {eAW1 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eAW2 :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {eqAW :: TPred prop (TriPair (TriPair a w) (TriPair a w))}
        {fxW :: TPred prop (TriPair (TriPair a w) a)}
        {fyW :: TPred prop (TriPair (TriPair a w) a)}
        {fstAW :: TPred prop (TriPair (TriPair a w) a)}
        {sxW :: TPred prop (TriPair (TriPair a w) w)}
        {syW :: TPred prop (TriPair (TriPair a w) w)}
        {sndAW :: TPred prop (TriPair (TriPair a w) w)}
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
        {sb1 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sb2 :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {sndBP :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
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
        {relPiProj :: TPred prop (TriPair (TriPair b (TPred prop (TriPair a c))) b)}
        {relK :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {k212 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k223 :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {k2m :: TPred prop (TriTriple w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)))}
        {relK2 :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {k23 :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {ev13' :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {mKEv :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {exKEv :: TPred prop (TriPair (TriPair a c) w)}
        {relUn :: TPred prop (TriPair (TriPair a w) c)}
        {relUnSwap :: TPred prop (TriPair (TriPair a c) w)}
        {eqWW :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {dom2' :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {eqDomL :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {r12L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {imp12L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {imp21L :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {iffL :: TPred prop (TriTriple (TriPair a c) w (TPred prop (TriPair a c)))}
        {allLam :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {relLamUn :: TPred prop (TriPair w (TPred prop (TriPair a c)))}
        {pq :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {plam :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}
        {relPairUn :: TPred prop (TriPair w (TriPair b (TPred prop (TriPair a c))))}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR w okW eqW b okB eqB relQ ->
    TriProdEqSpec prop meetR reidxR a w okA okW eqA eqW eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a w okA okW eqA eqW fxW fyW fstAW ->
    TriSndSpec prop meetR reidxR a w okA okW eqA eqW sxW syW sndAW ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) a b (PairOk a w okA okW) okA okB fstAW relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) w b (PairOk a w okA okW) okW okB sndAW relQ qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a w) b (PairOk a w okA okW) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a w) (TriPair a w) a (PairOk a w okA okW) (PairOk a w okA okW) okA eqPb fstAW p1a p1b p1m p1 ->
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriFstSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow fb1 fb2 fstBP ->
    TriSndSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow sb1 sb2 sndBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqBP isSec isSec1 eqPi ->
    TriCompSpec prop meetR reidxR exR (TriPair b (TPred prop (TriPair a c))) (TriPair b (TPred prop (TriPair a c))) b (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) okB eqPi fstBP pr12 pr23 prm relPiProj ->
    TriSliceMor prop ent meetR reidxR exR b okB eqB w okW eqW relQ (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) eqPi relPiProj relK ->
    TriCompSpec prop meetR reidxR exR w (TriPair b (TPred prop (TriPair a c))) (TPred prop (TriPair a c)) okW (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) (AllOk (TPred prop (TriPair a c))) relK sndBP k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk w (TPred prop (TriPair a c)) okW (AllOk (TPred prop (TriPair a c)))) (Proj23Rel (TriPair a c) w (TPred prop (TriPair a c))) relK2 k23 ->
    meetR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) k23 ev13' mKEv ->
    exR (TriTriple (TriPair a c) w (TPred prop (TriPair a c))) (TriPair (TriPair a c) w) (TripleOk (TriPair a c) w (TPred prop (TriPair a c)) (PairOk a c okA okC) okW (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (Proj12Rel (TriPair a c) w (TPred prop (TriPair a c))) mKEv exKEv ->
    reidxR (TriPair (TriPair a w) c) (TriPair (TriPair a c) w) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (AWCRel a w c) exKEv relUn ->
    reidxR (TriPair (TriPair a c) w) (TriPair (TriPair a w) c) (PairOk (TriPair a c) w (PairOk a c okA okC) okW) (PairOk (TriPair a w) c (PairOk a w okA okW) okC) (ACWRel a c w) relUn relUnSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a c) w (PairOk a c okA okC) okW eqW domP evTr relUnSwap eqWW dom2' eqDomL r12L ev13' imp12L imp21L iffL allLam relLamUn ->
    TriPairMorSpec prop meetR reidxR w b (TPred prop (TriPair a c)) okW okB (AllOk (TPred prop (TriPair a c))) relQ relLamUn pq plam relPairUn ->
    TriMorEq prop ent w okW (TriPair b (TPred prop (TriPair a c))) (PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) relPairUn relK
triPullPiRoundTripR tp pc morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp spP1 prodAC powSp prodBP fstSp sndSp secSp subSp spProj slK spK2 rK23 mrKEv eKEv rUn rUnSwap lamUnSp@(MkTriLamSpec _ _ _ _ rEv13' _ _ _) pairUnSp =
    let slUn = triPullPiBwd tp morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp spP1 prodAC powSp prodBP fstSp sndSp secSp subSp spProj slK spK2 rK23 rEv13' mrKEv eKEv rUn
        morLamUn = triPullPiLamMor tp pc (tmDom morF) (tmDom morP) (tmDom morQ) prodAW eqSp prodAC powSp (tsmMor slUn) rUnSwap lamUnSp
        objPow = triPowObj tp powSp
        objBP = triProdObj tp (tmCod morF) objPow prodBP
        morKLift = triSubLiftCod tp objBP subSp (tsmMor slK)
        sndM = triSndMor tp (tmCod morF) objPow prodBP sndSp
        morK2 = compTriMor tp sndM morKLift spK2
        hpACW = trFiber tp @(TriPair (TriPair a c) w) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW)
        acw = acwSetFun @a @c @w @okA @okC @okW
        awc = awcSetFun @a @w @c @okA @okW @okC
        idACW = idSetFun @(TriPair (TriPair a c) w) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW)
     in case (trReidxTot tp @(TriPair (TriPair a c) w) @(TriPair (TriPair a c) w) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(PairOk (TriPair a c) w (PairOk a c okA okC) okW) @(IdRel (TriPair (TriPair a c) w)) @exKEv idACW, triCompTot tp @w @(TriPair b (TPred prop (TriPair a c))) @b @okW @(PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))) @okB @relK @fstBP) of
            (MkSomeTriposPred rIdEx, MkSome4 spFstK) ->
                let eqExSwap = preEquivTrans hpACW (preEquivSym (trReidxId tp rIdEx)) (triReidxCompExt tp acw awc idACW (MkSetFunExtEq (\(MkPairOk (MkPairOk _ _) _) MkIdRel -> MkTriCompRel MkACWRel MkAWCRel) (\_ (MkTriCompRel MkACWRel MkAWCRel) -> MkIdRel)) rUn rUnSwap rIdEx)
                    eqK2Lam = triPowUnique tp powSp lamUnSp morLamUn morK2 rK23 mrKEv eKEv eqExSwap
                    eqFstQ = triPiSliceFstEq tp morF morP prodAC powSp prodBP fstSp secSp subSp spProj slK spFstK
                 in triMorEqSym (triProdUnique tp morQ morLamUn prodBP fstSp sndSp pairUnSp morKLift spFstK spK2 eqFstQ eqK2Lam)

-- | The carrier of the selected object of sections over the base.
type PiCarrier prop a b c = TriPair b (TPred prop (TriPair a c))

-- | Retained points of the carrier. Its PER imposes admissibility.
type PiPoint prop a b c okB = PairOk b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c)))

-- | Apply the chosen dependent product to a slice arrow @g : p -> p'@.
-- The result also proves the evaluation beta law. Untransposing the result
-- gives the same graph as postcomposing evaluation for @p@ with @g@.
-- Both directions share the same pullback and target evaluation witness.
triPiMor ::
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
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB} {relF} {c} {okC} {eqC} {relP} {d}
        {okD} {eqD} {relD}
        {eAC1} {eAC2} {eqAC} {evTr} {eqXX} {strictImp} {strictP}
        {eq12} {ev13P} {ev23P} {mEqEv} {extImp} {extP} {domP}
        {pe12} {pe13} {pImp12} {pImp21} {pIff} {allIff} {dom1}
        {dom2} {dom12} {eqPow} {eBP1} {eBP2} {eqBP} {fb1}
        {fb2} {fstBP} {sb1} {sb2} {sndBP} {fAb} {pCa}
        {mFP} {ev13} {fibImp} {secFib} {ev1} {ev2} {mEv12}
        {eqC23} {sglImp} {secSglS} {secSgl} {exC} {f12} {ex13}
        {totImp} {secTot} {mFibSgl} {isSec} {isSec1} {eqPi} {pr12}
        {pr23} {prm} {relPiProj}
        {eAC1T} {eAC2T} {eqACT} {evTrT} {eqXXT} {strictImpT} {strictPT}
        {eq12T} {ev13PT} {ev23PT} {mEqEvT} {extImpT} {extPT} {domPT}
        {pe12T} {pe13T} {pImp12T} {pImp21T} {pIffT} {allIffT} {dom1T}
        {dom2T} {dom12T} {eqPowT} {eBP1T} {eBP2T} {eqBPT} {fb1T}
        {fb2T} {fstBPT} {sb1T} {sb2T} {sndBPT} {fAbT} {pCaT}
        {mFPT} {ev13T} {fibImpT} {secFibT} {ev1T} {ev2T} {mEv12T}
        {eqC23T} {sglImpT} {secSglST} {secSglT} {exCT} {f12T} {ex13T}
        {totImpT} {secTotT} {mFibSglT} {isSecT} {isSec1T} {eqPiT} {pr12T}
        {pr23T} {prmT} {relPiProjT}
        {eAW1} {eAW2} {eqAW} {fxW} {fyW} {fstAW} {sxW}
        {syW} {sndAW} {ff12} {ff23} {ffm} {fFst} {qs12}
        {qs23} {qsm} {qSnd} {fgMeet} {exEq} {eqDom} {eqPb}
        {p1a} {p1b} {p1m} {p1}
        {k212E} {k223E} {k2mE} {relK2E} {k23E} {ev13E} {mKEvE}
        {exKEvE} {relEval}
        {relG} {j12} {j23} {jm} {relH}
        {relHSwap} {eqWW} {dom2'} {eqDomL} {r12L} {ev13L} {imp12L}
        {imp21L} {iffL} {allLam} {relLam} {pq} {plam} {relPair}
        {k212} {k223} {k2m} {relK2} {k23} {mKEv} {exKEv}
        {relBeta}.
    -- Base map and source and target projections.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    TriMor prop ent meetR reidxR exR d okD eqD a okA eqA relD ->
    -- Chosen dependent product of p.
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriFstSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow fb1 fb2 fstBP ->
    TriSndSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow sb1 sb2 sndBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (PiCarrier prop a b c) (PiPoint prop a b c okB) eqBP isSec isSec1 eqPi ->
    TriCompSpec prop meetR reidxR exR (PiCarrier prop a b c) (PiCarrier prop a b c) b (PiPoint prop a b c okB) (PiPoint prop a b c okB) okB eqPi fstBP pr12 pr23 prm relPiProj ->
    -- Chosen dependent product of the target of g.
    TriProdEqSpec prop meetR reidxR a d okA okD eqA eqD eAC1T eAC2T eqACT ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a d) (PairOk a d okA okD) eqACT evTrT eqXXT strictImpT strictPT eq12T ev13PT ev23PT mEqEvT extImpT extPT domPT pe12T pe13T pImp12T pImp21T pIffT allIffT dom1T dom2T dom12T eqPowT ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a d)) okB (AllOk (TPred prop (TriPair a d))) eqB eqPowT eBP1T eBP2T eqBPT ->
    TriFstSpec prop meetR reidxR b (TPred prop (TriPair a d)) okB (AllOk (TPred prop (TriPair a d))) eqB eqPowT fb1T fb2T fstBPT ->
    TriSndSpec prop meetR reidxR b (TPred prop (TriPair a d)) okB (AllOk (TPred prop (TriPair a d))) eqB eqPowT sb1T sb2T sndBPT ->
    TriPiSecSpec prop meetR impR reidxR exR allR a d b okA okD okB eqD relF relD evTrT fAbT pCaT mFPT ev13T fibImpT secFibT ev1T ev2T mEv12T eqC23T sglImpT secSglST secSglT exCT f12T ex13T totImpT secTotT mFibSglT isSecT ->
    TriSubObjSpec prop meetR reidxR (PiCarrier prop a b d) (PiPoint prop a b d okB) eqBPT isSecT isSec1T eqPiT ->
    TriCompSpec prop meetR reidxR exR (PiCarrier prop a b d) (PiCarrier prop a b d) b (PiPoint prop a b d okB) (PiPoint prop a b d okB) okB eqPiT fstBPT pr12T pr23T prmT relPiProjT ->
    -- One pullback of the source dependent product.
    TriProdEqSpec prop meetR reidxR a (PiCarrier prop a b c) okA (PiPoint prop a b c okB) eqA eqPi eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a (PiCarrier prop a b c) okA (PiPoint prop a b c okB) eqA eqPi fxW fyW fstAW ->
    TriSndSpec prop meetR reidxR a (PiCarrier prop a b c) okA (PiPoint prop a b c okB) eqA eqPi sxW syW sndAW ->
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) a b (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okA okB fstAW relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) (PiCarrier prop a b c) b (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) (PiPoint prop a b c okB) okB sndAW relPiProj qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) b (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) (TriPair a (PiCarrier prop a b c)) a (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okA eqPb fstAW p1a p1b p1m p1 ->
    -- Graph of evaluation, obtained by untransposing the slice identity.
    TriCompSpec prop meetR reidxR exR (PiCarrier prop a b c) (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PiPoint prop a b c okB) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c))) eqPi sndBP k212E k223E k2mE relK2E ->
    reidxR (TriTriple (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) (TriPair (PiCarrier prop a b c) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c)))) (PairOk (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c)))) (Proj23Rel (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) relK2E k23E ->
    reidxR (TriTriple (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) (TriPair (TriPair a c) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (AllOk (TPred prop (TriPair a c)))) (Proj13Rel (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) evTr ev13E ->
    meetR (TriTriple (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c)))) k23E ev13E mKEvE ->
    exR (TriTriple (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) (TriPair (TriPair a c) (PiCarrier prop a b c)) (TripleOk (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (PiCarrier prop a b c) (PairOk a c okA okC) (PiPoint prop a b c okB)) (Proj12Rel (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) mKEvE exKEvE ->
    reidxR (TriPair (TriPair a (PiCarrier prop a b c)) c) (TriPair (TriPair a c) (PiCarrier prop a b c)) (PairOk (TriPair a (PiCarrier prop a b c)) c (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okC) (PairOk (TriPair a c) (PiCarrier prop a b c) (PairOk a c okA okC) (PiPoint prop a b c okB)) (AWCRel a (PiCarrier prop a b c) c) exKEvE relEval ->
    -- Graph of postcomposition with g.
    TriSliceMor prop ent meetR reidxR exR a okA eqA c okC eqC relP d okD eqD relD relG ->
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) c d (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okC okD relEval relG j12 j23 jm relH ->
    -- Graph of the forward transpose.
    reidxR (TriPair (TriPair a d) (PiCarrier prop a b c)) (TriPair (TriPair a (PiCarrier prop a b c)) d) (PairOk (TriPair a d) (PiCarrier prop a b c) (PairOk a d okA okD) (PiPoint prop a b c okB)) (PairOk (TriPair a (PiCarrier prop a b c)) d (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okD) (ACWRel a d (PiCarrier prop a b c)) relH relHSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a d) (PiCarrier prop a b c) (PairOk a d okA okD) (PiPoint prop a b c okB) eqPi domPT evTrT relHSwap eqWW dom2' eqDomL r12L ev13L imp12L imp21L iffL allLam relLam ->
    TriPairMorSpec prop meetR reidxR (PiCarrier prop a b c) b (TPred prop (TriPair a d)) (PiPoint prop a b c okB) okB (AllOk (TPred prop (TriPair a d))) relPiProj relLam pq plam relPair ->
    -- Graph of the backward transpose, sharing the lambda evaluation witness.
    TriCompSpec prop meetR reidxR exR (PiCarrier prop a b c) (PiCarrier prop a b d) (TPred prop (TriPair a d)) (PiPoint prop a b c okB) (PiPoint prop a b d okB) (AllOk (TPred prop (TriPair a d))) relPair sndBPT k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair a d) (PiCarrier prop a b c) (TPred prop (TriPair a d))) (TriPair (PiCarrier prop a b c) (TPred prop (TriPair a d))) (TripleOk (TriPair a d) (PiCarrier prop a b c) (TPred prop (TriPair a d)) (PairOk a d okA okD) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a d)))) (PairOk (PiCarrier prop a b c) (TPred prop (TriPair a d)) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a d)))) (Proj23Rel (TriPair a d) (PiCarrier prop a b c) (TPred prop (TriPair a d))) relK2 k23 ->
    meetR (TriTriple (TriPair a d) (PiCarrier prop a b c) (TPred prop (TriPair a d))) (TripleOk (TriPair a d) (PiCarrier prop a b c) (TPred prop (TriPair a d)) (PairOk a d okA okD) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a d)))) k23 ev13L mKEv ->
    exR (TriTriple (TriPair a d) (PiCarrier prop a b c) (TPred prop (TriPair a d))) (TriPair (TriPair a d) (PiCarrier prop a b c)) (TripleOk (TriPair a d) (PiCarrier prop a b c) (TPred prop (TriPair a d)) (PairOk a d okA okD) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a d)))) (PairOk (TriPair a d) (PiCarrier prop a b c) (PairOk a d okA okD) (PiPoint prop a b c okB)) (Proj12Rel (TriPair a d) (PiCarrier prop a b c) (TPred prop (TriPair a d))) mKEv exKEv ->
    reidxR (TriPair (TriPair a (PiCarrier prop a b c)) d) (TriPair (TriPair a d) (PiCarrier prop a b c)) (PairOk (TriPair a (PiCarrier prop a b c)) d (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okD) (PairOk (TriPair a d) (PiCarrier prop a b c) (PairOk a d okA okD) (PiPoint prop a b c okB)) (AWCRel a (PiCarrier prop a b c) d) exKEv relBeta ->
    Tuple2
        (TriSliceMor prop ent meetR reidxR exR b okB eqB (PiCarrier prop a b c) (PiPoint prop a b c okB) eqPi relPiProj (PiCarrier prop a b d) (PiPoint prop a b d okB) eqPiT relPiProjT relPair)
        (TriMorEq prop ent (TriPair a (PiCarrier prop a b c)) (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) d okD relBeta relH)
triPiMor tp pc morF morP morD
        prodAC powSp prodBP fstSp sndSp secSp subSp spProj
        prodAD powSpT prodBD fstSpT sndSpT secSpT subSpT spProjT
        prodAW fstAW sndAW spFFst spQSnd eqSp spP1
        spE2 rE23 rEvE mrE eE rE
        slG spG rHSwap lamSp pairSp
        spK2 rK23 mrK eK rUn =
    let morQ = triPiProjMor tp morF morP prodAC powSp prodBP fstSp secSp subSp spProj
        evaluation =
            triPullPiBwd tp morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp spP1
                prodAC powSp prodBP fstSp sndSp secSp subSp spProj
                (triSliceId tp morQ) spE2 rE23 rEvE mrE eE rE
        composed = triSliceComp tp morD slG evaluation spG
        lifted =
            triPullPiFwd tp pc morF morD morQ prodAW fstAW sndAW spFFst spQSnd eqSp spP1
                prodAD powSpT prodBD fstSpT secSpT subSpT spProjT
                composed rHSwap lamSp pairSp
        beta =
            triPullPiRoundTripL tp pc morF morD morQ prodAW eqSp
                prodAD powSpT prodBD sndSpT (tsmMor composed) rHSwap lamSp pairSp
                spK2 rK23 mrK eK rUn
     in (lifted, beta)

-- | The chosen product action respects equality of the two input graphs.
-- The two compositions use the same source evaluation graph. Their transpose
-- specifications may make separate choices for each output graph.
triPiMorCong ::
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
        {b :: Type}
        {c :: Type}
        {d :: Type}
        {okA :: a -> Type}
        {okB :: b -> Type}
        {okC :: c -> Type}
        {okD :: d -> Type}
        {relEval} {relG} {relG'}
        {j12} {j23} {jm} {j12'} {j23'} {jm'}
        {eqPi} {domP} {evTr} {relPiProj}
        {h} {h'} {hs} {hs'}
        {w0} {d0} {wd} {r12} {ev13} {im1} {im2} {iff} {aLam} {lam}
        {w0'} {d0'} {wd'} {r12'} {ev13'} {im1'} {im2'} {iff'} {aLam'} {lam'}
        {qLeg} {sLeg} {paired} {qLeg'} {sLeg'} {paired'}.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) c d (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okC okD relEval relG j12 j23 jm h ->
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) c d (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okC okD relEval relG' j12' j23' jm' h' ->
    reidxR (TriPair (TriPair a d) (PiCarrier prop a b c)) (TriPair (TriPair a (PiCarrier prop a b c)) d) (PairOk (TriPair a d) (PiCarrier prop a b c) (PairOk a d okA okD) (PiPoint prop a b c okB)) (PairOk (TriPair a (PiCarrier prop a b c)) d (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okD) (ACWRel a d (PiCarrier prop a b c)) h hs ->
    reidxR (TriPair (TriPair a d) (PiCarrier prop a b c)) (TriPair (TriPair a (PiCarrier prop a b c)) d) (PairOk (TriPair a d) (PiCarrier prop a b c) (PairOk a d okA okD) (PiPoint prop a b c okB)) (PairOk (TriPair a (PiCarrier prop a b c)) d (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okD) (ACWRel a d (PiCarrier prop a b c)) h' hs' ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a d) (PiCarrier prop a b c) (PairOk a d okA okD) (PiPoint prop a b c okB) eqPi domP evTr hs w0 d0 wd r12 ev13 im1 im2 iff aLam lam ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a d) (PiCarrier prop a b c) (PairOk a d okA okD) (PiPoint prop a b c okB) eqPi domP evTr hs' w0' d0' wd' r12' ev13' im1' im2' iff' aLam' lam' ->
    TriPairMorSpec prop meetR reidxR (PiCarrier prop a b c) b (TPred prop (TriPair a d)) (PiPoint prop a b c okB) okB (AllOk (TPred prop (TriPair a d))) relPiProj lam qLeg sLeg paired ->
    TriPairMorSpec prop meetR reidxR (PiCarrier prop a b c) b (TPred prop (TriPair a d)) (PiPoint prop a b c okB) okB (AllOk (TPred prop (TriPair a d))) relPiProj lam' qLeg' sLeg' paired' ->
    TriMorEq prop ent c okC d okD relG relG' ->
    TriMorEq prop ent (PiCarrier prop a b c) (PiPoint prop a b c okB) (PiCarrier prop a b d) (PiPoint prop a b d okB) paired paired'
triPiMorCong tp comp comp' rH rH' lam lam' pair pair' eqG =
    triPullPiFwdCong tp rH rH' lam lam' pair pair'
        (triSliceCompCong tp comp comp' (triMorEqRefl tp) eqG)

-- | The chosen dependent product action preserves the slice identity.
-- The result compares the pairing graph of 'triPiMor' on the source
-- identity with the PER graph of the identity on the chosen product.
-- The second transpose takes the same counit used by 'triPiMor'.
triPiMorId ::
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
        {a :: Type}
        {okA :: a -> Type}
        {eqA :: TPred prop (TriPair a a)}
        {b :: Type}
        {okB :: b -> Type}
        {eqB :: TPred prop (TriPair b b)}
        {c :: Type}
        {okC :: c -> Type}
        {relF} {eqC} {relP}
        {eAC1} {eAC2} {eqAC} {evTr} {eqXX} {strictImp} {strictP}
        {eq12} {ev13P} {ev23P} {mEqEv} {extImp} {extP} {domP}
        {pe12} {pe13} {pImp12} {pImp21} {pIff} {allIff} {dom1}
        {dom2} {dom12} {eqPow} {eBP1} {eBP2} {eqBP} {fb1}
        {fb2} {fstBP} {sb1} {sb2} {sndBP} {fAb} {pCa}
        {mFP} {ev13} {fibImp} {secFib} {ev1} {ev2} {mEv12}
        {eqC23} {sglImp} {secSglS} {secSgl} {exC} {f12} {ex13}
        {totImp} {secTot} {mFibSgl} {isSec} {isSec1} {eqPi} {pr12}
        {pr23} {prm} {relPiProj}
        {eAW1} {eAW2} {eqAW} {fxW} {fyW} {fstAW} {sxW}
        {syW} {sndAW} {ff12} {ff23} {ffm} {fFst} {qs12}
        {qs23} {qsm} {qSnd} {fgMeet} {exEq} {eqDom} {eqPb}
        {p1a} {p1b} {p1m} {p1}
        {k212} {k223} {k2m} {relK2} {k23} {ev13'} {mKEv}
        {exKEv} {relUn}
        {eid12} {eid23} {eidMeet} {relHId} {relHIdSwap} {eqWWId} {dom2Id}
        {eqDomId} {r12Id} {ev13Id} {imp12Id} {imp21Id} {iffId} {allLamId}
        {relLamId} {pqId} {plamId} {relPairId}
        {relUnSwap} {eqWW} {dom2'} {eqDomL} {r12L} {imp12L} {imp21L}
        {iffL} {allLam} {relLamUn} {pq} {plam} {relPairUn}.
    -- Base map and source projection.
    Tripos prop ent meetR impR reidxR exR allR tr ->
    HasPowerCarrier prop ent meetR impR reidxR exR allR tr curryR ->
    TriMor prop ent meetR reidxR exR a okA eqA b okB eqB relF ->
    TriMor prop ent meetR reidxR exR c okC eqC a okA eqA relP ->
    -- The dependent product choice used on both sides.
    TriProdEqSpec prop meetR reidxR a c okA okC eqA eqC eAC1 eAC2 eqAC ->
    TriPowEqSpec prop meetR impR reidxR allR tr (TriPair a c) (PairOk a c okA okC) eqAC evTr eqXX strictImp strictP eq12 ev13P ev23P mEqEv extImp extP domP pe12 pe13 pImp12 pImp21 pIff allIff dom1 dom2 dom12 eqPow ->
    TriProdEqSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow eBP1 eBP2 eqBP ->
    TriFstSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow fb1 fb2 fstBP ->
    TriSndSpec prop meetR reidxR b (TPred prop (TriPair a c)) okB (AllOk (TPred prop (TriPair a c))) eqB eqPow sb1 sb2 sndBP ->
    TriPiSecSpec prop meetR impR reidxR exR allR a c b okA okC okB eqC relF relP evTr fAb pCa mFP ev13 fibImp secFib ev1 ev2 mEv12 eqC23 sglImp secSglS secSgl exC f12 ex13 totImp secTot mFibSgl isSec ->
    TriSubObjSpec prop meetR reidxR (PiCarrier prop a b c) (PiPoint prop a b c okB) eqBP isSec isSec1 eqPi ->
    TriCompSpec prop meetR reidxR exR (PiCarrier prop a b c) (PiCarrier prop a b c) b (PiPoint prop a b c okB) (PiPoint prop a b c okB) okB eqPi fstBP pr12 pr23 prm relPiProj ->
    -- The common pullback of that dependent product.
    TriProdEqSpec prop meetR reidxR a (PiCarrier prop a b c) okA (PiPoint prop a b c okB) eqA eqPi eAW1 eAW2 eqAW ->
    TriFstSpec prop meetR reidxR a (PiCarrier prop a b c) okA (PiPoint prop a b c okB) eqA eqPi fxW fyW fstAW ->
    TriSndSpec prop meetR reidxR a (PiCarrier prop a b c) okA (PiPoint prop a b c okB) eqA eqPi sxW syW sndAW ->
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) a b (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okA okB fstAW relF ff12 ff23 ffm fFst ->
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) (PiCarrier prop a b c) b (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) (PiPoint prop a b c okB) okB sndAW relPiProj qs12 qs23 qsm qSnd ->
    TriEqObjSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) b (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okB eqAW fFst qSnd fgMeet exEq eqDom eqPb ->
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) (TriPair a (PiCarrier prop a b c)) a (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okA eqPb fstAW p1a p1b p1m p1 ->
    -- The counit graph used in the action and the right round trip.
    TriCompSpec prop meetR reidxR exR (PiCarrier prop a b c) (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PiPoint prop a b c okB) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c))) eqPi sndBP k212 k223 k2m relK2 ->
    reidxR (TriTriple (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) (TriPair (PiCarrier prop a b c) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c)))) (PairOk (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c)))) (Proj23Rel (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) relK2 k23 ->
    meetR (TriTriple (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) (TripleOk (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c)))) k23 ev13' mKEv ->
    exR (TriTriple (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) (TriPair (TriPair a c) (PiCarrier prop a b c)) (TripleOk (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c)) (PairOk a c okA okC) (PiPoint prop a b c okB) (AllOk (TPred prop (TriPair a c)))) (PairOk (TriPair a c) (PiCarrier prop a b c) (PairOk a c okA okC) (PiPoint prop a b c okB)) (Proj12Rel (TriPair a c) (PiCarrier prop a b c) (TPred prop (TriPair a c))) mKEv exKEv ->
    reidxR (TriPair (TriPair a (PiCarrier prop a b c)) c) (TriPair (TriPair a c) (PiCarrier prop a b c)) (PairOk (TriPair a (PiCarrier prop a b c)) c (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okC) (PairOk (TriPair a c) (PiCarrier prop a b c) (PairOk a c okA okC) (PiPoint prop a b c okB)) (AWCRel a (PiCarrier prop a b c) c) exKEv relUn ->
    -- The composition with the source identity and its forward graph.
    TriCompSpec prop meetR reidxR exR (TriPair a (PiCarrier prop a b c)) c c (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okC okC relUn eqC eid12 eid23 eidMeet relHId ->
    reidxR (TriPair (TriPair a c) (PiCarrier prop a b c)) (TriPair (TriPair a (PiCarrier prop a b c)) c) (PairOk (TriPair a c) (PiCarrier prop a b c) (PairOk a c okA okC) (PiPoint prop a b c okB)) (PairOk (TriPair a (PiCarrier prop a b c)) c (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okC) (ACWRel a c (PiCarrier prop a b c)) relHId relHIdSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a c) (PiCarrier prop a b c) (PairOk a c okA okC) (PiPoint prop a b c okB) eqPi domP evTr relHIdSwap eqWWId dom2Id eqDomId r12Id ev13Id imp12Id imp21Id iffId allLamId relLamId ->
    TriPairMorSpec prop meetR reidxR (PiCarrier prop a b c) b (TPred prop (TriPair a c)) (PiPoint prop a b c okB) okB (AllOk (TPred prop (TriPair a c))) relPiProj relLamId pqId plamId relPairId ->
    -- The forward graph of the counit. The lambda uses the same evaluation witness.
    reidxR (TriPair (TriPair a c) (PiCarrier prop a b c)) (TriPair (TriPair a (PiCarrier prop a b c)) c) (PairOk (TriPair a c) (PiCarrier prop a b c) (PairOk a c okA okC) (PiPoint prop a b c okB)) (PairOk (TriPair a (PiCarrier prop a b c)) c (PairOk a (PiCarrier prop a b c) okA (PiPoint prop a b c okB)) okC) (ACWRel a c (PiCarrier prop a b c)) relUn relUnSwap ->
    TriLamSpec prop meetR impR reidxR allR (TriPair a c) (PiCarrier prop a b c) (PairOk a c okA okC) (PiPoint prop a b c okB) eqPi domP evTr relUnSwap eqWW dom2' eqDomL r12L ev13' imp12L imp21L iffL allLam relLamUn ->
    TriPairMorSpec prop meetR reidxR (PiCarrier prop a b c) b (TPred prop (TriPair a c)) (PiPoint prop a b c okB) okB (AllOk (TPred prop (TriPair a c))) relPiProj relLamUn pq plam relPairUn ->
    TriMorEq prop ent (PiCarrier prop a b c) (PiPoint prop a b c okB) (PiCarrier prop a b c) (PiPoint prop a b c okB) relPairId eqPi
triPiMorId tp pc morF morP
        prodAC powSp prodBP fstSp sndSp secSp subSp spProj
        prodAW fstAW sndAW spFFst spQSnd eqSp spP1
        spE2 rE23 mrE eE rE
        spEId rActSwap lamAct pairAct
        rESwap lamE@(MkTriLamSpec _ _ _ _ rEvE _ _ _) pairE =
    let morQ = triPiProjMor tp morF morP prodAC powSp prodBP fstSp secSp subSp spProj
        identity = triSliceId tp morQ
        evaluation =
            triPullPiBwd tp morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp spP1
                prodAC powSp prodBP fstSp sndSp secSp subSp spProj
                identity spE2 rE23 rEvE mrE eE rE
        postIdentity = triIdLeft tp (tsmMor evaluation) spEId
        transposedIdentity = triPullPiFwdCong tp rActSwap rESwap lamAct lamE pairAct pairE postIdentity
        eta =
            triPullPiRoundTripR tp pc morF morP morQ prodAW fstAW sndAW spFFst spQSnd eqSp spP1
                prodAC powSp prodBP fstSp sndSp secSp subSp spProj
                identity spE2 rE23 mrE eE rE rESwap lamE pairE
     in triMorEqTrans tp transposedIdentity eta
