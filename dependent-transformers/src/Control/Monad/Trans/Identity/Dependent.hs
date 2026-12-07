{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Verified identity monad transformer ('IdentityT') preserving all
'LawfulMonad' laws and satisfying both 'LawfulMonadTrans' lifting laws.
-}
module Control.Monad.Trans.Identity.Dependent (
    IdentityT (..),
    runIdentityT,
    IdentityTSpec (..),
    UnIdentityTSpec,
    IdentityTEq (..),
    IdentityTWitness (..),
    IdentityStep,
) where

import Control.Monad.Lawful.Dependent (
    BindComp,
    BindOp,
    LawfulMonad (..),
    LawfulMonadCore (..),
    LawfulMonadTrans (..),
    LawfulMonadTransCore (..),
    LiftComp,
    LiftOp,
    MonadEq,
    MonadSpec,
    MonadWitness,
    PureFun,
    PureOp,
 )
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Prelude ()

-- | Zero-cost identity monad transformer wrapping a computation in monad @m@.
newtype IdentityT (m :: Type -> Type) (a :: Type) = MkIdentityT (m a)

-- | Unwrap an 'IdentityT' computation.
runIdentityT :: forall m a. IdentityT m a -> m a
runIdentityT (MkIdentityT mx) = mx
{-# INLINE runIdentityT #-}

-- | Proof-only type-level specification carrier for 'IdentityT'.
type IdentityTSpec :: (Type -> Type) -> Type -> Type
data IdentityTSpec m a = MkIdentityTSpec (MonadSpec m a)

-- | Type-level projection of 'IdentityTSpec'.
type UnIdentityTSpec :: forall (m :: Type -> Type) (a :: Type). IdentityTSpec m a -> MonadSpec m a
type family UnIdentityTSpec x where
    UnIdentityTSpec (MkIdentityTSpec mx) = mx

-- | Setoid equivalence lifted through 'IdentityT'.
type IdentityTEq :: forall (m :: Type -> Type) (a :: Type) -> IdentityTSpec m a -> IdentityTSpec m a -> Type
data IdentityTEq m a x y where
    MkIdentityTEq ::
        forall {m :: Type -> Type} {a} {x :: IdentityTSpec m a} {y :: IdentityTSpec m a}.
        MonadEq m a (UnIdentityTSpec x) (UnIdentityTSpec y) ->
        IdentityTEq m a x y

-- | Proof witness for an 'IdentityT' specification.
type IdentityTWitness :: forall (m :: Type -> Type) (a :: Type) -> IdentityTSpec m a -> Type
data IdentityTWitness m a mx where
    IdentityTW ::
        forall {m :: Type -> Type} {a} (inner :: MonadSpec m a).
        MonadWitness m a inner ->
        IdentityTWitness m a (MkIdentityTSpec inner)

-- | Type-level continuation unwrapping 'IdentityTSpec' results.
type IdentityStep ::
    forall (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> IdentityTSpec m b) -> a %U -> MonadSpec m b
type IdentityStep @m @a @b k = \x -> UnIdentityTSpec (k x)

type instance MonadSpec (IdentityT m) a = IdentityTSpec m a
type instance MonadWitness (IdentityT m) a mx = IdentityTWitness m a mx
type instance MonadEq (IdentityT m) a x y = IdentityTEq m a x y
type instance PureOp (IdentityT m) a x = MkIdentityTSpec (PureOp m a x)
type instance
    BindOp (IdentityT m) a b mx k =
        MkIdentityTSpec (BindOp m a b (UnIdentityTSpec mx) (IdentityStep @m @a @b k))
type instance LiftOp IdentityT m a mx = MkIdentityTSpec mx

instance (LawfulMonadCore m) => LawfulMonadCore (IdentityT m) where
    mPure x = MkIdentityT (mPure x)
    {-# INLINE mPure #-}
    mBind (MkIdentityT mx) k = MkIdentityT (mBind mx (\x -> runIdentityT (k x)))
    {-# INLINE mBind #-}

instance (LawfulMonad m) => LawfulMonad (IdentityT m) where
    mPureW x = IdentityTW (mPureW @m x)
    mRefl x = MkIdentityTEq (mRefl (type (UnIdentityTSpec x)))
    mSym x y (MkIdentityTEq eq) =
        MkIdentityTEq (mSym (type (UnIdentityTSpec x)) (type (UnIdentityTSpec y)) eq)
    mTrans x y z (MkIdentityTEq eq1) (MkIdentityTEq eq2) =
        MkIdentityTEq (mTrans (type (UnIdentityTSpec x)) (type (UnIdentityTSpec y)) (type (UnIdentityTSpec z)) eq1 eq2)
    mBindCongL @a @b mx my k (MkIdentityTEq eq) =
        MkIdentityTEq (mBindCongL (type (UnIdentityTSpec mx)) (type (UnIdentityTSpec my)) (type (IdentityStep @m @a @b k)) eq)
    mBindCong @a @b _ my f g (IdentityTW @inner w) (MkIdentityTEq eq) fg =
        MkIdentityTEq
            ( mBindCong
                (type inner)
                (type (UnIdentityTSpec my))
                (type (IdentityStep @m @a @b f))
                (type (IdentityStep @m @a @b g))
                w
                eq
                (\x -> case fg x of MkIdentityTEq eqK -> eqK)
            )
    mLeftId @a @b x k =
        MkIdentityTEq (mLeftId x (type (IdentityStep @m @a @b k)))
    mRightId @a _ (IdentityTW @inner w) =
        MkIdentityTEq
            ( mTrans
                (type (BindOp m a a inner (IdentityStep @m @a @a (PureFun (IdentityT m) a))))
                (type (BindOp m a a inner (PureFun m a)))
                (type inner)
                ( mBindCong
                    (type inner)
                    (type inner)
                    (type (IdentityStep @m @a @a (PureFun (IdentityT m) a)))
                    (type (PureFun m a))
                    w
                    (mRefl (type inner))
                    (\x -> mRefl (type (PureOp m a x)))
                )
                (mRightId @m @a (type inner) w)
            )
    mAssoc @a @b @c f g _ (IdentityTW @inner w) =
        MkIdentityTEq
            ( mTrans
                (type (BindOp m b c (BindOp m a b inner (IdentityStep @m @a @b f)) (IdentityStep @m @b @c g)))
                (type (BindOp m a c inner (BindComp @m @a @b @c (IdentityStep @m @a @b f) (IdentityStep @m @b @c g))))
                (type (BindOp m a c inner (IdentityStep @m @a @c (BindComp @(IdentityT m) @a @b @c f g))))
                (mAssoc (type (IdentityStep @m @a @b f)) (type (IdentityStep @m @b @c g)) (type inner) w)
                ( mBindCong
                    (type inner)
                    (type inner)
                    (type (BindComp @m @a @b @c (IdentityStep @m @a @b f) (IdentityStep @m @b @c g)))
                    (type (IdentityStep @m @a @c (BindComp @(IdentityT m) @a @b @c f g)))
                    w
                    (mRefl (type inner))
                    (\x -> mRefl (type (BindOp m b c (UnIdentityTSpec (f x)) (IdentityStep @m @b @c g))))
                )
            )

instance LawfulMonadTransCore IdentityT where
    tLift = MkIdentityT
    {-# INLINE tLift #-}

instance LawfulMonadTrans IdentityT where
    liftReturn @m @a x = MkIdentityTEq (mRefl (type (PureOp m a x)))
    liftBind @m @a @b k mx w =
        MkIdentityTEq
            ( mBindCong
                (type mx)
                (type mx)
                k
                (type (IdentityStep @m @a @b (LiftComp @IdentityT @m @a @b k)))
                w
                (mRefl (type mx))
                (\x -> mRefl (type (k x)))
            )
