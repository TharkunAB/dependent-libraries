{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Verified identity monad transformer ('IdentityT') preserving all
'LawfulMonad' laws and satisfying both 'LawfulMonadTrans' lifting laws.
-}
module Control.Monad.Trans.Identity.Dependent (
    IdentityT (..),
    runIdentityT (..),
    UnIdentityT,
    IdentityTEq (..),
    IdentityStep,
) where

import Control.Monad.Lawful.Dependent (
    BindComp,
    BindOp,
    LawfulMonad (..),
    LawfulMonadTrans (..),
    LiftComp,
    LiftOp,
    MonadEq,
    PureFun,
    PureOp,
 )
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Prelude ()

-- | Identity monad transformer wrapping a computation in monad @m@.
data IdentityT (m :: Type -> Type) (a :: Type) = MkIdentityT (m a)

-- | Unwrap an 'IdentityT' computation.
runIdentityT :: forall m a. IdentityT m a -> m a
runIdentityT (MkIdentityT mx) = mx

-- | Type-level projection of 'IdentityT'.
type UnIdentityT (x :: IdentityT m a) = runIdentityT x

-- | Setoid equivalence lifted through 'IdentityT'.
data IdentityTEq (m :: Type -> Type) (a :: Type) (x :: IdentityT m a) (y :: IdentityT m a) where
    MkIdentityTEq ::
        forall {m :: Type -> Type} {a} {x :: IdentityT m a} {y :: IdentityT m a}.
        MonadEq m a (runIdentityT x) (runIdentityT y) ->
        IdentityTEq m a x y

-- | Type-level continuation unwrapping 'IdentityT' results.
type IdentityStep ::
    forall (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> IdentityT m b) -> a %U -> m b
type IdentityStep @m @a @b k = \x -> runIdentityT (k x)

type instance MonadEq (IdentityT m) a x y = IdentityTEq m a x y
type instance PureOp (IdentityT m) a x = MkIdentityT (PureOp m a x)
type instance
    BindOp (IdentityT m) a b mx k =
        MkIdentityT (BindOp m a b (runIdentityT mx) (IdentityStep @m @a @b k))
type instance LiftOp IdentityT m a mx = MkIdentityT mx

instance (LawfulMonad m) => LawfulMonad (IdentityT m) where
    mPure x = MkIdentityT (mPure x)
    mBind (MkIdentityT mx) k = MkIdentityT (mBind mx (\x -> runIdentityT (k x)))
    mRefl x = MkIdentityTEq (mRefl (type (runIdentityT x)))
    mSym x y (MkIdentityTEq eq) =
        MkIdentityTEq (mSym (type (runIdentityT x)) (type (runIdentityT y)) eq)
    mTrans x y z (MkIdentityTEq eq1) (MkIdentityTEq eq2) =
        MkIdentityTEq (mTrans (type (runIdentityT x)) (type (runIdentityT y)) (type (runIdentityT z)) eq1 eq2)
    mBindCongL @a @b mx my k (MkIdentityTEq eq) =
        MkIdentityTEq (mBindCongL (type (runIdentityT mx)) (type (runIdentityT my)) (type (IdentityStep @m @a @b k)) eq)
    mBindCong @a @b my f g mx = case mx of
        MkIdentityT inner -> \(MkIdentityTEq eq) fg ->
            MkIdentityTEq
                ( mBindCong
                    (type (runIdentityT my))
                    (type (IdentityStep @m @a @b f))
                    (type (IdentityStep @m @a @b g))
                    inner
                    eq
                    (\x -> case fg x of MkIdentityTEq eqK -> eqK)
                )
    mLeftId @a @b x k =
        MkIdentityTEq (mLeftId x (type (IdentityStep @m @a @b k)))
    mRightId @a mx = case mx of
        MkIdentityT inner ->
            MkIdentityTEq
                ( mTrans
                    (type (BindOp m a a inner (IdentityStep @m @a @a (PureFun (IdentityT m) a))))
                    (type (BindOp m a a inner (PureFun m a)))
                    inner
                    ( mBindCong
                        inner
                        (type (IdentityStep @m @a @a (PureFun (IdentityT m) a)))
                        (type (PureFun m a))
                        inner
                        (mRefl inner)
                        (\x -> mRefl (type (PureOp m a x)))
                    )
                    (mRightId @m @a inner)
                )
    mAssoc @a @b @c f g mx = case mx of
        MkIdentityT inner ->
            MkIdentityTEq
                ( mTrans
                    (type (BindOp m b c (BindOp m a b inner (IdentityStep @m @a @b f)) (IdentityStep @m @b @c g)))
                    (type (BindOp m a c inner (BindComp @m @a @b @c (IdentityStep @m @a @b f) (IdentityStep @m @b @c g))))
                    (type (BindOp m a c inner (IdentityStep @m @a @c (BindComp @(IdentityT m) @a @b @c f g))))
                    (mAssoc (type (IdentityStep @m @a @b f)) (type (IdentityStep @m @b @c g)) inner)
                    ( mBindCong
                        inner
                        (type (BindComp @m @a @b @c (IdentityStep @m @a @b f) (IdentityStep @m @b @c g)))
                        (type (IdentityStep @m @a @c (BindComp @(IdentityT m) @a @b @c f g)))
                        inner
                        (mRefl inner)
                        (\x -> mRefl (type (BindOp m b c (runIdentityT (f x)) (IdentityStep @m @b @c g))))
                    )
                )

instance LawfulMonadTrans IdentityT where
    tLift = MkIdentityT
    liftReturn @m @a x = MkIdentityTEq (mRefl (type (PureOp m a x)))
    liftBind @m @a @b k mx =
        MkIdentityTEq
            ( mBindCong
                mx
                k
                (type (IdentityStep @m @a @b (LiftComp @IdentityT @m @a @b k)))
                mx
                (mRefl mx)
                (\x -> mRefl (type (k x)))
            )
