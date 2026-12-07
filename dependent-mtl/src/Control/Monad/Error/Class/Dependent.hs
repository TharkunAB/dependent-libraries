{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Lawful mtl-style error capability class ('LawfulMonadError') with
verified algebraic laws ('meThrowBind', 'meCatchPure', 'meCatchThrow',
'meCatchAssoc') and lawful lifting instances across 'Either', 'ExceptT',
'IdentityT', 'ReaderT', 'StateT', and 'WriterT'.
-}
module Control.Monad.Error.Class.Dependent (
    -- * Type-level bridges
    ErrorThrowOp,
    ErrorCatchOp,
    ErrorCatchComp,
    CatchEither,

    -- * Lawful MonadError capability class
    LawfulMonadErrorCore (..),
    LawfulMonadError (..),
) where

import Control.Monad.Lawful.Dependent (
    BindComp,
    BindOp,
    EitherWitness (..),
    LawfulMonad (..),
    LawfulMonadCore (..),
    MonadEq,
    MonadSpec,
    MonadWitness,
    PureOp,
 )
import Control.Monad.Trans.Except.Dependent (
    CatchOp,
    CatchStep,
    ExceptT (..),
    ExceptTEq (..),
    ExceptTWitness (..),
    ThrowOp,
    UnExceptTSpec,
    catchE,
    catchPure,
    catchThrow,
    throwBind,
    throwE,
 )
import Control.Monad.Trans.Identity.Dependent (
    IdentityStep,
    IdentityT (..),
    IdentityTEq (..),
    IdentityTSpec (..),
    IdentityTWitness (..),
    UnIdentityTSpec,
    runIdentityT,
 )
import Control.Monad.Trans.Reader.Dependent (
    ReaderStep,
    ReaderT (..),
    ReaderTEq (..),
    ReaderTSpec (..),
    ReaderTWitness (..),
    UnReaderTSpec,
    runReaderT,
 )
import Control.Monad.Trans.State.Dependent (
    StateStep,
    StateT (..),
    StateTEq (..),
    StateTSpec (..),
    StateTWitness (..),
    UnStateTSpec,
    runStateT,
 )
import Control.Monad.Trans.Writer.Dependent (
    UnWriterTSpec,
    WriterStep,
    WriterT (..),
    WriterTEq (..),
    WriterTSpec (..),
    WriterTWitness (..),
 )
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Either (..))

-- | Type-level bridge for 'mThrowError' in error-capable monad @m@.
type ErrorThrowOp :: forall (e :: Type) (m :: Type -> Type) (a :: Type) -> e -> MonadSpec m a
type family ErrorThrowOp e m a err

-- | Type-level bridge for 'mCatchError' in error-capable monad @m@.
type ErrorCatchOp ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type) ->
    MonadSpec m a ->
    (e %U -> MonadSpec m a) ->
    MonadSpec m a
type family ErrorCatchOp e m a mx h

-- | Nested error handler composition @\err -> catchError (h1 err) h2@.
type ErrorCatchComp ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type).
    (e %U -> MonadSpec m a) -> (e %U -> MonadSpec m a) -> e %U -> MonadSpec m a
type ErrorCatchComp @e @m @a h1 h2 = \err -> ErrorCatchOp e m a (h1 err) h2

-- | Computational mtl-style error capability class without proof methods.
class (LawfulMonadCore m) => LawfulMonadErrorCore (e :: Type) (m :: Type -> Type) | m -> e where
    -- | Abort the computation with error @err@.
    mThrowError :: forall a. e -> m a

    -- | Handle an error raised by a computation.
    mCatchError :: forall a. m a -> (e -> m a) -> m a

-- | Lawful mtl-style error capability class with verified algebraic laws.
class (LawfulMonad m, LawfulMonadErrorCore e m) => LawfulMonadError (e :: Type) (m :: Type -> Type) | m -> e where
    -- | Exception law: @throwError err >>= k == throwError err@.
    meThrowBind ::
        forall a b.
        forall (k :: a %U -> MonadSpec m b) ->
        foreach (err :: e) ->
        MonadEq m b (BindOp m a b (ErrorThrowOp e m a err) k) (ErrorThrowOp e m b err)

    -- | Exception law: @catchError (pure x) h == pure x@.
    meCatchPure ::
        forall a.
        forall (h :: e %U -> MonadSpec m a) ->
        foreach (x :: a) ->
        MonadEq m a (ErrorCatchOp e m a (PureOp m a x) h) (PureOp m a x)

    -- | Exception law: @catchError (throwError err) h == h err@.
    meCatchThrow ::
        forall a.
        forall (h :: e %U -> MonadSpec m a) ->
        foreach (err :: e) ->
        MonadEq m a (ErrorCatchOp e m a (ErrorThrowOp e m a err) h) (h err)

    -- | Pointwise congruence of 'mCatchError' in the error handler.
    meCatchCongR ::
        forall a.
        forall (h1 :: e %U -> MonadSpec m a) (h2 :: e %U -> MonadSpec m a) (mx :: MonadSpec m a) ->
        MonadWitness m a mx ->
        (foreach (err :: e) -> MonadEq m a (h1 err) (h2 err)) ->
        MonadEq m a (ErrorCatchOp e m a mx h1) (ErrorCatchOp e m a mx h2)

    -- | Exception law: @catchError (catchError mx h1) h2 == catchError mx (\err -> catchError (h1 err) h2)@.
    meCatchAssoc ::
        forall a.
        forall (h1 :: e %U -> MonadSpec m a) (h2 :: e %U -> MonadSpec m a) (mx :: MonadSpec m a) ->
        MonadWitness m a mx ->
        MonadEq
            m
            a
            (ErrorCatchOp e m a (ErrorCatchOp e m a mx h1) h2)
            (ErrorCatchOp e m a mx (ErrorCatchComp @e @m @a h1 h2))

-- Base instance: Either e

-- | Type-level catch on @Either e a@.
type family
    CatchEither (e :: Type) (a :: Type) (mx :: Either e a) (h :: e %U -> Either e a) ::
        Either e a
    where
    CatchEither _ _ (Left err) h = h err
    CatchEither _ _ (Right x) _ = Right x

type instance ErrorThrowOp e (Either e) a err = Left err
type instance ErrorCatchOp e (Either e) a mx h = CatchEither e a mx h

instance LawfulMonadErrorCore e (Either e) where
    mThrowError = Left
    {-# INLINE mThrowError #-}
    mCatchError (Left err) h = h err
    mCatchError (Right x) _ = Right x
    {-# INLINE mCatchError #-}

instance LawfulMonadError e (Either e) where
    meThrowBind _ _ = Refl
    meCatchPure _ _ = Refl
    meCatchThrow _ _ = Refl
    meCatchCongR _ _ _ (LeftW err) eq = eq err
    meCatchCongR _ _ _ (RightW _) _ = Refl
    meCatchAssoc _ _ _ (LeftW _) = Refl
    meCatchAssoc _ _ _ (RightW _) = Refl

-- Base transformer instance: ExceptT e m

type instance ErrorThrowOp e (ExceptT e m) a err = ThrowOp @e @m @a err
type instance ErrorCatchOp e (ExceptT e m) a mx h = CatchOp @e @m @a mx h

instance (LawfulMonadCore m) => LawfulMonadErrorCore e (ExceptT e m) where
    mThrowError = throwE
    {-# INLINE mThrowError #-}
    mCatchError = catchE
    {-# INLINE mCatchError #-}

instance (LawfulMonad m) => LawfulMonadError e (ExceptT e m) where
    meThrowBind @a @b k = throwBind @e @m @a @b @k
    meCatchPure @a h = catchPure @e @m @a @h
    meCatchThrow @a h = catchThrow @e @m @a @h
    meCatchCongR @a h1 h2 _ (ExceptTW @inner w) eq =
        MkExceptTEq
            ( mBindCong
                (type inner)
                (type inner)
                (type (CatchStep @e @m @a h1))
                (type (CatchStep @e @m @a h2))
                w
                (mRefl (type inner))
                ( \res -> case res of
                    Left err -> case eq err of MkExceptTEq eqE -> eqE
                    Right val -> mRefl (type (PureOp m (Either e a) (Right val)))
                )
            )
    meCatchAssoc @a h1 h2 _ (ExceptTW @inner w) =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e a) (Either e a) (BindOp m (Either e a) (Either e a) inner (CatchStep @e @m @a h1)) (CatchStep @e @m @a h2)))
                (type (BindOp m (Either e a) (Either e a) inner (BindComp @m @(Either e a) @(Either e a) @(Either e a) (CatchStep @e @m @a h1) (CatchStep @e @m @a h2))))
                (type (BindOp m (Either e a) (Either e a) inner (CatchStep @e @m @a (ErrorCatchComp @e @(ExceptT e m) @a h1 h2))))
                ( mAssoc
                    (type (CatchStep @e @m @a h1))
                    (type (CatchStep @e @m @a h2))
                    (type inner)
                    w
                )
                ( mBindCong
                    (type inner)
                    (type inner)
                    (type (BindComp @m @(Either e a) @(Either e a) @(Either e a) (CatchStep @e @m @a h1) (CatchStep @e @m @a h2)))
                    (type (CatchStep @e @m @a (ErrorCatchComp @e @(ExceptT e m) @a h1 h2)))
                    w
                    (mRefl (type inner))
                    ( \res -> case res of
                        Left err ->
                            mRefl
                                (type (BindOp m (Either e a) (Either e a) (UnExceptTSpec (h1 err)) (CatchStep @e @m @a h2)))
                        Right val ->
                            mLeftId (type (Right val)) (type (CatchStep @e @m @a h2))
                    )
                )
            )

-- Lifting instance: IdentityT m

type instance ErrorThrowOp e (IdentityT m) a err = MkIdentityTSpec (ErrorThrowOp e m a err)
type instance
    ErrorCatchOp e (IdentityT m) a mx h =
        MkIdentityTSpec (ErrorCatchOp e m a (UnIdentityTSpec mx) (IdentityStep @m @e @a h))

instance (LawfulMonadErrorCore e m) => LawfulMonadErrorCore e (IdentityT m) where
    mThrowError err = MkIdentityT (mThrowError err)
    {-# INLINE mThrowError #-}
    mCatchError (MkIdentityT mx) h = MkIdentityT (mCatchError mx (\err -> runIdentityT (h err)))
    {-# INLINE mCatchError #-}

instance (LawfulMonadError e m) => LawfulMonadError e (IdentityT m) where
    meThrowBind @a @b k err =
        MkIdentityTEq (meThrowBind (type (IdentityStep @m @a @b k)) err)
    meCatchPure @a h x =
        MkIdentityTEq (meCatchPure (type (IdentityStep @m @e @a h)) x)
    meCatchThrow @a h err =
        MkIdentityTEq (meCatchThrow (type (IdentityStep @m @e @a h)) err)
    meCatchCongR @a h1 h2 _ (IdentityTW @inner w) eq =
        MkIdentityTEq
            ( meCatchCongR
                (type (IdentityStep @m @e @a h1))
                (type (IdentityStep @m @e @a h2))
                (type inner)
                w
                (\err -> case eq err of MkIdentityTEq eqE -> eqE)
            )
    meCatchAssoc @a h1 h2 _ (IdentityTW @inner w) =
        MkIdentityTEq
            ( mTrans
                (type (ErrorCatchOp e m a (ErrorCatchOp e m a inner (IdentityStep @m @e @a h1)) (IdentityStep @m @e @a h2)))
                (type (ErrorCatchOp e m a inner (ErrorCatchComp @e @m @a (IdentityStep @m @e @a h1) (IdentityStep @m @e @a h2))))
                (type (ErrorCatchOp e m a inner (IdentityStep @m @e @a (ErrorCatchComp @e @(IdentityT m) @a h1 h2))))
                (meCatchAssoc (type (IdentityStep @m @e @a h1)) (type (IdentityStep @m @e @a h2)) (type inner) w)
                ( meCatchCongR
                    (type (ErrorCatchComp @e @m @a (IdentityStep @m @e @a h1) (IdentityStep @m @e @a h2)))
                    (type (IdentityStep @m @e @a (ErrorCatchComp @e @(IdentityT m) @a h1 h2)))
                    (type inner)
                    w
                    (\err -> mRefl (type (ErrorCatchOp e m a (UnIdentityTSpec (h1 err)) (IdentityStep @m @e @a h2))))
                )
            )

-- Lifting instance: ReaderT r m

type instance ErrorThrowOp e (ReaderT r m) a err = MkReaderTSpec (\_ -> ErrorThrowOp e m a err)
type instance
    ErrorCatchOp e (ReaderT r m) a mx h =
        MkReaderTSpec (\env -> ErrorCatchOp e m a (UnReaderTSpec mx env) (ReaderStep @r @m @e @a h env))

instance (LawfulMonadErrorCore e m) => LawfulMonadErrorCore e (ReaderT r m) where
    mThrowError err = MkReaderT (\_ -> mThrowError err)
    {-# INLINE mThrowError #-}
    mCatchError (MkReaderT f) h = MkReaderT (\env -> mCatchError (f env) (\err -> runReaderT (h err) env))
    {-# INLINE mCatchError #-}

instance (LawfulMonadError e m) => LawfulMonadError e (ReaderT r m) where
    meThrowBind @a @b k err =
        MkReaderTEq (\env -> meThrowBind (type (ReaderStep @r @m @a @b k env)) err)
    meCatchPure @a h x =
        MkReaderTEq (\env -> meCatchPure (type (ReaderStep @r @m @e @a h env)) x)
    meCatchThrow @a h err =
        MkReaderTEq (\env -> meCatchThrow (type (ReaderStep @r @m @e @a h env)) err)
    meCatchCongR @a h1 h2 _ (ReaderTW @f w) eq =
        MkReaderTEq
            ( \env ->
                meCatchCongR
                    (type (ReaderStep @r @m @e @a h1 env))
                    (type (ReaderStep @r @m @e @a h2 env))
                    (type (f env))
                    (w env)
                    (\err -> case eq err of MkReaderTEq eqE -> eqE env)
            )
    meCatchAssoc @a h1 h2 _ (ReaderTW @f w) =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (ErrorCatchOp e m a (ErrorCatchOp e m a (f env) (ReaderStep @r @m @e @a h1 env)) (ReaderStep @r @m @e @a h2 env)))
                    (type (ErrorCatchOp e m a (f env) (ErrorCatchComp @e @m @a (ReaderStep @r @m @e @a h1 env) (ReaderStep @r @m @e @a h2 env))))
                    (type (ErrorCatchOp e m a (f env) (ReaderStep @r @m @e @a (ErrorCatchComp @e @(ReaderT r m) @a h1 h2) env)))
                    ( meCatchAssoc
                        (type (ReaderStep @r @m @e @a h1 env))
                        (type (ReaderStep @r @m @e @a h2 env))
                        (type (f env))
                        (w env)
                    )
                    ( meCatchCongR
                        (type (ErrorCatchComp @e @m @a (ReaderStep @r @m @e @a h1 env) (ReaderStep @r @m @e @a h2 env)))
                        (type (ReaderStep @r @m @e @a (ErrorCatchComp @e @(ReaderT r m) @a h1 h2) env))
                        (type (f env))
                        (w env)
                        (\err -> mRefl (type (ErrorCatchOp e m a (UnReaderTSpec (h1 err) env) (ReaderStep @r @m @e @a h2 env))))
                    )
            )

-- Lifting instance: StateT s m

-- | Type-level handler unwrapping 'StateTSpec' at state @st@.
type StateCatchStep ::
    forall (s :: Type) (m :: Type -> Type) (e :: Type) (a :: Type).
    (e %U -> StateTSpec s m a) -> s -> e %U -> MonadSpec m (a, s)
type StateCatchStep @s @m @e @a h st = \err -> UnStateTSpec (h err) st

type instance ErrorThrowOp e (StateT s m) a err = MkStateTSpec (\_ -> ErrorThrowOp e m (a, s) err)
type instance
    ErrorCatchOp e (StateT s m) a mx h =
        MkStateTSpec (\st -> ErrorCatchOp e m (a, s) (UnStateTSpec mx st) (StateCatchStep @s @m @e @a h st))

instance (LawfulMonadErrorCore e m) => LawfulMonadErrorCore e (StateT s m) where
    mThrowError err = MkStateT (\_ -> mThrowError err)
    {-# INLINE mThrowError #-}
    mCatchError (MkStateT f) h = MkStateT (\st -> mCatchError (f st) (\err -> runStateT (h err) st))
    {-# INLINE mCatchError #-}

instance (LawfulMonadError e m) => LawfulMonadError e (StateT s m) where
    meThrowBind @a @b k err =
        MkStateTEq (\_ -> meThrowBind (type (StateStep @s @m @a @b k)) err)
    meCatchPure @a h x =
        MkStateTEq (\st -> meCatchPure (type (StateCatchStep @s @m @e @a h st)) (x, st))
    meCatchThrow @a h err =
        MkStateTEq (\st -> meCatchThrow (type (StateCatchStep @s @m @e @a h st)) err)
    meCatchCongR @a h1 h2 _ (StateTW @f w) eq =
        MkStateTEq
            ( \st ->
                meCatchCongR
                    (type (StateCatchStep @s @m @e @a h1 st))
                    (type (StateCatchStep @s @m @e @a h2 st))
                    (type (f st))
                    (w st)
                    (\err -> case eq err of MkStateTEq eqE -> eqE st)
            )
    meCatchAssoc @a h1 h2 _ (StateTW @f w) =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (ErrorCatchOp e m (a, s) (ErrorCatchOp e m (a, s) (f st) (StateCatchStep @s @m @e @a h1 st)) (StateCatchStep @s @m @e @a h2 st)))
                    (type (ErrorCatchOp e m (a, s) (f st) (ErrorCatchComp @e @m @(a, s) (StateCatchStep @s @m @e @a h1 st) (StateCatchStep @s @m @e @a h2 st))))
                    (type (ErrorCatchOp e m (a, s) (f st) (StateCatchStep @s @m @e @a (ErrorCatchComp @e @(StateT s m) @a h1 h2) st)))
                    ( meCatchAssoc
                        (type (StateCatchStep @s @m @e @a h1 st))
                        (type (StateCatchStep @s @m @e @a h2 st))
                        (type (f st))
                        (w st)
                    )
                    ( meCatchCongR
                        (type (ErrorCatchComp @e @m @(a, s) (StateCatchStep @s @m @e @a h1 st) (StateCatchStep @s @m @e @a h2 st)))
                        (type (StateCatchStep @s @m @e @a (ErrorCatchComp @e @(StateT s m) @a h1 h2) st))
                        (type (f st))
                        (w st)
                        (\err -> mRefl (type (ErrorCatchOp e m (a, s) (UnStateTSpec (h1 err) st) (StateCatchStep @s @m @e @a h2 st))))
                    )
            )

-- Lifting instance: WriterT w m

-- | Type-level handler unwrapping 'WriterTSpec' at accumulator @acc@.
type WriterCatchStep ::
    forall (w :: Type) (m :: Type -> Type) (e :: Type) (a :: Type).
    (e %U -> WriterTSpec w m a) -> w -> e %U -> MonadSpec m (a, w)
type WriterCatchStep @w @m @e @a h acc = \err -> UnWriterTSpec (h err) acc

type instance ErrorThrowOp e (WriterT w m) a err = MkWriterTSpec (\_ -> ErrorThrowOp e m (a, w) err)
type instance
    ErrorCatchOp e (WriterT w m) a mx h =
        MkWriterTSpec (\acc -> ErrorCatchOp e m (a, w) (UnWriterTSpec mx acc) (WriterCatchStep @w @m @e @a h acc))

instance (LawfulMonadErrorCore e m) => LawfulMonadErrorCore e (WriterT w m) where
    mThrowError err = MkWriterT (\_ -> mThrowError err)
    {-# INLINE mThrowError #-}
    mCatchError (MkWriterT f) h =
        MkWriterT (\acc -> mCatchError (f acc) (\err -> case h err of MkWriterT g -> g acc))
    {-# INLINE mCatchError #-}

instance (LawfulMonadError e m) => LawfulMonadError e (WriterT w m) where
    meThrowBind @a @b k err =
        MkWriterTEq (\_ -> meThrowBind (type (WriterStep @w @m @a @b k)) err)
    meCatchPure @a h x =
        MkWriterTEq (\acc -> meCatchPure (type (WriterCatchStep @w @m @e @a h acc)) (x, acc))
    meCatchThrow @a h err =
        MkWriterTEq (\acc -> meCatchThrow (type (WriterCatchStep @w @m @e @a h acc)) err)
    meCatchCongR @a h1 h2 _ (WriterTW @f w) eq =
        MkWriterTEq
            ( \acc ->
                meCatchCongR
                    (type (WriterCatchStep @w @m @e @a h1 acc))
                    (type (WriterCatchStep @w @m @e @a h2 acc))
                    (type (f acc))
                    (w acc)
                    (\err -> case eq err of MkWriterTEq eqE -> eqE acc)
            )
    meCatchAssoc @a h1 h2 _ (WriterTW @f w) =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (ErrorCatchOp e m (a, w) (ErrorCatchOp e m (a, w) (f acc) (WriterCatchStep @w @m @e @a h1 acc)) (WriterCatchStep @w @m @e @a h2 acc)))
                    (type (ErrorCatchOp e m (a, w) (f acc) (ErrorCatchComp @e @m @(a, w) (WriterCatchStep @w @m @e @a h1 acc) (WriterCatchStep @w @m @e @a h2 acc))))
                    (type (ErrorCatchOp e m (a, w) (f acc) (WriterCatchStep @w @m @e @a (ErrorCatchComp @e @(WriterT w m) @a h1 h2) acc)))
                    ( meCatchAssoc
                        (type (WriterCatchStep @w @m @e @a h1 acc))
                        (type (WriterCatchStep @w @m @e @a h2 acc))
                        (type (f acc))
                        (w acc)
                    )
                    ( meCatchCongR
                        (type (ErrorCatchComp @e @m @(a, w) (WriterCatchStep @w @m @e @a h1 acc) (WriterCatchStep @w @m @e @a h2 acc)))
                        (type (WriterCatchStep @w @m @e @a (ErrorCatchComp @e @(WriterT w m) @a h1 h2) acc))
                        (type (f acc))
                        (w acc)
                        (\err -> mRefl (type (ErrorCatchOp e m (a, w) (UnWriterTSpec (h1 err) acc) (WriterCatchStep @w @m @e @a h2 acc))))
                    )
            )
