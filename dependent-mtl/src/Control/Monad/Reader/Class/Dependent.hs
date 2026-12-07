{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Lawful mtl-style reader capability class ('LawfulMonadReader') with
verified algebraic laws ('mrLocalId', 'mrLocalComp', 'mrAskLocal',
'mrAskBindDrop') and lawful lifting instances across 'ReaderT', 'IdentityT',
'StateT', 'ExceptT', and 'WriterT'.
-}
module Control.Monad.Reader.Class.Dependent (
    -- * Type-level bridges
    ReaderAsksOp,
    ReaderAskOp,
    ReaderLocalOp,
    ReaderMapCont,
    ReaderConstCont,

    -- * Lawful MonadReader capability class
    LawfulMonadReaderCore (..),
    LawfulMonadReader (..),
    mAsk,

    -- * Derived verified Reader laws
    mrAskLocal,
    mrAskBindDrop,
) where

import Control.Monad.Lawful.Dependent (
    BindOp,
    LawfulMonad (..),
    LawfulMonadCore (..),
    MonadEq,
    MonadSpec,
    PureOp,
 )
import Control.Monad.Trans.Except.Dependent (
    ExceptStep,
    ExceptT (..),
    ExceptTEq (..),
    ExceptTSpec (..),
    UnExceptTSpec,
 )
import Control.Monad.Trans.Identity.Dependent (
    IdentityStep,
    IdentityT (..),
    IdentityTEq (..),
    IdentityTSpec (..),
    UnIdentityTSpec,
 )
import Control.Monad.Trans.Reader.Dependent (
    LocalOp,
    ReaderStep,
    ReaderT (..),
    ReaderTEq (..),
    ReaderTSpec (..),
    UnReaderTSpec,
    asks,
    local,
    localComp,
    localId,
 )
import Control.Monad.Trans.State.Dependent (
    StateStep,
    StateT (..),
    StateTEq (..),
    StateTSpec (..),
    UnStateTSpec,
 )
import Control.Monad.Trans.Writer.Dependent (
    UnWriterTSpec,
    WriterStep,
    WriterT (..),
    WriterTEq (..),
    WriterTSpec (..),
 )
import Data.Category.Dependent (CompFun)
import Data.Function.Dependent (id (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Either (..))

-- | Type-level bridge for 'mAsks' in reader-capable monad @m@.
type ReaderAsksOp :: forall (r :: Type) (m :: Type -> Type) (a :: Type) -> (r %U -> a) -> MonadSpec m a
type family ReaderAsksOp r m a g

-- | Type-level bridge for 'mAsk' defined as @asks id@.
type ReaderAskOp :: forall (r :: Type) (m :: Type -> Type). MonadSpec m r
type ReaderAskOp @r @m = ReaderAsksOp r m r id

-- | Type-level bridge for 'mLocal' in reader-capable monad @m@.
type ReaderLocalOp ::
    forall (r :: Type) (m :: Type -> Type) (a :: Type) ->
    (r %U -> r) ->
    MonadSpec m a ->
    MonadSpec m a
type family ReaderLocalOp r m a f mx

-- | Type-level map continuation @\x -> PureOp m r (f x)@.
type ReaderMapCont :: forall (r :: Type) (m :: Type -> Type). (r %U -> r) -> r %U -> MonadSpec m r
type ReaderMapCont @r @m f = \x -> PureOp m r (f x)

-- | Constant continuation ignoring the environment value.
type ReaderConstCont :: forall (r :: Type) (m :: Type -> Type) (a :: Type). MonadSpec m a -> r %U -> MonadSpec m a
type ReaderConstCont @r @m @a mx = \_ -> mx

-- | Computational mtl-style reader capability class without proof methods.
class (LawfulMonadCore m) => LawfulMonadReaderCore (r :: Type) (m :: Type -> Type) | m -> r where
    -- | Project a value from the ambient read-only environment.
    mAsks :: forall a. (r -> a) -> m a

    -- | Run a computation under a locally transformed environment.
    mLocal :: forall a. (r -> r) -> m a -> m a

-- | Lawful mtl-style reader capability class with verified laws.
class (LawfulMonad m, LawfulMonadReaderCore r m) => LawfulMonadReader (r :: Type) (m :: Type -> Type) | m -> r where
    -- | Reader law: @local id mx == mx@.
    mrLocalId :: forall a. forall (mx :: MonadSpec m a) -> MonadEq m a (ReaderLocalOp r m a id mx) mx

    -- | Reader law: @local f (local g mx) == local (g . f) mx@.
    mrLocalComp ::
        forall a.
        forall (f :: r %U -> r) (g :: r %U -> r) (mx :: MonadSpec m a) ->
        MonadEq
            m
            a
            (ReaderLocalOp r m a f (ReaderLocalOp r m a g mx))
            (ReaderLocalOp r m a (CompFun g f) mx)

    -- | Pointwise congruence of 'ReaderAsksOp'.
    mrAsksCong ::
        forall a.
        forall (f :: r %U -> a) (g :: r %U -> a) ->
        (foreach (env :: r) -> f env :~: g env) ->
        MonadEq m a (ReaderAsksOp r m a f) (ReaderAsksOp r m a g)

    -- | Reader law: @local f (asks g) == asks (g . f)@.
    mrLocalAsks ::
        forall a.
        forall (f :: r %U -> r) (g :: r %U -> a) ->
        MonadEq m a (ReaderLocalOp r m a f (ReaderAsksOp r m a g)) (ReaderAsksOp r m a (CompFun g f))

    -- | Reduction law: if @k (g env) == pure (h env)@ for every @env@, then @asks g >>= k == asks h@.
    mrAsksBindPure ::
        forall a b.
        forall (g :: r %U -> a) (k :: a %U -> MonadSpec m b) (h :: r %U -> b) ->
        (foreach (env :: r) -> MonadEq m b (k (g env)) (PureOp m b (h env))) ->
        MonadEq m b (BindOp m a b (ReaderAsksOp r m a g) k) (ReaderAsksOp r m b h)

    -- | Elimination law: if @k (g env) == my@ for every @env@, then @asks g >>= k == my@.
    mrAsksBindConst ::
        forall a b.
        forall (g :: r %U -> a) (k :: a %U -> MonadSpec m b) (my :: MonadSpec m b) ->
        (foreach (env :: r) -> MonadEq m b (k (g env)) my) ->
        MonadEq m b (BindOp m a b (ReaderAsksOp r m a g) k) my

-- | Read the full ambient environment.
mAsk :: forall r m. (LawfulMonadReaderCore r m) => m r
mAsk = mAsks id
{-# INLINE mAsk #-}

-- | Derived Reader law: @local f ask == ask >>= (pure . f)@.
mrAskLocal ::
    forall r m (f :: r %U -> r).
    (LawfulMonadReader r m) =>
    MonadEq
        m
        r
        (ReaderLocalOp r m r f (ReaderAskOp @r @m))
        (BindOp m r r (ReaderAskOp @r @m) (ReaderMapCont @r @m f))
mrAskLocal =
    mTrans
        (type (ReaderLocalOp r m r f (ReaderAsksOp r m r id)))
        (type (ReaderAsksOp r m r (CompFun id f)))
        (type (BindOp m r r (ReaderAsksOp r m r id) (ReaderMapCont @r @m f)))
        (mrLocalAsks @r @m f id)
        ( mSym
            (type (BindOp m r r (ReaderAsksOp r m r id) (ReaderMapCont @r @m f)))
            (type (ReaderAsksOp r m r (CompFun id f)))
            ( mrAsksBindPure
                id
                (type (ReaderMapCont @r @m f))
                (type (CompFun id f))
                (\env -> mRefl (type (PureOp m r (f env))))
            )
        )

-- | Derived Reader law: @ask >>= (\_ -> mx) == mx@.
mrAskBindDrop ::
    forall r m a (mx :: MonadSpec m a).
    (LawfulMonadReader r m) =>
    MonadEq m a (BindOp m r a (ReaderAskOp @r @m) (ReaderConstCont @r @m @a mx)) mx
mrAskBindDrop =
    mrAsksBindConst
        id
        (type (ReaderConstCont @r @m @a mx))
        mx
        (\_ -> mRefl mx)

-- Base instance: ReaderT r m

-- | Lift propositional equality on values to 'MonadEq' on 'PureOp'.
eqPure ::
    forall m a (x :: a) (y :: a).
    (LawfulMonad m) =>
    x :~: y ->
    MonadEq m a (PureOp m a x) (PureOp m a y)
eqPure Refl = mRefl (type (PureOp m a x))

type instance ReaderAsksOp r (ReaderT r m) a g = MkReaderTSpec (\env -> PureOp m a (g env))
type instance ReaderLocalOp r (ReaderT r m) a f mx = LocalOp @r @m @a f mx

instance (LawfulMonadCore m) => LawfulMonadReaderCore r (ReaderT r m) where
    mAsks = asks
    {-# INLINE mAsks #-}
    mLocal = local
    {-# INLINE mLocal #-}

instance (LawfulMonad m) => LawfulMonadReader r (ReaderT r m) where
    mrLocalId @a mx = localId @r @m @a @mx
    mrLocalComp @a f g mx = localComp @r @m @a @f @g @mx
    mrAsksCong @a f g eq =
        MkReaderTEq (\env -> eqPure @m @a @(f env) @(g env) (eq env))
    mrLocalAsks @a f g = MkReaderTEq (\env -> mRefl (type (PureOp m a (g (f env)))))
    mrAsksBindPure @a @b g k h eq =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m a b (PureOp m a (g env)) (ReaderStep @r @m @a @b k env)))
                    (type (UnReaderTSpec (k (g env)) env))
                    (type (PureOp m b (h env)))
                    (mLeftId (type (g env)) (type (ReaderStep @r @m @a @b k env)))
                    (case eq env of MkReaderTEq eqEnv -> eqEnv env)
            )
    mrAsksBindConst @a @b g k my eq =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m a b (PureOp m a (g env)) (ReaderStep @r @m @a @b k env)))
                    (type (UnReaderTSpec (k (g env)) env))
                    (type (UnReaderTSpec my env))
                    (mLeftId (type (g env)) (type (ReaderStep @r @m @a @b k env)))
                    (case eq env of MkReaderTEq eqEnv -> eqEnv env)
            )

-- Lifting instance: IdentityT m

type instance ReaderAsksOp r (IdentityT m) a g = MkIdentityTSpec (ReaderAsksOp r m a g)
type instance ReaderLocalOp r (IdentityT m) a f mx = MkIdentityTSpec (ReaderLocalOp r m a f (UnIdentityTSpec mx))

instance (LawfulMonadReaderCore r m) => LawfulMonadReaderCore r (IdentityT m) where
    mAsks g = MkIdentityT (mAsks g)
    {-# INLINE mAsks #-}
    mLocal f (MkIdentityT mx) = MkIdentityT (mLocal f mx)
    {-# INLINE mLocal #-}

instance (LawfulMonadReader r m) => LawfulMonadReader r (IdentityT m) where
    mrLocalId mx = MkIdentityTEq (mrLocalId (type (UnIdentityTSpec mx)))
    mrLocalComp f g mx = MkIdentityTEq (mrLocalComp f g (type (UnIdentityTSpec mx)))
    mrAsksCong f g eq = MkIdentityTEq (mrAsksCong @r @m f g eq)
    mrLocalAsks f g = MkIdentityTEq (mrLocalAsks @r @m f g)
    mrAsksBindPure @a @b g k h eq =
        MkIdentityTEq
            ( mrAsksBindPure
                g
                (type (IdentityStep @m @a @b k))
                h
                (\env -> case eq env of MkIdentityTEq e -> e)
            )
    mrAsksBindConst @a @b g k my eq =
        MkIdentityTEq
            ( mrAsksBindConst
                g
                (type (IdentityStep @m @a @b k))
                (type (UnIdentityTSpec my))
                (\env -> case eq env of MkIdentityTEq e -> e)
            )

-- Lifting instance: StateT s m

-- | Pair a reader projection with a fixed state value.
type StateAsksFn :: forall (r :: Type) (a :: Type) (s :: Type). (r %U -> a) -> s -> r %U -> (a, s)
type StateAsksFn @r @a @s g st = \env -> '(g env, st)

type instance
    ReaderAsksOp r (StateT s m) a g =
        MkStateTSpec (\st -> ReaderAsksOp r m (a, s) (StateAsksFn @r @a @s g st))
type instance
    ReaderLocalOp r (StateT s m) a f mx =
        MkStateTSpec (\st -> ReaderLocalOp r m (a, s) f (UnStateTSpec mx st))

instance (LawfulMonadReaderCore r m) => LawfulMonadReaderCore r (StateT s m) where
    mAsks g = MkStateT (\st -> mAsks (\env -> (g env, st)))
    {-# INLINE mAsks #-}
    mLocal f (MkStateT run) = MkStateT (\st -> mLocal f (run st))
    {-# INLINE mLocal #-}

instance (LawfulMonadReader r m) => LawfulMonadReader r (StateT s m) where
    mrLocalId mx = MkStateTEq (\st -> mrLocalId (type (UnStateTSpec mx st)))
    mrLocalComp f g mx = MkStateTEq (\st -> mrLocalComp f g (type (UnStateTSpec mx st)))
    mrAsksCong @a f g eq =
        MkStateTEq
            ( \st ->
                mrAsksCong
                    @r
                    @m
                    (type (StateAsksFn @r @a @s f st))
                    (type (StateAsksFn @r @a @s g st))
                    (\env -> case eq env of Refl -> Refl)
            )
    mrLocalAsks @a f g =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (ReaderLocalOp r m (a, s) f (ReaderAsksOp r m (a, s) (StateAsksFn @r @a @s g st))))
                    (type (ReaderAsksOp r m (a, s) (CompFun (StateAsksFn @r @a @s g st) f)))
                    (type (ReaderAsksOp r m (a, s) (StateAsksFn @r @a @s (CompFun g f) st)))
                    (mrLocalAsks @r @m f (type (StateAsksFn @r @a @s g st)))
                    ( mrAsksCong
                        @r
                        @m
                        (type (CompFun (StateAsksFn @r @a @s g st) f))
                        (type (StateAsksFn @r @a @s (CompFun g f) st))
                        (\_ -> Refl)
                    )
            )
    mrAsksBindPure @a @b g k h eq =
        MkStateTEq
            ( \st ->
                mrAsksBindPure
                    (type (StateAsksFn @r @a @s g st))
                    (type (StateStep @s @m @a @b k))
                    (type (StateAsksFn @r @b @s h st))
                    (\env -> case eq env of MkStateTEq eqSt -> eqSt st)
            )
    mrAsksBindConst @a @b g k my eq =
        MkStateTEq
            ( \st ->
                mrAsksBindConst
                    (type (StateAsksFn @r @a @s g st))
                    (type (StateStep @s @m @a @b k))
                    (type (UnStateTSpec my st))
                    (\env -> case eq env of MkStateTEq eqSt -> eqSt st)
            )

-- Lifting instance: ExceptT e m

-- | Wrap a reader projection in 'Right'.
type ExceptAsksFn :: forall (e :: Type) (r :: Type) (a :: Type). (r %U -> a) -> r %U -> Either e a
type ExceptAsksFn @e @r @a g = \env -> Right (g env)

type instance
    ReaderAsksOp r (ExceptT e m) a g =
        MkExceptTSpec (ReaderAsksOp r m (Either e a) (ExceptAsksFn @e @r @a g))
type instance
    ReaderLocalOp r (ExceptT e m) a f mx =
        MkExceptTSpec (ReaderLocalOp r m (Either e a) f (UnExceptTSpec mx))

instance (LawfulMonadReaderCore r m) => LawfulMonadReaderCore r (ExceptT e m) where
    mAsks g = MkExceptT (mAsks (\env -> Right (g env)))
    {-# INLINE mAsks #-}
    mLocal f (MkExceptT mx) = MkExceptT (mLocal f mx)
    {-# INLINE mLocal #-}

instance (LawfulMonadReader r m) => LawfulMonadReader r (ExceptT e m) where
    mrLocalId mx = MkExceptTEq (mrLocalId (type (UnExceptTSpec mx)))
    mrLocalComp f g mx = MkExceptTEq (mrLocalComp f g (type (UnExceptTSpec mx)))
    mrAsksCong @a f g eq =
        MkExceptTEq
            ( mrAsksCong
                @r
                @m
                (type (ExceptAsksFn @e @r @a f))
                (type (ExceptAsksFn @e @r @a g))
                (\env -> case eq env of Refl -> Refl)
            )
    mrLocalAsks @a f g =
        MkExceptTEq
            ( mTrans
                (type (ReaderLocalOp r m (Either e a) f (ReaderAsksOp r m (Either e a) (ExceptAsksFn @e @r @a g))))
                (type (ReaderAsksOp r m (Either e a) (CompFun (ExceptAsksFn @e @r @a g) f)))
                (type (ReaderAsksOp r m (Either e a) (ExceptAsksFn @e @r @a (CompFun g f))))
                (mrLocalAsks @r @m f (type (ExceptAsksFn @e @r @a g)))
                ( mrAsksCong
                    @r
                    @m
                    (type (CompFun (ExceptAsksFn @e @r @a g) f))
                    (type (ExceptAsksFn @e @r @a (CompFun g f)))
                    (\_ -> Refl)
                )
            )
    mrAsksBindPure @a @b g k h eq =
        MkExceptTEq
            ( mrAsksBindPure
                (type (ExceptAsksFn @e @r @a g))
                (type (ExceptStep @e @m @a @b k))
                (type (ExceptAsksFn @e @r @b h))
                (\env -> case eq env of MkExceptTEq e -> e)
            )
    mrAsksBindConst @a @b g k my eq =
        MkExceptTEq
            ( mrAsksBindConst
                (type (ExceptAsksFn @e @r @a g))
                (type (ExceptStep @e @m @a @b k))
                (type (UnExceptTSpec my))
                (\env -> case eq env of MkExceptTEq e -> e)
            )

-- Lifting instance: WriterT w m

-- | Pair a reader projection with the current writer accumulator.
type WriterAsksFn :: forall (r :: Type) (a :: Type) (w :: Type). (r %U -> a) -> w -> r %U -> (a, w)
type WriterAsksFn @r @a @w g acc = \env -> '(g env, acc)

type instance
    ReaderAsksOp r (WriterT w m) a g =
        MkWriterTSpec (\acc -> ReaderAsksOp r m (a, w) (WriterAsksFn @r @a @w g acc))
type instance
    ReaderLocalOp r (WriterT w m) a f mx =
        MkWriterTSpec (\acc -> ReaderLocalOp r m (a, w) f (UnWriterTSpec mx acc))

instance (LawfulMonadReaderCore r m) => LawfulMonadReaderCore r (WriterT w m) where
    mAsks g = MkWriterT (\acc -> mAsks (\env -> (g env, acc)))
    {-# INLINE mAsks #-}
    mLocal f (MkWriterT run) = MkWriterT (\acc -> mLocal f (run acc))
    {-# INLINE mLocal #-}

instance (LawfulMonadReader r m) => LawfulMonadReader r (WriterT w m) where
    mrLocalId mx = MkWriterTEq (\acc -> mrLocalId (type (UnWriterTSpec mx acc)))
    mrLocalComp f g mx = MkWriterTEq (\acc -> mrLocalComp f g (type (UnWriterTSpec mx acc)))
    mrAsksCong @a f g eq =
        MkWriterTEq
            ( \acc ->
                mrAsksCong
                    @r
                    @m
                    (type (WriterAsksFn @r @a @w f acc))
                    (type (WriterAsksFn @r @a @w g acc))
                    (\env -> case eq env of Refl -> Refl)
            )
    mrLocalAsks @a f g =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (ReaderLocalOp r m (a, w) f (ReaderAsksOp r m (a, w) (WriterAsksFn @r @a @w g acc))))
                    (type (ReaderAsksOp r m (a, w) (CompFun (WriterAsksFn @r @a @w g acc) f)))
                    (type (ReaderAsksOp r m (a, w) (WriterAsksFn @r @a @w (CompFun g f) acc)))
                    (mrLocalAsks @r @m f (type (WriterAsksFn @r @a @w g acc)))
                    ( mrAsksCong
                        @r
                        @m
                        (type (CompFun (WriterAsksFn @r @a @w g acc) f))
                        (type (WriterAsksFn @r @a @w (CompFun g f) acc))
                        (\_ -> Refl)
                    )
            )
    mrAsksBindPure @a @b g k h eq =
        MkWriterTEq
            ( \acc ->
                mrAsksBindPure
                    (type (WriterAsksFn @r @a @w g acc))
                    (type (WriterStep @w @m @a @b k))
                    (type (WriterAsksFn @r @b @w h acc))
                    (\env -> case eq env of MkWriterTEq eqAcc -> eqAcc acc)
            )
    mrAsksBindConst @a @b g k my eq =
        MkWriterTEq
            ( \acc ->
                mrAsksBindConst
                    (type (WriterAsksFn @r @a @w g acc))
                    (type (WriterStep @w @m @a @b k))
                    (type (UnWriterTSpec my acc))
                    (\env -> case eq env of MkWriterTEq eqAcc -> eqAcc acc)
            )
