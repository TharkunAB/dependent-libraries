{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Verified reader monad transformer ('ReaderT') with FunExt-free pointwise
monad laws, transformer lifting laws, and Reader algebraic laws ('localId',
'localComp', 'askLocal', 'askBindDrop').
-}
module Control.Monad.Trans.Reader.Dependent (
    -- * ReaderT type and equivalence
    ReaderT (..),
    runReaderT,
    ReaderTSpec (..),
    UnReaderTSpec,
    ReaderTEq (..),
    ReaderTWitness (..),
    ReaderStep,

    -- * Reader operations and type-level bridges
    ask,
    asks,
    local,
    AskOp,
    LocalOp,
    ConstCont,

    -- * Verified Reader algebraic laws
    localId,
    localComp,
    askLocal,
    askBindDrop,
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
import Data.Category.Dependent (CompFun)
import Data.Function.Dependent (id (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Prelude ()

-- | Zero-cost reader monad transformer threading a read-only environment @r@ over monad @m@.
newtype ReaderT (r :: Type) (m :: Type -> Type) (a :: Type) = MkReaderT (r -> m a)

-- | Execute a 'ReaderT' computation against environment @r@.
runReaderT :: forall r m a. ReaderT r m a -> r -> m a
runReaderT (MkReaderT f) = f
{-# INLINE runReaderT #-}

-- | Proof-only type-level specification carrier for 'ReaderT'.
type ReaderTSpec :: Type -> (Type -> Type) -> Type -> Type
data ReaderTSpec r m a = MkReaderTSpec (r %U -> MonadSpec m a)

-- | Type-level projection of the function inside 'ReaderTSpec'.
type UnReaderTSpec :: forall (r :: Type) (m :: Type -> Type) (a :: Type). ReaderTSpec r m a -> r %U -> MonadSpec m a
type family UnReaderTSpec x where
    UnReaderTSpec (MkReaderTSpec f) = f

-- | Pointwise setoid equivalence on 'ReaderT' specifications (no FunExt axiom).
type ReaderTEq :: forall (r :: Type) (m :: Type -> Type) (a :: Type) -> ReaderTSpec r m a -> ReaderTSpec r m a -> Type
data ReaderTEq r m a x y where
    MkReaderTEq ::
        forall {r} {m :: Type -> Type} {a} {x :: ReaderTSpec r m a} {y :: ReaderTSpec r m a}.
        (foreach (env :: r) -> MonadEq m a (UnReaderTSpec x env) (UnReaderTSpec y env)) ->
        ReaderTEq r m a x y

-- | Type-level continuation passing environment @env@ into each 'ReaderTSpec' result.
type ReaderStep ::
    forall (r :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> ReaderTSpec r m b) -> r -> a %U -> MonadSpec m b
type ReaderStep @r @m @a @b k env = \x -> UnReaderTSpec (k x) env

-- | Proof witness for a 'ReaderT' specification.
type ReaderTWitness :: forall (r :: Type) (m :: Type -> Type) (a :: Type) -> ReaderTSpec r m a -> Type
data ReaderTWitness r m a mx where
    ReaderTW ::
        forall {r} {m :: Type -> Type} {a} (f :: r %U -> MonadSpec m a).
        (foreach (env :: r) -> MonadWitness m a (f env)) ->
        ReaderTWitness r m a (MkReaderTSpec f)

type instance MonadSpec (ReaderT r m) a = ReaderTSpec r m a
type instance MonadWitness (ReaderT r m) a mx = ReaderTWitness r m a mx
type instance MonadEq (ReaderT r m) a x y = ReaderTEq r m a x y
type instance PureOp (ReaderT r m) a x = MkReaderTSpec (\_ -> PureOp m a x)
type instance
    BindOp (ReaderT r m) a b mx k =
        MkReaderTSpec (\env -> BindOp m a b (UnReaderTSpec mx env) (ReaderStep @r @m @a @b k env))
type instance LiftOp (ReaderT r) m a mx = MkReaderTSpec (\_ -> mx)

instance (LawfulMonadCore m) => LawfulMonadCore (ReaderT r m) where
    mPure x = MkReaderT (\_ -> mPure x)
    {-# INLINE mPure #-}
    mBind (MkReaderT f) k = MkReaderT (\env -> mBind (f env) (\x -> runReaderT (k x) env))
    {-# INLINE mBind #-}

instance (LawfulMonad m) => LawfulMonad (ReaderT r m) where
    mPureW x = ReaderTW (\_ -> mPureW @m x)
    mRefl x = MkReaderTEq (\env -> mRefl (type (UnReaderTSpec x env)))
    mSym x y (MkReaderTEq eq) =
        MkReaderTEq (\env -> mSym (type (UnReaderTSpec x env)) (type (UnReaderTSpec y env)) (eq env))
    mTrans x y z (MkReaderTEq eq1) (MkReaderTEq eq2) =
        MkReaderTEq (\env -> mTrans (type (UnReaderTSpec x env)) (type (UnReaderTSpec y env)) (type (UnReaderTSpec z env)) (eq1 env) (eq2 env))
    mBindCongL @a @b mx my k (MkReaderTEq eq) =
        MkReaderTEq
            (\env -> mBindCongL (type (UnReaderTSpec mx env)) (type (UnReaderTSpec my env)) (type (ReaderStep @r @m @a @b k env)) (eq env))
    mBindCong @a @b _ my f g (ReaderTW @fn w) (MkReaderTEq eq) fg =
        MkReaderTEq
            ( \env ->
                mBindCong
                    (type (fn env))
                    (type (UnReaderTSpec my env))
                    (type (ReaderStep @r @m @a @b f env))
                    (type (ReaderStep @r @m @a @b g env))
                    (w env)
                    (eq env)
                    (\x -> case fg x of MkReaderTEq eqK -> eqK env)
            )
    mLeftId @a @b x k =
        MkReaderTEq (\env -> mLeftId x (type (ReaderStep @r @m @a @b k env)))
    mRightId @a _ (ReaderTW @fn w) =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m a a (fn env) (ReaderStep @r @m @a @a (PureFun (ReaderT r m) a) env)))
                    (type (BindOp m a a (fn env) (PureFun m a)))
                    (type (fn env))
                    ( mBindCong
                        (type (fn env))
                        (type (fn env))
                        (type (ReaderStep @r @m @a @a (PureFun (ReaderT r m) a) env))
                        (type (PureFun m a))
                        (w env)
                        (mRefl (type (fn env)))
                        (\x -> mRefl (type (PureOp m a x)))
                    )
                    (mRightId @m @a (type (fn env)) (w env))
            )
    mAssoc @a @b @c f g _ (ReaderTW @fn w) =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m b c (BindOp m a b (fn env) (ReaderStep @r @m @a @b f env)) (ReaderStep @r @m @b @c g env)))
                    (type (BindOp m a c (fn env) (BindComp @m @a @b @c (ReaderStep @r @m @a @b f env) (ReaderStep @r @m @b @c g env))))
                    (type (BindOp m a c (fn env) (ReaderStep @r @m @a @c (BindComp @(ReaderT r m) @a @b @c f g) env)))
                    (mAssoc (type (ReaderStep @r @m @a @b f env)) (type (ReaderStep @r @m @b @c g env)) (type (fn env)) (w env))
                    ( mBindCong
                        (type (fn env))
                        (type (fn env))
                        (type (BindComp @m @a @b @c (ReaderStep @r @m @a @b f env) (ReaderStep @r @m @b @c g env)))
                        (type (ReaderStep @r @m @a @c (BindComp @(ReaderT r m) @a @b @c f g) env))
                        (w env)
                        (mRefl (type (fn env)))
                        (\x -> mRefl (type (BindOp m b c (UnReaderTSpec (f x) env) (ReaderStep @r @m @b @c g env))))
                    )
            )

instance LawfulMonadTransCore (ReaderT r) where
    tLift mx = MkReaderT (\_ -> mx)
    {-# INLINE tLift #-}

instance LawfulMonadTrans (ReaderT r) where
    liftReturn @m @a x = MkReaderTEq (\_ -> mRefl (type (PureOp m a x)))
    liftBind @m @a @b k mx w =
        MkReaderTEq
            ( \env ->
                mBindCong
                    (type mx)
                    (type mx)
                    k
                    (type (ReaderStep @r @m @a @b (LiftComp @(ReaderT r) @m @a @b k) env))
                    w
                    (mRefl (type mx))
                    (\x -> mRefl (type (k x)))
            )

-- | Read the current environment.
ask :: forall r m. (LawfulMonadCore m) => ReaderT r m r
ask = MkReaderT mPure
{-# INLINE ask #-}

-- | Project a value from the current environment.
asks :: forall r m a. (LawfulMonadCore m) => (r -> a) -> ReaderT r m a
asks f = MkReaderT (\env -> mPure (f env))
{-# INLINE asks #-}

-- | Run a 'ReaderT' computation under a modified environment.
local :: forall r m a. (r -> r) -> ReaderT r m a -> ReaderT r m a
local f (MkReaderT g) = MkReaderT (\env -> g (f env))
{-# INLINE local #-}

-- | Type-level bridge for 'ask'.
type AskOp :: forall (r :: Type) (m :: Type -> Type). ReaderTSpec r m r
type AskOp @r @m = MkReaderTSpec (\env -> PureOp m r env)

-- | Type-level bridge for 'local'.
type LocalOp ::
    forall (r :: Type) (m :: Type -> Type) (a :: Type).
    (r %U -> r) -> ReaderTSpec r m a -> ReaderTSpec r m a
type LocalOp @r @m @a f mx = MkReaderTSpec (\env -> UnReaderTSpec mx (f env))

-- | Constant continuation ignoring its input.
type ConstCont :: forall (a :: Type) (b :: Type). b -> a %U -> b
type ConstCont @a @b y = \_ -> y

-- | Reader law: @local id mx == mx@.
localId ::
    forall r m a (mx :: ReaderTSpec r m a).
    (LawfulMonad m) =>
    MonadEq (ReaderT r m) a (LocalOp @r @m @a id mx) mx
localId = MkReaderTEq (\env -> mRefl (type (UnReaderTSpec mx env)))

-- | Reader law: @local f (local g mx) == local (g . f) mx@.
localComp ::
    forall r m a (f :: r %U -> r) (g :: r %U -> r) (mx :: ReaderTSpec r m a).
    (LawfulMonad m) =>
    MonadEq (ReaderT r m) a (LocalOp @r @m @a f (LocalOp @r @m @a g mx)) (LocalOp @r @m @a (CompFun g f) mx)
localComp = MkReaderTEq (\env -> mRefl (type (UnReaderTSpec mx (g (f env)))))

-- | Type-level map over 'ask': @\x -> PureOp (ReaderT r m) r (f x)@.
type AskMapCont :: forall (r :: Type) (m :: Type -> Type). (r %U -> r) -> r %U -> ReaderTSpec r m r
type AskMapCont @r @m f = \x -> PureOp (ReaderT r m) r (f x)

-- | Reader law: @local f ask == ask >>= (pure . f)@.
askLocal ::
    forall r m (f :: r %U -> r).
    (LawfulMonad m) =>
    MonadEq
        (ReaderT r m)
        r
        (LocalOp @r @m @r f (AskOp @r @m))
        (BindOp (ReaderT r m) r r (AskOp @r @m) (AskMapCont @r @m f))
askLocal =
    MkReaderTEq
        ( \env ->
            mSym
                (type (BindOp m r r (PureOp m r env) (ReaderStep @r @m @r @r (AskMapCont @r @m f) env)))
                (type (PureOp m r (f env)))
                (mLeftId env (type (ReaderStep @r @m @r @r (AskMapCont @r @m f) env)))
        )

-- | Reader law: @ask >>= (\_ -> mx) == mx@.
askBindDrop ::
    forall r m a (mx :: ReaderTSpec r m a).
    (LawfulMonad m) =>
    MonadEq
        (ReaderT r m)
        a
        (BindOp (ReaderT r m) r a (AskOp @r @m) (ConstCont @r @(ReaderTSpec r m a) mx))
        mx
askBindDrop =
    MkReaderTEq
        ( \env ->
            mLeftId env (type (ReaderStep @r @m @r @a (ConstCont @r @(ReaderTSpec r m a) mx) env))
        )
