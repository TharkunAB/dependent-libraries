{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Verified exception monad transformer ('ExceptT') with FunExt-free setoid
monad laws, transformer lifting laws, and exception algebraic laws
('throwBind', 'catchPure', 'catchThrow', 'catchAssoc').
-}
module Control.Monad.Trans.Except.Dependent (
    -- * ExceptT type and equivalence
    ExceptT (..),
    runExceptT,
    ExceptTSpec (..),
    UnExceptTSpec,
    ExceptTEq (..),
    ExceptTWitness (..),
    RunExceptStep,
    ExceptStep,
    ExceptLiftCont,

    -- * Exception operations and type-level bridges
    throwE,
    catchE,
    withExceptT,
    noteExceptT,
    hoistEither,
    decExceptT,
    guardExceptT,
    exceptT,
    ThrowOp,
    RunCatchStep,
    CatchStep,
    CatchOp,
    RunWithExceptStep,
    WithExceptStep,
    WithExceptOp,
    ErrorId,
    ErrorComp,
    NoteEither,
    NoteExceptOp,
    HoistEitherOp,

    -- * Verified exception algebraic laws
    throwBind,
    catchPure,
    catchThrow,
    catchAssoc,
    withExceptPure,
    withExceptThrow,
    withExceptId,
    withExceptComp,
    noteExceptNothing,
    noteExceptJust,
    hoistEitherLeft,
    hoistEitherRight,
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
import Data.Decision (Dec (..))
import Data.Kind (Type)
import Data.Type.Equality.Dependent (Matchability, U)
import Prelude (Bool (..), Either (..), Maybe (..))

-- | Zero-cost exception monad transformer layering error @e@ over monad @m@.
newtype ExceptT (e :: Type) (m :: Type -> Type) (a :: Type) = MkExceptT (m (Either e a))

-- | Run an 'ExceptT' computation, exposing @Either e a@ inside monad @m@.
runExceptT :: forall e m a. ExceptT e m a -> m (Either e a)
runExceptT (MkExceptT mx) = mx
{-# INLINE runExceptT #-}

-- | Proof-only type-level specification carrier for 'ExceptT'.
type ExceptTSpec :: Type -> (Type -> Type) -> Type -> Type
data ExceptTSpec e m a = MkExceptTSpec (MonadSpec m (Either e a))

-- | Type-level projection of the inner specification inside 'ExceptTSpec'.
type UnExceptTSpec :: forall (e :: Type) (m :: Type -> Type) (a :: Type). ExceptTSpec e m a -> MonadSpec m (Either e a)
type family UnExceptTSpec x where
    UnExceptTSpec (MkExceptTSpec mx) = mx

-- | Type-level 'Either' case split for 'ExceptT' bind.
type RunExceptStep ::
    forall (m :: Type -> Type) (e :: Type) (a :: Type) (b :: Type) ->
    (a %U -> ExceptTSpec e m b) ->
    Either e a ->
    MonadSpec m (Either e b)
type family RunExceptStep m e a b k res where
    RunExceptStep m e a b _ (Left err) = PureOp m (Either e b) (Left err)
    RunExceptStep m e a b k (Right val) = UnExceptTSpec (k val)

-- | Type-level lambda wrapping 'RunExceptStep' for 'BindOp'.
type ExceptStep ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> ExceptTSpec e m b) -> Either e a %U -> MonadSpec m (Either e b)
type ExceptStep @e @m @a @b k = \res -> RunExceptStep m e a b k res

-- | Type-level lift continuation wrapping each value in 'Right'.
type ExceptLiftCont :: forall (e :: Type) (m :: Type -> Type) (a :: Type). a %U -> MonadSpec m (Either e a)
type ExceptLiftCont @e @m @a = \x -> PureOp m (Either e a) (Right x)

-- | Setoid equivalence lifted through 'ExceptT'.
type ExceptTEq :: forall (e :: Type) (m :: Type -> Type) (a :: Type) -> ExceptTSpec e m a -> ExceptTSpec e m a -> Type
data ExceptTEq e m a x y where
    MkExceptTEq ::
        forall {e} {m :: Type -> Type} {a} {x :: ExceptTSpec e m a} {y :: ExceptTSpec e m a}.
        MonadEq m (Either e a) (UnExceptTSpec x) (UnExceptTSpec y) ->
        ExceptTEq e m a x y

-- | Proof witness for an 'ExceptT' specification.
type ExceptTWitness :: forall (e :: Type) (m :: Type -> Type) (a :: Type) -> ExceptTSpec e m a -> Type
data ExceptTWitness e m a mx where
    ExceptTW ::
        forall {e} {m :: Type -> Type} {a} (inner :: MonadSpec m (Either e a)).
        MonadWitness m (Either e a) inner ->
        ExceptTWitness e m a (MkExceptTSpec inner)

type instance MonadSpec (ExceptT e m) a = ExceptTSpec e m a
type instance MonadWitness (ExceptT e m) a mx = ExceptTWitness e m a mx
type instance MonadEq (ExceptT e m) a x y = ExceptTEq e m a x y
type instance PureOp (ExceptT e m) a x = MkExceptTSpec (PureOp m (Either e a) (Right x))
type instance
    BindOp (ExceptT e m) a b mx k =
        MkExceptTSpec (BindOp m (Either e a) (Either e b) (UnExceptTSpec mx) (ExceptStep @e @m @a @b k))
type instance
    LiftOp (ExceptT e) m a mx =
        MkExceptTSpec (BindOp m a (Either e a) mx (ExceptLiftCont @e @m @a))

instance (LawfulMonadCore m) => LawfulMonadCore (ExceptT e m) where
    mPure x = MkExceptT (mPure (Right x))
    {-# INLINE mPure #-}
    mBind (MkExceptT mx) k =
        MkExceptT
            ( mBind
                mx
                ( \res -> case res of
                    Left err -> mPure (Left err)
                    Right val -> runExceptT (k val)
                )
            )
    {-# INLINE mBind #-}

instance (LawfulMonad m) => LawfulMonad (ExceptT e m) where
    mPureW @a x = ExceptTW (mPureW @m @(Either e a) (Right @e @a x))
    mRefl x = MkExceptTEq (mRefl (type (UnExceptTSpec x)))
    mSym x y (MkExceptTEq eq) =
        MkExceptTEq (mSym (type (UnExceptTSpec x)) (type (UnExceptTSpec y)) eq)
    mTrans x y z (MkExceptTEq eq1) (MkExceptTEq eq2) =
        MkExceptTEq (mTrans (type (UnExceptTSpec x)) (type (UnExceptTSpec y)) (type (UnExceptTSpec z)) eq1 eq2)
    mBindCongL @a @b mx my k (MkExceptTEq eq) =
        MkExceptTEq
            (mBindCongL (type (UnExceptTSpec mx)) (type (UnExceptTSpec my)) (type (ExceptStep @e @m @a @b k)) eq)
    mBindCong @a @b _ my f g (ExceptTW @inner w) (MkExceptTEq eq) fg =
        MkExceptTEq
            ( mBindCong
                (type inner)
                (type (UnExceptTSpec my))
                (type (ExceptStep @e @m @a @b f))
                (type (ExceptStep @e @m @a @b g))
                w
                eq
                ( \res -> case res of
                    Left err -> mRefl (type (PureOp m (Either e b) (Left err)))
                    Right val -> case fg val of MkExceptTEq eqK -> eqK
                )
            )
    mLeftId @a @b x k =
        MkExceptTEq (mLeftId (type (Right x)) (type (ExceptStep @e @m @a @b k)))
    mRightId @a _ (ExceptTW @inner w) =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e a) (Either e a) inner (ExceptStep @e @m @a @a (PureFun (ExceptT e m) a))))
                (type (BindOp m (Either e a) (Either e a) inner (PureFun m (Either e a))))
                (type inner)
                ( mBindCong
                    (type inner)
                    (type inner)
                    (type (ExceptStep @e @m @a @a (PureFun (ExceptT e m) a)))
                    (type (PureFun m (Either e a)))
                    w
                    (mRefl (type inner))
                    ( \res -> case res of
                        Left err -> mRefl (type (PureOp m (Either e a) (Left err)))
                        Right val -> mRefl (type (PureOp m (Either e a) (Right val)))
                    )
                )
                (mRightId @m @(Either e a) (type inner) w)
            )
    mAssoc @a @b @c f g _ (ExceptTW @inner w) =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e b) (Either e c) (BindOp m (Either e a) (Either e b) inner (ExceptStep @e @m @a @b f)) (ExceptStep @e @m @b @c g)))
                (type (BindOp m (Either e a) (Either e c) inner (BindComp @m @(Either e a) @(Either e b) @(Either e c) (ExceptStep @e @m @a @b f) (ExceptStep @e @m @b @c g))))
                (type (BindOp m (Either e a) (Either e c) inner (ExceptStep @e @m @a @c (BindComp @(ExceptT e m) @a @b @c f g))))
                ( mAssoc
                    (type (ExceptStep @e @m @a @b f))
                    (type (ExceptStep @e @m @b @c g))
                    (type inner)
                    w
                )
                ( mBindCong
                    (type inner)
                    (type inner)
                    (type (BindComp @m @(Either e a) @(Either e b) @(Either e c) (ExceptStep @e @m @a @b f) (ExceptStep @e @m @b @c g)))
                    (type (ExceptStep @e @m @a @c (BindComp @(ExceptT e m) @a @b @c f g)))
                    w
                    (mRefl (type inner))
                    ( \res -> case res of
                        Left err ->
                            mLeftId (type (Left err)) (type (ExceptStep @e @m @b @c g))
                        Right val ->
                            mRefl
                                (type (BindOp m (Either e b) (Either e c) (UnExceptTSpec (f val)) (ExceptStep @e @m @b @c g)))
                    )
                )
            )

instance LawfulMonadTransCore (ExceptT e) where
    tLift mx = MkExceptT (mBind mx (\x -> mPure (Right x)))
    {-# INLINE tLift #-}

instance LawfulMonadTrans (ExceptT e) where
    liftReturn @m @a x =
        MkExceptTEq (mLeftId x (type (ExceptLiftCont @e @m @a)))
    liftBind @m @a @b k mx w =
        MkExceptTEq
            ( mTrans
                (type (BindOp m b (Either e b) (BindOp m a b mx k) (ExceptLiftCont @e @m @b)))
                (type (BindOp m a (Either e b) mx (BindComp @m @a @b @(Either e b) k (ExceptLiftCont @e @m @b))))
                (type (BindOp m (Either e a) (Either e b) (BindOp m a (Either e a) mx (ExceptLiftCont @e @m @a)) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k))))
                (mAssoc k (type (ExceptLiftCont @e @m @b)) (type mx) w)
                ( mSym
                    (type (BindOp m (Either e a) (Either e b) (BindOp m a (Either e a) mx (ExceptLiftCont @e @m @a)) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k))))
                    (type (BindOp m a (Either e b) mx (BindComp @m @a @b @(Either e b) k (ExceptLiftCont @e @m @b))))
                    ( mTrans
                        (type (BindOp m (Either e a) (Either e b) (BindOp m a (Either e a) mx (ExceptLiftCont @e @m @a)) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k))))
                        (type (BindOp m a (Either e b) mx (BindComp @m @a @(Either e a) @(Either e b) (ExceptLiftCont @e @m @a) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k)))))
                        (type (BindOp m a (Either e b) mx (BindComp @m @a @b @(Either e b) k (ExceptLiftCont @e @m @b))))
                        ( mAssoc
                            (type (ExceptLiftCont @e @m @a))
                            (type (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k)))
                            (type mx)
                            w
                        )
                        ( mBindCong
                            (type mx)
                            (type mx)
                            (type (BindComp @m @a @(Either e a) @(Either e b) (ExceptLiftCont @e @m @a) (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k))))
                            (type (BindComp @m @a @b @(Either e b) k (ExceptLiftCont @e @m @b)))
                            w
                            (mRefl (type mx))
                            ( \x ->
                                mLeftId
                                    (type (Right x))
                                    (type (ExceptStep @e @m @a @b (LiftComp @(ExceptT e) @m @a @b k)))
                            )
                        )
                    )
                )
            )

-- | Abort computation with error @err@.
throwE :: forall e m a. (LawfulMonadCore m) => e -> ExceptT e m a
throwE err = MkExceptT (mPure (Left err))
{-# INLINE throwE #-}

-- | Handle an error raised by an 'ExceptT' computation.
catchE :: forall e m a. (LawfulMonadCore m) => ExceptT e m a -> (e -> ExceptT e m a) -> ExceptT e m a
catchE (MkExceptT mx) h =
    MkExceptT
        ( mBind
            mx
            ( \res -> case res of
                Left err -> runExceptT (h err)
                Right val -> mPure (Right val)
            )
        )
{-# INLINE catchE #-}

-- | Map a structured error transformation @f :: e -> e'@ over an 'ExceptT' computation.
withExceptT :: forall e e' m a. (LawfulMonadCore m) => (e -> e') -> ExceptT e m a -> ExceptT e' m a
withExceptT f (MkExceptT mx) =
    MkExceptT
        ( mBind
            mx
            ( \res -> case res of
                Left err -> mPure (Left (f err))
                Right val -> mPure (Right val)
            )
        )
{-# INLINE withExceptT #-}

-- | Lift a 'Maybe' into 'ExceptT', attaching structured error @err@ on 'Nothing'.
noteExceptT :: forall e m a. (LawfulMonadCore m) => e -> Maybe a -> ExceptT e m a
noteExceptT err Nothing = throwE err
noteExceptT _ (Just x) = mPure x
{-# INLINE noteExceptT #-}

-- | Lift a pure 'Either' value directly into 'ExceptT'.
hoistEither :: forall e m a. (LawfulMonadCore m) => Either e a -> ExceptT e m a
hoistEither res = MkExceptT (mPure res)
{-# INLINE hoistEither #-}

-- | Lift a 'Dec' decision into 'ExceptT', failing with structured error @err@ on 'No'.
decExceptT :: forall e m p. (LawfulMonadCore m) => e -> Dec p -> ExceptT e m p
decExceptT err (No _) = throwE err
decExceptT _ (Yes pf) = mPure pf
{-# INLINE decExceptT #-}

-- | Guard a boolean condition inside 'ExceptT', failing with structured error @err@ when 'False'.
guardExceptT :: forall e m. (LawfulMonadCore m) => e -> Bool -> ExceptT e m ()
guardExceptT err False = throwE err
guardExceptT _ True = mPure ()
{-# INLINE guardExceptT #-}

-- | Eliminate an 'ExceptT' computation into the underlying monad @m@.
exceptT :: forall e m a b. (LawfulMonadCore m) => (e -> m b) -> (a -> m b) -> ExceptT e m a -> m b
exceptT onErr onOk (MkExceptT mx) =
    mBind mx (\res -> case res of Left err -> onErr err; Right val -> onOk val)
{-# INLINE exceptT #-}

-- | Type-level bridge for 'throwE'.
type ThrowOp :: forall (e :: Type) (m :: Type -> Type) (a :: Type). e -> ExceptTSpec e m a
type ThrowOp @e @m @a err = MkExceptTSpec (PureOp m (Either e a) (Left err))

-- | Type-level 'Either' case split for 'catchE'.
type RunCatchStep ::
    forall (m :: Type -> Type) (e :: Type) (a :: Type) ->
    (e %U -> ExceptTSpec e m a) ->
    Either e a ->
    MonadSpec m (Either e a)
type family RunCatchStep m e a h res where
    RunCatchStep m e a h (Left err) = UnExceptTSpec (h err)
    RunCatchStep m e a _ (Right val) = PureOp m (Either e a) (Right val)

-- | Type-level lambda wrapping 'RunCatchStep'.
type CatchStep ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type).
    (e %U -> ExceptTSpec e m a) -> Either e a %U -> MonadSpec m (Either e a)
type CatchStep @e @m @a h = \res -> RunCatchStep m e a h res

-- | Type-level bridge for 'catchE'.
type CatchOp ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type).
    ExceptTSpec e m a -> (e %U -> ExceptTSpec e m a) -> ExceptTSpec e m a
type CatchOp @e @m @a mx h =
    MkExceptTSpec (BindOp m (Either e a) (Either e a) (UnExceptTSpec mx) (CatchStep @e @m @a h))

-- | Type-level nested catch handler @\err -> catchE (h1 err) h2@.
type CatchComp ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type).
    (e %U -> ExceptTSpec e m a) -> (e %U -> ExceptTSpec e m a) -> e %U -> ExceptTSpec e m a
type CatchComp @e @m @a h1 h2 = \err -> CatchOp @e @m @a (h1 err) h2

-- | Exception law: @throwE err >>= k == throwE err@.
throwBind ::
    forall e m a b (k :: a %U -> ExceptTSpec e m b).
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e m)
        b
        (BindOp (ExceptT e m) a b (ThrowOp @e @m @a err) k)
        (ThrowOp @e @m @b err)
throwBind err =
    MkExceptTEq (mLeftId (type (Left err)) (type (ExceptStep @e @m @a @b k)))

-- | Exception law: @catchE (pure x) h == pure x@.
catchPure ::
    forall e m a (h :: e %U -> ExceptTSpec e m a).
    (LawfulMonad m) =>
    foreach (x :: a) ->
    MonadEq
        (ExceptT e m)
        a
        (CatchOp @e @m @a (PureOp (ExceptT e m) a x) h)
        (PureOp (ExceptT e m) a x)
catchPure x =
    MkExceptTEq (mLeftId (type (Right x)) (type (CatchStep @e @m @a h)))

-- | Exception law: @catchE (throwE err) h == h err@.
catchThrow ::
    forall e m a (h :: e %U -> ExceptTSpec e m a).
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e m)
        a
        (CatchOp @e @m @a (ThrowOp @e @m @a err) h)
        (h err)
catchThrow err =
    MkExceptTEq (mLeftId (type (Left err)) (type (CatchStep @e @m @a h)))

-- | Exception law: @catchE (catchE mx h1) h2 == catchE mx (\err -> catchE (h1 err) h2)@.
catchAssoc ::
    forall e m a (h1 :: e %U -> ExceptTSpec e m a) (h2 :: e %U -> ExceptTSpec e m a) (mx :: ExceptTSpec e m a).
    (LawfulMonad m) =>
    MonadWitness (ExceptT e m) a mx ->
    MonadEq
        (ExceptT e m)
        a
        (CatchOp @e @m @a (CatchOp @e @m @a mx h1) h2)
        (CatchOp @e @m @a mx (CatchComp @e @m @a h1 h2))
catchAssoc (ExceptTW @inner w) =
    MkExceptTEq
        ( mTrans
            (type (BindOp m (Either e a) (Either e a) (BindOp m (Either e a) (Either e a) inner (CatchStep @e @m @a h1)) (CatchStep @e @m @a h2)))
            (type (BindOp m (Either e a) (Either e a) inner (BindComp @m @(Either e a) @(Either e a) @(Either e a) (CatchStep @e @m @a h1) (CatchStep @e @m @a h2))))
            (type (BindOp m (Either e a) (Either e a) inner (CatchStep @e @m @a (CatchComp @e @m @a h1 h2))))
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
                (type (CatchStep @e @m @a (CatchComp @e @m @a h1 h2)))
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

-- | Type-level 'Either' case split for 'withExceptT'.
type RunWithExceptStep ::
    forall {mf :: Matchability}.
    forall (m :: Type -> Type) (e :: Type) (e' :: Type) (a :: Type) ->
    (e %mf -> e') ->
    Either e a ->
    MonadSpec m (Either e' a)
type family RunWithExceptStep m e e' a f res where
    RunWithExceptStep m e e' a f (Left err) = PureOp m (Either e' a) (Left (f err))
    RunWithExceptStep m e e' a _ (Right val) = PureOp m (Either e' a) (Right val)

-- | Type-level lambda wrapping 'RunWithExceptStep'.
type WithExceptStep ::
    forall {mf :: Matchability} (e :: Type) (e' :: Type) (m :: Type -> Type) (a :: Type).
    (e %mf -> e') -> Either e a %U -> MonadSpec m (Either e' a)
type WithExceptStep @e @e' @m @a f = \res -> RunWithExceptStep m e e' a f res

-- | Type-level bridge for 'withExceptT'.
type WithExceptOp ::
    forall {mf :: Matchability} (e :: Type) (e' :: Type) (m :: Type -> Type) (a :: Type).
    (e %mf -> e') -> ExceptTSpec e m a -> ExceptTSpec e' m a
type WithExceptOp @e @e' @m @a f mx =
    MkExceptTSpec (BindOp m (Either e a) (Either e' a) (UnExceptTSpec mx) (WithExceptStep @e @e' @m @a f))

-- | Type-level identity function on error type @e@ for 'withExceptId'.
type ErrorId :: forall (e :: Type). e %U -> e
type ErrorId @e = \err -> err

-- | Type-level composition of error transformations for 'withExceptComp'.
type ErrorComp ::
    forall {mf :: Matchability} {mg :: Matchability} (e :: Type) (e1 :: Type) (e2 :: Type).
    (e1 %mg -> e2) -> (e %mf -> e1) -> e %U -> e2
type ErrorComp @e @e1 @e2 g f = \err -> g (f err)

-- | Type-level conversion from 'Maybe' to 'Either' with error @err@.
type family NoteEither (e :: Type) (a :: Type) (err :: e) (mx :: Maybe a) :: Either e a where
    NoteEither e a err Nothing = Left err
    NoteEither e a _ (Just x) = Right x

-- | Type-level bridge for 'noteExceptT'.
type NoteExceptOp :: forall (e :: Type) (m :: Type -> Type) (a :: Type). e -> Maybe a -> ExceptTSpec e m a
type NoteExceptOp @e @m @a err mx = MkExceptTSpec (PureOp m (Either e a) (NoteEither e a err mx))

-- | Type-level bridge for 'hoistEither'.
type HoistEitherOp :: forall (e :: Type) (m :: Type -> Type) (a :: Type). Either e a -> ExceptTSpec e m a
type HoistEitherOp @e @m @a res = MkExceptTSpec (PureOp m (Either e a) res)

-- | Structured-error law: @withExceptT f (pure x) == pure x@.
withExceptPure ::
    forall {mf :: Matchability} e e' m a (f :: e %mf -> e').
    (LawfulMonad m) =>
    foreach (x :: a) ->
    MonadEq
        (ExceptT e' m)
        a
        (WithExceptOp @e @e' @m @a f (PureOp (ExceptT e m) a x))
        (PureOp (ExceptT e' m) a x)
withExceptPure x =
    MkExceptTEq (mLeftId (type (Right x)) (type (WithExceptStep @e @e' @m @a f)))

-- | Structured-error law: @withExceptT f (throwE err) == throwE (f err)@.
withExceptThrow ::
    forall {mf :: Matchability} e e' m a (f :: e %mf -> e').
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e' m)
        a
        (WithExceptOp @e @e' @m @a f (ThrowOp @e @m @a err))
        (ThrowOp @e' @m @a (f err))
withExceptThrow err =
    MkExceptTEq (mLeftId (type (Left err)) (type (WithExceptStep @e @e' @m @a f)))

-- | Structured-error functor identity law: @withExceptT id mx == mx@.
withExceptId ::
    forall e m a (mx :: ExceptTSpec e m a).
    (LawfulMonad m) =>
    MonadWitness (ExceptT e m) a mx ->
    MonadEq
        (ExceptT e m)
        a
        (WithExceptOp @e @e @m @a (ErrorId @e) mx)
        mx
withExceptId (ExceptTW @inner w) =
    MkExceptTEq
        ( mTrans
            (type (BindOp m (Either e a) (Either e a) inner (WithExceptStep @e @e @m @a (ErrorId @e))))
            (type (BindOp m (Either e a) (Either e a) inner (PureFun m (Either e a))))
            (type inner)
            ( mBindCong
                (type inner)
                (type inner)
                (type (WithExceptStep @e @e @m @a (ErrorId @e)))
                (type (PureFun m (Either e a)))
                w
                (mRefl (type inner))
                ( \res -> case res of
                    Left err -> mRefl (type (PureOp m (Either e a) (Left err)))
                    Right val -> mRefl (type (PureOp m (Either e a) (Right val)))
                )
            )
            (mRightId @m @(Either e a) (type inner) w)
        )

-- | Structured-error functor composition law: @withExceptT g (withExceptT f mx) == withExceptT (g . f) mx@.
withExceptComp ::
    forall {mf :: Matchability} {mg :: Matchability} e e1 e2 m a (f :: e %mf -> e1) (g :: e1 %mg -> e2) (mx :: ExceptTSpec e m a).
    (LawfulMonad m) =>
    MonadWitness (ExceptT e m) a mx ->
    MonadEq
        (ExceptT e2 m)
        a
        (WithExceptOp @e1 @e2 @m @a g (WithExceptOp @e @e1 @m @a f mx))
        (WithExceptOp @e @e2 @m @a (ErrorComp @e @e1 @e2 g f) mx)
withExceptComp (ExceptTW @inner w) =
    MkExceptTEq
        ( mTrans
            (type (BindOp m (Either e1 a) (Either e2 a) (BindOp m (Either e a) (Either e1 a) inner (WithExceptStep @e @e1 @m @a f)) (WithExceptStep @e1 @e2 @m @a g)))
            (type (BindOp m (Either e a) (Either e2 a) inner (BindComp @m @(Either e a) @(Either e1 a) @(Either e2 a) (WithExceptStep @e @e1 @m @a f) (WithExceptStep @e1 @e2 @m @a g))))
            (type (BindOp m (Either e a) (Either e2 a) inner (WithExceptStep @e @e2 @m @a (ErrorComp @e @e1 @e2 g f))))
            ( mAssoc
                (type (WithExceptStep @e @e1 @m @a f))
                (type (WithExceptStep @e1 @e2 @m @a g))
                (type inner)
                w
            )
            ( mBindCong
                (type inner)
                (type inner)
                (type (BindComp @m @(Either e a) @(Either e1 a) @(Either e2 a) (WithExceptStep @e @e1 @m @a f) (WithExceptStep @e1 @e2 @m @a g)))
                (type (WithExceptStep @e @e2 @m @a (ErrorComp @e @e1 @e2 g f)))
                w
                (mRefl (type inner))
                ( \res -> case res of
                    Left err ->
                        mLeftId (type (Left (f err))) (type (WithExceptStep @e1 @e2 @m @a g))
                    Right val ->
                        mLeftId (type (Right val)) (type (WithExceptStep @e1 @e2 @m @a g))
                )
            )
        )

-- | Lifting 'Nothing' with 'noteExceptT' equals 'throwE'.
noteExceptNothing ::
    forall e m a.
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e m)
        a
        (NoteExceptOp @e @m @a err Nothing)
        (ThrowOp @e @m @a err)
noteExceptNothing err =
    MkExceptTEq (mRefl (type (PureOp m (Either e a) (Left err))))

-- | Lifting 'Just' with 'noteExceptT' equals 'mPure'.
noteExceptJust ::
    forall e m a.
    (LawfulMonad m) =>
    foreach (err :: e) ->
    foreach (x :: a) ->
    MonadEq
        (ExceptT e m)
        a
        (NoteExceptOp @e @m @a err (Just x))
        (PureOp (ExceptT e m) a x)
noteExceptJust _ x =
    MkExceptTEq (mRefl (type (PureOp m (Either e a) (Right x))))

-- | Hoisting 'Left' equals 'throwE'.
hoistEitherLeft ::
    forall e m a.
    (LawfulMonad m) =>
    foreach (err :: e) ->
    MonadEq
        (ExceptT e m)
        a
        (HoistEitherOp @e @m @a (Left err))
        (ThrowOp @e @m @a err)
hoistEitherLeft err =
    MkExceptTEq (mRefl (type (PureOp m (Either e a) (Left err))))

-- | Hoisting 'Right' equals 'mPure'.
hoistEitherRight ::
    forall e m a.
    (LawfulMonad m) =>
    foreach (x :: a) ->
    MonadEq
        (ExceptT e m)
        a
        (HoistEitherOp @e @m @a (Right x))
        (PureOp (ExceptT e m) a x)
hoistEitherRight x =
    MkExceptTEq (mRefl (type (PureOp m (Either e a) (Right x))))
