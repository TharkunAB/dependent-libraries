{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Verified state monad transformer ('StateT') with FunExt-free pointwise
monad laws, transformer lifting laws, and all four Put-Get algebraic laws
('putPut', 'putGet', 'getPut', 'getGet').
-}
module Control.Monad.Trans.State.Dependent (
    -- * StateT type and equivalence
    StateT (..),
    runStateT,
    evalStateT,
    execStateT,
    StateTSpec (..),
    UnStateTSpec,
    StateTEq (..),
    StateTWitness (..),
    RunStateStep,
    StateStep,
    StateLiftCont,

    -- * State operations and type-level bridges
    get,
    put,
    gets,
    modify,
    GetOp,
    PutOp,
    PutSeq,
    PutCont,
    PurePairCont,
    GetGetStep,

    -- * Verified Put-Get algebraic laws
    putPut,
    putGet,
    getPut,
    getGet,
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
    mMap,
 )
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Prelude (fst, snd)

-- | Zero-cost state monad transformer threading mutable state @s@ through monad @m@.
newtype StateT (s :: Type) (m :: Type -> Type) (a :: Type) = MkStateT (s -> m (a, s))

-- | Run a 'StateT' computation from an initial state, returning @(result, finalState)@.
runStateT :: forall s m a. StateT s m a -> s -> m (a, s)
runStateT (MkStateT f) = f
{-# INLINE runStateT #-}

-- | Run a 'StateT' computation and keep only the result value.
evalStateT :: forall s m a. (LawfulMonadCore m) => StateT s m a -> s -> m a
evalStateT m s = mMap fst (runStateT m s)
{-# INLINE evalStateT #-}

-- | Run a 'StateT' computation and keep only the final state.
execStateT :: forall s m a. (LawfulMonadCore m) => StateT s m a -> s -> m s
execStateT m s = mMap snd (runStateT m s)
{-# INLINE execStateT #-}

-- | Proof-only type-level specification carrier for 'StateT'.
type StateTSpec :: Type -> (Type -> Type) -> Type -> Type
data StateTSpec s m a = MkStateTSpec (s %U -> MonadSpec m (a, s))

-- | Type-level projection of the state-transition function inside 'StateTSpec'.
type UnStateTSpec :: forall (s :: Type) (m :: Type -> Type) (a :: Type). StateTSpec s m a -> s %U -> MonadSpec m (a, s)
type family UnStateTSpec x where
    UnStateTSpec (MkStateTSpec f) = f

-- | Type-level pair unpacking step for 'StateT' bind.
type RunStateStep ::
    forall (m :: Type -> Type) (s :: Type) (a :: Type) (b :: Type) ->
    (a %U -> StateTSpec s m b) ->
    (a, s) ->
    MonadSpec m (b, s)
type family RunStateStep m s a b k p where
    RunStateStep m s a b k '(aVal, sVal) = UnStateTSpec (k aVal) sVal

-- | Type-level lambda wrapping 'RunStateStep' for 'BindOp'.
type StateStep ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> StateTSpec s m b) -> (a, s) %U -> MonadSpec m (b, s)
type StateStep @s @m @a @b k = \p -> RunStateStep m s a b k p

-- | Type-level lift continuation pairing each result with state @st@.
type StateLiftCont :: forall (s :: Type) (m :: Type -> Type) (a :: Type). s -> a %U -> MonadSpec m (a, s)
type StateLiftCont @s @m @a st = \x -> PureOp m (a, s) '(x, st)

-- | Pointwise setoid equivalence on 'StateT' specifications (no FunExt axiom).
type StateTEq :: forall (s :: Type) (m :: Type -> Type) (a :: Type) -> StateTSpec s m a -> StateTSpec s m a -> Type
data StateTEq s m a x y where
    MkStateTEq ::
        forall {s} {m :: Type -> Type} {a} {x :: StateTSpec s m a} {y :: StateTSpec s m a}.
        (foreach (st :: s) -> MonadEq m (a, s) (UnStateTSpec x st) (UnStateTSpec y st)) ->
        StateTEq s m a x y

-- | Proof witness for a 'StateT' specification.
type StateTWitness :: forall (s :: Type) (m :: Type -> Type) (a :: Type) -> StateTSpec s m a -> Type
data StateTWitness s m a mx where
    StateTW ::
        forall {s} {m :: Type -> Type} {a} (f :: s %U -> MonadSpec m (a, s)).
        (foreach (st :: s) -> MonadWitness m (a, s) (f st)) ->
        StateTWitness s m a (MkStateTSpec f)

type instance MonadSpec (StateT s m) a = StateTSpec s m a
type instance MonadWitness (StateT s m) a mx = StateTWitness s m a mx
type instance MonadEq (StateT s m) a x y = StateTEq s m a x y
type instance PureOp (StateT s m) a x = MkStateTSpec (\st -> PureOp m (a, s) '(x, st))
type instance
    BindOp (StateT s m) a b mx k =
        MkStateTSpec (\st -> BindOp m (a, s) (b, s) (UnStateTSpec mx st) (StateStep @s @m @a @b k))
type instance
    LiftOp (StateT s) m a mx =
        MkStateTSpec (\st -> BindOp m a (a, s) mx (StateLiftCont @s @m @a st))

instance (LawfulMonadCore m) => LawfulMonadCore (StateT s m) where
    mPure x = MkStateT (\st -> mPure (x, st))
    {-# INLINE mPure #-}
    mBind (MkStateT f) k = MkStateT (\st -> mBind (f st) (\(x, st') -> runStateT (k x) st'))
    {-# INLINE mBind #-}

instance (LawfulMonad m) => LawfulMonad (StateT s m) where
    mPureW x = StateTW (\st -> mPureW @m (x, st))
    mRefl x = MkStateTEq (\st -> mRefl (type (UnStateTSpec x st)))
    mSym x y (MkStateTEq eq) =
        MkStateTEq (\st -> mSym (type (UnStateTSpec x st)) (type (UnStateTSpec y st)) (eq st))
    mTrans x y z (MkStateTEq eq1) (MkStateTEq eq2) =
        MkStateTEq
            ( \st ->
                mTrans (type (UnStateTSpec x st)) (type (UnStateTSpec y st)) (type (UnStateTSpec z st)) (eq1 st) (eq2 st)
            )
    mBindCongL @a @b mx my k (MkStateTEq eq) =
        MkStateTEq
            (\st -> mBindCongL (type (UnStateTSpec mx st)) (type (UnStateTSpec my st)) (type (StateStep @s @m @a @b k)) (eq st))
    mBindCong @a @b _ my f g (StateTW @fn w) (MkStateTEq eq) fg =
        MkStateTEq
            ( \st ->
                mBindCong
                    (type (fn st))
                    (type (UnStateTSpec my st))
                    (type (StateStep @s @m @a @b f))
                    (type (StateStep @s @m @a @b g))
                    (w st)
                    (eq st)
                    ( \(x, st') -> case fg x of
                        MkStateTEq eqK -> eqK st'
                    )
            )
    mLeftId @a @b x k =
        MkStateTEq (\st -> mLeftId (type '(x, st)) (type (StateStep @s @m @a @b k)))
    mRightId @a _ (StateTW @fn w) =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (BindOp m (a, s) (a, s) (fn st) (StateStep @s @m @a @a (PureFun (StateT s m) a))))
                    (type (BindOp m (a, s) (a, s) (fn st) (PureFun m (a, s))))
                    (type (fn st))
                    ( mBindCong
                        (type (fn st))
                        (type (fn st))
                        (type (StateStep @s @m @a @a (PureFun (StateT s m) a)))
                        (type (PureFun m (a, s)))
                        (w st)
                        (mRefl (type (fn st)))
                        (\(x, st') -> mRefl (type (PureOp m (a, s) '(x, st'))))
                    )
                    (mRightId @m @(a, s) (type (fn st)) (w st))
            )
    mAssoc @a @b @c f g _ (StateTW @fn w) =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (BindOp m (b, s) (c, s) (BindOp m (a, s) (b, s) (fn st) (StateStep @s @m @a @b f)) (StateStep @s @m @b @c g)))
                    (type (BindOp m (a, s) (c, s) (fn st) (BindComp @m @(a, s) @(b, s) @(c, s) (StateStep @s @m @a @b f) (StateStep @s @m @b @c g))))
                    (type (BindOp m (a, s) (c, s) (fn st) (StateStep @s @m @a @c (BindComp @(StateT s m) @a @b @c f g))))
                    (mAssoc (type (StateStep @s @m @a @b f)) (type (StateStep @s @m @b @c g)) (type (fn st)) (w st))
                    ( mBindCong
                        (type (fn st))
                        (type (fn st))
                        (type (BindComp @m @(a, s) @(b, s) @(c, s) (StateStep @s @m @a @b f) (StateStep @s @m @b @c g)))
                        (type (StateStep @s @m @a @c (BindComp @(StateT s m) @a @b @c f g)))
                        (w st)
                        (mRefl (type (fn st)))
                        ( \(x, st') ->
                            mRefl
                                (type (BindOp m (b, s) (c, s) (UnStateTSpec (f x) st') (StateStep @s @m @b @c g)))
                        )
                    )
            )

instance LawfulMonadTransCore (StateT s) where
    tLift mx = MkStateT (\st -> mBind mx (\x -> mPure (x, st)))
    {-# INLINE tLift #-}

instance LawfulMonadTrans (StateT s) where
    liftReturn @m @a x =
        MkStateTEq (\st -> mLeftId x (type (StateLiftCont @s @m @a st)))
    liftBind @m @a @b k mx w =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (BindOp m b (b, s) (BindOp m a b mx k) (StateLiftCont @s @m @b st)))
                    (type (BindOp m a (b, s) mx (BindComp @m @a @b @(b, s) k (StateLiftCont @s @m @b st))))
                    (type (BindOp m (a, s) (b, s) (BindOp m a (a, s) mx (StateLiftCont @s @m @a st)) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k))))
                    (mAssoc k (type (StateLiftCont @s @m @b st)) (type mx) w)
                    ( mSym
                        (type (BindOp m (a, s) (b, s) (BindOp m a (a, s) mx (StateLiftCont @s @m @a st)) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k))))
                        (type (BindOp m a (b, s) mx (BindComp @m @a @b @(b, s) k (StateLiftCont @s @m @b st))))
                        ( mTrans
                            (type (BindOp m (a, s) (b, s) (BindOp m a (a, s) mx (StateLiftCont @s @m @a st)) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k))))
                            (type (BindOp m a (b, s) mx (BindComp @m @a @(a, s) @(b, s) (StateLiftCont @s @m @a st) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k)))))
                            (type (BindOp m a (b, s) mx (BindComp @m @a @b @(b, s) k (StateLiftCont @s @m @b st))))
                            ( mAssoc
                                (type (StateLiftCont @s @m @a st))
                                (type (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k)))
                                (type mx)
                                w
                            )
                            ( mBindCong
                                (type mx)
                                (type mx)
                                (type (BindComp @m @a @(a, s) @(b, s) (StateLiftCont @s @m @a st) (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k))))
                                (type (BindComp @m @a @b @(b, s) k (StateLiftCont @s @m @b st)))
                                w
                                (mRefl (type mx))
                                ( \x ->
                                    mLeftId
                                        (type '(x, st))
                                        (type (StateStep @s @m @a @b (LiftComp @(StateT s) @m @a @b k)))
                                )
                            )
                        )
                    )
            )

-- | Read the current state.
get :: forall s m. (LawfulMonadCore m) => StateT s m s
get = MkStateT (\st -> mPure (st, st))
{-# INLINE get #-}

-- | Overwrite the current state.
put :: forall s m. (LawfulMonadCore m) => s -> StateT s m ()
put st' = MkStateT (\_ -> mPure ((), st'))
{-# INLINE put #-}

-- | Project a value from the current state.
gets :: forall s m a. (LawfulMonadCore m) => (s -> a) -> StateT s m a
gets f = MkStateT (\st -> mPure (f st, st))
{-# INLINE gets #-}

-- | Update the current state with a pure function.
modify :: forall s m. (LawfulMonadCore m) => (s -> s) -> StateT s m ()
modify f = MkStateT (\st -> mPure ((), f st))
{-# INLINE modify #-}

-- | Type-level bridge for 'get'.
type GetOp :: forall (s :: Type) (m :: Type -> Type). StateTSpec s m s
type GetOp @s @m = MkStateTSpec (\st -> PureOp m (s, s) '(st, st))

-- | Type-level bridge for 'put'.
type PutOp :: forall (s :: Type) (m :: Type -> Type). s -> StateTSpec s m ()
type PutOp @s @m st' = MkStateTSpec (\_ -> PureOp m ((), s) '( '(), st'))

-- | Constant continuation ignoring @()@ for sequencing after 'put'.
type PutSeq :: forall (s :: Type) (m :: Type -> Type) (a :: Type). StateTSpec s m a -> () %U -> StateTSpec s m a
type PutSeq @s @m @a mx = \_ -> mx

-- | Type-level continuation passing the read state directly into 'put'.
type PutCont :: forall (s :: Type) (m :: Type -> Type). s %U -> StateTSpec s m ()
type PutCont @s @m = \st -> PutOp @s @m st

-- | Type-level continuation ignoring @()@ and returning @pure s@.
type PurePairCont :: forall (s :: Type) (m :: Type -> Type). s -> () %U -> StateTSpec s m s
type PurePairCont @s @m st = \_ -> PureOp (StateT s m) s st

-- | Inner continuation @\s2 -> k s1 s2@ for the 'getGet' law.
type GetGetInner ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> StateTSpec s m a) -> s -> s %U -> StateTSpec s m a
type GetGetInner @s @m @a k s1 = \s2 -> k s1 s2

-- | Nested @get >>= (\s2 -> k s1 s2)@ continuation for the 'getGet' law.
type GetGetStep ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> StateTSpec s m a) -> s %U -> StateTSpec s m a
type GetGetStep @s @m @a k = \s1 -> BindOp (StateT s m) s a (GetOp @s @m) (GetGetInner @s @m @a k s1)

-- | Diagonal continuation @\s -> k s s@ for the 'getGet' law.
type DiagCont ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> StateTSpec s m a) -> s %U -> StateTSpec s m a
type DiagCont @s @m @a k = \st -> k st st

-- | State law (Put-Put): @put s1 >> put s2 == put s2@.
putPut ::
    forall s m.
    (LawfulMonad m) =>
    foreach (s1 :: s) ->
    foreach (s2 :: s) ->
    MonadEq
        (StateT s m)
        ()
        (BindOp (StateT s m) () () (PutOp @s @m s1) (PutSeq @s @m @() (PutOp @s @m s2)))
        (PutOp @s @m s2)
putPut s1 s2 =
    MkStateTEq
        ( \_ ->
            mLeftId (type '( '(), s1)) (type (StateStep @s @m @() @() (PutSeq @s @m @() (PutOp @s @m s2))))
        )

-- | State law (Put-Get): @put s >> get == put s >> pure s@.
putGet ::
    forall s m.
    (LawfulMonad m) =>
    foreach (st :: s) ->
    MonadEq
        (StateT s m)
        s
        (BindOp (StateT s m) () s (PutOp @s @m st) (PutSeq @s @m @s (GetOp @s @m)))
        (BindOp (StateT s m) () s (PutOp @s @m st) (PurePairCont @s @m st))
putGet st =
    MkStateTEq
        ( \_ ->
            mTrans
                (type (BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (PutSeq @s @m @s (GetOp @s @m)))))
                (type (PureOp m (s, s) '(st, st)))
                (type (BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (PurePairCont @s @m st))))
                (mLeftId (type '( '(), st)) (type (StateStep @s @m @() @s (PutSeq @s @m @s (GetOp @s @m)))))
                ( mSym
                    (type (BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (PurePairCont @s @m st))))
                    (type (PureOp m (s, s) '(st, st)))
                    (mLeftId (type '( '(), st)) (type (StateStep @s @m @() @s (PurePairCont @s @m st))))
                )
        )

-- | State law (Get-Put): @get >>= put == pure ()@.
getPut ::
    forall s m.
    (LawfulMonad m) =>
    MonadEq
        (StateT s m)
        ()
        (BindOp (StateT s m) s () (GetOp @s @m) (PutCont @s @m))
        (PureOp (StateT s m) () '())
getPut =
    MkStateTEq
        ( \st ->
            mLeftId (type '(st, st)) (type (StateStep @s @m @s @() (PutCont @s @m)))
        )

-- | State law (Get-Get): @get >>= (\s1 -> get >>= (\s2 -> k s1 s2)) == get >>= (\s -> k s s)@.
getGet ::
    forall s m a (k :: s %U -> s %U -> StateTSpec s m a).
    (LawfulMonad m) =>
    MonadEq
        (StateT s m)
        a
        (BindOp (StateT s m) s a (GetOp @s @m) (GetGetStep @s @m @a k))
        (BindOp (StateT s m) s a (GetOp @s @m) (DiagCont @s @m @a k))
getGet =
    MkStateTEq
        ( \st ->
            mTrans
                (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (GetGetStep @s @m @a k))))
                (type (UnStateTSpec (k st st) st))
                (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (DiagCont @s @m @a k))))
                ( mTrans
                    (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (GetGetStep @s @m @a k))))
                    (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (GetGetInner @s @m @a k st))))
                    (type (UnStateTSpec (k st st) st))
                    (mLeftId (type '(st, st)) (type (StateStep @s @m @s @a (GetGetStep @s @m @a k))))
                    (mLeftId (type '(st, st)) (type (StateStep @s @m @s @a (GetGetInner @s @m @a k st))))
                )
                ( mSym
                    (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (DiagCont @s @m @a k))))
                    (type (UnStateTSpec (k st st) st))
                    (mLeftId (type '(st, st)) (type (StateStep @s @m @s @a (DiagCont @s @m @a k))))
                )
        )
