{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Lawful mtl-style state capability class ('LawfulMonadState') with
verified Put-Get algebraic laws ('msPutPut', 'msPutGet', 'msGetPut',
'msGetGet') and lawful lifting instances across 'StateT', 'IdentityT',
'ReaderT', 'ExceptT', and 'WriterT'.
-}
module Control.Monad.State.Class.Dependent (
    -- * Type-level bridges
    StateGetOp,
    StatePutOp,
    StatePutSeq,
    StatePutCont,
    StatePureCont,
    StateGetGetInner,
    StateGetGetStep,
    StateDiagCont,

    -- * Lawful MonadState capability class
    LawfulMonadStateCore (..),
    LawfulMonadState (..),
    mGets,
    mModify,
) where

import Control.Monad.Lawful.Dependent (
    BindComp,
    BindOp,
    LawfulMonad (..),
    LawfulMonadCore (..),
    LiftOp,
    MonadEq,
    MonadSpec,
    PureOp,
    mMap,
 )
import Control.Monad.Trans.Except.Dependent (
    ExceptLiftCont,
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
    ReaderStep,
    ReaderT (..),
    ReaderTEq (..),
    ReaderTSpec (..),
    UnReaderTSpec,
 )
import Control.Monad.Trans.State.Dependent (
    GetOp,
    PutOp,
    StateStep,
    StateT (..),
    StateTEq (..),
    UnStateTSpec,
    get,
    put,
 )
import Control.Monad.Trans.Writer.Dependent (
    UnWriterTSpec,
    WriterLiftCont,
    WriterStep,
    WriterT (..),
    WriterTEq (..),
    WriterTSpec (..),
 )
import Data.Kind (Type)
import Data.Type.Equality.Dependent (U)
import Prelude (Either (..))

-- | Type-level bridge for 'mGet' in state-capable monad @m@.
type StateGetOp :: forall (s :: Type) (m :: Type -> Type) -> MonadSpec m s
type family StateGetOp s m

-- | Type-level bridge for 'mPut' in state-capable monad @m@.
type StatePutOp :: forall (s :: Type) (m :: Type -> Type) -> s -> MonadSpec m ()
type family StatePutOp s m st'

-- | Constant continuation ignoring @()@ for sequencing after 'mPut'.
type StatePutSeq :: forall (m :: Type -> Type) (a :: Type). MonadSpec m a -> () %U -> MonadSpec m a
type StatePutSeq @m @a mx = \_ -> mx

-- | Continuation feeding a read state directly into 'mPut'.
type StatePutCont :: forall (s :: Type) (m :: Type -> Type). s %U -> MonadSpec m ()
type StatePutCont @s @m = \st -> StatePutOp s m st

-- | Continuation ignoring @()@ and returning @pure st@.
type StatePureCont :: forall (m :: Type -> Type) (s :: Type). s -> () %U -> MonadSpec m s
type StatePureCont @m @s st = \_ -> PureOp m s st

-- | Inner continuation @\s2 -> k s1 s2@ for 'msGetGet'.
type StateGetGetInner ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> MonadSpec m a) -> s -> s %U -> MonadSpec m a
type StateGetGetInner @s @m @a k s1 = \s2 -> k s1 s2

-- | Nested @get >>= (\s2 -> k s1 s2)@ continuation for 'msGetGet'.
type StateGetGetStep ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> MonadSpec m a) -> s %U -> MonadSpec m a
type StateGetGetStep @s @m @a k = \s1 -> BindOp m s a (StateGetOp s m) (StateGetGetInner @s @m @a k s1)

-- | Diagonal continuation @\st -> k st st@ for 'msGetGet'.
type StateDiagCont ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> MonadSpec m a) -> s %U -> MonadSpec m a
type StateDiagCont @s @m @a k = \st -> k st st

-- | Computational mtl-style state capability class without proof methods.
class (LawfulMonadCore m) => LawfulMonadStateCore (s :: Type) (m :: Type -> Type) | m -> s where
    -- | Read the current state.
    mGet :: m s

    -- | Overwrite the current state.
    mPut :: s -> m ()

-- | Lawful mtl-style state capability class with verified Put-Get laws.
class (LawfulMonad m, LawfulMonadStateCore s m) => LawfulMonadState (s :: Type) (m :: Type -> Type) | m -> s where
    -- | Associativity specialized to 'StateGetOp'.
    msGetAssoc ::
        forall a b.
        forall (f :: s %U -> MonadSpec m a) (g :: a %U -> MonadSpec m b) ->
        MonadEq
            m
            b
            (BindOp m a b (BindOp m s a (StateGetOp s m) f) g)
            (BindOp m s b (StateGetOp s m) (BindComp @m @s @a @b f g))

    -- | Pointwise continuation congruence specialized to 'StateGetOp'.
    msGetCong ::
        forall a.
        forall (f :: s %U -> MonadSpec m a) (g :: s %U -> MonadSpec m a) ->
        (foreach (st :: s) -> MonadEq m a (f st) (g st)) ->
        MonadEq m a (BindOp m s a (StateGetOp s m) f) (BindOp m s a (StateGetOp s m) g)

    -- | Associativity specialized to 'StatePutOp'.
    msPutAssoc ::
        forall a b.
        forall (f :: () %U -> MonadSpec m a) (g :: a %U -> MonadSpec m b) ->
        foreach (st :: s) ->
        MonadEq
            m
            b
            (BindOp m a b (BindOp m () a (StatePutOp s m st) f) g)
            (BindOp m () b (StatePutOp s m st) (BindComp @m @() @a @b f g))

    -- | Continuation congruence specialized to 'StatePutOp'.
    msPutCong ::
        forall a.
        forall (f :: () %U -> MonadSpec m a) (g :: () %U -> MonadSpec m a) ->
        foreach (st :: s) ->
        MonadEq m a (f '()) (g '()) ->
        MonadEq m a (BindOp m () a (StatePutOp s m st) f) (BindOp m () a (StatePutOp s m st) g)

    -- | State law (Put-Put): @put s1 >> put s2 == put s2@.
    msPutPut ::
        foreach (s1 :: s) ->
        foreach (s2 :: s) ->
        MonadEq m () (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (StatePutOp s m s2)

    -- | State law (Put-Get): @put st >> get == put st >> pure st@.
    msPutGet ::
        foreach (st :: s) ->
        MonadEq
            m
            s
            (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m)))
            (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st))

    -- | State law (Get-Put): @get >>= put == pure ()@.
    msGetPut ::
        MonadEq m () (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (PureOp m () '())

    -- | State law (Get-Get): @get >>= (\s1 -> get >>= (\s2 -> k s1 s2)) == get >>= (\s -> k s s)@.
    msGetGet ::
        forall a.
        forall (k :: s %U -> s %U -> MonadSpec m a) ->
        MonadEq
            m
            a
            (BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a k))
            (BindOp m s a (StateGetOp s m) (StateDiagCont @s @m @a k))

-- | Project a value from the current state.
mGets :: forall s m a. (LawfulMonadStateCore s m) => (s -> a) -> m a
mGets f = mMap f mGet
{-# INLINE mGets #-}

-- | Update the current state using a pure function.
mModify :: forall s m. (LawfulMonadStateCore s m) => (s -> s) -> m ()
mModify f = mBind mGet (\st -> mPut (f st))
{-# INLINE mModify #-}

-- Base instance: StateT s m

type instance StateGetOp s (StateT s m) = GetOp @s @m
type instance StatePutOp s (StateT s m) st' = PutOp @s @m st'

instance (LawfulMonadCore m) => LawfulMonadStateCore s (StateT s m) where
    mGet = get
    {-# INLINE mGet #-}
    mPut = put
    {-# INLINE mPut #-}

instance (LawfulMonad m) => LawfulMonadState s (StateT s m) where
    msGetAssoc @a @b f g =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (BindOp m (a, s) (b, s) (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a f)) (StateStep @s @m @a @b g)))
                    (type (BindOp m (a, s) (b, s) (UnStateTSpec (f st) st) (StateStep @s @m @a @b g)))
                    (type (BindOp m (s, s) (b, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @b (BindComp @(StateT s m) @s @a @b f g))))
                    ( mBindCongL
                        (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a f)))
                        (type (UnStateTSpec (f st) st))
                        (type (StateStep @s @m @a @b g))
                        (mLeftId (type '(st, st)) (type (StateStep @s @m @s @a f)))
                    )
                    ( mSym
                        (type (BindOp m (s, s) (b, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @b (BindComp @(StateT s m) @s @a @b f g))))
                        (type (BindOp m (a, s) (b, s) (UnStateTSpec (f st) st) (StateStep @s @m @a @b g)))
                        (mLeftId (type '(st, st)) (type (StateStep @s @m @s @b (BindComp @(StateT s m) @s @a @b f g))))
                    )
            )
    msGetCong @a f g fg =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a f)))
                    (type (UnStateTSpec (f st) st))
                    (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a g)))
                    (mLeftId (type '(st, st)) (type (StateStep @s @m @s @a f)))
                    ( mTrans
                        (type (UnStateTSpec (f st) st))
                        (type (UnStateTSpec (g st) st))
                        (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a g)))
                        (case fg st of MkStateTEq eqSt -> eqSt st)
                        ( mSym
                            (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a g)))
                            (type (UnStateTSpec (g st) st))
                            (mLeftId (type '(st, st)) (type (StateStep @s @m @s @a g)))
                        )
                    )
            )
    msPutAssoc @a @b f g st =
        MkStateTEq
            ( \_ ->
                mTrans
                    (type (BindOp m (a, s) (b, s) (BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a f)) (StateStep @s @m @a @b g)))
                    (type (BindOp m (a, s) (b, s) (UnStateTSpec (f '()) st) (StateStep @s @m @a @b g)))
                    (type (BindOp m ((), s) (b, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @b (BindComp @(StateT s m) @() @a @b f g))))
                    ( mBindCongL
                        (type (BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a f)))
                        (type (UnStateTSpec (f '()) st))
                        (type (StateStep @s @m @a @b g))
                        (mLeftId (type '( '(), st)) (type (StateStep @s @m @() @a f)))
                    )
                    ( mSym
                        (type (BindOp m ((), s) (b, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @b (BindComp @(StateT s m) @() @a @b f g))))
                        (type (BindOp m (a, s) (b, s) (UnStateTSpec (f '()) st) (StateStep @s @m @a @b g)))
                        (mLeftId (type '( '(), st)) (type (StateStep @s @m @() @b (BindComp @(StateT s m) @() @a @b f g))))
                    )
            )
    msPutCong @a f g st fg =
        MkStateTEq
            ( \_ ->
                mTrans
                    (type (BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a f)))
                    (type (UnStateTSpec (f '()) st))
                    (type (BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a g)))
                    (mLeftId (type '( '(), st)) (type (StateStep @s @m @() @a f)))
                    ( mTrans
                        (type (UnStateTSpec (f '()) st))
                        (type (UnStateTSpec (g '()) st))
                        (type (BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a g)))
                        (case fg of MkStateTEq eqSt -> eqSt st)
                        ( mSym
                            (type (BindOp m ((), s) (a, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @a g)))
                            (type (UnStateTSpec (g '()) st))
                            (mLeftId (type '( '(), st)) (type (StateStep @s @m @() @a g)))
                        )
                    )
            )
    msPutPut s1 s2 =
        MkStateTEq
            ( \_ ->
                mLeftId
                    (type '( '(), s1))
                    (type (StateStep @s @m @() @() (StatePutSeq @(StateT s m) @() (PutOp @s @m s2))))
            )
    msPutGet st =
        MkStateTEq
            ( \_ ->
                mTrans
                    (type (BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (StatePutSeq @(StateT s m) @s (GetOp @s @m)))))
                    (type (PureOp m (s, s) '(st, st)))
                    (type (BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (StatePureCont @(StateT s m) @s st))))
                    ( mLeftId
                        (type '( '(), st))
                        (type (StateStep @s @m @() @s (StatePutSeq @(StateT s m) @s (GetOp @s @m))))
                    )
                    ( mSym
                        (type (BindOp m ((), s) (s, s) (PureOp m ((), s) '( '(), st)) (StateStep @s @m @() @s (StatePureCont @(StateT s m) @s st))))
                        (type (PureOp m (s, s) '(st, st)))
                        ( mLeftId
                            (type '( '(), st))
                            (type (StateStep @s @m @() @s (StatePureCont @(StateT s m) @s st)))
                        )
                    )
            )
    msGetPut =
        MkStateTEq
            ( \st ->
                mLeftId (type '(st, st)) (type (StateStep @s @m @s @() (StatePutCont @s @(StateT s m))))
            )
    msGetGet @a k =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateGetGetStep @s @(StateT s m) @a k))))
                    (type (UnStateTSpec (k st st) st))
                    (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateDiagCont @s @(StateT s m) @a k))))
                    ( mTrans
                        (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateGetGetStep @s @(StateT s m) @a k))))
                        (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateGetGetInner @s @(StateT s m) @a k st))))
                        (type (UnStateTSpec (k st st) st))
                        (mLeftId (type '(st, st)) (type (StateStep @s @m @s @a (StateGetGetStep @s @(StateT s m) @a k))))
                        (mLeftId (type '(st, st)) (type (StateStep @s @m @s @a (StateGetGetInner @s @(StateT s m) @a k st))))
                    )
                    ( mSym
                        (type (BindOp m (s, s) (a, s) (PureOp m (s, s) '(st, st)) (StateStep @s @m @s @a (StateDiagCont @s @(StateT s m) @a k))))
                        (type (UnStateTSpec (k st st) st))
                        (mLeftId (type '(st, st)) (type (StateStep @s @m @s @a (StateDiagCont @s @(StateT s m) @a k))))
                    )
            )

-- Lifting instance: IdentityT m

-- | Unwrap a binary continuation inside 'IdentityTSpec'.
type IdGetGetK ::
    forall (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> IdentityTSpec m a) -> s %U -> s %U -> MonadSpec m a
type IdGetGetK @s @m @a k = \s1 s2 -> UnIdentityTSpec (k s1 s2)

type instance StateGetOp s (IdentityT m) = MkIdentityTSpec (StateGetOp s m)
type instance StatePutOp s (IdentityT m) st' = MkIdentityTSpec (StatePutOp s m st')

instance (LawfulMonadStateCore s m) => LawfulMonadStateCore s (IdentityT m) where
    mGet = MkIdentityT mGet
    {-# INLINE mGet #-}
    mPut st = MkIdentityT (mPut st)
    {-# INLINE mPut #-}

instance (LawfulMonadState s m) => LawfulMonadState s (IdentityT m) where
    msGetAssoc @a @b f g =
        MkIdentityTEq
            ( mTrans
                (type (BindOp m a b (BindOp m s a (StateGetOp s m) (IdentityStep @m @s @a f)) (IdentityStep @m @a @b g)))
                (type (BindOp m s b (StateGetOp s m) (BindComp @m @s @a @b (IdentityStep @m @s @a f) (IdentityStep @m @a @b g))))
                (type (BindOp m s b (StateGetOp s m) (IdentityStep @m @s @b (BindComp @(IdentityT m) @s @a @b f g))))
                (msGetAssoc (type (IdentityStep @m @s @a f)) (type (IdentityStep @m @a @b g)))
                ( msGetCong
                    (type (BindComp @m @s @a @b (IdentityStep @m @s @a f) (IdentityStep @m @a @b g)))
                    (type (IdentityStep @m @s @b (BindComp @(IdentityT m) @s @a @b f g)))
                    (\st -> mRefl (type (BindOp m a b (UnIdentityTSpec (f st)) (IdentityStep @m @a @b g))))
                )
            )
    msGetCong @a f g fg =
        MkIdentityTEq
            ( msGetCong
                (type (IdentityStep @m @s @a f))
                (type (IdentityStep @m @s @a g))
                (\st -> case fg st of MkIdentityTEq eq -> eq)
            )
    msPutAssoc @a @b f g st =
        MkIdentityTEq
            ( mTrans
                (type (BindOp m a b (BindOp m () a (StatePutOp s m st) (IdentityStep @m @() @a f)) (IdentityStep @m @a @b g)))
                (type (BindOp m () b (StatePutOp s m st) (BindComp @m @() @a @b (IdentityStep @m @() @a f) (IdentityStep @m @a @b g))))
                (type (BindOp m () b (StatePutOp s m st) (IdentityStep @m @() @b (BindComp @(IdentityT m) @() @a @b f g))))
                (msPutAssoc (type (IdentityStep @m @() @a f)) (type (IdentityStep @m @a @b g)) st)
                ( msPutCong
                    (type (BindComp @m @() @a @b (IdentityStep @m @() @a f) (IdentityStep @m @a @b g)))
                    (type (IdentityStep @m @() @b (BindComp @(IdentityT m) @() @a @b f g)))
                    st
                    (mRefl (type (BindOp m a b (UnIdentityTSpec (f '())) (IdentityStep @m @a @b g))))
                )
            )
    msPutCong @a f g st (MkIdentityTEq fg) =
        MkIdentityTEq
            (msPutCong (type (IdentityStep @m @() @a f)) (type (IdentityStep @m @() @a g)) st fg)
    msPutPut s1 s2 =
        MkIdentityTEq
            ( mTrans
                (type (BindOp m () () (StatePutOp s m s1) (IdentityStep @m @() @() (StatePutSeq @(IdentityT m) @() (StatePutOp s (IdentityT m) s2)))))
                (type (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))))
                (type (StatePutOp s m s2))
                ( msPutCong
                    (type (IdentityStep @m @() @() (StatePutSeq @(IdentityT m) @() (StatePutOp s (IdentityT m) s2))))
                    (type (StatePutSeq @m @() (StatePutOp s m s2)))
                    s1
                    (mRefl (type (StatePutOp s m s2)))
                )
                (msPutPut @s @m s1 s2)
            )
    msPutGet st =
        MkIdentityTEq
            ( mTrans
                (type (BindOp m () s (StatePutOp s m st) (IdentityStep @m @() @s (StatePutSeq @(IdentityT m) @s (StateGetOp s (IdentityT m))))))
                (type (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))))
                (type (BindOp m () s (StatePutOp s m st) (IdentityStep @m @() @s (StatePureCont @(IdentityT m) @s st))))
                ( msPutCong
                    (type (IdentityStep @m @() @s (StatePutSeq @(IdentityT m) @s (StateGetOp s (IdentityT m)))))
                    (type (StatePutSeq @m @s (StateGetOp s m)))
                    st
                    (mRefl (type (StateGetOp s m)))
                )
                ( mTrans
                    (type (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))))
                    (type (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)))
                    (type (BindOp m () s (StatePutOp s m st) (IdentityStep @m @() @s (StatePureCont @(IdentityT m) @s st))))
                    (msPutGet @s @m st)
                    ( msPutCong
                        (type (StatePureCont @m @s st))
                        (type (IdentityStep @m @() @s (StatePureCont @(IdentityT m) @s st)))
                        st
                        (mRefl (type (PureOp m s st)))
                    )
                )
            )
    msGetPut =
        MkIdentityTEq
            ( mTrans
                (type (BindOp m s () (StateGetOp s m) (IdentityStep @m @s @() (StatePutCont @s @(IdentityT m)))))
                (type (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)))
                (type (PureOp m () '()))
                ( msGetCong
                    (type (IdentityStep @m @s @() (StatePutCont @s @(IdentityT m))))
                    (type (StatePutCont @s @m))
                    (\st -> mRefl (type (StatePutOp s m st)))
                )
                (msGetPut @s @m)
            )
    msGetGet @a k =
        MkIdentityTEq
            ( mTrans
                (type (BindOp m s a (StateGetOp s m) (IdentityStep @m @s @a (StateGetGetStep @s @(IdentityT m) @a k))))
                (type (BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a (IdGetGetK @s @m @a k))))
                (type (BindOp m s a (StateGetOp s m) (IdentityStep @m @s @a (StateDiagCont @s @(IdentityT m) @a k))))
                ( msGetCong
                    (type (IdentityStep @m @s @a (StateGetGetStep @s @(IdentityT m) @a k)))
                    (type (StateGetGetStep @s @m @a (IdGetGetK @s @m @a k)))
                    ( \s1 ->
                        msGetCong
                            (type (IdentityStep @m @s @a (StateGetGetInner @s @(IdentityT m) @a k s1)))
                            (type (StateGetGetInner @s @m @a (IdGetGetK @s @m @a k) s1))
                            (\s2 -> mRefl (type (UnIdentityTSpec (k s1 s2))))
                    )
                )
                ( mTrans
                    (type (BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a (IdGetGetK @s @m @a k))))
                    (type (BindOp m s a (StateGetOp s m) (StateDiagCont @s @m @a (IdGetGetK @s @m @a k))))
                    (type (BindOp m s a (StateGetOp s m) (IdentityStep @m @s @a (StateDiagCont @s @(IdentityT m) @a k))))
                    (msGetGet (type (IdGetGetK @s @m @a k)))
                    ( msGetCong
                        (type (StateDiagCont @s @m @a (IdGetGetK @s @m @a k)))
                        (type (IdentityStep @m @s @a (StateDiagCont @s @(IdentityT m) @a k)))
                        (\st -> mRefl (type (UnIdentityTSpec (k st st))))
                    )
                )
            )

-- Lifting instance: ReaderT r m

-- | Unwrap a binary continuation inside 'ReaderTSpec' at environment @env@.
type ReaderGetGetK ::
    forall (r :: Type) (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> ReaderTSpec r m a) -> r -> s %U -> s %U -> MonadSpec m a
type ReaderGetGetK @r @s @m @a k env = \s1 s2 -> UnReaderTSpec (k s1 s2) env

type instance StateGetOp s (ReaderT r m) = MkReaderTSpec (\_ -> StateGetOp s m)
type instance StatePutOp s (ReaderT r m) st' = MkReaderTSpec (\_ -> StatePutOp s m st')

instance (LawfulMonadStateCore s m) => LawfulMonadStateCore s (ReaderT r m) where
    mGet = MkReaderT (\_ -> mGet)
    {-# INLINE mGet #-}
    mPut st = MkReaderT (\_ -> mPut st)
    {-# INLINE mPut #-}

instance (LawfulMonadState s m) => LawfulMonadState s (ReaderT r m) where
    msGetAssoc @a @b f g =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m a b (BindOp m s a (StateGetOp s m) (ReaderStep @r @m @s @a f env)) (ReaderStep @r @m @a @b g env)))
                    (type (BindOp m s b (StateGetOp s m) (BindComp @m @s @a @b (ReaderStep @r @m @s @a f env) (ReaderStep @r @m @a @b g env))))
                    (type (BindOp m s b (StateGetOp s m) (ReaderStep @r @m @s @b (BindComp @(ReaderT r m) @s @a @b f g) env)))
                    (msGetAssoc (type (ReaderStep @r @m @s @a f env)) (type (ReaderStep @r @m @a @b g env)))
                    ( msGetCong
                        (type (BindComp @m @s @a @b (ReaderStep @r @m @s @a f env) (ReaderStep @r @m @a @b g env)))
                        (type (ReaderStep @r @m @s @b (BindComp @(ReaderT r m) @s @a @b f g) env))
                        (\st -> mRefl (type (BindOp m a b (UnReaderTSpec (f st) env) (ReaderStep @r @m @a @b g env))))
                    )
            )
    msGetCong @a f g fg =
        MkReaderTEq
            ( \env ->
                msGetCong
                    (type (ReaderStep @r @m @s @a f env))
                    (type (ReaderStep @r @m @s @a g env))
                    (\st -> case fg st of MkReaderTEq eq -> eq env)
            )
    msPutAssoc @a @b f g st =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m a b (BindOp m () a (StatePutOp s m st) (ReaderStep @r @m @() @a f env)) (ReaderStep @r @m @a @b g env)))
                    (type (BindOp m () b (StatePutOp s m st) (BindComp @m @() @a @b (ReaderStep @r @m @() @a f env) (ReaderStep @r @m @a @b g env))))
                    (type (BindOp m () b (StatePutOp s m st) (ReaderStep @r @m @() @b (BindComp @(ReaderT r m) @() @a @b f g) env)))
                    (msPutAssoc (type (ReaderStep @r @m @() @a f env)) (type (ReaderStep @r @m @a @b g env)) st)
                    ( msPutCong
                        (type (BindComp @m @() @a @b (ReaderStep @r @m @() @a f env) (ReaderStep @r @m @a @b g env)))
                        (type (ReaderStep @r @m @() @b (BindComp @(ReaderT r m) @() @a @b f g) env))
                        st
                        (mRefl (type (BindOp m a b (UnReaderTSpec (f '()) env) (ReaderStep @r @m @a @b g env))))
                    )
            )
    msPutCong @a f g st (MkReaderTEq fg) =
        MkReaderTEq
            (\env -> msPutCong (type (ReaderStep @r @m @() @a f env)) (type (ReaderStep @r @m @() @a g env)) st (fg env))
    msPutPut s1 s2 =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m () () (StatePutOp s m s1) (ReaderStep @r @m @() @() (StatePutSeq @(ReaderT r m) @() (StatePutOp s (ReaderT r m) s2)) env)))
                    (type (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))))
                    (type (StatePutOp s m s2))
                    ( msPutCong
                        (type (ReaderStep @r @m @() @() (StatePutSeq @(ReaderT r m) @() (StatePutOp s (ReaderT r m) s2)) env))
                        (type (StatePutSeq @m @() (StatePutOp s m s2)))
                        s1
                        (mRefl (type (StatePutOp s m s2)))
                    )
                    (msPutPut @s @m s1 s2)
            )
    msPutGet st =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m () s (StatePutOp s m st) (ReaderStep @r @m @() @s (StatePutSeq @(ReaderT r m) @s (StateGetOp s (ReaderT r m))) env)))
                    (type (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))))
                    (type (BindOp m () s (StatePutOp s m st) (ReaderStep @r @m @() @s (StatePureCont @(ReaderT r m) @s st) env)))
                    ( msPutCong
                        (type (ReaderStep @r @m @() @s (StatePutSeq @(ReaderT r m) @s (StateGetOp s (ReaderT r m))) env))
                        (type (StatePutSeq @m @s (StateGetOp s m)))
                        st
                        (mRefl (type (StateGetOp s m)))
                    )
                    ( mTrans
                        (type (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))))
                        (type (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)))
                        (type (BindOp m () s (StatePutOp s m st) (ReaderStep @r @m @() @s (StatePureCont @(ReaderT r m) @s st) env)))
                        (msPutGet @s @m st)
                        ( msPutCong
                            (type (StatePureCont @m @s st))
                            (type (ReaderStep @r @m @() @s (StatePureCont @(ReaderT r m) @s st) env))
                            st
                            (mRefl (type (PureOp m s st)))
                        )
                    )
            )
    msGetPut =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m s () (StateGetOp s m) (ReaderStep @r @m @s @() (StatePutCont @s @(ReaderT r m)) env)))
                    (type (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)))
                    (type (PureOp m () '()))
                    ( msGetCong
                        (type (ReaderStep @r @m @s @() (StatePutCont @s @(ReaderT r m)) env))
                        (type (StatePutCont @s @m))
                        (\st -> mRefl (type (StatePutOp s m st)))
                    )
                    (msGetPut @s @m)
            )
    msGetGet @a k =
        MkReaderTEq
            ( \env ->
                mTrans
                    (type (BindOp m s a (StateGetOp s m) (ReaderStep @r @m @s @a (StateGetGetStep @s @(ReaderT r m) @a k) env)))
                    (type (BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a (ReaderGetGetK @r @s @m @a k env))))
                    (type (BindOp m s a (StateGetOp s m) (ReaderStep @r @m @s @a (StateDiagCont @s @(ReaderT r m) @a k) env)))
                    ( msGetCong
                        (type (ReaderStep @r @m @s @a (StateGetGetStep @s @(ReaderT r m) @a k) env))
                        (type (StateGetGetStep @s @m @a (ReaderGetGetK @r @s @m @a k env)))
                        ( \s1 ->
                            msGetCong
                                (type (ReaderStep @r @m @s @a (StateGetGetInner @s @(ReaderT r m) @a k s1) env))
                                (type (StateGetGetInner @s @m @a (ReaderGetGetK @r @s @m @a k env) s1))
                                (\s2 -> mRefl (type (UnReaderTSpec (k s1 s2) env)))
                        )
                    )
                    ( mTrans
                        (type (BindOp m s a (StateGetOp s m) (StateGetGetStep @s @m @a (ReaderGetGetK @r @s @m @a k env))))
                        (type (BindOp m s a (StateGetOp s m) (StateDiagCont @s @m @a (ReaderGetGetK @r @s @m @a k env))))
                        (type (BindOp m s a (StateGetOp s m) (ReaderStep @r @m @s @a (StateDiagCont @s @(ReaderT r m) @a k) env)))
                        (msGetGet (type (ReaderGetGetK @r @s @m @a k env)))
                        ( msGetCong
                            (type (StateDiagCont @s @m @a (ReaderGetGetK @r @s @m @a k env)))
                            (type (ReaderStep @r @m @s @a (StateDiagCont @s @(ReaderT r m) @a k) env))
                            (\st -> mRefl (type (UnReaderTSpec (k st st) env)))
                        )
                    )
            )

-- Lifting instance: ExceptT e m

type instance StateGetOp s (ExceptT e m) = LiftOp (ExceptT e) m s (StateGetOp s m)
type instance StatePutOp s (ExceptT e m) st' = LiftOp (ExceptT e) m () (StatePutOp s m st')

-- | Helper: unwrap @ExceptTSpec@ continuation for direct binding inside @m@.
type ExceptUnwrapCont ::
    forall (e :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> ExceptTSpec e m b) -> a %U -> MonadSpec m (Either e b)
type ExceptUnwrapCont @e @m @a @b k = \x -> UnExceptTSpec (k x)

-- | Unwrap a binary continuation inside 'ExceptTSpec'.
type ExceptGetGetK ::
    forall (e :: Type) (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> ExceptTSpec e m a) -> s %U -> s %U -> MonadSpec m (Either e a)
type ExceptGetGetK @e @s @m @a k = \s1 s2 -> UnExceptTSpec (k s1 s2)

-- | Simplify @BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) get ExceptLiftCont) (ExceptStep k)@.
exceptGetCollapse ::
    forall e s m a (k :: s %U -> ExceptTSpec e m a).
    (LawfulMonadState s m) =>
    MonadEq
        m
        (Either e a)
        (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a k))
        (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a k))
exceptGetCollapse =
    mTrans
        (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a k)))
        (type (BindOp m s (Either e a) (StateGetOp s m) (BindComp @m @s @(Either e s) @(Either e a) (ExceptLiftCont @e @m @s) (ExceptStep @e @m @s @a k))))
        (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a k)))
        (msGetAssoc (type (ExceptLiftCont @e @m @s)) (type (ExceptStep @e @m @s @a k)))
        ( msGetCong
            (type (BindComp @m @s @(Either e s) @(Either e a) (ExceptLiftCont @e @m @s) (ExceptStep @e @m @s @a k)))
            (type (ExceptUnwrapCont @e @m @s @a k))
            (\st -> mLeftId (type (Right st)) (type (ExceptStep @e @m @s @a k)))
        )

-- | Simplify @BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (put st) ExceptLiftCont) (ExceptStep k)@.
exceptPutCollapse ::
    forall e s m a (k :: () %U -> ExceptTSpec e m a).
    (LawfulMonadState s m) =>
    foreach (st :: s) ->
    MonadEq
        m
        (Either e a)
        (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a k))
        (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a k))
exceptPutCollapse st =
    mTrans
        (type (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a k)))
        (type (BindOp m () (Either e a) (StatePutOp s m st) (BindComp @m @() @(Either e ()) @(Either e a) (ExceptLiftCont @e @m @()) (ExceptStep @e @m @() @a k))))
        (type (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a k)))
        (msPutAssoc (type (ExceptLiftCont @e @m @())) (type (ExceptStep @e @m @() @a k)) st)
        ( msPutCong
            (type (BindComp @m @() @(Either e ()) @(Either e a) (ExceptLiftCont @e @m @()) (ExceptStep @e @m @() @a k)))
            (type (ExceptUnwrapCont @e @m @() @a k))
            st
            (mLeftId (type (Right '())) (type (ExceptStep @e @m @() @a k)))
        )

instance (LawfulMonadStateCore s m) => LawfulMonadStateCore s (ExceptT e m) where
    mGet = MkExceptT (mBind mGet (\st -> mPure (Right st)))
    {-# INLINE mGet #-}
    mPut st = MkExceptT (mBind (mPut st) (\u -> mPure (Right u)))
    {-# INLINE mPut #-}

instance (LawfulMonadState s m) => LawfulMonadState s (ExceptT e m) where
    msGetAssoc @a @b f g =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e a) (Either e b) (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a f)) (ExceptStep @e @m @a @b g)))
                (type (BindOp m s (Either e b) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g))))
                (type (BindOp m (Either e s) (Either e b) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g))))
                ( mTrans
                    (type (BindOp m (Either e a) (Either e b) (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a f)) (ExceptStep @e @m @a @b g)))
                    (type (BindOp m (Either e a) (Either e b) (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f)) (ExceptStep @e @m @a @b g)))
                    (type (BindOp m s (Either e b) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g))))
                    ( mBindCongL
                        (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a f)))
                        (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f)))
                        (type (ExceptStep @e @m @a @b g))
                        (exceptGetCollapse @e @s @m @a @f)
                    )
                    ( mTrans
                        (type (BindOp m (Either e a) (Either e b) (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f)) (ExceptStep @e @m @a @b g)))
                        (type (BindOp m s (Either e b) (StateGetOp s m) (BindComp @m @s @(Either e a) @(Either e b) (ExceptUnwrapCont @e @m @s @a f) (ExceptStep @e @m @a @b g))))
                        (type (BindOp m s (Either e b) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g))))
                        (msGetAssoc (type (ExceptUnwrapCont @e @m @s @a f)) (type (ExceptStep @e @m @a @b g)))
                        ( msGetCong
                            (type (BindComp @m @s @(Either e a) @(Either e b) (ExceptUnwrapCont @e @m @s @a f) (ExceptStep @e @m @a @b g)))
                            (type (ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g)))
                            (\st -> mRefl (type (BindOp m (Either e a) (Either e b) (UnExceptTSpec (f st)) (ExceptStep @e @m @a @b g))))
                        )
                    )
                )
                ( mSym
                    (type (BindOp m (Either e s) (Either e b) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g))))
                    (type (BindOp m s (Either e b) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @b (BindComp @(ExceptT e m) @s @a @b f g))))
                    (exceptGetCollapse @e @s @m @b @(BindComp @(ExceptT e m) @s @a @b f g))
                )
            )
    msGetCong @a f g fg =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a f)))
                (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f)))
                (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a g)))
                (exceptGetCollapse @e @s @m @a @f)
                ( mTrans
                    (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a f)))
                    (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a g)))
                    (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a g)))
                    ( msGetCong
                        (type (ExceptUnwrapCont @e @m @s @a f))
                        (type (ExceptUnwrapCont @e @m @s @a g))
                        (\st -> case fg st of MkExceptTEq eq -> eq)
                    )
                    ( mSym
                        (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a g)))
                        (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a g)))
                        (exceptGetCollapse @e @s @m @a @g)
                    )
                )
            )
    msPutAssoc @a @b f g st =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e a) (Either e b) (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a f)) (ExceptStep @e @m @a @b g)))
                (type (BindOp m () (Either e b) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g))))
                (type (BindOp m (Either e ()) (Either e b) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g))))
                ( mTrans
                    (type (BindOp m (Either e a) (Either e b) (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a f)) (ExceptStep @e @m @a @b g)))
                    (type (BindOp m (Either e a) (Either e b) (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f)) (ExceptStep @e @m @a @b g)))
                    (type (BindOp m () (Either e b) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g))))
                    ( mBindCongL
                        (type (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a f)))
                        (type (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f)))
                        (type (ExceptStep @e @m @a @b g))
                        (exceptPutCollapse @e @s @m @a @f st)
                    )
                    ( mTrans
                        (type (BindOp m (Either e a) (Either e b) (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f)) (ExceptStep @e @m @a @b g)))
                        (type (BindOp m () (Either e b) (StatePutOp s m st) (BindComp @m @() @(Either e a) @(Either e b) (ExceptUnwrapCont @e @m @() @a f) (ExceptStep @e @m @a @b g))))
                        (type (BindOp m () (Either e b) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g))))
                        (msPutAssoc (type (ExceptUnwrapCont @e @m @() @a f)) (type (ExceptStep @e @m @a @b g)) st)
                        ( msPutCong
                            (type (BindComp @m @() @(Either e a) @(Either e b) (ExceptUnwrapCont @e @m @() @a f) (ExceptStep @e @m @a @b g)))
                            (type (ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g)))
                            st
                            (mRefl (type (BindOp m (Either e a) (Either e b) (UnExceptTSpec (f '())) (ExceptStep @e @m @a @b g))))
                        )
                    )
                )
                ( mSym
                    (type (BindOp m (Either e ()) (Either e b) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g))))
                    (type (BindOp m () (Either e b) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @b (BindComp @(ExceptT e m) @() @a @b f g))))
                    (exceptPutCollapse @e @s @m @b @(BindComp @(ExceptT e m) @() @a @b f g) st)
                )
            )
    msPutCong @a f g st (MkExceptTEq fg) =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a f)))
                (type (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f)))
                (type (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a g)))
                (exceptPutCollapse @e @s @m @a @f st)
                ( mTrans
                    (type (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a f)))
                    (type (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a g)))
                    (type (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a g)))
                    (msPutCong (type (ExceptUnwrapCont @e @m @() @a f)) (type (ExceptUnwrapCont @e @m @() @a g)) st fg)
                    ( mSym
                        (type (BindOp m (Either e ()) (Either e a) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @a g)))
                        (type (BindOp m () (Either e a) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @a g)))
                        (exceptPutCollapse @e @s @m @a @g st)
                    )
                )
            )
    msPutPut s1 s2 =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e ()) (Either e ()) (BindOp m () (Either e ()) (StatePutOp s m s1) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2)))))
                (type (BindOp m () (Either e ()) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (ExceptLiftCont @e @m @())))
                (type (BindOp m () (Either e ()) (StatePutOp s m s2) (ExceptLiftCont @e @m @())))
                ( mTrans
                    (type (BindOp m (Either e ()) (Either e ()) (BindOp m () (Either e ()) (StatePutOp s m s1) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2)))))
                    (type (BindOp m () (Either e ()) (StatePutOp s m s1) (ExceptUnwrapCont @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2)))))
                    (type (BindOp m () (Either e ()) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (ExceptLiftCont @e @m @())))
                    (exceptPutCollapse @e @s @m @() @(StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2)) s1)
                    ( mTrans
                        (type (BindOp m () (Either e ()) (StatePutOp s m s1) (ExceptUnwrapCont @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2)))))
                        (type (BindOp m () (Either e ()) (StatePutOp s m s1) (BindComp @m @() @() @(Either e ()) (StatePutSeq @m @() (StatePutOp s m s2)) (ExceptLiftCont @e @m @()))))
                        (type (BindOp m () (Either e ()) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (ExceptLiftCont @e @m @())))
                        ( msPutCong
                            (type (ExceptUnwrapCont @e @m @() @() (StatePutSeq @(ExceptT e m) @() (StatePutOp s (ExceptT e m) s2))))
                            (type (BindComp @m @() @() @(Either e ()) (StatePutSeq @m @() (StatePutOp s m s2)) (ExceptLiftCont @e @m @())))
                            s1
                            (mRefl (type (BindOp m () (Either e ()) (StatePutOp s m s2) (ExceptLiftCont @e @m @()))))
                        )
                        ( mSym
                            (type (BindOp m () (Either e ()) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (ExceptLiftCont @e @m @())))
                            (type (BindOp m () (Either e ()) (StatePutOp s m s1) (BindComp @m @() @() @(Either e ()) (StatePutSeq @m @() (StatePutOp s m s2)) (ExceptLiftCont @e @m @()))))
                            (msPutAssoc (type (StatePutSeq @m @() (StatePutOp s m s2))) (type (ExceptLiftCont @e @m @())) s1)
                        )
                    )
                )
                ( mBindCongL
                    (type (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))))
                    (type (StatePutOp s m s2))
                    (type (ExceptLiftCont @e @m @()))
                    (msPutPut @s @m s1 s2)
                )
            )
    msPutGet st =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m))))))
                (type (BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s)))
                (type (BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePureCont @(ExceptT e m) @s st))))
                ( mTrans
                    (type (BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m))))))
                    (type (BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m))))))
                    (type (BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s)))
                    (exceptPutCollapse @e @s @m @s @(StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m))) st)
                    ( mTrans
                        (type (BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m))))))
                        (type (BindOp m () (Either e s) (StatePutOp s m st) (BindComp @m @() @s @(Either e s) (StatePutSeq @m @s (StateGetOp s m)) (ExceptLiftCont @e @m @s))))
                        (type (BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s)))
                        ( msPutCong
                            (type (ExceptUnwrapCont @e @m @() @s (StatePutSeq @(ExceptT e m) @s (StateGetOp s (ExceptT e m)))))
                            (type (BindComp @m @() @s @(Either e s) (StatePutSeq @m @s (StateGetOp s m)) (ExceptLiftCont @e @m @s)))
                            st
                            (mRefl (type (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s))))
                        )
                        ( mSym
                            (type (BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s)))
                            (type (BindOp m () (Either e s) (StatePutOp s m st) (BindComp @m @() @s @(Either e s) (StatePutSeq @m @s (StateGetOp s m)) (ExceptLiftCont @e @m @s))))
                            (msPutAssoc (type (StatePutSeq @m @s (StateGetOp s m))) (type (ExceptLiftCont @e @m @s)) st)
                        )
                    )
                )
                ( mTrans
                    (type (BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s)))
                    (type (BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st))))
                    (type (BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePureCont @(ExceptT e m) @s st))))
                    ( mTrans
                        (type (BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (ExceptLiftCont @e @m @s)))
                        (type (BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)) (ExceptLiftCont @e @m @s)))
                        (type (BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st))))
                        ( mBindCongL
                            (type (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))))
                            (type (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)))
                            (type (ExceptLiftCont @e @m @s))
                            (msPutGet @s @m st)
                        )
                        ( mTrans
                            (type (BindOp m s (Either e s) (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)) (ExceptLiftCont @e @m @s)))
                            (type (BindOp m () (Either e s) (StatePutOp s m st) (BindComp @m @() @s @(Either e s) (StatePureCont @m @s st) (ExceptLiftCont @e @m @s))))
                            (type (BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st))))
                            (msPutAssoc (type (StatePureCont @m @s st)) (type (ExceptLiftCont @e @m @s)) st)
                            ( msPutCong
                                (type (BindComp @m @() @s @(Either e s) (StatePureCont @m @s st) (ExceptLiftCont @e @m @s)))
                                (type (ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st)))
                                st
                                (mLeftId st (type (ExceptLiftCont @e @m @s)))
                            )
                        )
                    )
                    ( mSym
                        (type (BindOp m (Either e ()) (Either e s) (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @())) (ExceptStep @e @m @() @s (StatePureCont @(ExceptT e m) @s st))))
                        (type (BindOp m () (Either e s) (StatePutOp s m st) (ExceptUnwrapCont @e @m @() @s (StatePureCont @(ExceptT e m) @s st))))
                        (exceptPutCollapse @e @s @m @s @(StatePureCont @(ExceptT e m) @s st) st)
                    )
                )
            )
    msGetPut =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e s) (Either e ()) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @() (StatePutCont @s @(ExceptT e m)))))
                (type (BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @())))
                (type (PureOp m (Either e ()) (Right '())))
                ( mTrans
                    (type (BindOp m (Either e s) (Either e ()) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @() (StatePutCont @s @(ExceptT e m)))))
                    (type (BindOp m s (Either e ()) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @() (StatePutCont @s @(ExceptT e m)))))
                    (type (BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @())))
                    (exceptGetCollapse @e @s @m @() @(StatePutCont @s @(ExceptT e m)))
                    ( mTrans
                        (type (BindOp m s (Either e ()) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @() (StatePutCont @s @(ExceptT e m)))))
                        (type (BindOp m s (Either e ()) (StateGetOp s m) (BindComp @m @s @() @(Either e ()) (StatePutCont @s @m) (ExceptLiftCont @e @m @()))))
                        (type (BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @())))
                        ( msGetCong
                            (type (ExceptUnwrapCont @e @m @s @() (StatePutCont @s @(ExceptT e m))))
                            (type (BindComp @m @s @() @(Either e ()) (StatePutCont @s @m) (ExceptLiftCont @e @m @())))
                            (\st -> mRefl (type (BindOp m () (Either e ()) (StatePutOp s m st) (ExceptLiftCont @e @m @()))))
                        )
                        ( mSym
                            (type (BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @())))
                            (type (BindOp m s (Either e ()) (StateGetOp s m) (BindComp @m @s @() @(Either e ()) (StatePutCont @s @m) (ExceptLiftCont @e @m @()))))
                            (msGetAssoc (type (StatePutCont @s @m)) (type (ExceptLiftCont @e @m @())))
                        )
                    )
                )
                ( mTrans
                    (type (BindOp m () (Either e ()) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (ExceptLiftCont @e @m @())))
                    (type (BindOp m () (Either e ()) (PureOp m () '()) (ExceptLiftCont @e @m @())))
                    (type (PureOp m (Either e ()) (Right '())))
                    ( mBindCongL
                        (type (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)))
                        (type (PureOp m () '()))
                        (type (ExceptLiftCont @e @m @()))
                        (msGetPut @s @m)
                    )
                    (mLeftId (type '()) (type (ExceptLiftCont @e @m @())))
                )
            )
    msGetGet @a k =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateGetGetStep @s @(ExceptT e m) @a k))))
                (type (BindOp m s (Either e a) (StateGetOp s m) (StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k))))
                (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k))))
                ( mTrans
                    (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateGetGetStep @s @(ExceptT e m) @a k))))
                    (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateGetGetStep @s @(ExceptT e m) @a k))))
                    (type (BindOp m s (Either e a) (StateGetOp s m) (StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k))))
                    (exceptGetCollapse @e @s @m @a @(StateGetGetStep @s @(ExceptT e m) @a k))
                    ( msGetCong
                        (type (ExceptUnwrapCont @e @m @s @a (StateGetGetStep @s @(ExceptT e m) @a k)))
                        (type (StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k)))
                        ( \s1 ->
                            mTrans
                                (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateGetGetInner @s @(ExceptT e m) @a k s1))))
                                (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateGetGetInner @s @(ExceptT e m) @a k s1))))
                                (type (BindOp m s (Either e a) (StateGetOp s m) (StateGetGetInner @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k) s1)))
                                (exceptGetCollapse @e @s @m @a @(StateGetGetInner @s @(ExceptT e m) @a k s1))
                                ( msGetCong
                                    (type (ExceptUnwrapCont @e @m @s @a (StateGetGetInner @s @(ExceptT e m) @a k s1)))
                                    (type (StateGetGetInner @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k) s1))
                                    (\s2 -> mRefl (type (UnExceptTSpec (k s1 s2))))
                                )
                        )
                    )
                )
                ( mTrans
                    (type (BindOp m s (Either e a) (StateGetOp s m) (StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k))))
                    (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k))))
                    (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k))))
                    ( mTrans
                        (type (BindOp m s (Either e a) (StateGetOp s m) (StateGetGetStep @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k))))
                        (type (BindOp m s (Either e a) (StateGetOp s m) (StateDiagCont @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k))))
                        (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k))))
                        (msGetGet (type (ExceptGetGetK @e @s @m @a k)))
                        ( msGetCong
                            (type (StateDiagCont @s @m @(Either e a) (ExceptGetGetK @e @s @m @a k)))
                            (type (ExceptUnwrapCont @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k)))
                            (\st -> mRefl (type (UnExceptTSpec (k st st))))
                        )
                    )
                    ( mSym
                        (type (BindOp m (Either e s) (Either e a) (BindOp m s (Either e s) (StateGetOp s m) (ExceptLiftCont @e @m @s)) (ExceptStep @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k))))
                        (type (BindOp m s (Either e a) (StateGetOp s m) (ExceptUnwrapCont @e @m @s @a (StateDiagCont @s @(ExceptT e m) @a k))))
                        (exceptGetCollapse @e @s @m @a @(StateDiagCont @s @(ExceptT e m) @a k))
                    )
                )
            )

-- Lifting instance: WriterT w m

type instance StateGetOp s (WriterT w m) = LiftOp (WriterT w) m s (StateGetOp s m)
type instance StatePutOp s (WriterT w m) st' = LiftOp (WriterT w) m () (StatePutOp s m st')

-- | Helper: unwrap @WriterTSpec@ continuation at accumulator @acc@ for direct binding inside @m@.
type WriterUnwrapCont ::
    forall (w :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> WriterTSpec w m b) -> w -> a %U -> MonadSpec m (b, w)
type WriterUnwrapCont @w @m @a @b k acc = \x -> UnWriterTSpec (k x) acc

-- | Unwrap a binary continuation inside 'WriterTSpec' at accumulator @acc@.
type WriterGetGetK ::
    forall (w :: Type) (s :: Type) (m :: Type -> Type) (a :: Type).
    (s %U -> s %U -> WriterTSpec w m a) -> w -> s %U -> s %U -> MonadSpec m (a, w)
type WriterGetGetK @w @s @m @a k acc = \s1 s2 -> UnWriterTSpec (k s1 s2) acc

-- | Simplify @BindOp m (s, w) (a, w) (BindOp m s (s, w) get (WriterLiftCont acc)) (WriterStep k)@.
writerGetCollapse ::
    forall w s m a (acc :: w) (k :: s %U -> WriterTSpec w m a).
    (LawfulMonadState s m) =>
    MonadEq
        m
        (a, w)
        (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a k))
        (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a k acc))
writerGetCollapse =
    mTrans
        (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a k)))
        (type (BindOp m s (a, w) (StateGetOp s m) (BindComp @m @s @(s, w) @(a, w) (WriterLiftCont @w @m @s acc) (WriterStep @w @m @s @a k))))
        (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a k acc)))
        (msGetAssoc (type (WriterLiftCont @w @m @s acc)) (type (WriterStep @w @m @s @a k)))
        ( msGetCong
            (type (BindComp @m @s @(s, w) @(a, w) (WriterLiftCont @w @m @s acc) (WriterStep @w @m @s @a k)))
            (type (WriterUnwrapCont @w @m @s @a k acc))
            (\st -> mLeftId (type '(st, acc)) (type (WriterStep @w @m @s @a k)))
        )

-- | Simplify @BindOp m ((), w) (a, w) (BindOp m () ((), w) (put st) (WriterLiftCont acc)) (WriterStep k)@.
writerPutCollapse ::
    forall w s m a (acc :: w) (k :: () %U -> WriterTSpec w m a).
    (LawfulMonadState s m) =>
    foreach (st :: s) ->
    MonadEq
        m
        (a, w)
        (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a k))
        (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a k acc))
writerPutCollapse st =
    mTrans
        (type (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a k)))
        (type (BindOp m () (a, w) (StatePutOp s m st) (BindComp @m @() @((), w) @(a, w) (WriterLiftCont @w @m @() acc) (WriterStep @w @m @() @a k))))
        (type (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a k acc)))
        (msPutAssoc (type (WriterLiftCont @w @m @() acc)) (type (WriterStep @w @m @() @a k)) st)
        ( msPutCong
            (type (BindComp @m @() @((), w) @(a, w) (WriterLiftCont @w @m @() acc) (WriterStep @w @m @() @a k)))
            (type (WriterUnwrapCont @w @m @() @a k acc))
            st
            (mLeftId (type '( '(), acc)) (type (WriterStep @w @m @() @a k)))
        )

instance (LawfulMonadStateCore s m) => LawfulMonadStateCore s (WriterT w m) where
    mGet = MkWriterT (\acc -> mBind mGet (\st -> mPure (st, acc)))
    {-# INLINE mGet #-}
    mPut st = MkWriterT (\acc -> mBind (mPut st) (\u -> mPure (u, acc)))
    {-# INLINE mPut #-}

instance (LawfulMonadState s m) => LawfulMonadState s (WriterT w m) where
    msGetAssoc @a @b f g =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m (a, w) (b, w) (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a f)) (WriterStep @w @m @a @b g)))
                    (type (BindOp m s (b, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc)))
                    (type (BindOp m (s, w) (b, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g))))
                    ( mTrans
                        (type (BindOp m (a, w) (b, w) (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a f)) (WriterStep @w @m @a @b g)))
                        (type (BindOp m (a, w) (b, w) (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc)) (WriterStep @w @m @a @b g)))
                        (type (BindOp m s (b, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc)))
                        ( mBindCongL
                            (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a f)))
                            (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc)))
                            (type (WriterStep @w @m @a @b g))
                            (writerGetCollapse @w @s @m @a @acc @f)
                        )
                        ( mTrans
                            (type (BindOp m (a, w) (b, w) (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc)) (WriterStep @w @m @a @b g)))
                            (type (BindOp m s (b, w) (StateGetOp s m) (BindComp @m @s @(a, w) @(b, w) (WriterUnwrapCont @w @m @s @a f acc) (WriterStep @w @m @a @b g))))
                            (type (BindOp m s (b, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc)))
                            (msGetAssoc (type (WriterUnwrapCont @w @m @s @a f acc)) (type (WriterStep @w @m @a @b g)))
                            ( msGetCong
                                (type (BindComp @m @s @(a, w) @(b, w) (WriterUnwrapCont @w @m @s @a f acc) (WriterStep @w @m @a @b g)))
                                (type (WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc))
                                (\st -> mRefl (type (BindOp m (a, w) (b, w) (UnWriterTSpec (f st) acc) (WriterStep @w @m @a @b g))))
                            )
                        )
                    )
                    ( mSym
                        (type (BindOp m (s, w) (b, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g))))
                        (type (BindOp m s (b, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @b (BindComp @(WriterT w m) @s @a @b f g) acc)))
                        (writerGetCollapse @w @s @m @b @acc @(BindComp @(WriterT w m) @s @a @b f g))
                    )
            )
    msGetCong @a f g fg =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a f)))
                    (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc)))
                    (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a g)))
                    (writerGetCollapse @w @s @m @a @acc @f)
                    ( mTrans
                        (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a f acc)))
                        (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a g acc)))
                        (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a g)))
                        ( msGetCong
                            (type (WriterUnwrapCont @w @m @s @a f acc))
                            (type (WriterUnwrapCont @w @m @s @a g acc))
                            (\st -> case fg st of MkWriterTEq eq -> eq acc)
                        )
                        ( mSym
                            (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a g)))
                            (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a g acc)))
                            (writerGetCollapse @w @s @m @a @acc @g)
                        )
                    )
            )
    msPutAssoc @a @b f g st =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m (a, w) (b, w) (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a f)) (WriterStep @w @m @a @b g)))
                    (type (BindOp m () (b, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc)))
                    (type (BindOp m ((), w) (b, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g))))
                    ( mTrans
                        (type (BindOp m (a, w) (b, w) (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a f)) (WriterStep @w @m @a @b g)))
                        (type (BindOp m (a, w) (b, w) (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc)) (WriterStep @w @m @a @b g)))
                        (type (BindOp m () (b, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc)))
                        ( mBindCongL
                            (type (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a f)))
                            (type (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc)))
                            (type (WriterStep @w @m @a @b g))
                            (writerPutCollapse @w @s @m @a @acc @f st)
                        )
                        ( mTrans
                            (type (BindOp m (a, w) (b, w) (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc)) (WriterStep @w @m @a @b g)))
                            (type (BindOp m () (b, w) (StatePutOp s m st) (BindComp @m @() @(a, w) @(b, w) (WriterUnwrapCont @w @m @() @a f acc) (WriterStep @w @m @a @b g))))
                            (type (BindOp m () (b, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc)))
                            (msPutAssoc (type (WriterUnwrapCont @w @m @() @a f acc)) (type (WriterStep @w @m @a @b g)) st)
                            ( msPutCong
                                (type (BindComp @m @() @(a, w) @(b, w) (WriterUnwrapCont @w @m @() @a f acc) (WriterStep @w @m @a @b g)))
                                (type (WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc))
                                st
                                (mRefl (type (BindOp m (a, w) (b, w) (UnWriterTSpec (f '()) acc) (WriterStep @w @m @a @b g))))
                            )
                        )
                    )
                    ( mSym
                        (type (BindOp m ((), w) (b, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g))))
                        (type (BindOp m () (b, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @b (BindComp @(WriterT w m) @() @a @b f g) acc)))
                        (writerPutCollapse @w @s @m @b @acc @(BindComp @(WriterT w m) @() @a @b f g) st)
                    )
            )
    msPutCong @a f g st (MkWriterTEq fg) =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a f)))
                    (type (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc)))
                    (type (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a g)))
                    (writerPutCollapse @w @s @m @a @acc @f st)
                    ( mTrans
                        (type (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a f acc)))
                        (type (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a g acc)))
                        (type (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a g)))
                        (msPutCong (type (WriterUnwrapCont @w @m @() @a f acc)) (type (WriterUnwrapCont @w @m @() @a g acc)) st (fg acc))
                        ( mSym
                            (type (BindOp m ((), w) (a, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @a g)))
                            (type (BindOp m () (a, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @a g acc)))
                            (writerPutCollapse @w @s @m @a @acc @g st)
                        )
                    )
            )
    msPutPut s1 s2 =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m ((), w) ((), w) (BindOp m () ((), w) (StatePutOp s m s1) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)))))
                    (type (BindOp m () ((), w) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (WriterLiftCont @w @m @() acc)))
                    (type (BindOp m () ((), w) (StatePutOp s m s2) (WriterLiftCont @w @m @() acc)))
                    ( mTrans
                        (type (BindOp m ((), w) ((), w) (BindOp m () ((), w) (StatePutOp s m s1) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)))))
                        (type (BindOp m () ((), w) (StatePutOp s m s1) (WriterUnwrapCont @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)) acc)))
                        (type (BindOp m () ((), w) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (WriterLiftCont @w @m @() acc)))
                        (writerPutCollapse @w @s @m @() @acc @(StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)) s1)
                        ( mTrans
                            (type (BindOp m () ((), w) (StatePutOp s m s1) (WriterUnwrapCont @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)) acc)))
                            (type (BindOp m () ((), w) (StatePutOp s m s1) (BindComp @m @() @() @((), w) (StatePutSeq @m @() (StatePutOp s m s2)) (WriterLiftCont @w @m @() acc))))
                            (type (BindOp m () ((), w) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (WriterLiftCont @w @m @() acc)))
                            ( msPutCong
                                (type (WriterUnwrapCont @w @m @() @() (StatePutSeq @(WriterT w m) @() (StatePutOp s (WriterT w m) s2)) acc))
                                (type (BindComp @m @() @() @((), w) (StatePutSeq @m @() (StatePutOp s m s2)) (WriterLiftCont @w @m @() acc)))
                                s1
                                (mRefl (type (BindOp m () ((), w) (StatePutOp s m s2) (WriterLiftCont @w @m @() acc))))
                            )
                            ( mSym
                                (type (BindOp m () ((), w) (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))) (WriterLiftCont @w @m @() acc)))
                                (type (BindOp m () ((), w) (StatePutOp s m s1) (BindComp @m @() @() @((), w) (StatePutSeq @m @() (StatePutOp s m s2)) (WriterLiftCont @w @m @() acc))))
                                (msPutAssoc (type (StatePutSeq @m @() (StatePutOp s m s2))) (type (WriterLiftCont @w @m @() acc)) s1)
                            )
                        )
                    )
                    ( mBindCongL
                        (type (BindOp m () () (StatePutOp s m s1) (StatePutSeq @m @() (StatePutOp s m s2))))
                        (type (StatePutOp s m s2))
                        (type (WriterLiftCont @w @m @() acc))
                        (msPutPut @s @m s1 s2)
                    )
            )
    msPutGet st =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))))))
                    (type (BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc)))
                    (type (BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePureCont @(WriterT w m) @s st))))
                    ( mTrans
                        (type (BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))))))
                        (type (BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))) acc)))
                        (type (BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc)))
                        (writerPutCollapse @w @s @m @s @acc @(StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))) st)
                        ( mTrans
                            (type (BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))) acc)))
                            (type (BindOp m () (s, w) (StatePutOp s m st) (BindComp @m @() @s @(s, w) (StatePutSeq @m @s (StateGetOp s m)) (WriterLiftCont @w @m @s acc))))
                            (type (BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc)))
                            ( msPutCong
                                (type (WriterUnwrapCont @w @m @() @s (StatePutSeq @(WriterT w m) @s (StateGetOp s (WriterT w m))) acc))
                                (type (BindComp @m @() @s @(s, w) (StatePutSeq @m @s (StateGetOp s m)) (WriterLiftCont @w @m @s acc)))
                                st
                                (mRefl (type (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc))))
                            )
                            ( mSym
                                (type (BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc)))
                                (type (BindOp m () (s, w) (StatePutOp s m st) (BindComp @m @() @s @(s, w) (StatePutSeq @m @s (StateGetOp s m)) (WriterLiftCont @w @m @s acc))))
                                (msPutAssoc (type (StatePutSeq @m @s (StateGetOp s m))) (type (WriterLiftCont @w @m @s acc)) st)
                            )
                        )
                    )
                    ( mTrans
                        (type (BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc)))
                        (type (BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc)))
                        (type (BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePureCont @(WriterT w m) @s st))))
                        ( mTrans
                            (type (BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))) (WriterLiftCont @w @m @s acc)))
                            (type (BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)) (WriterLiftCont @w @m @s acc)))
                            (type (BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc)))
                            ( mBindCongL
                                (type (BindOp m () s (StatePutOp s m st) (StatePutSeq @m @s (StateGetOp s m))))
                                (type (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)))
                                (type (WriterLiftCont @w @m @s acc))
                                (msPutGet @s @m st)
                            )
                            ( mTrans
                                (type (BindOp m s (s, w) (BindOp m () s (StatePutOp s m st) (StatePureCont @m @s st)) (WriterLiftCont @w @m @s acc)))
                                (type (BindOp m () (s, w) (StatePutOp s m st) (BindComp @m @() @s @(s, w) (StatePureCont @m @s st) (WriterLiftCont @w @m @s acc))))
                                (type (BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc)))
                                (msPutAssoc (type (StatePureCont @m @s st)) (type (WriterLiftCont @w @m @s acc)) st)
                                ( msPutCong
                                    (type (BindComp @m @() @s @(s, w) (StatePureCont @m @s st) (WriterLiftCont @w @m @s acc)))
                                    (type (WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc))
                                    st
                                    (mLeftId st (type (WriterLiftCont @w @m @s acc)))
                                )
                            )
                        )
                        ( mSym
                            (type (BindOp m ((), w) (s, w) (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc)) (WriterStep @w @m @() @s (StatePureCont @(WriterT w m) @s st))))
                            (type (BindOp m () (s, w) (StatePutOp s m st) (WriterUnwrapCont @w @m @() @s (StatePureCont @(WriterT w m) @s st) acc)))
                            (writerPutCollapse @w @s @m @s @acc @(StatePureCont @(WriterT w m) @s st) st)
                        )
                    )
            )
    msGetPut =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m (s, w) ((), w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @() (StatePutCont @s @(WriterT w m)))))
                    (type (BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc)))
                    (type (PureOp m ((), w) '( '(), acc)))
                    ( mTrans
                        (type (BindOp m (s, w) ((), w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @() (StatePutCont @s @(WriterT w m)))))
                        (type (BindOp m s ((), w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @() (StatePutCont @s @(WriterT w m)) acc)))
                        (type (BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc)))
                        (writerGetCollapse @w @s @m @() @acc @(StatePutCont @s @(WriterT w m)))
                        ( mTrans
                            (type (BindOp m s ((), w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @() (StatePutCont @s @(WriterT w m)) acc)))
                            (type (BindOp m s ((), w) (StateGetOp s m) (BindComp @m @s @() @((), w) (StatePutCont @s @m) (WriterLiftCont @w @m @() acc))))
                            (type (BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc)))
                            ( msGetCong
                                (type (WriterUnwrapCont @w @m @s @() (StatePutCont @s @(WriterT w m)) acc))
                                (type (BindComp @m @s @() @((), w) (StatePutCont @s @m) (WriterLiftCont @w @m @() acc)))
                                (\st -> mRefl (type (BindOp m () ((), w) (StatePutOp s m st) (WriterLiftCont @w @m @() acc))))
                            )
                            ( mSym
                                (type (BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc)))
                                (type (BindOp m s ((), w) (StateGetOp s m) (BindComp @m @s @() @((), w) (StatePutCont @s @m) (WriterLiftCont @w @m @() acc))))
                                (msGetAssoc (type (StatePutCont @s @m)) (type (WriterLiftCont @w @m @() acc)))
                            )
                        )
                    )
                    ( mTrans
                        (type (BindOp m () ((), w) (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)) (WriterLiftCont @w @m @() acc)))
                        (type (BindOp m () ((), w) (PureOp m () '()) (WriterLiftCont @w @m @() acc)))
                        (type (PureOp m ((), w) '( '(), acc)))
                        ( mBindCongL
                            (type (BindOp m s () (StateGetOp s m) (StatePutCont @s @m)))
                            (type (PureOp m () '()))
                            (type (WriterLiftCont @w @m @() acc))
                            (msGetPut @s @m)
                        )
                        (mLeftId (type '()) (type (WriterLiftCont @w @m @() acc)))
                    )
            )
    msGetGet @a k =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateGetGetStep @s @(WriterT w m) @a k))))
                    (type (BindOp m s (a, w) (StateGetOp s m) (StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc))))
                    (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k))))
                    ( mTrans
                        (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateGetGetStep @s @(WriterT w m) @a k))))
                        (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateGetGetStep @s @(WriterT w m) @a k) acc)))
                        (type (BindOp m s (a, w) (StateGetOp s m) (StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc))))
                        (writerGetCollapse @w @s @m @a @acc @(StateGetGetStep @s @(WriterT w m) @a k))
                        ( msGetCong
                            (type (WriterUnwrapCont @w @m @s @a (StateGetGetStep @s @(WriterT w m) @a k) acc))
                            (type (StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc)))
                            ( \s1 ->
                                mTrans
                                    (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateGetGetInner @s @(WriterT w m) @a k s1))))
                                    (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateGetGetInner @s @(WriterT w m) @a k s1) acc)))
                                    (type (BindOp m s (a, w) (StateGetOp s m) (StateGetGetInner @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc) s1)))
                                    (writerGetCollapse @w @s @m @a @acc @(StateGetGetInner @s @(WriterT w m) @a k s1))
                                    ( msGetCong
                                        (type (WriterUnwrapCont @w @m @s @a (StateGetGetInner @s @(WriterT w m) @a k s1) acc))
                                        (type (StateGetGetInner @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc) s1))
                                        (\s2 -> mRefl (type (UnWriterTSpec (k s1 s2) acc)))
                                    )
                            )
                        )
                    )
                    ( mTrans
                        (type (BindOp m s (a, w) (StateGetOp s m) (StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc))))
                        (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k) acc)))
                        (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k))))
                        ( mTrans
                            (type (BindOp m s (a, w) (StateGetOp s m) (StateGetGetStep @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc))))
                            (type (BindOp m s (a, w) (StateGetOp s m) (StateDiagCont @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc))))
                            (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k) acc)))
                            (msGetGet (type (WriterGetGetK @w @s @m @a k acc)))
                            ( msGetCong
                                (type (StateDiagCont @s @m @(a, w) (WriterGetGetK @w @s @m @a k acc)))
                                (type (WriterUnwrapCont @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k) acc))
                                (\st -> mRefl (type (UnWriterTSpec (k st st) acc)))
                            )
                        )
                        ( mSym
                            (type (BindOp m (s, w) (a, w) (BindOp m s (s, w) (StateGetOp s m) (WriterLiftCont @w @m @s acc)) (WriterStep @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k))))
                            (type (BindOp m s (a, w) (StateGetOp s m) (WriterUnwrapCont @w @m @s @a (StateDiagCont @s @(WriterT w m) @a k) acc)))
                            (writerGetCollapse @w @s @m @a @acc @(StateDiagCont @s @(WriterT w m) @a k))
                        )
                    )
            )
