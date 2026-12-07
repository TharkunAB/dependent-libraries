{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Lawful mtl-style writer capability class ('LawfulMonadWriter') with
verified algebraic laws ('mwTellMempty', 'mwTellAppend', 'mwListenPure',
'mwListenTell', 'mwPassPureId') and lawful lifting instances across
'WriterT', 'IdentityT', 'ReaderT', 'StateT', and 'ExceptT'.
-}
module Control.Monad.Writer.Class.Dependent (
    -- * Type-level bridges
    WriterOp,
    WriterTellOp,
    WriterListenOp,
    WriterPassOp,
    WriterSeqCont,

    -- * Lawful MonadWriter capability class
    LawfulMonadWriterCore (..),
    LawfulMonadWriter (..),
    mTell,

    -- * Derived verified Writer laws
    mwTellMempty,
    mwTellAppend,
    mwListenPure,
    mwListenTell,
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
    ReaderStep,
    ReaderT (..),
    ReaderTEq (..),
    ReaderTSpec (..),
    UnReaderTSpec,
 )
import Control.Monad.Trans.State.Dependent (
    StateStep,
    StateT (..),
    StateTEq (..),
    StateTSpec (..),
    UnStateTSpec,
 )
import Control.Monad.Trans.Writer.Dependent (
    LawfulMonoid (..),
    LawfulMonoidCore (..),
    ListenAccCont,
    ListenOp,
    MappendOp,
    MemptyOp,
    PassAccCont,
    PassOp,
    UnWriterTSpec,
    WriterStep,
    WriterT (..),
    WriterTEq (..),
    WriterTSpec (..),
    listen,
    pass,
    passPureId,
 )
import Data.Function.Dependent (id (..))
import Data.Kind (Type)
import Data.Sigma.Dependent (Sigma (..))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Either (..))

-- | Type-level bridge for 'mWriter' in writer-capable monad @m@.
type WriterOp :: forall (w :: Type) (m :: Type -> Type) (a :: Type) -> a -> w -> MonadSpec m a
type family WriterOp w m a x w1

-- | Type-level bridge for 'mTell' defined as @writer ((), w1)@.
type WriterTellOp :: forall (w :: Type) (m :: Type -> Type). w -> MonadSpec m ()
type WriterTellOp @w @m w1 = WriterOp w m () '() w1

-- | Type-level bridge for 'mListen' in writer-capable monad @m@.
type WriterListenOp :: forall (w :: Type) (m :: Type -> Type) (a :: Type) -> MonadSpec m a -> MonadSpec m (a, w)
type family WriterListenOp w m a mx

-- | Type-level bridge for 'mPass' in writer-capable monad @m@.
type WriterPassOp ::
    forall (w :: Type) (m :: Type -> Type) (a :: Type) ->
    MonadSpec m (a, w %U -> w) ->
    MonadSpec m a
type family WriterPassOp w m a mx

-- | Constant continuation ignoring @()@ for sequencing after 'mTell'.
type WriterSeqCont :: forall (m :: Type -> Type) (a :: Type). MonadSpec m a -> () %U -> MonadSpec m a
type WriterSeqCont @m @a mx = \_ -> mx

-- | Computational mtl-style writer capability class without proof methods.
class (LawfulMonoidCore w, LawfulMonadCore m) => LawfulMonadWriterCore (w :: Type) (m :: Type -> Type) | m -> w where
    -- | Emit a result value paired with a log entry.
    mWriter :: forall a. (a, w) -> m a

    -- | Run a computation and expose its local log alongside its result.
    mListen :: forall a. m a -> m (a, w)

    -- | Run a computation producing a log transformation and apply it to its local log.
    mPass :: forall a. m (a, w -> w) -> m a

-- | Lawful mtl-style writer capability class with verified algebraic laws.
class (LawfulMonoid w, LawfulMonad m, LawfulMonadWriterCore w m) => LawfulMonadWriter (w :: Type) (m :: Type -> Type) | m -> w where
    -- | Writer identity law: @writer (x, mempty) == pure x@.
    mwWriterMempty ::
        forall a.
        forall (x :: a) ->
        MonadEq m a (WriterOp w m a x (MemptyOp w)) (PureOp m a x)

    -- | Binding after 'WriterOp' into a pure result preserves the emitted log.
    mwWriterBindPure ::
        forall a b.
        forall (x :: a) (y :: b) (w1 :: w) (k :: a %U -> MonadSpec m b) ->
        (k x :~: PureOp m b y) ->
        MonadEq m b (BindOp m a b (WriterOp w m a x w1) k) (WriterOp w m b y w1)

    -- | Binding after 'WriterOp' into another 'WriterOp' concatenates logs associatively.
    mwWriterBindWriter ::
        forall a b.
        forall (x :: a) (y :: b) (k :: a %U -> MonadSpec m b) ->
        foreach (w1 :: w) ->
        foreach (w2 :: w) ->
        (k x :~: WriterOp w m b y w2) ->
        MonadEq m b (BindOp m a b (WriterOp w m a x w1) k) (WriterOp w m b y (MappendOp w w1 w2))

    -- | Listening to a 'WriterOp' exposes its log entry alongside the value.
    mwListenWriter ::
        forall a.
        forall (x :: a) ->
        foreach (w1 :: w) ->
        MonadEq m (a, w) (WriterListenOp w m a (WriterOp w m a x w1)) (WriterOp w m (a, w) '(x, w1) w1)

    -- | Listening to a pure computation produces an empty local log.
    mwListenPureCore ::
        forall a.
        forall (x :: a) ->
        MonadEq m (a, w) (WriterListenOp w m a (PureOp m a x)) (PureOp m (a, w) '(x, MemptyOp w))

    -- | Congruence of 'mPass' under 'MonadEq'.
    mwPassCong ::
        forall a.
        forall (mx :: MonadSpec m (a, w %U -> w)) (my :: MonadSpec m (a, w %U -> w)) ->
        MonadEq m (a, w %U -> w) mx my ->
        MonadEq m a (WriterPassOp w m a mx) (WriterPassOp w m a my)

    -- | Writer law: @pass (pure (x, id)) == pure x@.
    mwPassPureId ::
        forall a.
        forall (x :: a) ->
        MonadEq m a (WriterPassOp w m a (PureOp m (a, w %U -> w) '(x, id))) (PureOp m a x)

-- | Append log entry @w1@ onto the ambient writer log.
mTell :: forall w m. (LawfulMonadWriterCore w m) => w -> m ()
mTell w1 = mWriter ((), w1)
{-# INLINE mTell #-}

-- | Derived Writer law: @tell mempty == pure ()@.
mwTellMempty ::
    forall w m.
    (LawfulMonadWriter w m) =>
    MonadEq m () (WriterTellOp @w @m (MemptyOp w)) (PureOp m () '())
mwTellMempty = mwWriterMempty @w @m (type '())

-- | Derived Writer law: @tell w1 >> tell w2 == tell (w1 <> w2)@.
mwTellAppend ::
    forall w m.
    (LawfulMonadWriter w m) =>
    foreach (w1 :: w) ->
    foreach (w2 :: w) ->
    MonadEq
        m
        ()
        (BindOp m () () (WriterTellOp @w @m w1) (WriterSeqCont @m @() (WriterTellOp @w @m w2)))
        (WriterTellOp @w @m (MappendOp w w1 w2))
mwTellAppend w1 w2 =
    mwWriterBindWriter (type '()) (type '()) (type (WriterSeqCont @m @() (WriterTellOp @w @m w2))) w1 w2 Refl

-- | Derived Writer law: @listen (pure x) == pure (x, mempty)@.
mwListenPure ::
    forall w m a (x :: a).
    (LawfulMonadWriter w m) =>
    MonadEq m (a, w) (WriterListenOp w m a (PureOp m a x)) (PureOp m (a, w) '(x, MemptyOp w))
mwListenPure = mwListenPureCore @w @m x

-- | Derived Writer law: @listen (tell w1) == tell w1 >> pure ((), w1)@.
mwListenTell ::
    forall w m.
    (LawfulMonadWriter w m) =>
    foreach (w1 :: w) ->
    MonadEq
        m
        ((), w)
        (WriterListenOp w m () (WriterTellOp @w @m w1))
        (BindOp m () ((), w) (WriterTellOp @w @m w1) (WriterSeqCont @m @((), w) (PureOp m ((), w) '( '(), w1))))
mwListenTell w1 =
    mTrans
        (type (WriterListenOp w m () (WriterTellOp @w @m w1)))
        (type (WriterOp w m ((), w) '( '(), w1) w1))
        (type (BindOp m () ((), w) (WriterTellOp @w @m w1) (WriterSeqCont @m @((), w) (PureOp m ((), w) '( '(), w1)))))
        (mwListenWriter @w @m (type '()) w1)
        ( mSym
            (type (BindOp m () ((), w) (WriterTellOp @w @m w1) (WriterSeqCont @m @((), w) (PureOp m ((), w) '( '(), w1)))))
            (type (WriterOp w m ((), w) '( '(), w1) w1))
            (mwWriterBindPure (type '()) (type '( '(), w1)) w1 (type (WriterSeqCont @m @((), w) (PureOp m ((), w) '( '(), w1)))) Refl)
        )

-- Base instance: WriterT w m

-- | Transport the right-hand side of 'MonadEq' along a propositional equality.
eqMonadEqR ::
    forall m a (x :: MonadSpec m a) (y1 :: MonadSpec m a) (y2 :: MonadSpec m a).
    y1 :~: y2 ->
    MonadEq m a x y1 ->
    MonadEq m a x y2
eqMonadEqR Refl eq = eq

-- | Congruence for 'UnWriterTSpec' at accumulator @acc@.
eqUnWriter ::
    forall w m a (acc :: w) (u :: WriterTSpec w m a) (v :: WriterTSpec w m a).
    u :~: v ->
    UnWriterTSpec u acc :~: UnWriterTSpec v acc
eqUnWriter Refl = Refl

-- | Congruence for 'UnIdentityTSpec'.
eqUnIdentity ::
    forall m a (u :: IdentityTSpec m a) (v :: IdentityTSpec m a).
    u :~: v ->
    UnIdentityTSpec u :~: UnIdentityTSpec v
eqUnIdentity Refl = Refl

-- | Congruence for 'UnReaderTSpec' at environment @env@.
eqUnReader ::
    forall r m a (env :: r) (u :: ReaderTSpec r m a) (v :: ReaderTSpec r m a).
    u :~: v ->
    UnReaderTSpec u env :~: UnReaderTSpec v env
eqUnReader Refl = Refl

-- | Congruence for 'UnStateTSpec' at state @st@.
eqUnState ::
    forall s m a (st :: s) (u :: StateTSpec s m a) (v :: StateTSpec s m a).
    u :~: v ->
    UnStateTSpec u st :~: UnStateTSpec v st
eqUnState Refl = Refl

-- | Congruence for 'UnExceptTSpec'.
eqUnExcept ::
    forall e m a (u :: ExceptTSpec e m a) (v :: ExceptTSpec e m a).
    u :~: v ->
    UnExceptTSpec u :~: UnExceptTSpec v
eqUnExcept Refl = Refl

type instance
    WriterOp w (WriterT w m) a x w1 =
        MkWriterTSpec (\acc -> PureOp m (a, w) '(x, MappendOp w acc w1))
type instance WriterListenOp w (WriterT w m) a mx = ListenOp @w @m @a mx
type instance WriterPassOp w (WriterT w m) a mx = PassOp @w @m @a mx

instance (LawfulMonoidCore w, LawfulMonadCore m) => LawfulMonadWriterCore w (WriterT w m) where
    mWriter (x, w1) = MkWriterT (\acc -> mPure (x, wMappend acc w1))
    {-# INLINE mWriter #-}
    mListen = listen
    {-# INLINE mListen #-}
    mPass = pass
    {-# INLINE mPass #-}

instance (LawfulMonoid w, LawfulMonad m) => LawfulMonadWriter w (WriterT w m) where
    mwWriterMempty @a x =
        MkWriterTEq
            ( \acc -> case wIdR @w acc of
                Refl -> mRefl (type (PureOp m (a, w) '(x, acc)))
            )
    mwWriterBindPure @a @b x y w1 k eqK =
        MkWriterTEq
            ( \acc ->
                eqMonadEqR
                    @m
                    @(b, w)
                    @(BindOp m (a, w) (b, w) (PureOp m (a, w) '(x, MappendOp w acc w1)) (WriterStep @w @m @a @b k))
                    @(UnWriterTSpec (k x) (MappendOp w acc w1))
                    @(PureOp m (b, w) '(y, MappendOp w acc w1))
                    (eqUnWriter @w @m @b @(MappendOp w acc w1) @(k x) @(PureOp (WriterT w m) b y) eqK)
                    (mLeftId (type '(x, MappendOp w acc w1)) (type (WriterStep @w @m @a @b k)))
            )
    mwWriterBindWriter @a @b x y k w1 w2 eqK =
        MkWriterTEq
            ( \acc -> case wAssoc @w acc w1 w2 of
                Refl ->
                    eqMonadEqR
                        @m
                        @(b, w)
                        @(BindOp m (a, w) (b, w) (PureOp m (a, w) '(x, MappendOp w acc w1)) (WriterStep @w @m @a @b k))
                        @(UnWriterTSpec (k x) (MappendOp w acc w1))
                        @(PureOp m (b, w) '(y, MappendOp w (MappendOp w acc w1) w2))
                        (eqUnWriter @w @m @b @(MappendOp w acc w1) @(k x) @(WriterOp w (WriterT w m) b y w2) eqK)
                        (mLeftId (type '(x, MappendOp w acc w1)) (type (WriterStep @w @m @a @b k)))
            )
    mwListenWriter @a x w1 =
        MkWriterTEq
            ( \acc -> case wIdL @w w1 of
                Refl ->
                    mLeftId (type '(x, w1)) (type (ListenAccCont @w @m @a acc))
            )
    mwListenPureCore @a x =
        MkWriterTEq
            ( \acc -> case wIdR @w acc of
                Refl ->
                    mLeftId (type '(x, MemptyOp w)) (type (ListenAccCont @w @m @a acc))
            )
    mwPassCong @a mx my (MkWriterTEq eq) =
        case wMemptyW @w of
            Pair e Refl ->
                MkWriterTEq
                    ( \acc ->
                        mBindCongL
                            (type (UnWriterTSpec mx (MemptyOp w)))
                            (type (UnWriterTSpec my (MemptyOp w)))
                            (type (PassAccCont @w @m @a acc))
                            (eq e)
                    )
    mwPassPureId @a x = passPureId @w @m @a @x

-- Lifting instance: IdentityT m

type instance WriterOp w (IdentityT m) a x w1 = MkIdentityTSpec (WriterOp w m a x w1)
type instance WriterListenOp w (IdentityT m) a mx = MkIdentityTSpec (WriterListenOp w m a (UnIdentityTSpec mx))
type instance WriterPassOp w (IdentityT m) a mx = MkIdentityTSpec (WriterPassOp w m a (UnIdentityTSpec mx))

instance (LawfulMonadWriterCore w m) => LawfulMonadWriterCore w (IdentityT m) where
    mWriter p = MkIdentityT (mWriter p)
    {-# INLINE mWriter #-}
    mListen (MkIdentityT mx) = MkIdentityT (mListen mx)
    {-# INLINE mListen #-}
    mPass (MkIdentityT mx) = MkIdentityT (mPass mx)
    {-# INLINE mPass #-}

instance (LawfulMonadWriter w m) => LawfulMonadWriter w (IdentityT m) where
    mwWriterMempty x = MkIdentityTEq (mwWriterMempty @w @m x)
    mwWriterBindPure @a @b x y w1 k eqK =
        MkIdentityTEq
            ( mwWriterBindPure
                x
                y
                w1
                (type (IdentityStep @m @a @b k))
                (eqUnIdentity @m @b @(k x) @(PureOp (IdentityT m) b y) eqK)
            )
    mwWriterBindWriter @a @b x y k w1 w2 eqK =
        MkIdentityTEq
            ( mwWriterBindWriter
                x
                y
                (type (IdentityStep @m @a @b k))
                w1
                w2
                (eqUnIdentity @m @b @(k x) @(WriterOp w (IdentityT m) b y w2) eqK)
            )
    mwListenWriter x w1 = MkIdentityTEq (mwListenWriter @w @m x w1)
    mwListenPureCore x = MkIdentityTEq (mwListenPureCore @w @m x)
    mwPassCong mx my (MkIdentityTEq eq) =
        MkIdentityTEq (mwPassCong (type (UnIdentityTSpec mx)) (type (UnIdentityTSpec my)) eq)
    mwPassPureId x = MkIdentityTEq (mwPassPureId @w @m x)

-- Lifting instance: ReaderT r m

type instance WriterOp w (ReaderT r m) a x w1 = MkReaderTSpec (\_ -> WriterOp w m a x w1)
type instance
    WriterListenOp w (ReaderT r m) a mx =
        MkReaderTSpec (\env -> WriterListenOp w m a (UnReaderTSpec mx env))
type instance
    WriterPassOp w (ReaderT r m) a mx =
        MkReaderTSpec (\env -> WriterPassOp w m a (UnReaderTSpec mx env))

instance (LawfulMonadWriterCore w m) => LawfulMonadWriterCore w (ReaderT r m) where
    mWriter p = MkReaderT (\_ -> mWriter p)
    {-# INLINE mWriter #-}
    mListen (MkReaderT f) = MkReaderT (\env -> mListen (f env))
    {-# INLINE mListen #-}
    mPass (MkReaderT f) = MkReaderT (\env -> mPass (f env))
    {-# INLINE mPass #-}

instance (LawfulMonadWriter w m) => LawfulMonadWriter w (ReaderT r m) where
    mwWriterMempty x = MkReaderTEq (\_ -> mwWriterMempty @w @m x)
    mwWriterBindPure @a @b x y w1 k eqK =
        MkReaderTEq
            ( \env ->
                mwWriterBindPure
                    x
                    y
                    w1
                    (type (ReaderStep @r @m @a @b k env))
                    (eqUnReader @r @m @b @env @(k x) @(PureOp (ReaderT r m) b y) eqK)
            )
    mwWriterBindWriter @a @b x y k w1 w2 eqK =
        MkReaderTEq
            ( \env ->
                mwWriterBindWriter
                    x
                    y
                    (type (ReaderStep @r @m @a @b k env))
                    w1
                    w2
                    (eqUnReader @r @m @b @env @(k x) @(WriterOp w (ReaderT r m) b y w2) eqK)
            )
    mwListenWriter x w1 = MkReaderTEq (\_ -> mwListenWriter @w @m x w1)
    mwListenPureCore x = MkReaderTEq (\_ -> mwListenPureCore @w @m x)
    mwPassCong mx my (MkReaderTEq eq) =
        MkReaderTEq (\env -> mwPassCong (type (UnReaderTSpec mx env)) (type (UnReaderTSpec my env)) (eq env))
    mwPassPureId x = MkReaderTEq (\_ -> mwPassPureId @w @m x)

-- Lifting instance: StateT s m

-- | Reassociate @((a, s), w)@ into @((a, w), s)@ for 'mListen' on 'StateT'.
type family StateListenPair (a :: Type) (s :: Type) (w :: Type) (p :: ((a, s), w)) :: ((a, w), s) where
    StateListenPair a s w '( '(x, st), wLog) = '( '(x, wLog), st)

-- | Continuation reassociating 'mListen' results inside 'StateT'.
type StateListenCont ::
    forall (m :: Type -> Type) (a :: Type) (s :: Type) (w :: Type).
    ((a, s), w) %U -> MonadSpec m ((a, w), s)
type StateListenCont @m @a @s @w = \p -> PureOp m ((a, w), s) (StateListenPair a s w p)

-- | Reassociate @((a, w -> w), s)@ into @((a, s), w -> w)@ for 'mPass' on 'StateT'.
type family
    StatePassPair (a :: Type) (s :: Type) (w :: Type) (p :: ((a, w %U -> w), s)) ::
        ((a, s), w %U -> w)
    where
    StatePassPair a s w '( '(x, g), st) = '( '(x, st), g)

-- | Continuation reassociating 'mPass' inputs inside 'StateT'.
type StatePassCont ::
    forall (m :: Type -> Type) (a :: Type) (s :: Type) (w :: Type).
    ((a, w %U -> w), s) %U -> MonadSpec m ((a, s), w %U -> w)
type StatePassCont @m @a @s @w = \p -> PureOp m ((a, s), w %U -> w) (StatePassPair a s w p)

type instance
    WriterOp w (StateT s m) a x w1 =
        MkStateTSpec (\st -> WriterOp w m (a, s) '(x, st) w1)
type instance
    WriterListenOp w (StateT s m) a mx =
        MkStateTSpec (\st -> BindOp m ((a, s), w) ((a, w), s) (WriterListenOp w m (a, s) (UnStateTSpec mx st)) (StateListenCont @m @a @s @w))
type instance
    WriterPassOp w (StateT s m) a mx =
        MkStateTSpec (\st -> WriterPassOp w m (a, s) (BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (UnStateTSpec mx st) (StatePassCont @m @a @s @w)))

instance (LawfulMonadWriterCore w m) => LawfulMonadWriterCore w (StateT s m) where
    mWriter (x, w1) = MkStateT (\st -> mWriter ((x, st), w1))
    {-# INLINE mWriter #-}
    mListen (MkStateT f) =
        MkStateT (\st -> mBind (mListen (f st)) (\((x, st'), wLog) -> mPure ((x, wLog), st')))
    {-# INLINE mListen #-}
    mPass (MkStateT f) =
        MkStateT (\st -> mPass (mBind (f st) (\((x, g), st') -> mPure ((x, st'), g))))
    {-# INLINE mPass #-}

instance (LawfulMonadWriter w m) => LawfulMonadWriter w (StateT s m) where
    mwWriterMempty x =
        MkStateTEq (\st -> mwWriterMempty @w @m (type '(x, st)))
    mwWriterBindPure @a @b x y w1 k eqK =
        MkStateTEq
            ( \st ->
                mwWriterBindPure
                    (type '(x, st))
                    (type '(y, st))
                    w1
                    (type (StateStep @s @m @a @b k))
                    (eqUnState @s @m @b @st @(k x) @(PureOp (StateT s m) b y) eqK)
            )
    mwWriterBindWriter @a @b x y k w1 w2 eqK =
        MkStateTEq
            ( \st ->
                mwWriterBindWriter
                    (type '(x, st))
                    (type '(y, st))
                    (type (StateStep @s @m @a @b k))
                    w1
                    w2
                    (eqUnState @s @m @b @st @(k x) @(WriterOp w (StateT s m) b y w2) eqK)
            )
    mwListenWriter @a x w1 =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (BindOp m ((a, s), w) ((a, w), s) (WriterListenOp w m (a, s) (WriterOp w m (a, s) '(x, st) w1)) (StateListenCont @m @a @s @w)))
                    (type (BindOp m ((a, s), w) ((a, w), s) (WriterOp w m ((a, s), w) '( '(x, st), w1) w1) (StateListenCont @m @a @s @w)))
                    (type (WriterOp w m ((a, w), s) '( '(x, w1), st) w1))
                    ( mBindCongL
                        (type (WriterListenOp w m (a, s) (WriterOp w m (a, s) '(x, st) w1)))
                        (type (WriterOp w m ((a, s), w) '( '(x, st), w1) w1))
                        (type (StateListenCont @m @a @s @w))
                        (mwListenWriter @w @m (type '(x, st)) w1)
                    )
                    (mwWriterBindPure (type '( '(x, st), w1)) (type '( '(x, w1), st)) w1 (type (StateListenCont @m @a @s @w)) Refl)
            )
    mwListenPureCore @a x =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (BindOp m ((a, s), w) ((a, w), s) (WriterListenOp w m (a, s) (PureOp m (a, s) '(x, st))) (StateListenCont @m @a @s @w)))
                    (type (BindOp m ((a, s), w) ((a, w), s) (PureOp m ((a, s), w) '( '(x, st), MemptyOp w)) (StateListenCont @m @a @s @w)))
                    (type (PureOp m ((a, w), s) '( '(x, MemptyOp w), st)))
                    ( mBindCongL
                        (type (WriterListenOp w m (a, s) (PureOp m (a, s) '(x, st))))
                        (type (PureOp m ((a, s), w) '( '(x, st), MemptyOp w)))
                        (type (StateListenCont @m @a @s @w))
                        (mwListenPureCore @w @m (type '(x, st)))
                    )
                    (mLeftId (type '( '(x, st), MemptyOp w)) (type (StateListenCont @m @a @s @w)))
            )
    mwPassCong @a mx my (MkStateTEq eq) =
        MkStateTEq
            ( \st ->
                mwPassCong
                    (type (BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (UnStateTSpec mx st) (StatePassCont @m @a @s @w)))
                    (type (BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (UnStateTSpec my st) (StatePassCont @m @a @s @w)))
                    ( mBindCongL
                        (type (UnStateTSpec mx st))
                        (type (UnStateTSpec my st))
                        (type (StatePassCont @m @a @s @w))
                        (eq st)
                    )
            )
    mwPassPureId @a x =
        MkStateTEq
            ( \st ->
                mTrans
                    (type (WriterPassOp w m (a, s) (BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (PureOp m ((a, w %U -> w), s) '( '(x, id), st)) (StatePassCont @m @a @s @w))))
                    (type (WriterPassOp w m (a, s) (PureOp m ((a, s), w %U -> w) '( '(x, st), id))))
                    (type (PureOp m (a, s) '(x, st)))
                    ( mwPassCong
                        (type (BindOp m ((a, w %U -> w), s) ((a, s), w %U -> w) (PureOp m ((a, w %U -> w), s) '( '(x, id), st)) (StatePassCont @m @a @s @w)))
                        (type (PureOp m ((a, s), w %U -> w) '( '(x, st), id)))
                        (mLeftId (type '( '(x, id), st)) (type (StatePassCont @m @a @s @w)))
                    )
                    (mwPassPureId @w @m (type '(x, st)))
            )

-- Lifting instance: ExceptT e m

-- | Reassociate @(Either e a, w)@ into @Either e (a, w)@ for 'mListen' on 'ExceptT'.
type family ExceptListenPair (e :: Type) (a :: Type) (w :: Type) (p :: (Either e a, w)) :: Either e (a, w) where
    ExceptListenPair _ _ _ '(Left err, _) = Left err
    ExceptListenPair _ _ _ '(Right x, wLog) = Right '(x, wLog)

-- | Continuation reassociating 'mListen' results inside 'ExceptT'.
type ExceptListenCont ::
    forall (m :: Type -> Type) (e :: Type) (a :: Type) (w :: Type).
    (Either e a, w) %U -> MonadSpec m (Either e (a, w))
type ExceptListenCont @m @e @a @w = \p -> PureOp m (Either e (a, w)) (ExceptListenPair e a w p)

-- | Reassociate @Either e (a, w -> w)@ into @(Either e a, w -> w)@ for 'mPass' on 'ExceptT'.
type family
    ExceptPassPair (e :: Type) (a :: Type) (w :: Type) (res :: Either e (a, w %U -> w)) ::
        (Either e a, w %U -> w)
    where
    ExceptPassPair _ _ _ (Left err) = '(Left err, id)
    ExceptPassPair _ _ _ (Right '(x, g)) = '(Right x, g)

-- | Continuation reassociating 'mPass' inputs inside 'ExceptT'.
type ExceptPassCont ::
    forall (m :: Type -> Type) (e :: Type) (a :: Type) (w :: Type).
    Either e (a, w %U -> w) %U -> MonadSpec m (Either e a, w %U -> w)
type ExceptPassCont @m @e @a @w = \res -> PureOp m (Either e a, w %U -> w) (ExceptPassPair e a w res)

type instance WriterOp w (ExceptT e m) a x w1 = MkExceptTSpec (WriterOp w m (Either e a) (Right x) w1)
type instance
    WriterListenOp w (ExceptT e m) a mx =
        MkExceptTSpec (BindOp m (Either e a, w) (Either e (a, w)) (WriterListenOp w m (Either e a) (UnExceptTSpec mx)) (ExceptListenCont @m @e @a @w))
type instance
    WriterPassOp w (ExceptT e m) a mx =
        MkExceptTSpec (WriterPassOp w m (Either e a) (BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (UnExceptTSpec mx) (ExceptPassCont @m @e @a @w)))

instance (LawfulMonadWriterCore w m) => LawfulMonadWriterCore w (ExceptT e m) where
    mWriter (x, w1) = MkExceptT (mWriter (Right x, w1))
    {-# INLINE mWriter #-}
    mListen (MkExceptT mx) =
        MkExceptT
            ( mBind
                (mListen mx)
                ( \(res, wLog) -> case res of
                    Left err -> mPure (Left err)
                    Right x -> mPure (Right (x, wLog))
                )
            )
    {-# INLINE mListen #-}
    mPass (MkExceptT mx) =
        MkExceptT
            ( mPass
                ( mBind
                    mx
                    ( \res -> case res of
                        Left err -> mPure (Left err, id)
                        Right (x, g) -> mPure (Right x, g)
                    )
                )
            )
    {-# INLINE mPass #-}

instance (LawfulMonadWriter w m) => LawfulMonadWriter w (ExceptT e m) where
    mwWriterMempty @a x =
        MkExceptTEq (mwWriterMempty @w @m @(Either e a) (type (Right x)))
    mwWriterBindPure @a @b x y w1 k eqK =
        MkExceptTEq
            ( mwWriterBindPure
                (type (Right x))
                (type (Right y))
                w1
                (type (ExceptStep @e @m @a @b k))
                (eqUnExcept @e @m @b @(k x) @(PureOp (ExceptT e m) b y) eqK)
            )
    mwWriterBindWriter @a @b x y k w1 w2 eqK =
        MkExceptTEq
            ( mwWriterBindWriter
                (type (Right x))
                (type (Right y))
                (type (ExceptStep @e @m @a @b k))
                w1
                w2
                (eqUnExcept @e @m @b @(k x) @(WriterOp w (ExceptT e m) b y w2) eqK)
            )
    mwListenWriter @a x w1 =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e a, w) (Either e (a, w)) (WriterListenOp w m (Either e a) (WriterOp w m (Either e a) (Right x) w1)) (ExceptListenCont @m @e @a @w)))
                (type (BindOp m (Either e a, w) (Either e (a, w)) (WriterOp w m (Either e a, w) '(Right x, w1) w1) (ExceptListenCont @m @e @a @w)))
                (type (WriterOp w m (Either e (a, w)) (Right '(x, w1)) w1))
                ( mBindCongL
                    (type (WriterListenOp w m (Either e a) (WriterOp w m (Either e a) (Right x) w1)))
                    (type (WriterOp w m (Either e a, w) '(Right x, w1) w1))
                    (type (ExceptListenCont @m @e @a @w))
                    (mwListenWriter @w @m @(Either e a) (type (Right x)) w1)
                )
                (mwWriterBindPure (type '(Right x, w1)) (type (Right '(x, w1))) w1 (type (ExceptListenCont @m @e @a @w)) Refl)
            )
    mwListenPureCore @a x =
        MkExceptTEq
            ( mTrans
                (type (BindOp m (Either e a, w) (Either e (a, w)) (WriterListenOp w m (Either e a) (PureOp m (Either e a) (Right x))) (ExceptListenCont @m @e @a @w)))
                (type (BindOp m (Either e a, w) (Either e (a, w)) (PureOp m (Either e a, w) '(Right x, MemptyOp w)) (ExceptListenCont @m @e @a @w)))
                (type (PureOp m (Either e (a, w)) (Right '(x, MemptyOp w))))
                ( mBindCongL
                    (type (WriterListenOp w m (Either e a) (PureOp m (Either e a) (Right x))))
                    (type (PureOp m (Either e a, w) '(Right x, MemptyOp w)))
                    (type (ExceptListenCont @m @e @a @w))
                    (mwListenPureCore @w @m @(Either e a) (type (Right x)))
                )
                (mLeftId (type '(Right x, MemptyOp w)) (type (ExceptListenCont @m @e @a @w)))
            )
    mwPassCong @a mx my (MkExceptTEq eq) =
        MkExceptTEq
            ( mwPassCong
                (type (BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (UnExceptTSpec mx) (ExceptPassCont @m @e @a @w)))
                (type (BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (UnExceptTSpec my) (ExceptPassCont @m @e @a @w)))
                ( mBindCongL
                    (type (UnExceptTSpec mx))
                    (type (UnExceptTSpec my))
                    (type (ExceptPassCont @m @e @a @w))
                    eq
                )
            )
    mwPassPureId @a x =
        MkExceptTEq
            ( mTrans
                (type (WriterPassOp w m (Either e a) (BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (PureOp m (Either e (a, w %U -> w)) (Right '(x, id))) (ExceptPassCont @m @e @a @w))))
                (type (WriterPassOp w m (Either e a) (PureOp m (Either e a, w %U -> w) '(Right x, id))))
                (type (PureOp m (Either e a) (Right x)))
                ( mwPassCong
                    (type (BindOp m (Either e (a, w %U -> w)) (Either e a, w %U -> w) (PureOp m (Either e (a, w %U -> w)) (Right '(x, id))) (ExceptPassCont @m @e @a @w)))
                    (type (PureOp m (Either e a, w %U -> w) '(Right x, id)))
                    (mLeftId (type (Right '(x, id))) (type (ExceptPassCont @m @e @a @w)))
                )
                (mwPassPureId @w @m @(Either e a) (type (Right x)))
            )
