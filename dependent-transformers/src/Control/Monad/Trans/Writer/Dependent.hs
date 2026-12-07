{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | Verified accumulating writer monad transformer ('WriterT') parameterized by
a lawful monoid ('LawfulMonoid'), with FunExt-free pointwise monad laws,
transformer lifting laws, and Writer algebraic laws ('tellMempty', 'tellAppend',
'listenPure', 'listenTell', 'passPureId').
-}
module Control.Monad.Trans.Writer.Dependent (
    -- * Lawful monoid bridge for writer logs
    MemptyOp,
    MappendOp,
    IsMempty,
    LawfulMonoidCore (..),
    LawfulMonoid (..),

    -- * WriterT type and equivalence
    WriterT (..),
    runWriterT,
    execWriterT,
    WriterTSpec (..),
    UnWriterTSpec,
    WriterTEq (..),
    WriterTWitness (..),
    RunWriterStep,
    WriterStep,
    WriterLiftCont,

    -- * Writer operations and type-level bridges
    tell,
    listen,
    pass,
    TellOp,
    TellSeq,
    ListenAccPair,
    ListenAccCont,
    ListenOp,
    PassAccPair,
    PassAccCont,
    PassOp,

    -- * Verified Writer algebraic laws
    tellMempty,
    tellAppend,
    listenPure,
    listenTell,
    passPureId,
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
import Data.Function.Dependent (id (..))
import Data.Kind (Type)
import Data.List.Dependent ((++) (..))
import Data.List.Dependent.Properties (appendAssoc, appendNilR)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusAssoc, plusZero)
import Data.Sigma.Dependent (Sigma (..))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (snd)

{- Note [Accumulating WriterT representation]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'WriterT w m a' wraps an accumulator-passing transition @w -> m (a, w)@ whose
initial accumulator in 'runWriterT' is 'wMempty'. Compared to the naive
@m (a, w)@ representation, accumulating 'WriterT':
  1. Avoids O(n^2) left-nested log appends in long monadic chains.
  2. Composes with 'LawfulMonad' and 'LawfulMonadTrans' using erased
     continuations, so arbitrary stacks such as
     @WriterT [Nat] (StateT Nat (ReaderT Nat Identity))@ verify cleanly without
     function extensionality.
  3. Uses all three 'LawfulMonoid' laws ('wIdL', 'wIdR', 'wAssoc') directly in
     the Writer algebraic laws ('tellMempty', 'tellAppend', 'listenPure',
     'listenTell', 'passPureId').
-}

-- | Type-level monoid identity element for log type @w@.
type family MemptyOp (w :: Type) :: w

-- | Type-level monoid binary operation for log type @w@.
type family MappendOp (w :: Type) (x :: w) (y :: w) :: w

-- | Type-level predicate asserting that a log value equals 'MemptyOp'.
type IsMempty :: forall (w :: Type) -> w %U -> Type
type IsMempty w = \e -> e :~: MemptyOp w

-- | Computational monoid operations without proof methods.
class LawfulMonoidCore (w :: Type) where
    -- | Identity log value.
    wMempty :: w

    -- | Associative log concatenation.
    wMappend :: w -> w -> w

-- | Verified monoid class providing retained identity witness and propositional monoid laws.
class (LawfulMonoidCore w) => LawfulMonoid (w :: Type) where
    -- | Retained witness connecting a runtime identity log value to 'MemptyOp'.
    wMemptyW :: Sigma w (IsMempty w)

    -- | Left identity law: @mempty <> x == x@.
    wIdL :: foreach (x :: w) -> MappendOp w (MemptyOp w) x :~: x

    -- | Right identity law: @x <> mempty == x@.
    wIdR :: foreach (x :: w) -> MappendOp w x (MemptyOp w) :~: x

    -- | Associativity law: @(x <> y) <> z == x <> (y <> z)@.
    wAssoc ::
        foreach (x :: w) ->
        foreach (y :: w) ->
        foreach (z :: w) ->
        MappendOp w (MappendOp w x y) z :~: MappendOp w x (MappendOp w y z)

type instance MemptyOp [a] = '[]
type instance MappendOp [a] xs ys = xs ++ ys

instance LawfulMonoidCore [a] where
    wMempty = []
    {-# INLINE wMempty #-}
    wMappend = (++)
    {-# INLINE wMappend #-}

instance LawfulMonoid [a] where
    wMemptyW = Pair [] Refl
    wIdL _ = Refl
    wIdR = appendNilR
    wAssoc = appendAssoc

type instance MemptyOp Nat = Zero
type instance MappendOp Nat m n = plus m n

instance LawfulMonoidCore Nat where
    wMempty = Zero
    {-# INLINE wMempty #-}
    wMappend = plus
    {-# INLINE wMappend #-}

instance LawfulMonoid Nat where
    wMemptyW = Pair Zero Refl
    wIdL _ = Refl
    wIdR = plusZero
    wAssoc = plusAssoc

{- Note [WriterT accumulator invariant and listen/pass]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
'WriterT w m a' stores an accumulator-passing function @w -> m (a, w)@ so that
'tell' appends onto an incoming log without quadratic reassociation of 'mBind'.
'MkWriterT' is exported so monad-transformer stack instances (such as
@dependent-mtl@) can lift effects across 'WriterT'.

Intended writer computations constructed via 'mPure', 'mBind', 'tLift', 'tell',
'listen', and 'pass' satisfy the monoid-homomorphism invariant: running the
action from incoming log @acc@ equals running it from 'wMempty' and left-
prepending @acc@ onto the produced local log. 'listen' and 'pass' rely on this
invariant by executing the subcomputation from 'wMempty' to isolate its local
log before appending it onto @acc@. Arbitrary functions wrapped directly with
'MkWriterT' that inspect the incoming prefix @acc@ break that invariant and can
observe a different result under 'listen'.
-}

{- | Accumulating writer monad transformer threading a monoidal log @w@ over
monad @m@. See @Note [WriterT accumulator invariant and listen/pass]@: writer
computations are expected to depend on the incoming accumulator only by
appending their local log on the right.
-}
newtype WriterT (w :: Type) (m :: Type -> Type) (a :: Type) = MkWriterT (w -> m (a, w))

-- | Run a 'WriterT' computation starting from 'wMempty', returning @(result, log)@.
runWriterT :: forall w m a. (LawfulMonoidCore w) => WriterT w m a -> m (a, w)
runWriterT (MkWriterT f) = f wMempty
{-# INLINE runWriterT #-}

-- | Run a 'WriterT' computation and keep only the accumulated log.
execWriterT :: forall w m a. (LawfulMonoidCore w, LawfulMonadCore m) => WriterT w m a -> m w
execWriterT m = mMap snd (runWriterT m)
{-# INLINE execWriterT #-}

-- | Proof-only type-level specification carrier for 'WriterT'.
type WriterTSpec :: Type -> (Type -> Type) -> Type -> Type
data WriterTSpec w m a = MkWriterTSpec (w %U -> MonadSpec m (a, w))

-- | Type-level projection of the accumulator-passing function inside 'WriterTSpec'.
type UnWriterTSpec :: forall (w :: Type) (m :: Type -> Type) (a :: Type). WriterTSpec w m a -> w %U -> MonadSpec m (a, w)
type family UnWriterTSpec x where
    UnWriterTSpec (MkWriterTSpec f) = f

-- | Type-level pair unpacking step for 'WriterT' bind.
type RunWriterStep ::
    forall (m :: Type -> Type) (w :: Type) (a :: Type) (b :: Type) ->
    (a %U -> WriterTSpec w m b) ->
    (a, w) ->
    MonadSpec m (b, w)
type family RunWriterStep m w a b k p where
    RunWriterStep m w a b k '(aVal, acc) = UnWriterTSpec (k aVal) acc

-- | Type-level lambda wrapping 'RunWriterStep' for 'BindOp'.
type WriterStep ::
    forall (w :: Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> WriterTSpec w m b) -> (a, w) %U -> MonadSpec m (b, w)
type WriterStep @w @m @a @b k = \p -> RunWriterStep m w a b k p

-- | Type-level lift continuation pairing each result with the current accumulator @acc@.
type WriterLiftCont :: forall (w :: Type) (m :: Type -> Type) (a :: Type). w -> a %U -> MonadSpec m (a, w)
type WriterLiftCont @w @m @a acc = \x -> PureOp m (a, w) '(x, acc)

-- | Pointwise setoid equivalence on 'WriterT' specifications (no FunExt axiom).
type WriterTEq :: forall (w :: Type) (m :: Type -> Type) (a :: Type) -> WriterTSpec w m a -> WriterTSpec w m a -> Type
data WriterTEq w m a x y where
    MkWriterTEq ::
        forall {w} {m :: Type -> Type} {a} {x :: WriterTSpec w m a} {y :: WriterTSpec w m a}.
        (foreach (acc :: w) -> MonadEq m (a, w) (UnWriterTSpec x acc) (UnWriterTSpec y acc)) ->
        WriterTEq w m a x y

-- | Proof witness for a 'WriterT' specification.
type WriterTWitness :: forall (w :: Type) (m :: Type -> Type) (a :: Type) -> WriterTSpec w m a -> Type
data WriterTWitness w m a mx where
    WriterTW ::
        forall {w} {m :: Type -> Type} {a} (f :: w %U -> MonadSpec m (a, w)).
        (foreach (acc :: w) -> MonadWitness m (a, w) (f acc)) ->
        WriterTWitness w m a (MkWriterTSpec f)

type instance MonadSpec (WriterT w m) a = WriterTSpec w m a
type instance MonadWitness (WriterT w m) a mx = WriterTWitness w m a mx
type instance MonadEq (WriterT w m) a x y = WriterTEq w m a x y
type instance PureOp (WriterT w m) a x = MkWriterTSpec (\acc -> PureOp m (a, w) '(x, acc))
type instance
    BindOp (WriterT w m) a b mx k =
        MkWriterTSpec (\acc -> BindOp m (a, w) (b, w) (UnWriterTSpec mx acc) (WriterStep @w @m @a @b k))
type instance
    LiftOp (WriterT w) m a mx =
        MkWriterTSpec (\acc -> BindOp m a (a, w) mx (WriterLiftCont @w @m @a acc))

instance (LawfulMonadCore m) => LawfulMonadCore (WriterT w m) where
    mPure x = MkWriterT (\acc -> mPure (x, acc))
    {-# INLINE mPure #-}
    mBind (MkWriterT f) k =
        MkWriterT (\acc -> mBind (f acc) (\(x, acc') -> case k x of MkWriterT g -> g acc'))
    {-# INLINE mBind #-}

instance (LawfulMonad m) => LawfulMonad (WriterT w m) where
    mPureW x = WriterTW (\acc -> mPureW @m (x, acc))
    mRefl x = MkWriterTEq (\acc -> mRefl (type (UnWriterTSpec x acc)))
    mSym x y (MkWriterTEq eq) =
        MkWriterTEq (\acc -> mSym (type (UnWriterTSpec x acc)) (type (UnWriterTSpec y acc)) (eq acc))
    mTrans x y z (MkWriterTEq eq1) (MkWriterTEq eq2) =
        MkWriterTEq
            (\acc -> mTrans (type (UnWriterTSpec x acc)) (type (UnWriterTSpec y acc)) (type (UnWriterTSpec z acc)) (eq1 acc) (eq2 acc))
    mBindCongL @a @b mx my k (MkWriterTEq eq) =
        MkWriterTEq
            (\acc -> mBindCongL (type (UnWriterTSpec mx acc)) (type (UnWriterTSpec my acc)) (type (WriterStep @w @m @a @b k)) (eq acc))
    mBindCong @a @b _ my f g (WriterTW @fn w) (MkWriterTEq eq) fg =
        MkWriterTEq
            ( \acc ->
                mBindCong
                    (type (fn acc))
                    (type (UnWriterTSpec my acc))
                    (type (WriterStep @w @m @a @b f))
                    (type (WriterStep @w @m @a @b g))
                    (w acc)
                    (eq acc)
                    ( \(x, acc') -> case fg x of
                        MkWriterTEq eqK -> eqK acc'
                    )
            )
    mLeftId @a @b x k =
        MkWriterTEq (\acc -> mLeftId (type '(x, acc)) (type (WriterStep @w @m @a @b k)))
    mRightId @a _ (WriterTW @fn w) =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m (a, w) (a, w) (fn acc) (WriterStep @w @m @a @a (PureFun (WriterT w m) a))))
                    (type (BindOp m (a, w) (a, w) (fn acc) (PureFun m (a, w))))
                    (type (fn acc))
                    ( mBindCong
                        (type (fn acc))
                        (type (fn acc))
                        (type (WriterStep @w @m @a @a (PureFun (WriterT w m) a)))
                        (type (PureFun m (a, w)))
                        (w acc)
                        (mRefl (type (fn acc)))
                        (\(x, acc') -> mRefl (type (PureOp m (a, w) '(x, acc'))))
                    )
                    (mRightId @m @(a, w) (type (fn acc)) (w acc))
            )
    mAssoc @a @b @c f g _ (WriterTW @fn w) =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m (b, w) (c, w) (BindOp m (a, w) (b, w) (fn acc) (WriterStep @w @m @a @b f)) (WriterStep @w @m @b @c g)))
                    (type (BindOp m (a, w) (c, w) (fn acc) (BindComp @m @(a, w) @(b, w) @(c, w) (WriterStep @w @m @a @b f) (WriterStep @w @m @b @c g))))
                    (type (BindOp m (a, w) (c, w) (fn acc) (WriterStep @w @m @a @c (BindComp @(WriterT w m) @a @b @c f g))))
                    (mAssoc (type (WriterStep @w @m @a @b f)) (type (WriterStep @w @m @b @c g)) (type (fn acc)) (w acc))
                    ( mBindCong
                        (type (fn acc))
                        (type (fn acc))
                        (type (BindComp @m @(a, w) @(b, w) @(c, w) (WriterStep @w @m @a @b f) (WriterStep @w @m @b @c g)))
                        (type (WriterStep @w @m @a @c (BindComp @(WriterT w m) @a @b @c f g)))
                        (w acc)
                        (mRefl (type (fn acc)))
                        ( \(x, acc') ->
                            mRefl
                                (type (BindOp m (b, w) (c, w) (UnWriterTSpec (f x) acc') (WriterStep @w @m @b @c g)))
                        )
                    )
            )

instance LawfulMonadTransCore (WriterT w) where
    tLift mx = MkWriterT (\acc -> mBind mx (\x -> mPure (x, acc)))
    {-# INLINE tLift #-}

instance LawfulMonadTrans (WriterT w) where
    liftReturn @m @a x =
        MkWriterTEq (\acc -> mLeftId x (type (WriterLiftCont @w @m @a acc)))
    liftBind @m @a @b k mx w =
        MkWriterTEq
            ( \acc ->
                mTrans
                    (type (BindOp m b (b, w) (BindOp m a b mx k) (WriterLiftCont @w @m @b acc)))
                    (type (BindOp m a (b, w) mx (BindComp @m @a @b @(b, w) k (WriterLiftCont @w @m @b acc))))
                    (type (BindOp m (a, w) (b, w) (BindOp m a (a, w) mx (WriterLiftCont @w @m @a acc)) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k))))
                    (mAssoc k (type (WriterLiftCont @w @m @b acc)) (type mx) w)
                    ( mSym
                        (type (BindOp m (a, w) (b, w) (BindOp m a (a, w) mx (WriterLiftCont @w @m @a acc)) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k))))
                        (type (BindOp m a (b, w) mx (BindComp @m @a @b @(b, w) k (WriterLiftCont @w @m @b acc))))
                        ( mTrans
                            (type (BindOp m (a, w) (b, w) (BindOp m a (a, w) mx (WriterLiftCont @w @m @a acc)) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k))))
                            (type (BindOp m a (b, w) mx (BindComp @m @a @(a, w) @(b, w) (WriterLiftCont @w @m @a acc) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k)))))
                            (type (BindOp m a (b, w) mx (BindComp @m @a @b @(b, w) k (WriterLiftCont @w @m @b acc))))
                            ( mAssoc
                                (type (WriterLiftCont @w @m @a acc))
                                (type (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k)))
                                (type mx)
                                w
                            )
                            ( mBindCong
                                (type mx)
                                (type mx)
                                (type (BindComp @m @a @(a, w) @(b, w) (WriterLiftCont @w @m @a acc) (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k))))
                                (type (BindComp @m @a @b @(b, w) k (WriterLiftCont @w @m @b acc)))
                                w
                                (mRefl (type mx))
                                ( \x ->
                                    mLeftId
                                        (type '(x, acc))
                                        (type (WriterStep @w @m @a @b (LiftComp @(WriterT w) @m @a @b k)))
                                )
                            )
                        )
                    )
            )

-- | Append log entry @w1@ onto the accumulated writer log.
tell :: forall w m. (LawfulMonoidCore w, LawfulMonadCore m) => w -> WriterT w m ()
tell w1 = MkWriterT (\acc -> mPure ((), wMappend acc w1))
{-# INLINE tell #-}

{- | Run a 'WriterT' computation from 'wMempty' to isolate its local log, return
@(result, localLog)@, and append @localLog@ onto the incoming accumulator.
Requires the computation to satisfy the writer accumulator invariant (as built
from 'mPure', 'mBind', 'tLift', 'tell', 'listen', and 'pass').
-}
listen :: forall w m a. (LawfulMonoidCore w, LawfulMonadCore m) => WriterT w m a -> WriterT w m (a, w)
listen (MkWriterT f) =
    MkWriterT (\acc -> mBind (f wMempty) (\(x, wLog) -> mPure ((x, wLog), wMappend acc wLog)))
{-# INLINE listen #-}

{- | Run a 'WriterT' computation from 'wMempty' to produce @(result, f)@ and a
local log @wLog@, then append @f wLog@ onto the incoming accumulator.
Requires the computation to satisfy the writer accumulator invariant.
-}
pass :: forall w m a. (LawfulMonoidCore w, LawfulMonadCore m) => WriterT w m (a, w -> w) -> WriterT w m a
pass (MkWriterT f) =
    MkWriterT (\acc -> mBind (f wMempty) (\((x, g), wLog) -> mPure (x, wMappend acc (g wLog))))
{-# INLINE pass #-}

-- | Type-level bridge for 'tell'.
type TellOp :: forall (w :: Type) (m :: Type -> Type). w -> WriterTSpec w m ()
type TellOp @w @m w1 = MkWriterTSpec (\acc -> PureOp m ((), w) '( '(), MappendOp w acc w1))

-- | Constant continuation ignoring @()@ for sequencing after 'tell'.
type TellSeq :: forall (w :: Type) (m :: Type -> Type) (a :: Type). WriterTSpec w m a -> () %U -> WriterTSpec w m a
type TellSeq @w @m @a mx = \_ -> mx

-- | Type-level pair combiner for 'listen'.
type family ListenAccPair (w :: Type) (a :: Type) (acc :: w) (p :: (a, w)) :: ((a, w), w) where
    ListenAccPair w a acc '(x, wLog) = '( '(x, wLog), MappendOp w acc wLog)

-- | Type-level continuation for 'listen'.
type ListenAccCont :: forall (w :: Type) (m :: Type -> Type) (a :: Type). w -> (a, w) %U -> MonadSpec m ((a, w), w)
type ListenAccCont @w @m @a acc = \p -> PureOp m ((a, w), w) (ListenAccPair w a acc p)

-- | Type-level bridge for 'listen'.
type ListenOp :: forall (w :: Type) (m :: Type -> Type) (a :: Type). WriterTSpec w m a -> WriterTSpec w m (a, w)
type ListenOp @w @m @a mx =
    MkWriterTSpec (\acc -> BindOp m (a, w) ((a, w), w) (UnWriterTSpec mx (MemptyOp w)) (ListenAccCont @w @m @a acc))

-- | Type-level pair transformer for 'pass'.
type family PassAccPair (w :: Type) (a :: Type) (acc :: w) (p :: ((a, w %U -> w), w)) :: (a, w) where
    PassAccPair w a acc '( '(x, g), wLog) = '(x, MappendOp w acc (g wLog))

-- | Type-level continuation for 'pass'.
type PassAccCont ::
    forall (w :: Type) (m :: Type -> Type) (a :: Type).
    w -> ((a, w %U -> w), w) %U -> MonadSpec m (a, w)
type PassAccCont @w @m @a acc = \p -> PureOp m (a, w) (PassAccPair w a acc p)

-- | Type-level bridge for 'pass'.
type PassOp ::
    forall (w :: Type) (m :: Type -> Type) (a :: Type).
    WriterTSpec w m (a, w %U -> w) -> WriterTSpec w m a
type PassOp @w @m @a mx =
    MkWriterTSpec (\acc -> BindOp m ((a, w %U -> w), w) (a, w) (UnWriterTSpec mx (MemptyOp w)) (PassAccCont @w @m @a acc))

-- | Writer law: @tell mempty == pure ()@.
tellMempty ::
    forall w m.
    (LawfulMonoid w, LawfulMonad m) =>
    MonadEq (WriterT w m) () (TellOp @w @m (MemptyOp w)) (PureOp (WriterT w m) () '())
tellMempty =
    MkWriterTEq
        ( \acc -> case wIdR @w acc of
            Refl -> mRefl (type (PureOp m ((), w) '( '(), acc)))
        )

-- | Writer law: @tell w1 >> tell w2 == tell (w1 <> w2)@.
tellAppend ::
    forall w m.
    (LawfulMonoid w, LawfulMonad m) =>
    foreach (w1 :: w) ->
    foreach (w2 :: w) ->
    MonadEq
        (WriterT w m)
        ()
        (BindOp (WriterT w m) () () (TellOp @w @m w1) (TellSeq @w @m @() (TellOp @w @m w2)))
        (TellOp @w @m (MappendOp w w1 w2))
tellAppend w1 w2 =
    MkWriterTEq
        ( \acc -> case wAssoc @w acc w1 w2 of
            Refl ->
                mLeftId
                    (type '( '(), MappendOp w acc w1))
                    (type (WriterStep @w @m @() @() (TellSeq @w @m @() (TellOp @w @m w2))))
        )

-- | Writer law: @listen (pure x) == pure (x, mempty)@.
listenPure ::
    forall w m a (x :: a).
    (LawfulMonoid w, LawfulMonad m) =>
    MonadEq
        (WriterT w m)
        (a, w)
        (ListenOp @w @m @a (PureOp (WriterT w m) a x))
        (PureOp (WriterT w m) (a, w) '(x, MemptyOp w))
listenPure =
    MkWriterTEq
        ( \acc -> case wIdR @w acc of
            Refl ->
                mLeftId (type '(x, MemptyOp w)) (type (ListenAccCont @w @m @a acc))
        )

-- | Writer law: @listen (tell w1) == tell w1 >> pure ((), w1)@.
listenTell ::
    forall w m.
    (LawfulMonoid w, LawfulMonad m) =>
    foreach (w1 :: w) ->
    MonadEq
        (WriterT w m)
        ((), w)
        (ListenOp @w @m @() (TellOp @w @m w1))
        (BindOp (WriterT w m) () ((), w) (TellOp @w @m w1) (TellSeq @w @m @((), w) (PureOp (WriterT w m) ((), w) '( '(), w1))))
listenTell w1 =
    MkWriterTEq
        ( \acc -> case wIdL @w w1 of
            Refl ->
                mTrans
                    (type (BindOp m ((), w) (((), w), w) (PureOp m ((), w) '( '(), w1)) (ListenAccCont @w @m @() acc)))
                    (type (PureOp m (((), w), w) '( '( '(), w1), MappendOp w acc w1)))
                    (type (BindOp m ((), w) (((), w), w) (PureOp m ((), w) '( '(), MappendOp w acc w1)) (WriterStep @w @m @() @((), w) (TellSeq @w @m @((), w) (PureOp (WriterT w m) ((), w) '( '(), w1))))))
                    (mLeftId (type '( '(), w1)) (type (ListenAccCont @w @m @() acc)))
                    ( mSym
                        (type (BindOp m ((), w) (((), w), w) (PureOp m ((), w) '( '(), MappendOp w acc w1)) (WriterStep @w @m @() @((), w) (TellSeq @w @m @((), w) (PureOp (WriterT w m) ((), w) '( '(), w1))))))
                        (type (PureOp m (((), w), w) '( '( '(), w1), MappendOp w acc w1)))
                        ( mLeftId
                            (type '( '(), MappendOp w acc w1))
                            (type (WriterStep @w @m @() @((), w) (TellSeq @w @m @((), w) (PureOp (WriterT w m) ((), w) '( '(), w1)))))
                        )
                    )
        )

-- | Writer law: @pass (pure (x, id)) == pure x@.
passPureId ::
    forall w m a (x :: a).
    (LawfulMonoid w, LawfulMonad m) =>
    MonadEq
        (WriterT w m)
        a
        (PassOp @w @m @a (PureOp (WriterT w m) (a, w %U -> w) '(x, id)))
        (PureOp (WriterT w m) a x)
passPureId =
    MkWriterTEq
        ( \acc -> case wIdR @w acc of
            Refl ->
                mLeftId (type '( '(x, id), MemptyOp w)) (type (PassAccCont @w @m @a acc))
        )
