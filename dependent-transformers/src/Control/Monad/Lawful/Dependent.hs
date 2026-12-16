{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeFamilyDependencies #-}
{-# LANGUAGE UndecidableInstances #-}

{- | FunExt-free setoid-enriched monad ('LawfulMonad') and monad transformer
('LawfulMonadTrans') law interfaces, together with canonical verified instances
for 'Identity', 'Maybe', and 'Either'.
-}
module Control.Monad.Lawful.Dependent (
    -- * Type-level monad and transformer operation bridges
    MonadSpec,
    MonadEq,
    MonadWitness,
    PureOp,
    BindOp,
    LiftOp,
    PureFun,
    BindComp,
    LiftComp,

    -- * Lawful monad and transformer classes
    LawfulMonadCore (..),
    LawfulMonad (..),
    LawfulMonadTransCore (..),
    LawfulMonadTrans (..),
    mMap,
    mSeq,
    mJoin,
    mAp,

    -- * Canonical base monads, specification carriers, and witnesses
    Identity (..),
    runIdentity,
    IdentitySpec (..),
    UnIdentitySpec,
    IdentityWitness (..),
    MaybeWitness (..),
    EitherWitness (..),
    bindMaybe (..),
    BindMaybe,
    bindEither (..),
    BindEither,
) where

import Data.Kind (Type)
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent (U, sym, trans, (:~:) (Refl))
import Prelude (Either (..), Maybe (..))

{- Note [FunExt-free setoid monad and transformer laws]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Pointwise equality of function-valued computations does not in general imply
propositional equality @(:~:)@ without function extensionality. Following the
setoid design of "Data.Category.Dependent", each monad @m@ supplies an open
equivalence family 'MonadEq' and type-level operations 'PureOp' and 'BindOp'.
Transformers also use 'LiftOp'.

The laws relate 'MonadSpec' indices. Right identity, associativity, and
pointwise continuation congruence require a 'MonadWitness' for the computation
being bound. The transformer lift law for bind requires a witness for its base
computation. Applying these laws to runtime programs requires the runtime
methods to agree with the type-level operations and 'MonadEq' to preserve the
observations of interest. Each instance is responsible for this agreement.

Computational methods ('mPure', 'mBind', 'tLift') live in proof-free '*Core'
superclasses so GHC exports full dictionary unfoldings. Runtime monads and
transformers ('Identity', 'IdentityT', 'ReaderT', 'StateT', 'ExceptT',
'WriterT') are zero-cost @newtype@ wrappers. Their type-level laws index over
the injective proof-only carrier family 'MonadSpec' (ordinary algebraic data
types with zero runtime allocation) paired with 'MonadWitness', avoiding both
runtime boxing and promoted-@newtype@ interface restrictions.
-}

-- | Injective type-level specification carrier for a lawful monad @m@.
type MonadSpec :: (Type -> Type) -> Type -> Type
type family MonadSpec m a = r | r -> m a

-- | Setoid equivalence relation on type-level computations in monad @m@.
type MonadEq :: forall (m :: Type -> Type) (a :: Type) -> MonadSpec m a -> MonadSpec m a -> Type
type family MonadEq m a x y

-- | Proof-only structural witness for a type-level computation @mx :: MonadSpec m a@.
type MonadWitness :: forall (m :: Type -> Type) (a :: Type) -> MonadSpec m a -> Type
type family MonadWitness m a mx

-- | Type-level bridge for 'mPure' in monad @m@.
type PureOp :: forall (m :: Type -> Type) (a :: Type) -> a -> MonadSpec m a
type family PureOp m a x

-- | Type-level bridge for 'mBind' in monad @m@.
type BindOp ::
    forall (m :: Type -> Type) (a :: Type) (b :: Type) ->
    MonadSpec m a ->
    (a %U -> MonadSpec m b) ->
    MonadSpec m b
type family BindOp m a b mx k

-- | Type-level bridge for 'tLift' in monad transformer @t@.
type LiftOp ::
    forall (t :: (Type -> Type) -> Type -> Type) (m :: Type -> Type) (a :: Type) ->
    MonadSpec m a ->
    MonadSpec (t m) a
type family LiftOp t m a mx

-- | Type-level lambda @\x -> PureOp m a x@ for the right-identity monad law.
type PureFun :: forall (m :: Type -> Type) -> forall (a :: Type) -> a %U -> MonadSpec m a
type PureFun m a = \x -> PureOp m a x

-- | Type-level Kleisli continuation @\x -> BindOp m b c (f x) g@ for associativity.
type BindComp ::
    forall (m :: Type -> Type) (a :: Type) (b :: Type) (c :: Type).
    (a %U -> MonadSpec m b) -> (b %U -> MonadSpec m c) -> a %U -> MonadSpec m c
type BindComp @m @a @b @c f g = \x -> BindOp m b c (f x) g

-- | Type-level lifted continuation @\x -> LiftOp t m b (k x)@ for 'liftBind'.
type LiftComp ::
    forall (t :: (Type -> Type) -> Type -> Type) (m :: Type -> Type) (a :: Type) (b :: Type).
    (a %U -> MonadSpec m b) -> a %U -> MonadSpec (t m) b
type LiftComp @t @m @a @b k = \x -> LiftOp t m b (k x)

-- | Computational monad operations without proof methods so GHC exports full dictionary unfoldings.
class LawfulMonadCore (m :: Type -> Type) where
    -- | Inject a pure value into @m@.
    mPure :: forall a. a -> m a

    -- | Sequentially compose a computation with a continuation in @m@.
    mBind :: forall a b. m a -> (a -> m b) -> m b

-- | Setoid-enriched monad equipped with verified identity, associativity, and congruence laws.
class (LawfulMonadCore m) => LawfulMonad (m :: Type -> Type) where
    -- | Construct the structural witness for 'PureOp'.
    mPureW :: forall a. foreach (x :: a) -> MonadWitness m a (PureOp m a x)

    -- | Reflexivity of 'MonadEq'.
    mRefl :: forall a. forall (x :: MonadSpec m a) -> MonadEq m a x x

    -- | Symmetry of 'MonadEq'.
    mSym :: forall a. forall (x :: MonadSpec m a) (y :: MonadSpec m a) -> MonadEq m a x y -> MonadEq m a y x

    -- | Transitivity of 'MonadEq'.
    mTrans ::
        forall a.
        forall (x :: MonadSpec m a) (y :: MonadSpec m a) (z :: MonadSpec m a) ->
        MonadEq m a x y ->
        MonadEq m a y z ->
        MonadEq m a x z

    -- | Left congruence of 'BindOp' with erased scrutinees: @mx == my ==> (mx >>= k) == (my >>= k)@.
    mBindCongL ::
        forall a b.
        forall (mx :: MonadSpec m a) (my :: MonadSpec m a) (k :: a %U -> MonadSpec m b) ->
        MonadEq m a mx my ->
        MonadEq m b (BindOp m a b mx k) (BindOp m a b my k)

    -- | Congruence of 'BindOp' in both the scrutinised computation and pointwise-equal continuations.
    mBindCong ::
        forall a b.
        forall (mx :: MonadSpec m a) (my :: MonadSpec m a) (f :: a %U -> MonadSpec m b) (g :: a %U -> MonadSpec m b) ->
        MonadWitness m a mx ->
        MonadEq m a mx my ->
        (foreach (x :: a) -> MonadEq m b (f x) (g x)) ->
        MonadEq m b (BindOp m a b mx f) (BindOp m a b my g)

    -- | Left identity law: @mPure x >>= k == k x@.
    mLeftId ::
        forall a b.
        forall (x :: a) (k :: a %U -> MonadSpec m b) ->
        MonadEq m b (BindOp m a b (PureOp m a x) k) (k x)

    -- | Right identity law: @mx >>= mPure == mx@.
    mRightId ::
        forall a.
        forall (mx :: MonadSpec m a) ->
        MonadWitness m a mx ->
        MonadEq m a (BindOp m a a mx (PureFun m a)) mx

    -- | Associativity law: @(mx >>= f) >>= g == mx >>= (\x -> f x >>= g)@.
    mAssoc ::
        forall a b c.
        forall (f :: a %U -> MonadSpec m b) (g :: b %U -> MonadSpec m c) (mx :: MonadSpec m a) ->
        MonadWitness m a mx ->
        MonadEq m c (BindOp m b c (BindOp m a b mx f) g) (BindOp m a c mx (BindComp @m @a @b @c f g))

-- | Computational monad transformer lift operation without proof methods.
class LawfulMonadTransCore (t :: (Type -> Type) -> Type -> Type) where
    -- | Lift a base computation from @m@ into @t m@.
    tLift :: forall m a. (LawfulMonadCore m) => m a -> t m a

-- | Monad transformer equipped with verified Moggi / Liang-Hudak-Jones lifting laws.
class (LawfulMonadTransCore t) => LawfulMonadTrans (t :: (Type -> Type) -> Type -> Type) where
    -- | Lifting preserves 'mPure': @lift (pure x) == pure x@.
    liftReturn ::
        forall m a.
        forall (x :: a) ->
        (LawfulMonad m) =>
        MonadEq (t m) a (LiftOp t m a (PureOp m a x)) (PureOp (t m) a x)

    -- | Lifting preserves 'mBind': @lift (mx >>= k) == lift mx >>= (lift . k)@.
    liftBind ::
        forall m a b.
        forall (k :: a %U -> MonadSpec m b) (mx :: MonadSpec m a) ->
        (LawfulMonad m) =>
        MonadWitness m a mx ->
        MonadEq
            (t m)
            b
            (LiftOp t m b (BindOp m a b mx k))
            (BindOp (t m) a b (LiftOp t m a mx) (LiftComp @t @m @a @b k))

-- | Derived functor map from 'mBind' and 'mPure'.
mMap :: forall m a b. (LawfulMonadCore m) => (a -> b) -> m a -> m b
mMap f mx = mBind mx (\x -> mPure (f x))
{-# INLINE mMap #-}

-- | Derived sequencing operator discarding the first result.
mSeq :: forall m a b. (LawfulMonadCore m) => m a -> m b -> m b
mSeq mx my = mBind mx (\_ -> my)
{-# INLINE mSeq #-}

-- | Derived monadic join.
mJoin :: forall m a. (LawfulMonadCore m) => m (m a) -> m a
mJoin mmx = mBind mmx (\mx -> mx)
{-# INLINE mJoin #-}

-- | Derived applicative application.
mAp :: forall m a b. (LawfulMonadCore m) => m (a -> b) -> m a -> m b
mAp mf mx = mBind mf (\f -> mMap f mx)
{-# INLINE mAp #-}

-- | Zero-cost identity base monad.
newtype Identity (a :: Type) = MkIdentity a

-- | Unwrap an 'Identity' computation.
runIdentity :: forall a. Identity a -> a
runIdentity (MkIdentity x) = x
{-# INLINE runIdentity #-}

-- | Proof-only type-level specification carrier for 'Identity'.
type IdentitySpec :: Type -> Type
data IdentitySpec a = MkIdentitySpec a

-- | Type-level projection of 'IdentitySpec'.
type UnIdentitySpec :: forall (a :: Type). IdentitySpec a -> a
type family UnIdentitySpec x where
    UnIdentitySpec (MkIdentitySpec x) = x

-- | Proof witness for an 'Identity' specification.
type IdentityWitness :: forall (a :: Type) -> IdentitySpec a -> Type
data IdentityWitness a mx where
    IdW :: forall {a} {mx :: IdentitySpec a}. foreach (x :: a) -> (mx ~ MkIdentitySpec x) => IdentityWitness a mx

type instance MonadSpec Identity a = IdentitySpec a
type instance MonadWitness Identity a mx = IdentityWitness a mx
type instance MonadEq Identity a x y = x :~: y
type instance PureOp Identity a x = MkIdentitySpec x
type instance BindOp Identity a b mx k = k (UnIdentitySpec mx)

instance LawfulMonadCore Identity where
    mPure = MkIdentity
    {-# INLINE mPure #-}
    mBind (MkIdentity x) k = k x
    {-# INLINE mBind #-}

instance LawfulMonad Identity where
    mPureW x = IdW x
    mRefl _ = Refl
    mSym _ _ = sym
    mTrans _ _ _ = trans
    mBindCongL _ _ _ Refl = Refl
    mBindCong _ _ _ _ (IdW x) Refl fg = fg x
    mLeftId _ _ = Refl
    mRightId _ (IdW _) = Refl
    mAssoc _ _ _ (IdW _) = Refl

-- | Sequentially compose a 'Maybe' computation with a continuation.
bindMaybe :: forall a b. Maybe a -> (a -> Maybe b) -> Maybe b
bindMaybe Nothing _ = Nothing
bindMaybe (Just x) k = k x

-- | Type-level bind for 'Maybe'.
type BindMaybe (a :: Type) (b :: Type) (mx :: Maybe a) (k :: a %U -> Maybe b) = bindMaybe mx k

-- | Proof witness for a 'Maybe' computation.
type MaybeWitness :: forall (a :: Type) -> Maybe a -> Type
data MaybeWitness a mx where
    NothingW :: MaybeWitness a Nothing
    JustW :: forall {a} {mx :: Maybe a}. foreach (x :: a) -> (mx ~ Just x) => MaybeWitness a mx

type instance MonadSpec Maybe a = Maybe a
type instance MonadWitness Maybe a mx = MaybeWitness a mx
type instance MonadEq Maybe a x y = x :~: y
type instance PureOp Maybe a x = Just x
type instance BindOp Maybe a b mx k = bindMaybe mx k

instance LawfulMonadCore Maybe where
    mPure = Just
    {-# INLINE mPure #-}
    mBind = bindMaybe
    {-# INLINE mBind #-}

instance LawfulMonad Maybe where
    mPureW x = JustW x
    mRefl _ = Refl
    mSym _ _ = sym
    mTrans _ _ _ = trans
    mBindCongL _ _ _ Refl = Refl
    mBindCong _ _ _ _ NothingW Refl _ = Refl
    mBindCong _ _ _ _ (JustW x) Refl fg = fg x
    mLeftId _ _ = Refl
    mRightId _ NothingW = Refl
    mRightId _ (JustW _) = Refl
    mAssoc _ _ _ NothingW = Refl
    mAssoc _ _ _ (JustW _) = Refl

-- | Sequentially compose an @Either e@ computation with a continuation.
bindEither :: forall e a b. Either e a -> (a -> Either e b) -> Either e b
bindEither (Left err) _ = Left err
bindEither (Right x) k = k x

-- | Type-level bind for @Either e@.
type BindEither (e :: Type) (a :: Type) (b :: Type) (mx :: Either e a) (k :: a %U -> Either e b) = bindEither mx k

-- | Proof witness for an @Either e@ computation.
type EitherWitness :: forall (e :: Type) (a :: Type) -> Either e a -> Type
data EitherWitness e a mx where
    LeftW :: forall {e} {a} {mx :: Either e a}. foreach (err :: e) -> (mx ~ Left err) => EitherWitness e a mx
    RightW :: forall {e} {a} {mx :: Either e a}. foreach (x :: a) -> (mx ~ Right x) => EitherWitness e a mx

type instance MonadSpec (Either e) a = Either e a
type instance MonadWitness (Either e) a mx = EitherWitness e a mx
type instance MonadEq (Either e) a x y = x :~: y
type instance PureOp (Either e) a x = Right x
type instance BindOp (Either e) a b mx k = bindEither mx k

instance LawfulMonadCore (Either e) where
    mPure = Right
    {-# INLINE mPure #-}
    mBind = bindEither
    {-# INLINE mBind #-}

instance LawfulMonad (Either e) where
    mPureW x = RightW x
    mRefl _ = Refl
    mSym _ _ = sym
    mTrans _ _ _ = trans
    mBindCongL _ _ _ Refl = Refl
    mBindCong _ _ _ _ (LeftW _) Refl _ = Refl
    mBindCong _ _ _ _ (RightW x) Refl fg = fg x
    mLeftId _ _ = Refl
    mRightId _ (LeftW _) = Refl
    mRightId _ (RightW _) = Refl
    mAssoc _ _ _ (LeftW _) = Refl
    mAssoc _ _ _ (RightW _) = Refl
