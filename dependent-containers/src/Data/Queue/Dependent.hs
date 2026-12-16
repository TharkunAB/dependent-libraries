{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Length-indexed purely functional Okasaki banker's queues ('Queue').

Every @Queue n a@ stores two length-indexed vectors @front :: Vec a f@ and
@rear :: Vec a r@ (stored reversed), indexes its result directly by
@plus r f@, and carries the banker's balance invariant @LE r f@.
Because @r <= f@ always holds:

- Any non-empty queue @Queue (Succ n) a@ is statically guaranteed to have a
  non-empty @front@ vector, making 'headQ' strictly O(1) worst-case.
- Placing @r@ on the left of 'plus' makes non-rotating 'snocQ' definitionally
  length-preserving without arithmetic proof traversal.
- Rotations occur only when @r@ would exceed @f@, preserving FIFO order and
  the exact type-level length @n :: Nat@.

For evaluated lengths, each insertion and removal compares the unary
lengths in O(r + 1) steps. This cost occurs even without a rotation.
Start with front length @n@ and an empty rear. The first @n@ insertions
visit @1, 2, ..., n@ pairs of successors respectively, for @n(n+1)/2@
comparisons before any rotation.
A rotation also appends and reverses vectors and checks an equality proof.
-}
module Data.Queue.Dependent (
    -- * Length-indexed banker's queue
    Queue (..),
    SomeQueue,
    emptyQ,
    singletonQ,
    nullQ,
    lengthQ,
    sizeQ,

    -- * FIFO operations
    snocQ,
    headQ,
    tailQ,
    unconsQ,
    mapQ,
    appendQ,

    -- * Vector and list conversions
    fromVecQ,
    toVecQ,
    fromListQ,
    toListQ,
) where

import Data.Kind (Type)
import Data.List.Dependent (reverseShunt, (++))
import Data.Nat.Dependent (LE (..), Nat (..), natToInt, plus (..))
import Data.Nat.Dependent.Properties (plusComm, plusSucc)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality.Dependent ((:~:) (Refl))
import Data.Vec.Dependent (
    Vec (..),
    appendVec,
    mapVec,
    packListVec,
    reverseVec,
    toListVec,
 )
import Prelude (Bool (..), Eq (..), Int, Show (..), showList, showString, (.))

{- Note [Length-indexed banker's queue invariant]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Constructor 'MkQueue' retains the front and rear lengths @f@ and @r@, indexes
the result directly by @plus r f@, and carries the strict balance witness
@!(LE r f)@ alongside strict front and rear vectors.

1. Non-empty head safety: for @Queue (Succ m) a@, if @front@ were @VNil@ then
   @f ~ Zero@, forcing @LE r Zero@ to be @LEZero@ (@r ~ Zero@) and yielding
   @plus Zero Zero ~ Zero ~ Succ m@, which GHC eliminates as unreachable.
2. Non-rotating enqueue: when @Succ r <= f@, @snocQ@ prepends onto @rear@ without
   calling 'plusSucc' because @plus (Succ r) f@ reduces definitionally to
   @Succ (plus r f)@.
3. Rotation: when @Succ r > f@ (in 'snocQ') or @r > f'@ (in 'unconsQ'),
   the queue rotates into @(appendVec front (reverseVec rear), VNil)@ with
   @LEZero@, using 'plusComm' to witness @plus Zero (plus f r) ~ plus r f@.
-}

-- | Purely functional FIFO queue of statically tracked length @n :: Nat@.
data Queue (n :: Nat) (a :: Type) where
    MkQueue ::
        forall {a :: Type}.
        foreach (f :: Nat) ->
        foreach (r :: Nat) ->
        !(LE r f) ->
        !(Vec a f) ->
        !(Vec a r) ->
        Queue (plus r f) a

-- | Queue paired with its existential runtime length @n :: Nat@.
type SomeQueue a = some (n :: Nat) | Queue n a

instance (Eq a) => Eq (Queue n a) where
    q1 == q2 = toListQ q1 == toListQ q2

instance (Show a) => Show (Queue n a) where
    showsPrec _ q = showString "fromListQ " . showList (toListQ q)

-- | The empty queue of length 'Zero'.
emptyQ :: forall a. Queue Zero a
emptyQ = MkQueue Zero Zero LEZero VNil VNil

-- | Construct a single-element queue of length @Succ Zero@.
singletonQ :: forall a. a -> Queue (Succ Zero) a
singletonQ x = MkQueue (Succ Zero) Zero LEZero (VCons x VNil) VNil

-- | Test whether a queue is empty in O(1).
nullQ :: forall {n :: Nat} a. Queue n a -> Bool
nullQ (MkQueue f _ _ _ _) = case f of
    Zero -> True
    Succ _ -> False

-- | Return the queue's exact Peano length @n@.
lengthQ :: forall {n :: Nat} a. Queue n a -> Nat
lengthQ (MkQueue f r _ _ _) = plus r f

-- | Return the queue's exact length as a machine 'Int'.
sizeQ :: forall {n :: Nat} a. Queue n a -> Int
sizeQ = natToInt . lengthQ

leNatBool :: Nat -> Nat -> Bool
leNatBool Zero _ = True
leNatBool (Succ _) Zero = False
leNatBool (Succ m) (Succ n) = leNatBool m n

leFromTrue :: foreach (m :: Nat) -> foreach (n :: Nat) -> leNatBool m n :~: True -> LE m n
leFromTrue Zero _ Refl = LEZero
leFromTrue (Succ _) Zero eq = case eq of {}
leFromTrue (Succ m) (Succ n) eq = LESucc (leFromTrue m n eq)

-- | Enqueue one element at the back. Compare the unary lengths before
-- rotating if necessary.
snocQ :: forall {n :: Nat} a. Queue n a -> a -> Queue (Succ n) a
snocQ (MkQueue f r _ front rear) x =
    case leNatBool (Succ r) f of
        True -> MkQueue f (Succ r) (leFromTrue (Succ r) f Refl) front (VCons x rear)
        False ->
            case plusComm (Succ r) f of
                Refl ->
                    MkQueue
                        (plus f (Succ r))
                        Zero
                        LEZero
                        (appendVec front (reverseVec (VCons x rear)))
                        VNil

-- | Read the oldest front element of a non-empty queue in O(1) worst-case time.
headQ :: forall {n :: Nat} a. Queue (Succ n) a -> a
headQ (MkQueue _ _ _ (VCons x _) _) = x

-- | Remove and return the oldest element. Compare the unary lengths before
-- rotating if necessary and check a length equality.
unconsQ :: forall {n :: Nat} a. Queue (Succ n) a -> (a, Queue n a)
unconsQ (MkQueue (Succ f') r _ (VCons x front') rear) =
    case plusSucc r f' of
        Refl ->
            case leNatBool r f' of
                True -> (x, MkQueue f' r (leFromTrue r f' Refl) front' rear)
                False ->
                    case plusComm r f' of
                        Refl ->
                            ( x
                            , MkQueue
                                (plus f' r)
                                Zero
                                LEZero
                                (appendVec front' (reverseVec rear))
                                VNil
                            )

-- | Drop the oldest element of a non-empty queue with the same cost as 'unconsQ'.
tailQ :: forall {n :: Nat} a. Queue (Succ n) a -> Queue n a
tailQ q = case unconsQ q of
    (_, q') -> q'

-- | Map a function over every element in the queue, preserving balance and length @n@.
mapQ :: forall {n :: Nat} a b. (a -> b) -> Queue n a -> Queue n b
mapQ g (MkQueue f r leRF front rear) =
    MkQueue f r leRF (mapVec g front) (mapVec g rear)

-- | Construct a balanced queue directly from a length-indexed 'Vec' in O(1).
fromVecQ :: forall a. foreach (n :: Nat) -> Vec a n -> Queue n a
fromVecQ n vec = MkQueue n Zero LEZero vec VNil

-- | Flatten a queue into a length-indexed 'Vec' in FIFO order.
toVecQ :: forall {n :: Nat} a. Queue n a -> Vec a n
toVecQ (MkQueue f r _ front rear) =
    case plusComm r f of
        Refl -> appendVec front (reverseVec rear)

-- | Concatenate two length-indexed queues in FIFO order, tracking exact length @plus m n@.
appendQ :: forall {m :: Nat} {n :: Nat} a. Queue m a -> Queue n a -> Queue (plus m n) a
appendQ q1@(MkQueue f1 r1 _ _ _) q2@(MkQueue f2 r2 _ _ _) =
    fromVecQ (plus (plus r1 f1) (plus r2 f2)) (appendVec (toVecQ q1) (toVecQ q2))

-- | Pack an ordinary list into an existentially length-indexed 'SomeQueue'.
fromListQ :: forall a. [a] -> SomeQueue a
fromListQ xs = case packListVec xs of
    Pair n vec -> Pair n (fromVecQ n vec)

-- | Export all queued elements into an ordinary list in FIFO order in O(n) time.
toListQ :: forall {n :: Nat} a. Queue n a -> [a]
toListQ (MkQueue _ _ _ front rear) =
    toListVec front ++ reverseShunt (toListVec rear)
