{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Intrinsically min-heap-ordered and rank-balanced Leftist priority queues
('LeftistHeap', 'MinHeap') using zero-bit @(~) =>@ ordering and rank proofs,
providing O(1) 'findMin', O(1) bound weakening, O(log n) 'mergeHeap',
'insertHeap', and 'deleteMin', and O(n log n) intrinsically verified 'heapSort'
returning 'SortedList'.
-}
module Data.Heap.Dependent (
    -- * Certified predicates and core leftist heap
    isNotGT (..),
    leNatBool (..),
    LeftistHeap (..),
    SomeRankHeap (..),
    rankLeftist,
    weakenLeftist,
    mergeLeftist,

    -- * Rank-erased min-heap API
    MinHeap (..),
    emptyHeap,
    singletonHeap,
    nullHeap,
    sizeHeap,
    rankHeap,
    findMin,
    mergeHeap,
    insertHeap,
    deleteMin,
    fromListHeap,
    toAscListHeap,

    -- * Intrinsically verified O(n log n) heap sort
    BoundedSorted (..),
    drainSorted,
    heapSort,
) where

import Data.List.Sorted.Dependent (Sorted (..), SortedList)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Ord.Dependent (Ordering (..))
import Data.Relation.Dependent (IsTotalOrder (..), NotGT (..))
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Tree.BST.Dependent (Ext (..), cmpExt (..))
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Bool (..), Either (..), Maybe (..))

-- | Non-strict ordering predicate: 'True' for 'LT' and 'EQ', 'False' for 'GT'.
isNotGT :: Ordering -> Bool
isNotGT LT = True
isNotGT EQ = True
isNotGT GT = False

-- | Boolean non-strict order @m <= n@ on Peano naturals.
leNatBool :: Nat -> Nat -> Bool
leNatBool Zero _ = True
leNatBool (Succ _) Zero = False
leNatBool (Succ m) (Succ n) = leNatBool m n

{- Note [Zero-bit 4-word Leftist Heap]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Constructor 'HNode' retains the key @foreach (x :: k)@ and the right-spine rank
of its right child @foreach (rr :: Nat)@. It binds the rank of its left child
as the existential @forall (rl :: Nat).@ and has three zero-bit equality
constraints:
  - @r ~ Succ rr@ (the node's rank equals one plus its right-spine rank),
  - @isNotGT (cmpExt cmp lo (Key x)) ~ True@ (min-heap ordering below @lo@),
  - @leNatBool rr rl ~ True@ (the leftist rank invariant @rr <= rl@).

GHC unboxes all three constraints into @ZeroBitRep@ @~#@ coercions, so each
heap node occupies the exact 4 payload words @(x, rr, l, r)@ of an unverified
Okasaki leftist heap. A match on 'HNode' gives the rank @Succ rr@ in O(1).

Because children are bounded below by @Key x@ rather than @lo@, weakening the
outer lower bound of a non-empty heap ('weakenLeftist') inspects only the root
and runs in O(1) time via transitivity of @isNotGT . cmpExt@.
-}

-- | Intrinsically min-heap-ordered and leftist rank-balanced heap.
data LeftistHeap (cmp :: k %U -> k %U -> Ordering) (lo :: Ext k) (r :: Nat) where
    HEmpty :: LeftistHeap cmp lo Zero
    HNode ::
        forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {r :: Nat}.
        foreach (x :: k) ->
        foreach (rr :: Nat) ->
        forall (rl :: Nat).
        (r ~ Succ rr, isNotGT (cmpExt cmp lo (Key x)) ~ True, leNatBool rr rl ~ True) =>
        !(LeftistHeap cmp (Key x) rl) ->
        !(LeftistHeap cmp (Key x) rr) ->
        LeftistHeap cmp lo r

-- | Leftist heap with an existential rank at lower bound @lo@.
data SomeRankHeap (cmp :: k %U -> k %U -> Ordering) (lo :: Ext k) where
    MkSomeRankHeap ::
        forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {r :: Nat}.
        !(LeftistHeap cmp lo r) ->
        SomeRankHeap cmp lo

-- | Read the right-spine rank of a 'LeftistHeap' in O(1).
rankLeftist ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {r :: Nat}.
    LeftistHeap cmp lo r ->
    (some (m :: Nat) | m :~: r)
rankLeftist HEmpty = Pair Zero Refl
rankLeftist (HNode _ rr _ _) = Pair (Succ rr) Refl

-- | Decide total non-strict order between two ranks.
decLeNatBool ::
    foreach (a :: Nat) ->
    foreach (b :: Nat) ->
    Either (leNatBool b a :~: True) (leNatBool a b :~: True)
decLeNatBool Zero _ = Right Refl
decLeNatBool (Succ _) Zero = Left Refl
decLeNatBool (Succ a) (Succ b) = decLeNatBool a b

absurdFalseTrue :: forall a. False :~: True -> a
absurdFalseTrue = \case {}

-- | Transitivity of non-strict @isNotGT . cmpExt@ under a total order.
leExtTrans ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (x :: Ext k) ->
    foreach (y :: Ext k) ->
    foreach (z :: Ext k) ->
    isNotGT (cmpExt cmp x y) :~: True ->
    isNotGT (cmpExt cmp y z) :~: True ->
    isNotGT (cmpExt cmp x z) :~: True
leExtTrans cmp ord x y z xy yz = case x of
    NegInf -> case z of
        NegInf -> Refl
        Key _ -> Refl
        PosInf -> Refl
    PosInf -> case y of
        NegInf -> case xy of {}
        Key _ -> case xy of {}
        PosInf -> case z of
            NegInf -> case yz of {}
            Key _ -> case yz of {}
            PosInf -> Refl
    Key a -> case y of
        NegInf -> case xy of {}
        PosInf -> case z of
            NegInf -> case yz of {}
            Key _ -> case yz of {}
            PosInf -> Refl
        Key b -> case z of
            NegInf -> case yz of {}
            PosInf -> Refl
            Key c -> case ord of
                MkIsTotalOrder _ eqK _ tr -> case cmp a b of
                    GT -> absurdFalseTrue xy
                    EQ -> case eqK a b Refl of
                        Refl -> yz
                    LT -> case cmp b c of
                        GT -> absurdFalseTrue yz
                        EQ -> case eqK b c Refl of
                            Refl -> xy
                        LT -> case tr a b c (Refl :: cmp a b :~: LT) (Refl :: cmp b c :~: LT) of
                            Refl -> Refl

-- | Build a leftist 'HNode', swapping children if needed so @rr <= rl@.
makeT ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {r1 :: Nat} {r2 :: Nat}.
    foreach (x :: k) ->
    (isNotGT (cmpExt cmp lo (Key x)) ~ True) =>
    LeftistHeap cmp (Key x) r1 ->
    LeftistHeap cmp (Key x) r2 ->
    SomeRankHeap cmp lo
makeT x h1 h2 = case rankLeftist h1 of
    Pair r1 Refl -> case rankLeftist h2 of
        Pair r2 Refl -> case decLeNatBool r1 r2 of
            Left Refl -> MkSomeRankHeap (HNode x r2 h1 h2)
            Right Refl -> MkSomeRankHeap (HNode x r1 h2 h1)

-- | Weaken the outer lower bound of a leftist heap in O(1) time (inspects only the root).
weakenLeftist ::
    forall {k} {r :: Nat}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo1 :: Ext k) ->
    foreach (lo2 :: Ext k) ->
    (isNotGT (cmpExt cmp lo1 lo2) ~ True) =>
    LeftistHeap cmp lo2 r ->
    LeftistHeap cmp lo1 r
weakenLeftist cmp ord lo1 lo2 h = case h of
    HEmpty -> HEmpty
    HNode x rk l r ->
        case leExtTrans cmp ord lo1 lo2 (Key x) Refl Refl of
            Refl -> HNode x rk l r

-- | Merge two leftist heaps sharing lower bound @lo@ in O(log n) time.
mergeLeftist ::
    forall {k} {r1 :: Nat} {r2 :: Nat}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo :: Ext k) ->
    LeftistHeap cmp lo r1 ->
    LeftistHeap cmp lo r2 ->
    SomeRankHeap cmp lo
mergeLeftist cmp ord _ h1 h2 = case h1 of
    HEmpty -> MkSomeRankHeap h2
    HNode x rk1 l1 r1 -> case h2 of
        HEmpty -> MkSomeRankHeap h1
        HNode y rk2 l2 r2 -> case cmp x y of
            LT -> case mergeLeftist cmp ord (Key x) r1 (HNode y rk2 l2 r2) of
                MkSomeRankHeap merged -> makeT x l1 merged
            EQ -> case mergeLeftist cmp ord (Key x) r1 (HNode y rk2 l2 r2) of
                MkSomeRankHeap merged -> makeT x l1 merged
            GT -> case ord of
                MkIsTotalOrder _ _ fl _ -> case fl x y (Refl :: cmp x y :~: GT) of
                    Refl -> case mergeLeftist cmp ord (Key y) (HNode x rk1 l1 r1) r2 of
                        MkSomeRankHeap merged -> makeT y l2 merged

-- | Count the elements stored in a 'LeftistHeap'.
sizeLeftist ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k} {r :: Nat}.
    LeftistHeap cmp lo r ->
    Nat
sizeLeftist HEmpty = Zero
sizeLeftist (HNode _ _ l r) = Succ (plus (sizeLeftist l) (sizeLeftist r))

-- | Rank-erased min-heap wrapper backed by an intrinsically verified 'LeftistHeap'.
data MinHeap (cmp :: k %U -> k %U -> Ordering) where
    MkMinHeap ::
        forall {k} {cmp :: k %U -> k %U -> Ordering} {r :: Nat}.
        LeftistHeap cmp NegInf r ->
        MinHeap cmp

-- | The empty min-heap.
emptyHeap :: forall {k} {cmp :: k %U -> k %U -> Ordering}. MinHeap cmp
emptyHeap = MkMinHeap HEmpty

-- | Construct a singleton min-heap.
singletonHeap ::
    forall {k} {cmp :: k %U -> k %U -> Ordering}.
    foreach (x :: k) ->
    MinHeap cmp
singletonHeap x = MkMinHeap (HNode x Zero HEmpty HEmpty)

-- | Test whether a min-heap is empty in O(1).
nullHeap :: forall {k} {cmp :: k %U -> k %U -> Ordering}. MinHeap cmp -> Bool
nullHeap (MkMinHeap HEmpty) = True
nullHeap (MkMinHeap (HNode _ _ _ _)) = False

-- | Count the elements stored in a min-heap.
sizeHeap :: forall {k} {cmp :: k %U -> k %U -> Ordering}. MinHeap cmp -> Nat
sizeHeap (MkMinHeap h) = sizeLeftist h

-- | Return the right-spine rank of a min-heap in O(1).
rankHeap :: forall {k} {cmp :: k %U -> k %U -> Ordering}. MinHeap cmp -> Nat
rankHeap (MkMinHeap h) = case rankLeftist h of
    Pair r _ -> r

-- | Return the minimum element of a min-heap in O(1) time.
findMin :: forall {k} {cmp :: k %U -> k %U -> Ordering}. MinHeap cmp -> Maybe k
findMin (MkMinHeap HEmpty) = Nothing
findMin (MkMinHeap (HNode x _ _ _)) = Just x

-- | Merge two min-heaps in O(log n) time.
mergeHeap ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    MinHeap cmp ->
    MinHeap cmp ->
    MinHeap cmp
mergeHeap cmp ord m1 m2 = case (m1, m2) of
    (MkMinHeap h1, MkMinHeap h2) ->
        case mergeLeftist cmp ord NegInf h1 h2 of
            MkSomeRankHeap h -> MkMinHeap h

-- | Insert an element into a min-heap in O(log n) time.
insertHeap ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (x :: k) ->
    MinHeap cmp ->
    MinHeap cmp
insertHeap cmp ord x h = mergeHeap cmp ord (singletonHeap x) h

-- | Remove and return the minimum element of a min-heap in O(log n) time.
deleteMin ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    MinHeap cmp ->
    Maybe (k, MinHeap cmp)
deleteMin cmp ord m = case m of
    MkMinHeap HEmpty -> Nothing
    MkMinHeap (HNode x _ l r) ->
        case mergeLeftist cmp ord (Key x) l r of
            MkSomeRankHeap merged ->
                Just (x, MkMinHeap (weakenLeftist cmp ord NegInf (Key x) merged))

-- | Build a min-heap from a list of elements in O(n log n) time.
fromListHeap ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    [k] ->
    MinHeap cmp
fromListHeap cmp ord = go emptyHeap
  where
    go :: MinHeap cmp -> [k] -> MinHeap cmp
    go acc [] = acc
    go acc (x : xs) = go (insertHeap cmp ord x acc) xs

-- | Convert a min-heap to an ascending list by repeated 'deleteMin'.
toAscListHeap ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    MinHeap cmp ->
    [k]
toAscListHeap cmp ord h = case deleteMin cmp ord h of
    Nothing -> []
    Just (x, h') -> x : toAscListHeap cmp ord h'

-- | Sorted list whose elements are all bounded below by @lo@.
data BoundedSorted (cmp :: k %U -> k %U -> Ordering) (lo :: Ext k) where
    BSNil :: BoundedSorted cmp lo
    BSCons ::
        forall {k} {cmp :: k %U -> k %U -> Ordering} {lo :: Ext k}.
        foreach (x :: k) ->
        foreach (xs :: [k]) ->
        (isNotGT (cmpExt cmp lo (Key x)) ~ True) =>
        Sorted cmp (x : xs) ->
        BoundedSorted cmp lo

leExtToNotGT ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (x :: k) ->
    foreach (y :: k) ->
    isNotGT (cmpExt cmp (Key x) (Key y)) :~: True ->
    NotGT (cmp x y)
leExtToNotGT cmp x y eq = case cmp x y of
    LT -> IsLT
    EQ -> IsEQ
    GT -> absurdFalseTrue eq

-- | Drain a verified 'LeftistHeap' into a 'BoundedSorted' list in O(n log n) time.
drainSorted ::
    forall {k} {r :: Nat}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (lo :: Ext k) ->
    LeftistHeap cmp lo r ->
    BoundedSorted cmp lo
drainSorted cmp ord _ h = case h of
    HEmpty -> BSNil
    HNode x _ l r ->
        case mergeLeftist cmp ord (Key x) l r of
            MkSomeRankHeap rest -> case drainSorted cmp ord (Key x) rest of
                BSNil -> BSCons x [] SOne
                BSCons y ys s ->
                    BSCons x (y : ys) (SCons (leExtToNotGT cmp x y Refl) s)

{- | Intrinsically verified O(n log n) heap sort: inserts all elements into a
'LeftistHeap' and drains them with a machine-checked 'Sorted' proof.
-}
heapSort ::
    forall {k}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    [k] ->
    SortedList cmp
heapSort cmp ord xs = case fromListHeap cmp ord xs of
    MkMinHeap h -> case drainSorted cmp ord NegInf h of
        BSNil -> Pair [] SNil
        BSCons y ys s -> Pair (y : ys) s
