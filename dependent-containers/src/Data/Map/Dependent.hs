{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Intrinsically ordered finite maps ('Map') backed by bound-indexed and
height-balanced AVL trees ('AVLMap').

Operations that construct or modify maps ('insert', 'fromList') require an
explicit 'IsTotalOrder' witness for @cmp@. Read-only queries ('lookup',
'member') assume @cmp@ satisfies the same strict total order laws.
-}
module Data.Map.Dependent (
    -- * Map type
    Map,
    empty,
    singleton,
    null,
    size,
    lookup,
    member,
    insert,
    fromList,
    toAscList,
    mapValues,
    toPlain,

    -- * Re-exported functional model and lookup laws
    PlainBST (..),
    lookupPlain (..),
    insertPlain (..),
    lookupPlainEmpty,
    lookupPlainInsertSame,
    lookupPlainInsertOther,
) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat)
import Data.Ord.Dependent (Ordering)
import Data.Relation.Dependent (IsTotalOrder)
import Data.Tree.AVL.Dependent (
    AVLMap,
    emptyAVLMap,
    fromListAVLMap,
    insertAVLMap,
    lookupAVLMap,
    mapAVLMap,
    memberAVLMap,
    nullAVLMap,
    singletonAVLMap,
    sizeAVLMap,
    toAscListAVLMap,
    toPlainAVLMap,
 )
import Data.Tree.BST.Dependent (
    PlainBST (..),
    insertPlain (..),
    lookupPlain (..),
    lookupPlainEmpty,
    lookupPlainInsertOther,
    lookupPlainInsertSame,
 )
import Data.Type.Equality.Dependent (U)
import Prelude (Bool, Maybe)

-- | Finite map ordered by comparator @cmp@ and backed by a height-balanced 'AVLMap'.
type Map :: forall {k}. (k %U -> k %U -> Ordering) -> Type -> Type
type Map cmp v = AVLMap cmp v

-- | The empty map.
empty :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v
empty = emptyAVLMap
{-# INLINE empty #-}

-- | Construct a map with one key-value entry.
singleton ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {v}.
    foreach (k0 :: k) ->
    v ->
    Map cmp v
singleton = singletonAVLMap
{-# INLINE singleton #-}

-- | Test whether a map is empty.
null :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v -> Bool
null = nullAVLMap
{-# INLINE null #-}

-- | Count the entries stored in a map in linear time.
size :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v -> Nat
size = sizeAVLMap
{-# INLINE size #-}

-- | Look up key @q@ in a map in O(log n) time. Assumes @cmp@ is a strict total order.
lookup ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    Map cmp v ->
    Maybe v
lookup = lookupAVLMap
{-# INLINE lookup #-}

-- | Test whether key @q@ is present in a map in O(log n) time. Assumes @cmp@ is a strict total order.
member ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    k ->
    Map cmp v ->
    Bool
member = memberAVLMap
{-# INLINE member #-}

-- | Insert or update @(q, val)@ in a map in O(log n) time using an 'IsTotalOrder' witness for @cmp@.
insert ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (q :: k) ->
    v ->
    Map cmp v ->
    Map cmp v
insert = insertAVLMap
{-# INLINE insert #-}

-- | Build a map from a list of key-value pairs using an 'IsTotalOrder' witness;
-- later duplicates replace earlier ones.
fromList ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    [(k, v)] ->
    Map cmp v
fromList = fromListAVLMap
{-# INLINE fromList #-}

-- | Collect the key-value entries of a map in ascending key order.
toAscList :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v -> [(k, v)]
toAscList = toAscListAVLMap
{-# INLINE toAscList #-}

-- | Map a function over every stored value in a map.
mapValues ::
    forall {k} {cmp :: k %U -> k %U -> Ordering} {v} {w}.
    (v -> w) ->
    Map cmp v ->
    Map cmp w
mapValues = mapAVLMap
{-# INLINE mapValues #-}

-- | Erase the bound and height proofs of a map to obtain its 'PlainBST' functional model.
toPlain :: forall {k} {cmp :: k %U -> k %U -> Ordering} {v}. Map cmp v -> PlainBST k v
toPlain = toPlainAVLMap
{-# INLINE toPlain #-}
