{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE StandaloneDeriving #-}

{- | Comparator-driven prefix tries ('Trie') keyed by @[k]@ with height-balanced
child maps ('ChildMap'), prefix subtrie queries ('subTrie',
'keysWithPrefixTrie'), pruning compaction ('pruneTrie'), and verified
lookup/insert/delete/map specification laws.
-}
module Data.Trie.Dependent (
    -- * Balanced child map and prefix trie types
    Bal (..),
    ChildMap (..),
    Trie (..),
    emptyTrie (..),
    nullTrie,
    lookupTrie (..),
    insertTrie (..),
    deleteTrie (..),
    pruneTrie,
    mapTrie (..),
    mapMaybeTrie (..),
    subTrie,
    sizeTrie,
    toAscListTrie,
    keysWithPrefixTrie,
    fromListTrie,

    -- * Verified specification laws
    lookupTrieEmpty,
    lookupTrieInsertSame,
    lookupTrieDeleteSame,
    lookupTrieMap,
) where

import Data.Nat.Dependent (Nat (..))
import Data.Ord.Dependent (Ordering (..))
import Data.Relation.Dependent (IsTotalOrder (..))
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent (U, (:~:) (Refl))
import Prelude (Bool (..), Eq, Int, Maybe (..), Show, map, otherwise, (+), (++), (>), (>=))

{- Note [Balanced ChildMap with invariant-free Trie proofs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each 'Trie' node stores its outgoing edges in a height-balanced binary search
tree 'ChildMap' parameterized by the edge comparator @cmp@. Lookup, insertion,
and deletion at a node take O(log d) time where @d@ is the node's out-degree,
avoiding the quadratic scaling of an association list on large alphabets.

Insertion uses a directional result 'InsChild' ('InsSame', 'InsGrow0',
'InsGrowL', 'InsGrowR') so that AVL rotations (LL, LR, RR, RL) only inspect
keys already compared during descent. The verified specification laws
('lookupTrieInsertSame', 'lookupTrieDeleteSame', 'lookupTrieMap') therefore
hold for arbitrary 'Trie' values using only reflexivity of @cmp@, without
requiring an ordering invariant on the input tree.
-}

-- | Height-balance factor of a 'ChildMap' node.
data Bal
    = BalL
    | BalE
    | BalR
    deriving (Eq, Show)

-- | Comparator-ordered height-balanced binary tree storing child edges.
data ChildMap k v
    = CLeaf
    | CNode Bal k v (ChildMap k v) (ChildMap k v)
    deriving (Eq, Show)

-- | A prefix trie node holding an optional value and a balanced child map.
data Trie k v = MkTrie (Maybe v) (ChildMap k (Trie k v))

deriving instance (Eq k, Eq v) => Eq (Trie k v)
deriving instance (Show k, Show v) => Show (Trie k v)

-- | The empty prefix trie.
emptyTrie :: Trie k v
emptyTrie = MkTrie Nothing CLeaf

-- | Return 'True' when a trie holds no stored values and no child branches.
nullTrie :: Trie k v -> Bool
nullTrie (MkTrie Nothing CLeaf) = True
nullTrie _ = False

-- | Continue 'lookupChild' after comparing edge label @c@ with node key @k0@.
lookupChildAt ::
    forall k v.
    Ordering ->
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    Trie k v ->
    ChildMap k (Trie k v) ->
    ChildMap k (Trie k v) ->
    Maybe v
lookupChildAt LT cmp c cs _ l _ = lookupChild cmp c cs l
lookupChildAt EQ cmp _ cs child _ _ = lookupTrie cmp cs child
lookupChildAt GT cmp c cs _ _ r = lookupChild cmp c cs r

-- | Look up key sequence @c : cs@ in a balanced child map.
lookupChild ::
    forall k v.
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    ChildMap k (Trie k v) ->
    Maybe v
lookupChild _ _ _ CLeaf = Nothing
lookupChild cmp c cs (CNode _ k0 child l r) =
    lookupChildAt (cmp c k0) cmp c cs child l r

-- | Directional result of inserting an edge into a 'ChildMap'.
data InsChild k v
    = InsSame (ChildMap k v)
    | InsGrow0 k v
    | InsGrowL k v (ChildMap k v) (ChildMap k v)
    | InsGrowR k v (ChildMap k v) (ChildMap k v)

-- | Extract the updated 'ChildMap' from an 'InsChild' result.
insChildTree :: forall k v. InsChild k v -> ChildMap k v
insChildTree (InsSame t) = t
insChildTree (InsGrow0 k0 v0) = CNode BalE k0 v0 CLeaf CLeaf
insChildTree (InsGrowL k0 v0 l r) = CNode BalL k0 v0 l r
insChildTree (InsGrowR k0 v0 l r) = CNode BalR k0 v0 l r

-- | Perform an LR double rotation when a left-heavy node grows in its left-right grandchild.
rotLR ::
    forall k v.
    k ->
    v ->
    k ->
    v ->
    ChildMap k v ->
    ChildMap k v ->
    ChildMap k v ->
    InsChild k v
rotLR k0 v0 kl vl ll CLeaf r =
    InsSame (CNode BalL k0 v0 (CNode BalR kl vl ll CLeaf) r)
rotLR k0 v0 kl vl ll (CNode BalE km vm ml mr) r =
    InsSame (CNode BalE km vm (CNode BalE kl vl ll ml) (CNode BalE k0 v0 mr r))
rotLR k0 v0 kl vl ll (CNode BalL km vm ml mr) r =
    InsSame (CNode BalE km vm (CNode BalE kl vl ll ml) (CNode BalR k0 v0 mr r))
rotLR k0 v0 kl vl ll (CNode BalR km vm ml mr) r =
    InsSame (CNode BalE km vm (CNode BalL kl vl ll ml) (CNode BalE k0 v0 mr r))

-- | Rebalance a node after inserting into its left subtree.
balLeft ::
    forall k v.
    Bal ->
    k ->
    v ->
    InsChild k v ->
    ChildMap k v ->
    InsChild k v
balLeft bal k0 v0 (InsSame l') r = InsSame (CNode bal k0 v0 l' r)
balLeft BalR k0 v0 (InsGrow0 kl vl) r = InsSame (CNode BalE k0 v0 (CNode BalE kl vl CLeaf CLeaf) r)
balLeft BalE k0 v0 (InsGrow0 kl vl) r = InsGrowL k0 v0 (CNode BalE kl vl CLeaf CLeaf) r
balLeft BalL k0 v0 (InsGrow0 kl vl) r = InsSame (CNode BalL k0 v0 (CNode BalE kl vl CLeaf CLeaf) r)
balLeft BalR k0 v0 (InsGrowL kl vl ll lr) r = InsSame (CNode BalE k0 v0 (CNode BalL kl vl ll lr) r)
balLeft BalE k0 v0 (InsGrowL kl vl ll lr) r = InsGrowL k0 v0 (CNode BalL kl vl ll lr) r
balLeft BalL k0 v0 (InsGrowL kl vl ll lr) r = InsSame (CNode BalE kl vl ll (CNode BalE k0 v0 lr r))
balLeft BalR k0 v0 (InsGrowR kl vl ll lr) r = InsSame (CNode BalE k0 v0 (CNode BalR kl vl ll lr) r)
balLeft BalE k0 v0 (InsGrowR kl vl ll lr) r = InsGrowL k0 v0 (CNode BalR kl vl ll lr) r
balLeft BalL k0 v0 (InsGrowR kl vl ll lr) r = rotLR k0 v0 kl vl ll lr r

-- | Perform an RL double rotation when a right-heavy node grows in its right-left grandchild.
rotRL ::
    forall k v.
    k ->
    v ->
    ChildMap k v ->
    k ->
    v ->
    ChildMap k v ->
    ChildMap k v ->
    InsChild k v
rotRL k0 v0 l kr vr CLeaf rr =
    InsSame (CNode BalR k0 v0 l (CNode BalL kr vr CLeaf rr))
rotRL k0 v0 l kr vr (CNode BalE km vm ml mr) rr =
    InsSame (CNode BalE km vm (CNode BalE k0 v0 l ml) (CNode BalE kr vr mr rr))
rotRL k0 v0 l kr vr (CNode BalL km vm ml mr) rr =
    InsSame (CNode BalE km vm (CNode BalE k0 v0 l ml) (CNode BalR kr vr mr rr))
rotRL k0 v0 l kr vr (CNode BalR km vm ml mr) rr =
    InsSame (CNode BalE km vm (CNode BalL k0 v0 l ml) (CNode BalE kr vr mr rr))

-- | Rebalance a node after inserting into its right subtree.
balRight ::
    forall k v.
    Bal ->
    k ->
    v ->
    ChildMap k v ->
    InsChild k v ->
    InsChild k v
balRight bal k0 v0 l (InsSame r') = InsSame (CNode bal k0 v0 l r')
balRight BalL k0 v0 l (InsGrow0 kr vr) = InsSame (CNode BalE k0 v0 l (CNode BalE kr vr CLeaf CLeaf))
balRight BalE k0 v0 l (InsGrow0 kr vr) = InsGrowR k0 v0 l (CNode BalE kr vr CLeaf CLeaf)
balRight BalR k0 v0 l (InsGrow0 kr vr) = InsSame (CNode BalR k0 v0 l (CNode BalE kr vr CLeaf CLeaf))
balRight BalL k0 v0 l (InsGrowR kr vr rl rr) = InsSame (CNode BalE k0 v0 l (CNode BalR kr vr rl rr))
balRight BalE k0 v0 l (InsGrowR kr vr rl rr) = InsGrowR k0 v0 l (CNode BalR kr vr rl rr)
balRight BalR k0 v0 l (InsGrowR kr vr rl rr) = InsSame (CNode BalE kr vr (CNode BalE k0 v0 l rl) rr)
balRight BalL k0 v0 l (InsGrowL kr vr rl rr) = InsSame (CNode BalE k0 v0 l (CNode BalL kr vr rl rr))
balRight BalE k0 v0 l (InsGrowL kr vr rl rr) = InsGrowR k0 v0 l (CNode BalL kr vr rl rr)
balRight BalR k0 v0 l (InsGrowL kr vr rl rr) = rotRL k0 v0 l kr vr rl rr

-- | Continue 'insChild' after comparing edge label @c@ with node key @k0@.
insChildAt ::
    forall k v.
    Ordering ->
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    v ->
    Bal ->
    k ->
    Trie k v ->
    ChildMap k (Trie k v) ->
    ChildMap k (Trie k v) ->
    InsChild k (Trie k v)
insChildAt LT cmp c cs v bal k0 child l r =
    balLeft bal k0 child (insChild cmp c cs v l) r
insChildAt EQ cmp _ cs v bal k0 child l r =
    InsSame (CNode bal k0 (insertTrie cmp cs v child) l r)
insChildAt GT cmp c cs v bal k0 child l r =
    balRight bal k0 child l (insChild cmp c cs v r)

-- | Insert or update a child subtrie in a balanced child map, tracking growth direction.
insChild ::
    forall k v.
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    v ->
    ChildMap k (Trie k v) ->
    InsChild k (Trie k v)
insChild cmp c cs v CLeaf =
    InsGrow0 c (insertTrie cmp cs v (MkTrie Nothing CLeaf))
insChild cmp c cs v (CNode bal k0 child l r) =
    insChildAt (cmp c k0) cmp c cs v bal k0 child l r

-- | Insert or update a child subtrie in a balanced child map.
insertChild ::
    forall k v.
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    v ->
    ChildMap k (Trie k v) ->
    ChildMap k (Trie k v)
insertChild cmp c cs v m = insChildTree (insChild cmp c cs v m)

-- | Continue 'deleteChild' after comparing edge label @c@ with node key @k0@.
deleteChildAt ::
    forall k v.
    Ordering ->
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    Bal ->
    k ->
    Trie k v ->
    ChildMap k (Trie k v) ->
    ChildMap k (Trie k v) ->
    ChildMap k (Trie k v)
deleteChildAt LT cmp c cs bal k0 child l r =
    CNode bal k0 child (deleteChild cmp c cs l) r
deleteChildAt EQ cmp _ cs bal k0 child l r =
    CNode bal k0 (deleteTrie cmp cs child) l r
deleteChildAt GT cmp c cs bal k0 child l r =
    CNode bal k0 child l (deleteChild cmp c cs r)

-- | Delete a key suffix from a balanced child map.
deleteChild ::
    forall k v.
    (k -> k -> Ordering) ->
    k ->
    [k] ->
    ChildMap k (Trie k v) ->
    ChildMap k (Trie k v)
deleteChild _ _ _ CLeaf = CLeaf
deleteChild cmp c cs (CNode bal k0 child l r) =
    deleteChildAt (cmp c k0) cmp c cs bal k0 child l r

-- | Split a list in half using a fast pointer for structural termination.
splitHalf :: forall a. [a] -> [a] -> ([a], [a])
splitHalf (_ : _ : fast) (x : slow) = case splitHalf fast slow of
    (l, r) -> (x : l, r)
splitHalf _ slow = ([], slow)

-- | Build a height-balanced 'ChildMap' from a list in ascending key order.
fromAscListChildMap :: forall k v. [(k, v)] -> ChildMap k v
fromAscListChildMap xs = case build xs xs of
    (_, t) -> t
  where
    build :: forall a. [a] -> [(k, v)] -> (Int, ChildMap k v)
    build _ [] = (0, CLeaf)
    build [] ((k0, v0) : _) = (1, CNode BalE k0 v0 CLeaf CLeaf)
    build (_ : fuel) ys = case splitHalf ys ys of
        (_, []) -> (0, CLeaf)
        (ls, (k0, v0) : rs) ->
            case build fuel ls of
                (hl, l) -> case build fuel rs of
                    (hr, r) ->
                        let bal
                                | hl > hr = BalL
                                | hr > hl = BalR
                                | otherwise = BalE
                            h = 1 + (if hl >= hr then hl else hr)
                         in (h, CNode bal k0 v0 l r)

-- | Compact a trie by pruning all empty child subtrees and rebalancing child maps.
pruneTrie :: Trie k v -> Trie k v
pruneTrie (MkTrie mv children) = MkTrie mv (fromAscListChildMap (collectPruned children []))
  where
    collectPruned :: ChildMap k (Trie k v) -> [(k, Trie k v)] -> [(k, Trie k v)]
    collectPruned CLeaf acc = acc
    collectPruned (CNode _ k0 child l r) acc =
        let accR = collectPruned r acc
            accMid = case pruneTrie child of
                MkTrie Nothing CLeaf -> accR
                child' -> (k0, child') : accR
         in collectPruned l accMid

-- | Map a function over a 'Maybe' value (certified for 'Data.Trie.Dependent.lookupTrieMap').
mapMaybeTrie :: (a -> b) -> Maybe a -> Maybe b
mapMaybeTrie _ Nothing = Nothing
mapMaybeTrie f (Just x) = Just (f x)

-- | Map a function over every child subtrie while preserving keys and tree shape.
mapChildren :: (a -> b) -> ChildMap k (Trie k a) -> ChildMap k (Trie k b)
mapChildren _ CLeaf = CLeaf
mapChildren f (CNode bal k0 child l r) =
    CNode bal k0 (mapTrie f child) (mapChildren f l) (mapChildren f r)

-- | Look up key sequence @ks@ in trie @t@.
lookupTrie :: forall k v. (k -> k -> Ordering) -> [k] -> Trie k v -> Maybe v
lookupTrie _ [] (MkTrie mv _) = mv
lookupTrie cmp (c : cs) (MkTrie _ children) =
    lookupChild cmp c cs children

-- | Insert or replace the value bound to key sequence @ks@.
insertTrie :: forall k v. (k -> k -> Ordering) -> [k] -> v -> Trie k v -> Trie k v
insertTrie _ [] v (MkTrie _ children) = MkTrie (Just v) children
insertTrie cmp (c : cs) v (MkTrie mv children) =
    MkTrie mv (insertChild cmp c cs v children)

-- | Delete key sequence @ks@ from trie @t@.
deleteTrie :: forall k v. (k -> k -> Ordering) -> [k] -> Trie k v -> Trie k v
deleteTrie _ [] (MkTrie _ children) = MkTrie Nothing children
deleteTrie cmp (c : cs) (MkTrie mv children) =
    MkTrie mv (deleteChild cmp c cs children)

-- | Apply a function to every stored value in a trie.
mapTrie :: (a -> b) -> Trie k a -> Trie k b
mapTrie f (MkTrie mv children) = MkTrie (mapMaybeTrie f mv) (mapChildren f children)

-- | Look up a single child edge for 'subTrie'.
findChildNode :: (k -> k -> Ordering) -> k -> ChildMap k (Trie k v) -> Maybe (Trie k v)
findChildNode _ _ CLeaf = Nothing
findChildNode cmp c (CNode _ k0 child l r) =
    case cmp c k0 of
        LT -> findChildNode cmp c l
        EQ -> Just child
        GT -> findChildNode cmp c r

-- | Return the subtrie rooted at prefix @prefix@, or 'emptyTrie' if absent.
subTrie :: (k -> k -> Ordering) -> [k] -> Trie k v -> Trie k v
subTrie _ [] t = t
subTrie cmp (c : cs) (MkTrie _ children) =
    case findChildNode cmp c children of
        Nothing -> emptyTrie
        Just child -> subTrie cmp cs child

-- | Count the total number of stored entries in a trie.
sizeTrie :: Trie k v -> Nat
sizeTrie trie = countTrie trie Zero
  where
    countTrie :: Trie k v -> Nat -> Nat
    countTrie (MkTrie mv children) rest = case mv of
        Nothing -> countChildren children rest
        Just _ -> Succ (countChildren children rest)

    countChildren :: ChildMap k (Trie k v) -> Nat -> Nat
    countChildren CLeaf rest = rest
    countChildren (CNode _ _ child l r) rest =
        countChildren l (countTrie child (countChildren r rest))

-- | Enumerate all @(key, value)@ pairs in ascending lexicographical key order.
toAscListTrie :: forall k v. Trie k v -> [([k], v)]
toAscListTrie t = goTrie [] t []
  where
    revAppend :: [k] -> [k] -> [k]
    revAppend [] acc = acc
    revAppend (x : xs) acc = revAppend xs (x : acc)

    goTrie :: [k] -> Trie k v -> [([k], v)] -> [([k], v)]
    goTrie revPrefix (MkTrie mv children) acc =
        let afterChildren = goChildren revPrefix children acc
         in case mv of
                Nothing -> afterChildren
                Just v -> (revAppend revPrefix [], v) : afterChildren

    goChildren :: [k] -> ChildMap k (Trie k v) -> [([k], v)] -> [([k], v)]
    goChildren _ CLeaf acc = acc
    goChildren revPrefix (CNode _ k0 child l r) acc =
        goChildren revPrefix l (goTrie (k0 : revPrefix) child (goChildren revPrefix r acc))

-- | Enumerate all entries whose keys start with @prefix@ in ascending order.
keysWithPrefixTrie :: (k -> k -> Ordering) -> [k] -> Trie k v -> [([k], v)]
keysWithPrefixTrie cmp prefix t =
    map (\(suffix, v) -> (prefix ++ suffix, v)) (toAscListTrie (subTrie cmp prefix t))

-- | Build a trie from a list of @(key, value)@ entries (later entries win on ties).
fromListTrie :: (k -> k -> Ordering) -> [([k], v)] -> Trie k v
fromListTrie cmp = go emptyTrie
  where
    go !acc [] = acc
    go !acc ((ks, v) : rest) = go (insertTrie cmp ks v acc) rest

-- | Looking up any key sequence in 'emptyTrie' returns 'Nothing'.
lookupTrieEmpty ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (ks :: [k]) ->
    lookupTrie cmp ks (MkTrie Nothing CLeaf :: Trie k v) :~: Nothing
lookupTrieEmpty _ [] = Refl
lookupTrieEmpty _ (_ : _) = Refl

-- | Proof witness linking an 'InsChild' outcome to its lookup result along the insertion path.
data InsSpec
    (cmp :: k %U -> k %U -> Ordering)
    (c :: k)
    (cs :: [k])
    (val :: v)
    (res :: InsChild k (Trie k v))
    where
    SpecSame ::
        forall {k} {v} {cmp :: k %U -> k %U -> Ordering} {c :: k} {cs :: [k]} {val :: v} {t :: ChildMap k (Trie k v)}.
        lookupChild cmp c cs t :~: Just val ->
        InsSpec cmp c cs val (InsSame t)
    SpecGrow0 ::
        forall {k} {v} {cmp :: k %U -> k %U -> Ordering} {c :: k} {cs :: [k]} {val :: v} {res :: InsChild k (Trie k v)}.
        foreach (k0 :: k) ->
        foreach (v0 :: Trie k v) ->
        (res ~ InsGrow0 k0 v0) =>
        cmp c k0 :~: EQ ->
        lookupTrie cmp cs v0 :~: Just val ->
        InsSpec cmp c cs val res
    SpecGrowL ::
        forall {k} {v} {cmp :: k %U -> k %U -> Ordering} {c :: k} {cs :: [k]} {val :: v} {res :: InsChild k (Trie k v)}.
        foreach (k0 :: k) ->
        foreach (v0 :: Trie k v) ->
        foreach (l :: ChildMap k (Trie k v)) ->
        foreach (r :: ChildMap k (Trie k v)) ->
        (res ~ InsGrowL k0 v0 l r) =>
        cmp c k0 :~: LT ->
        lookupChild cmp c cs l :~: Just val ->
        InsSpec cmp c cs val res
    SpecGrowR ::
        forall {k} {v} {cmp :: k %U -> k %U -> Ordering} {c :: k} {cs :: [k]} {val :: v} {res :: InsChild k (Trie k v)}.
        foreach (k0 :: k) ->
        foreach (v0 :: Trie k v) ->
        foreach (l :: ChildMap k (Trie k v)) ->
        foreach (r :: ChildMap k (Trie k v)) ->
        (res ~ InsGrowR k0 v0 l r) =>
        cmp c k0 :~: GT ->
        lookupChild cmp c cs r :~: Just val ->
        InsSpec cmp c cs val res

-- | Extract the lookup equality from an 'InsSpec' witness.
insSpecLookup ::
    forall {k} {v} {res :: InsChild k (Trie k v)}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (val :: v) ->
    InsSpec cmp c cs val res ->
    lookupChild cmp c cs (insChildTree res) :~: Just val
insSpecLookup _ _ _ _ (SpecSame eq) = eq
insSpecLookup _ _ _ _ (SpecGrow0 _ _ Refl eq) = eq
insSpecLookup _ _ _ _ (SpecGrowL _ _ _ _ Refl eq) = eq
insSpecLookup _ _ _ _ (SpecGrowR _ _ _ _ Refl eq) = eq

-- | Prove that 'rotLR' preserves lookup of the inserted key.
rotLRSpec ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (val :: v) ->
    foreach (k0 :: k) ->
    foreach (v0 :: Trie k v) ->
    foreach (kl :: k) ->
    foreach (vl :: Trie k v) ->
    foreach (ll :: ChildMap k (Trie k v)) ->
    foreach (lr :: ChildMap k (Trie k v)) ->
    foreach (r :: ChildMap k (Trie k v)) ->
    cmp c k0 :~: LT ->
    cmp c kl :~: GT ->
    lookupChild cmp c cs lr :~: Just val ->
    InsSpec cmp c cs val (rotLR k0 v0 kl vl ll lr r)
rotLRSpec cmp c _ _ _ _ _ _ _ lr _ eqK0 eqKl ihLr = case lr of
    CLeaf -> case ihLr of {}
    CNode balM km _ _ _ -> case balM of
        BalE -> case cmp c km of
            LT -> case eqKl of Refl -> SpecSame ihLr
            EQ -> SpecSame ihLr
            GT -> case eqK0 of Refl -> SpecSame ihLr
        BalL -> case cmp c km of
            LT -> case eqKl of Refl -> SpecSame ihLr
            EQ -> SpecSame ihLr
            GT -> case eqK0 of Refl -> SpecSame ihLr
        BalR -> case cmp c km of
            LT -> case eqKl of Refl -> SpecSame ihLr
            EQ -> SpecSame ihLr
            GT -> case eqK0 of Refl -> SpecSame ihLr

-- | Prove that 'balLeft' preserves the 'InsSpec' invariant.
balLeftSpec ::
    forall {k} {v} {resL :: InsChild k (Trie k v)}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (val :: v) ->
    foreach (bal :: Bal) ->
    foreach (k0 :: k) ->
    foreach (v0 :: Trie k v) ->
    foreach (r :: ChildMap k (Trie k v)) ->
    cmp c k0 :~: LT ->
    InsSpec cmp c cs val resL ->
    InsSpec cmp c cs val (balLeft bal k0 v0 resL r)
balLeftSpec cmp c cs val bal k0 v0 r eqK0 specL = case specL of
    SpecSame ih -> case eqK0 of
        Refl -> SpecSame ih
    SpecGrow0 kl vl eqKl ihVl -> case bal of
        BalR -> case eqK0 of Refl -> case eqKl of Refl -> SpecSame ihVl
        BalE -> case eqKl of Refl -> SpecGrowL k0 v0 (CNode BalE kl vl CLeaf CLeaf) r eqK0 ihVl
        BalL -> case eqK0 of Refl -> case eqKl of Refl -> SpecSame ihVl
    SpecGrowL kl vl ll lr eqKl ihLl -> case bal of
        BalR -> case eqK0 of Refl -> case eqKl of Refl -> SpecSame ihLl
        BalE -> case eqKl of Refl -> SpecGrowL k0 v0 (CNode BalL kl vl ll lr) r eqK0 ihLl
        BalL -> case eqKl of Refl -> SpecSame ihLl
    SpecGrowR kl vl ll lr eqKl ihLr -> case bal of
        BalR -> case eqK0 of Refl -> case eqKl of Refl -> SpecSame ihLr
        BalE -> case eqKl of Refl -> SpecGrowL k0 v0 (CNode BalR kl vl ll lr) r eqK0 ihLr
        BalL -> rotLRSpec cmp c cs val k0 v0 kl vl ll lr r eqK0 eqKl ihLr

-- | Prove that 'rotRL' preserves lookup of the inserted key.
rotRLSpec ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (val :: v) ->
    foreach (k0 :: k) ->
    foreach (v0 :: Trie k v) ->
    foreach (l :: ChildMap k (Trie k v)) ->
    foreach (kr :: k) ->
    foreach (vr :: Trie k v) ->
    foreach (rl :: ChildMap k (Trie k v)) ->
    foreach (rr :: ChildMap k (Trie k v)) ->
    cmp c k0 :~: GT ->
    cmp c kr :~: LT ->
    lookupChild cmp c cs rl :~: Just val ->
    InsSpec cmp c cs val (rotRL k0 v0 l kr vr rl rr)
rotRLSpec cmp c _ _ _ _ _ _ _ rl _ eqK0 eqKr ihRl = case rl of
    CLeaf -> case ihRl of {}
    CNode balM km _ _ _ -> case balM of
        BalE -> case cmp c km of
            LT -> case eqK0 of Refl -> SpecSame ihRl
            EQ -> SpecSame ihRl
            GT -> case eqKr of Refl -> SpecSame ihRl
        BalL -> case cmp c km of
            LT -> case eqK0 of Refl -> SpecSame ihRl
            EQ -> SpecSame ihRl
            GT -> case eqKr of Refl -> SpecSame ihRl
        BalR -> case cmp c km of
            LT -> case eqK0 of Refl -> SpecSame ihRl
            EQ -> SpecSame ihRl
            GT -> case eqKr of Refl -> SpecSame ihRl

-- | Prove that 'balRight' preserves the 'InsSpec' invariant.
balRightSpec ::
    forall {k} {v} {resR :: InsChild k (Trie k v)}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (val :: v) ->
    foreach (bal :: Bal) ->
    foreach (k0 :: k) ->
    foreach (v0 :: Trie k v) ->
    foreach (l :: ChildMap k (Trie k v)) ->
    cmp c k0 :~: GT ->
    InsSpec cmp c cs val resR ->
    InsSpec cmp c cs val (balRight bal k0 v0 l resR)
balRightSpec cmp c cs val bal k0 v0 l eqK0 specR = case specR of
    SpecSame ih -> case eqK0 of
        Refl -> SpecSame ih
    SpecGrow0 kr vr eqKr ihVr -> case bal of
        BalL -> case eqK0 of Refl -> case eqKr of Refl -> SpecSame ihVr
        BalE -> case eqKr of Refl -> SpecGrowR k0 v0 l (CNode BalE kr vr CLeaf CLeaf) eqK0 ihVr
        BalR -> case eqK0 of Refl -> case eqKr of Refl -> SpecSame ihVr
    SpecGrowR kr vr rl rr eqKr ihRr -> case bal of
        BalL -> case eqK0 of Refl -> case eqKr of Refl -> SpecSame ihRr
        BalE -> case eqKr of Refl -> SpecGrowR k0 v0 l (CNode BalR kr vr rl rr) eqK0 ihRr
        BalR -> case eqKr of Refl -> SpecSame ihRr
    SpecGrowL kr vr rl rr eqKr ihRl -> case bal of
        BalL -> case eqK0 of Refl -> case eqKr of Refl -> SpecSame ihRl
        BalE -> case eqKr of Refl -> SpecGrowR k0 v0 l (CNode BalL kr vr rl rr) eqK0 ihRl
        BalR -> rotRLSpec cmp c cs val k0 v0 l kr vr rl rr eqK0 eqKr ihRl

-- | Prove that 'insChild' satisfies 'InsSpec' for any balanced child map.
lookupInsChildSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (val :: v) ->
    foreach (children :: ChildMap k (Trie k v)) ->
    InsSpec cmp c cs val (insChild cmp c cs val children)
lookupInsChildSame cmp to@(MkIsTotalOrder cmpRefl _ _ _) c cs val children = case children of
    CLeaf ->
        SpecGrow0
            c
            (insertTrie cmp cs val (MkTrie Nothing CLeaf))
            (cmpRefl c)
            (lookupTrieInsertSame cmp to cs val (MkTrie Nothing CLeaf))
    CNode bal k0 child l r -> case cmp c k0 of
        LT ->
            balLeftSpec
                cmp
                c
                cs
                val
                bal
                k0
                child
                r
                Refl
                (lookupInsChildSame cmp to c cs val l)
        EQ ->
            SpecSame (lookupTrieInsertSame cmp to cs val child)
        GT ->
            balRightSpec
                cmp
                c
                cs
                val
                bal
                k0
                child
                l
                Refl
                (lookupInsChildSame cmp to c cs val r)

-- | Looking up a key after inserting into a balanced child map finds the updated child.
lookupInsertChildSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (val :: v) ->
    foreach (children :: ChildMap k (Trie k v)) ->
    lookupChild cmp c cs (insertChild cmp c cs val children) :~: Just val
lookupInsertChildSame cmp to c cs val children =
    insSpecLookup cmp c cs val (lookupInsChildSame cmp to c cs val children)

-- | Looking up the exact key sequence just inserted returns @Just val@.
lookupTrieInsertSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (ks :: [k]) ->
    foreach (val :: v) ->
    foreach (t :: Trie k v) ->
    lookupTrie cmp ks (insertTrie cmp ks val t) :~: Just val
lookupTrieInsertSame _ _ [] _ (MkTrie _ _) = Refl
lookupTrieInsertSame cmp to (c : cs) val (MkTrie _ children) =
    lookupInsertChildSame cmp to c cs val children

-- | Looking up a key after deleting from a balanced child map returns 'Nothing'.
lookupDeleteChildSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (children :: ChildMap k (Trie k v)) ->
    lookupChild cmp c cs (deleteChild cmp c cs children) :~: Nothing
lookupDeleteChildSame cmp to c cs children = case children of
    CLeaf -> Refl
    CNode _ k0 child l r ->
        case cmp c k0 of
            LT -> lookupDeleteChildSame cmp to c cs l
            EQ -> lookupTrieDeleteSame cmp to cs child
            GT -> lookupDeleteChildSame cmp to c cs r

-- | Looking up a key immediately after deleting it returns 'Nothing'.
lookupTrieDeleteSame ::
    forall {k} {v}.
    foreach (cmp :: k -> k -> Ordering) ->
    IsTotalOrder cmp ->
    foreach (ks :: [k]) ->
    foreach (t :: Trie k v) ->
    lookupTrie cmp ks (deleteTrie cmp ks t) :~: Nothing
lookupTrieDeleteSame _ _ [] (MkTrie _ _) = Refl
lookupTrieDeleteSame cmp to (c : cs) (MkTrie _ children) =
    lookupDeleteChildSame cmp to c cs children

-- | Looking up a key in a mapped child map commutes with 'mapMaybeTrie'.
lookupMapChild ::
    forall {k} {a} {b}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (f :: a -> b) ->
    foreach (c :: k) ->
    foreach (cs :: [k]) ->
    foreach (children :: ChildMap k (Trie k a)) ->
    lookupChild cmp c cs (mapChildren f children)
        :~: mapMaybeTrie f (lookupChild cmp c cs children)
lookupMapChild cmp f c cs children = case children of
    CLeaf -> Refl
    CNode _ k0 child l r ->
        case cmp c k0 of
            LT -> lookupMapChild cmp f c cs l
            EQ -> lookupTrieMap cmp f cs child
            GT -> lookupMapChild cmp f c cs r

-- | Lookup commutes with 'mapTrie' across all key sequences.
lookupTrieMap ::
    forall {k} {a} {b}.
    foreach (cmp :: k -> k -> Ordering) ->
    foreach (f :: a -> b) ->
    foreach (ks :: [k]) ->
    foreach (t :: Trie k a) ->
    lookupTrie cmp ks (mapTrie f t) :~: mapMaybeTrie f (lookupTrie cmp ks t)
lookupTrieMap _ _ [] (MkTrie _ _) = Refl
lookupTrieMap cmp f (c : cs) (MkTrie _ children) =
    lookupMapChild cmp f c cs children
