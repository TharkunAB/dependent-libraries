{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Certified rose trees ('Tree'), universal and existential tree predicates
('AllTree', 'AnyTree'), and verified size and functor laws.
-}
module Data.Tree.Dependent (
    -- * Rose tree type and certified operations
    Tree (..),
    rootLabel (..),
    subForest (..),
    sizeTree (..),
    sizeForest (..),
    flattenTree (..),
    flattenForest (..),
    mapTree (..),
    mapForest (..),

    -- * Universal and existential tree predicates
    AllTree (..),
    AllForest (..),
    AnyTree (..),
    AnyForest (..),
    mapAllTree,
    mapAllForest,
    mapAnyTree,
    mapAnyForest,
    decAllTree,
    decAllForest,
    decAnyTree,
    decAnyForest,

    -- * Verified size and functor laws
    sizeFlattenTree,
    sizeFlattenForest,
    mapTreeId,
    mapForestId,
    mapTreeCompose,
    mapForestCompose,
    sizeMapTree,
    sizeMapForest,
) where

import Data.Decision (Dec (..), DecPred)
import Data.Function.Dependent ((.))
import Data.Kind (Type)
import Data.List.Dependent (size (..))
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (congSucc, plusAssoc, plusZero)
import Data.Type.Equality.Dependent (cong2, sym, trans, (:~:) (Refl))
import Prelude (Eq, Show, id (..))

-- | Non-empty multi-way (rose) tree.
data Tree a = Node a [Tree a]
    deriving (Eq, Show)

-- | Return the root label of a rose tree.
rootLabel :: forall a. Tree a -> a
rootLabel (Node x _) = x

-- | Return the immediate child forest of a rose tree.
subForest :: forall a. Tree a -> [Tree a]
subForest (Node _ ts) = ts

-- | Count the nodes of a rose tree.
sizeTree :: forall a. Tree a -> Nat
sizeTree (Node _ ts) = Succ (sizeForest ts)

-- | Count the total nodes of a forest of rose trees.
sizeForest :: forall a. [Tree a] -> Nat
sizeForest [] = Zero
sizeForest (t : ts) = plus (sizeTree t) (sizeForest ts)

-- | Prepend all labels of a rose tree in pre-order onto @rest@.
flattenTreeOnto :: forall a. Tree a -> [a] -> [a]
flattenTreeOnto (Node x ts) rest = x : flattenForestOnto ts rest

-- | Prepend all labels of a forest in pre-order onto @rest@.
flattenForestOnto :: forall a. [Tree a] -> [a] -> [a]
flattenForestOnto [] rest = rest
flattenForestOnto (t : ts) rest = flattenTreeOnto t (flattenForestOnto ts rest)

-- | List all labels of a rose tree in pre-order in linear time.
flattenTree :: forall a. Tree a -> [a]
flattenTree t = flattenTreeOnto t []

-- | List all labels of a forest in pre-order in linear time.
flattenForest :: forall a. [Tree a] -> [a]
flattenForest ts = flattenForestOnto ts []

-- | Map a function over every label in a rose tree.
mapTree :: forall a b. (a -> b) -> Tree a -> Tree b
mapTree f (Node x ts) = Node (f x) (mapForest f ts)

-- | Map a function over every label in a forest.
mapForest :: forall a b. (a -> b) -> [Tree a] -> [Tree b]
mapForest _ [] = []
mapForest f (t : ts) = mapTree f t : mapForest f ts

-- | Proof that predicate @p@ holds for every label in a rose tree.
data AllTree (p :: a -> Type) (t :: Tree a) where
    AllNode ::
        forall {a} {p :: a -> Type} {x :: a} {ts :: [Tree a]}.
        p x ->
        AllForest p ts ->
        AllTree p ('Node x ts)

-- | Proof that predicate @p@ holds for every label in a forest.
data AllForest (p :: a -> Type) (ts :: [Tree a]) where
    AllForestNil :: AllForest p '[]
    AllForestCons ::
        forall {a} {p :: a -> Type} {t :: Tree a} {ts :: [Tree a]}.
        AllTree p t ->
        AllForest p ts ->
        AllForest p (t : ts)

-- | Proof that predicate @p@ holds for at least one label in a rose tree.
data AnyTree (p :: a -> Type) (t :: Tree a) where
    AnyRoot ::
        forall {a} {p :: a -> Type} {x :: a} {ts :: [Tree a]}.
        p x ->
        AnyTree p ('Node x ts)
    AnyChild ::
        forall {a} {p :: a -> Type} {x :: a} {ts :: [Tree a]}.
        AnyForest p ts ->
        AnyTree p ('Node x ts)

-- | Proof that predicate @p@ holds for at least one label in a forest.
data AnyForest (p :: a -> Type) (ts :: [Tree a]) where
    AnyForestHere ::
        forall {a} {p :: a -> Type} {t :: Tree a} {ts :: [Tree a]}.
        AnyTree p t ->
        AnyForest p (t : ts)
    AnyForestThere ::
        forall {a} {p :: a -> Type} {t :: Tree a} {ts :: [Tree a]}.
        AnyForest p ts ->
        AnyForest p (t : ts)

-- | Map a pointwise implication over an 'AllTree' witness.
mapAllTree ::
    forall {a} {p :: a -> Type} {q :: a -> Type} {t :: Tree a}.
    (forall {x :: a}. p x -> q x) ->
    AllTree p t ->
    AllTree q t
mapAllTree f (AllNode px pts) = AllNode (f px) (mapAllForest f pts)

-- | Map a pointwise implication over an 'AllForest' witness.
mapAllForest ::
    forall {a} {p :: a -> Type} {q :: a -> Type} {ts :: [Tree a]}.
    (forall {x :: a}. p x -> q x) ->
    AllForest p ts ->
    AllForest q ts
mapAllForest _ AllForestNil = AllForestNil
mapAllForest f (AllForestCons pt pts) = AllForestCons (mapAllTree f pt) (mapAllForest f pts)

-- | Map a pointwise implication over an 'AnyTree' witness.
mapAnyTree ::
    forall {a} {p :: a -> Type} {q :: a -> Type} {t :: Tree a}.
    (forall {x :: a}. p x -> q x) ->
    AnyTree p t ->
    AnyTree q t
mapAnyTree f (AnyRoot px) = AnyRoot (f px)
mapAnyTree f (AnyChild pts) = AnyChild (mapAnyForest f pts)

-- | Map a pointwise implication over an 'AnyForest' witness.
mapAnyForest ::
    forall {a} {p :: a -> Type} {q :: a -> Type} {ts :: [Tree a]}.
    (forall {x :: a}. p x -> q x) ->
    AnyForest p ts ->
    AnyForest q ts
mapAnyForest f (AnyForestHere pt) = AnyForestHere (mapAnyTree f pt)
mapAnyForest f (AnyForestThere pts) = AnyForestThere (mapAnyForest f pts)

-- | Decide whether a decidable predicate holds for every label in a rose tree.
decAllTree ::
    forall {a} {p :: a -> Type}.
    DecPred p ->
    foreach (t :: Tree a) ->
    Dec (AllTree p t)
decAllTree decP (Node x ts) = case decP x of
    No notX -> No (\case AllNode px _ -> notX px)
    Yes px -> case decAllForest decP ts of
        No notTs -> No (\case AllNode _ pts -> notTs pts)
        Yes pts -> Yes (AllNode px pts)

-- | Decide whether a decidable predicate holds for every label in a forest.
decAllForest ::
    forall {a} {p :: a -> Type}.
    DecPred p ->
    foreach (ts :: [Tree a]) ->
    Dec (AllForest p ts)
decAllForest _ [] = Yes AllForestNil
decAllForest decP (t : ts) = case decAllTree decP t of
    No notT -> No (\case AllForestCons pt _ -> notT pt)
    Yes pt -> case decAllForest decP ts of
        No notTs -> No (\case AllForestCons _ pts -> notTs pts)
        Yes pts -> Yes (AllForestCons pt pts)

-- | Decide whether a decidable predicate holds for some label in a rose tree.
decAnyTree ::
    forall {a} {p :: a -> Type}.
    DecPred p ->
    foreach (t :: Tree a) ->
    Dec (AnyTree p t)
decAnyTree decP (Node x ts) = case decP x of
    Yes px -> Yes (AnyRoot px)
    No notX -> case decAnyForest decP ts of
        Yes pts -> Yes (AnyChild pts)
        No notTs ->
            No
                ( \case
                    AnyRoot px -> notX px
                    AnyChild pts -> notTs pts
                )

-- | Decide whether a decidable predicate holds for some label in a forest.
decAnyForest ::
    forall {a} {p :: a -> Type}.
    DecPred p ->
    foreach (ts :: [Tree a]) ->
    Dec (AnyForest p ts)
decAnyForest _ [] = No (\case {})
decAnyForest decP (t : ts) = case decAnyTree decP t of
    Yes pt -> Yes (AnyForestHere pt)
    No notT -> case decAnyForest decP ts of
        Yes pts -> Yes (AnyForestThere pts)
        No notTs ->
            No
                ( \case
                    AnyForestHere pt -> notT pt
                    AnyForestThere pts -> notTs pts
                )

-- | Accumulator helper: prepending a flattened tree adds 'sizeTree' elements.
sizeFlattenTreeOnto ::
    forall a.
    foreach (t :: Tree a) ->
    foreach (rest :: [a]) ->
    size (flattenTreeOnto t rest) :~: plus (sizeTree t) (size rest)
sizeFlattenTreeOnto (Node _ ts) rest = congSucc (sizeFlattenForestOnto ts rest)

-- | Accumulator helper: prepending a flattened forest adds 'sizeForest' elements.
sizeFlattenForestOnto ::
    forall a.
    foreach (ts :: [Tree a]) ->
    foreach (rest :: [a]) ->
    size (flattenForestOnto ts rest) :~: plus (sizeForest ts) (size rest)
sizeFlattenForestOnto [] _ = Refl
sizeFlattenForestOnto (t : ts) rest =
    case sizeFlattenTreeOnto t (flattenForestOnto ts rest) of
        Refl -> case sizeFlattenForestOnto ts rest of
            Refl -> sym (plusAssoc (sizeTree t) (sizeForest ts) (size rest))

-- | Flattening a rose tree preserves its node count.
sizeFlattenTree :: forall a. foreach (t :: Tree a) -> size (flattenTree t) :~: sizeTree t
sizeFlattenTree t = trans (sizeFlattenTreeOnto t []) (plusZero (sizeTree t))

-- | Flattening a forest preserves its total node count.
sizeFlattenForest :: forall a. foreach (ts :: [Tree a]) -> size (flattenForest ts) :~: sizeForest ts
sizeFlattenForest ts = trans (sizeFlattenForestOnto ts []) (plusZero (sizeForest ts))

-- | Mapping 'id' over a rose tree returns the same tree.
mapTreeId :: forall a. foreach (t :: Tree a) -> mapTree id t :~: t
mapTreeId (Node _ ts) = cong2 Node Refl (mapForestId ts)

-- | Mapping 'id' over a forest returns the same forest.
mapForestId :: forall a. foreach (ts :: [Tree a]) -> mapForest id ts :~: ts
mapForestId [] = Refl
mapForestId (t : ts) = cong2 (:) (mapTreeId t) (mapForestId ts)

-- | Mapping a composed function over a rose tree agrees with sequential 'mapTree'.
mapTreeCompose ::
    forall a b c.
    foreach (g :: b -> c) ->
    foreach (f :: a -> b) ->
    foreach (t :: Tree a) ->
    mapTree (g . f) t :~: mapTree g (mapTree f t)
mapTreeCompose g f (Node _ ts) = case mapForestCompose g f ts of
    Refl -> Refl

-- | Mapping a composed function over a forest agrees with sequential 'mapForest'.
mapForestCompose ::
    forall a b c.
    foreach (g :: b -> c) ->
    foreach (f :: a -> b) ->
    foreach (ts :: [Tree a]) ->
    mapForest (g . f) ts :~: mapForest g (mapForest f ts)
mapForestCompose _ _ [] = Refl
mapForestCompose g f (t : ts) = case mapTreeCompose g f t of
    Refl -> case mapForestCompose g f ts of
        Refl -> Refl

-- | Mapping over a rose tree preserves its node count.
sizeMapTree ::
    forall a b.
    foreach (f :: a -> b) ->
    foreach (t :: Tree a) ->
    sizeTree (mapTree f t) :~: sizeTree t
sizeMapTree f (Node _ ts) = congSucc (sizeMapForest f ts)

-- | Mapping over a forest preserves its total node count.
sizeMapForest ::
    forall a b.
    foreach (f :: a -> b) ->
    foreach (ts :: [Tree a]) ->
    sizeForest (mapForest f ts) :~: sizeForest ts
sizeMapForest _ [] = Refl
sizeMapForest f (t : ts) = cong2 plus (sizeMapTree f t) (sizeMapForest f ts)
