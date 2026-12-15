{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

{- | Proof-carrying Dependent Haskell tree-and-vector pipeline.

This module defines depth-indexed complete binary trees ('BTree') and
length-indexed vectors ('Vec'), proves Peano arithmetic laws ('plusZeroR',
'plusSuccR', 'plusComm', 'plusAssoc'), and uses those proofs in a
length-preserving vector reversal ('revVec') applied to flattened trees
('flattenTree').

Every type index and equality proof is checked by Dependent GHC and an
independent kernel checker with zero assumptions, then erased completely
before combinator lowering and GPU Interaction Net execution.
-}
module VerifiedTreeVec (
    Nat (..),
    Bit2 (..),
    Vec (..),
    BTree (..),
    plus,
    pow2,
    notB,
    xorB,
    andB,
    bit2Left,
    bit2Right,
    bit2Parity,
    plusZeroR,
    plusSuccR,
    plusComm,
    plusAssoc,
    appendV,
    revAccV,
    revVec,
    buildTree,
    mirrorTree,
    zipWithTree,
    flattenTree,
    countTrueV,
    countTrueTree,
    leafCount,
    verifiedPipeline,
    verifiedTreePipeline,
    verifiedDepth4,
    verifiedTreeCount6,
    verifiedTreeCount8,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (..))

-- | Peano natural numbers.
data Nat = Z | S Nat

-- | Two-bit state for deterministic asymmetric tree generation.
data Bit2 = B2 Bool Bool

-- | Length-indexed vectors.
data Vec (a :: Type) (n :: Nat) where
    VNil :: Vec a Z
    VCons :: a -> Vec a n -> Vec a (S n)

-- | Depth-indexed complete binary trees holding @2^d@ leaves.
data BTree (a :: Type) (d :: Nat) where
    Leaf :: a -> BTree a Z
    Node :: BTree a d -> BTree a d -> BTree a (S d)

-- | Addition on Peano natural numbers.
plus :: Nat -> Nat -> Nat
plus Z m = m
plus (S n) m = S (plus n m)

-- | Power of two on Peano natural numbers.
pow2 :: Nat -> Nat
pow2 Z = S Z
pow2 (S d) = plus (pow2 d) (pow2 d)

-- | Boolean negation.
notB :: Bool -> Bool
notB False = True
notB True = False

-- | Boolean exclusive-or.
xorB :: Bool -> Bool -> Bool
xorB False y = y
xorB True y = notB y

-- | Boolean conjunction.
andB :: Bool -> Bool -> Bool
andB False _ = False
andB True y = y

-- | Asymmetric left child state transition.
bit2Left :: Bit2 -> Bit2
bit2Left (B2 a b) = B2 b (xorB a b)

-- | Asymmetric right child state transition.
bit2Right :: Bit2 -> Bit2
bit2Right (B2 a b) = B2 (notB a) (xorB a (notB b))

-- | Extract a boolean leaf value from a 2-bit state.
bit2Parity :: Bit2 -> Bool
bit2Parity (B2 a b) = xorB a (andB a b)

-- | Right identity of 'plus'.
plusZeroR :: foreach (n :: Nat) -> plus n Z :~: n
plusZeroR Z = Refl
plusZeroR (S m) = case plusZeroR m of
    Refl -> Refl

-- | Right successor law of 'plus'.
plusSuccR :: foreach (n :: Nat) -> foreach (m :: Nat) -> plus n (S m) :~: S (plus n m)
plusSuccR Z _ = Refl
plusSuccR (S k) m = case plusSuccR k m of
    Refl -> Refl

-- | Commutativity of 'plus'.
plusComm :: foreach (n :: Nat) -> foreach (m :: Nat) -> plus n m :~: plus m n
plusComm Z m = case plusZeroR m of
    Refl -> Refl
plusComm (S k) m = case plusComm k m of
    Refl -> case plusSuccR m k of
        Refl -> Refl

-- | Associativity of 'plus'.
plusAssoc ::
    foreach (a :: Nat) ->
    foreach (b :: Nat) ->
    foreach (c :: Nat) ->
    plus (plus a b) c :~: plus a (plus b c)
plusAssoc Z _ _ = Refl
plusAssoc (S k) b c = case plusAssoc k b c of
    Refl -> Refl

-- | Concatenate two length-indexed vectors.
appendV :: Vec a n -> Vec a m -> Vec a (plus n m)
appendV VNil ys = ys
appendV (VCons x xs) ys = VCons x (appendV xs ys)

-- | Tail-recursive vector reversal using 'plusSuccR' at every step.
revAccV :: forall a. foreach (n :: Nat) -> foreach (m :: Nat) -> Vec a n -> Vec a m -> Vec a (plus n m)
revAccV Z _ VNil acc = acc
revAccV (S k) m (VCons x xs) acc = case plusSuccR k m of
    Refl -> revAccV k (S m) xs (VCons x acc)

-- | Reverse a length-indexed vector with statically preserved length.
revVec :: forall a. foreach (n :: Nat) -> Vec a n -> Vec a n
revVec n xs = case plusZeroR n of
    Refl -> revAccV n Z xs VNil

-- | Build a deterministic asymmetric complete binary tree of depth @d@.
buildTree :: foreach (d :: Nat) -> Bit2 -> BTree Bool d
buildTree Z st = Leaf (bit2Parity st)
buildTree (S k) st = Node (buildTree k (bit2Left st)) (buildTree k (bit2Right st))

-- | Mirror a complete binary tree while preserving its depth index.
mirrorTree :: forall a (d :: Nat). BTree a d -> BTree a d
mirrorTree (Leaf x) = Leaf x
mirrorTree (Node l r) = Node (mirrorTree r) (mirrorTree l)

-- | Pointwise zip of two complete binary trees of matching depth.
zipWithTree :: forall a b c (d :: Nat). (a -> b -> c) -> BTree a d -> BTree b d -> BTree c d
zipWithTree f (Leaf x) (Leaf y) = Leaf (f x y)
zipWithTree f (Node l1 r1) (Node l2 r2) = Node (zipWithTree f l1 l2) (zipWithTree f r1 r2)

-- | Flatten a depth-@d@ binary tree into a vector of exact length @pow2 d@.
flattenTree :: forall a (d :: Nat). BTree a d -> Vec a (pow2 d)
flattenTree (Leaf x) = VCons x VNil
flattenTree (Node l r) = appendV (flattenTree l) (flattenTree r)

-- | Count 'True' entries in a length-indexed boolean vector.
countTrueV :: forall (n :: Nat). Vec Bool n -> Nat
countTrueV VNil = Z
countTrueV (VCons False xs) = countTrueV xs
countTrueV (VCons True xs) = S (countTrueV xs)

-- | Count 'True' leaves in a depth-indexed boolean binary tree.
countTrueTree :: forall (d :: Nat). BTree Bool d -> Nat
countTrueTree (Leaf False) = Z
countTrueTree (Leaf True) = S Z
countTrueTree (Node l r) = plus (countTrueTree l) (countTrueTree r)

-- | Count total leaves in a depth-indexed binary tree.
leafCount :: forall a (d :: Nat). BTree a d -> Nat
leafCount (Leaf _) = S Z
leafCount (Node l r) = plus (leafCount l) (leafCount r)

-- | Build, mirror, XOR-zip, flatten, proof-checked reverse, and count a depth-@d@ tree.
verifiedPipeline :: foreach (d :: Nat) -> Bit2 -> Nat
verifiedPipeline d st =
    let t = buildTree d st
        m = mirrorTree t
        z = zipWithTree xorB t m
        flat = flattenTree z
        rev = revVec (pow2 d) flat
     in countTrueV rev

-- | Build, mirror, XOR-zip, and count a depth-@d@ tree directly.
verifiedTreePipeline :: foreach (d :: Nat) -> Bit2 -> Nat
verifiedTreePipeline d st =
    let t = buildTree d st
        m = mirrorTree t
        z = zipWithTree xorB t m
     in countTrueTree z

-- | Depth-4 pipeline (16 leaves, mirror + XOR-zip + flatten + proof-checked reverse + count).
verifiedDepth4 :: Nat
verifiedDepth4 = verifiedPipeline (S (S (S (S Z)))) (B2 True False)

-- | Depth-6 tree pipeline (64 leaves, mirror + XOR-zip + tree count).
verifiedTreeCount6 :: Nat
verifiedTreeCount6 = verifiedTreePipeline (S (S (S (S (S (S Z)))))) (B2 True False)

-- | Depth-8 tree pipeline (256 leaves, mirror + XOR-zip + tree count).
verifiedTreeCount8 :: Nat
verifiedTreeCount8 = verifiedTreePipeline (S (S (S (S (S (S (S (S Z)))))))) (B2 True False)
