{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Verified sparse binary radix sets ('NatSet', 'PosSet') with O(log k)
membership, insertion, and deletion, and O(k) union, intersection, and
difference, together with full propositional set-algebra laws.
-}
module Data.NatSet.Dependent (
    -- * Sparse binary radix set
    PosSet (..),
    NatSet (..),
    emptyNatSet (..),
    memberPos (..),
    insertPosSet (..),
    deletePosSet (..),
    unionPosSet (..),
    interPosSet (..),
    diffPosSet (..),
    sizePosSet (..),
    memberBin (..),
    insertBinSet (..),
    deleteBinSet (..),
    unionNatSet (..),
    interNatSet (..),
    diffNatSet (..),
    sizeNatSet (..),
    memberNatSet,
    insertNatSet,
    deleteNatSet,
    fromListNatSet,

    -- * Verified set-algebra specification laws
    memberPosEmpty,
    memberPosPSNode,
    memberPosInsertSame,
    memberPosInsertOther,
    memberPosDeleteSame,
    memberPosDeleteOther,
    memberPosUnion,
    memberPosInter,
    memberPosDiff,
    memberBinEmpty,
    memberBinInsertSame,
    memberBinInsertOther,
    memberBinDeleteSame,
    memberBinDeleteOther,
    memberBinUnion,
    memberBinInter,
    memberBinDiff,
) where

import Data.Bool.Dependent (Bool (..), not (..), (&&) (..), (||) (..))
import Data.Decision (Not, absurd)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.NatMap.Dependent (BinNat (..), Pos (..), natToBin (..))
import Data.Type.Equality.Dependent (cong, sym, trans, (:~:) (Refl))
import Prelude (Eq, Show)

{- | Sparse binary radix trie keyed by 'Pos'. Each internal node stores a
membership bit for 'POne' and subtrees for 'PX0' (even) and 'PX1' (odd).
-}
data PosSet
    = PSEmpty
    | PSNode Bool PosSet PosSet
    deriving (Eq, Show)

-- | Pruning smart constructor: collapses empty leaves back to 'PSEmpty'.
psNode :: Bool -> PosSet -> PosSet -> PosSet
psNode False PSEmpty PSEmpty = PSEmpty
psNode b l r = PSNode b l r

-- | Test membership of a positive binary key in a 'PosSet'.
memberPos :: Pos -> PosSet -> Bool
memberPos _ PSEmpty = False
memberPos POne (PSNode b _ _) = b
memberPos (PX0 p) (PSNode _ l _) = memberPos p l
memberPos (PX1 p) (PSNode _ _ r) = memberPos p r

-- | Insert a positive binary key into a 'PosSet'.
insertPosSet :: Pos -> PosSet -> PosSet
insertPosSet POne PSEmpty = PSNode True PSEmpty PSEmpty
insertPosSet (PX0 p) PSEmpty = PSNode False (insertPosSet p PSEmpty) PSEmpty
insertPosSet (PX1 p) PSEmpty = PSNode False PSEmpty (insertPosSet p PSEmpty)
insertPosSet POne (PSNode _ l r) = PSNode True l r
insertPosSet (PX0 p) (PSNode b l r) = PSNode b (insertPosSet p l) r
insertPosSet (PX1 p) (PSNode b l r) = PSNode b l (insertPosSet p r)

-- | Delete a positive binary key from a 'PosSet', pruning empty branches.
deletePosSet :: Pos -> PosSet -> PosSet
deletePosSet _ PSEmpty = PSEmpty
deletePosSet POne (PSNode _ l r) = psNode False l r
deletePosSet (PX0 p) (PSNode b l r) = psNode b (deletePosSet p l) r
deletePosSet (PX1 p) (PSNode b l r) = psNode b l (deletePosSet p r)

-- | Pointwise union of two 'PosSet's.
unionPosSet :: PosSet -> PosSet -> PosSet
unionPosSet PSEmpty s2 = s2
unionPosSet s1 PSEmpty = s1
unionPosSet (PSNode b1 l1 r1) (PSNode b2 l2 r2) =
    PSNode (b1 || b2) (unionPosSet l1 l2) (unionPosSet r1 r2)

-- | Pointwise intersection of two 'PosSet's, pruning empty branches.
interPosSet :: PosSet -> PosSet -> PosSet
interPosSet PSEmpty _ = PSEmpty
interPosSet _ PSEmpty = PSEmpty
interPosSet (PSNode b1 l1 r1) (PSNode b2 l2 r2) =
    psNode (b1 && b2) (interPosSet l1 l2) (interPosSet r1 r2)

-- | Pointwise set difference of two 'PosSet's, pruning empty branches.
diffPosSet :: PosSet -> PosSet -> PosSet
diffPosSet PSEmpty _ = PSEmpty
diffPosSet s1 PSEmpty = s1
diffPosSet (PSNode b1 l1 r1) (PSNode b2 l2 r2) =
    psNode (b1 && not b2) (diffPosSet l1 l2) (diffPosSet r1 r2)

-- | Count the elements stored in a 'PosSet'.
sizePosSet :: PosSet -> Nat
sizePosSet PSEmpty = Zero
sizePosSet (PSNode False l r) = plus (sizePosSet l) (sizePosSet r)
sizePosSet (PSNode True l r) = Succ (plus (sizePosSet l) (sizePosSet r))

-- | Sparse binary radix set keyed by 'BinNat' (zero slot plus positive radix trie).
data NatSet = MkNatSet Bool PosSet
    deriving (Eq, Show)

-- | The empty 'NatSet'.
emptyNatSet :: NatSet
emptyNatSet = MkNatSet False PSEmpty

-- | Test membership of a 'BinNat' key in a 'NatSet'.
memberBin :: BinNat -> NatSet -> Bool
memberBin BZero (MkNatSet z _) = z
memberBin (BPos p) (MkNatSet _ ps) = memberPos p ps

-- | Insert a 'BinNat' key into a 'NatSet'.
insertBinSet :: BinNat -> NatSet -> NatSet
insertBinSet BZero (MkNatSet _ ps) = MkNatSet True ps
insertBinSet (BPos p) (MkNatSet z ps) = MkNatSet z (insertPosSet p ps)

-- | Delete a 'BinNat' key from a 'NatSet'.
deleteBinSet :: BinNat -> NatSet -> NatSet
deleteBinSet BZero (MkNatSet _ ps) = MkNatSet False ps
deleteBinSet (BPos p) (MkNatSet z ps) = MkNatSet z (deletePosSet p ps)

-- | Union of two 'NatSet's.
unionNatSet :: NatSet -> NatSet -> NatSet
unionNatSet (MkNatSet z1 ps1) (MkNatSet z2 ps2) =
    MkNatSet (z1 || z2) (unionPosSet ps1 ps2)

-- | Intersection of two 'NatSet's.
interNatSet :: NatSet -> NatSet -> NatSet
interNatSet (MkNatSet z1 ps1) (MkNatSet z2 ps2) =
    MkNatSet (z1 && z2) (interPosSet ps1 ps2)

-- | Difference of two 'NatSet's.
diffNatSet :: NatSet -> NatSet -> NatSet
diffNatSet (MkNatSet z1 ps1) (MkNatSet z2 ps2) =
    MkNatSet (z1 && not z2) (diffPosSet ps1 ps2)

-- | Count the elements stored in a 'NatSet'.
sizeNatSet :: NatSet -> Nat
sizeNatSet (MkNatSet False ps) = sizePosSet ps
sizeNatSet (MkNatSet True ps) = Succ (sizePosSet ps)

-- | Test membership of a Peano 'Nat' in a 'NatSet'.
memberNatSet :: Nat -> NatSet -> Bool
memberNatSet n s = memberBin (natToBin n) s

-- | Insert a Peano 'Nat' into a 'NatSet'.
insertNatSet :: Nat -> NatSet -> NatSet
insertNatSet n s = insertBinSet (natToBin n) s

-- | Delete a Peano 'Nat' from a 'NatSet'.
deleteNatSet :: Nat -> NatSet -> NatSet
deleteNatSet n s = deleteBinSet (natToBin n) s

-- | Build a 'NatSet' from a list of Peano naturals.
fromListNatSet :: [Nat] -> NatSet
fromListNatSet = go emptyNatSet
  where
    go :: NatSet -> [Nat] -> NatSet
    go acc [] = acc
    go acc (n : rest) = go (insertNatSet n acc) rest

-- | No positive key belongs to 'PSEmpty'.
memberPosEmpty :: foreach (p :: Pos) -> memberPos p PSEmpty :~: False
memberPosEmpty _ = Refl

-- | Smart constructor 'psNode' agrees with 'PSNode' on every membership query.
memberPosPSNode ::
    foreach (p :: Pos) ->
    foreach (b :: Bool) ->
    foreach (l :: PosSet) ->
    foreach (r :: PosSet) ->
    memberPos p (psNode b l r) :~: memberPos p (PSNode b l r)
memberPosPSNode p b l r = case b of
    True -> Refl
    False -> case l of
        PSNode _ _ _ -> Refl
        PSEmpty -> case r of
            PSNode _ _ _ -> Refl
            PSEmpty -> case p of
                POne -> Refl
                PX0 _ -> Refl
                PX1 _ -> Refl

-- | A positive key belongs to a 'PosSet' immediately after insertion.
memberPosInsertSame ::
    foreach (p :: Pos) ->
    foreach (s :: PosSet) ->
    memberPos p (insertPosSet p s) :~: True
memberPosInsertSame p s = case s of
    PSEmpty -> case p of
        POne -> Refl
        PX0 p' -> memberPosInsertSame p' PSEmpty
        PX1 p' -> memberPosInsertSame p' PSEmpty
    PSNode _ l r -> case p of
        POne -> Refl
        PX0 p' -> memberPosInsertSame p' l
        PX1 p' -> memberPosInsertSame p' r

-- | Inserting a distinct positive key leaves membership of @q@ unchanged.
memberPosInsertOther ::
    foreach (q :: Pos) ->
    foreach (p :: Pos) ->
    Not (q :~: p) ->
    foreach (s :: PosSet) ->
    memberPos q (insertPosSet p s) :~: memberPos q s
memberPosInsertOther q p neq s = case s of
    PSEmpty -> case p of
        POne -> case q of
            POne -> absurd (neq Refl)
            PX0 _ -> Refl
            PX1 _ -> Refl
        PX0 p' -> case q of
            POne -> Refl
            PX0 q' -> memberPosInsertOther q' p' (\eq -> neq (cong PX0 eq)) PSEmpty
            PX1 _ -> Refl
        PX1 p' -> case q of
            POne -> Refl
            PX0 _ -> Refl
            PX1 q' -> memberPosInsertOther q' p' (\eq -> neq (cong PX1 eq)) PSEmpty
    PSNode _ l r -> case p of
        POne -> case q of
            POne -> absurd (neq Refl)
            PX0 _ -> Refl
            PX1 _ -> Refl
        PX0 p' -> case q of
            POne -> Refl
            PX0 q' -> memberPosInsertOther q' p' (\eq -> neq (cong PX0 eq)) l
            PX1 _ -> Refl
        PX1 p' -> case q of
            POne -> Refl
            PX0 _ -> Refl
            PX1 q' -> memberPosInsertOther q' p' (\eq -> neq (cong PX1 eq)) r

-- | A positive key is absent immediately after deletion.
memberPosDeleteSame ::
    foreach (p :: Pos) ->
    foreach (s :: PosSet) ->
    memberPos p (deletePosSet p s) :~: False
memberPosDeleteSame p s = case s of
    PSEmpty -> Refl
    PSNode b l r -> case p of
        POne -> memberPosPSNode POne False l r
        PX0 p' ->
            trans
                (memberPosPSNode (PX0 p') b (deletePosSet p' l) r)
                (memberPosDeleteSame p' l)
        PX1 p' ->
            trans
                (memberPosPSNode (PX1 p') b l (deletePosSet p' r))
                (memberPosDeleteSame p' r)

-- | Deleting a distinct positive key leaves membership of @q@ unchanged.
memberPosDeleteOther ::
    foreach (q :: Pos) ->
    foreach (p :: Pos) ->
    Not (q :~: p) ->
    foreach (s :: PosSet) ->
    memberPos q (deletePosSet p s) :~: memberPos q s
memberPosDeleteOther q p neq s = case s of
    PSEmpty -> Refl
    PSNode b l r -> case p of
        POne -> case q of
            POne -> absurd (neq Refl)
            PX0 q' -> memberPosPSNode (PX0 q') False l r
            PX1 q' -> memberPosPSNode (PX1 q') False l r
        PX0 p' -> case q of
            POne -> memberPosPSNode POne b (deletePosSet p' l) r
            PX0 q' ->
                trans
                    (memberPosPSNode (PX0 q') b (deletePosSet p' l) r)
                    (memberPosDeleteOther q' p' (\eq -> neq (cong PX0 eq)) l)
            PX1 q' -> memberPosPSNode (PX1 q') b (deletePosSet p' l) r
        PX1 p' -> case q of
            POne -> memberPosPSNode POne b l (deletePosSet p' r)
            PX0 q' -> memberPosPSNode (PX0 q') b l (deletePosSet p' r)
            PX1 q' ->
                trans
                    (memberPosPSNode (PX1 q') b l (deletePosSet p' r))
                    (memberPosDeleteOther q' p' (\eq -> neq (cong PX1 eq)) r)

orFalseR :: foreach (b :: Bool) -> (b || False) :~: b
orFalseR False = Refl
orFalseR True = Refl

andFalseR :: foreach (b :: Bool) -> (b && False) :~: False
andFalseR False = Refl
andFalseR True = Refl

andTrueR :: foreach (b :: Bool) -> (b && True) :~: b
andTrueR False = Refl
andTrueR True = Refl

-- | Membership in 'unionPosSet' equals Boolean disjunction of memberships.
memberPosUnion ::
    foreach (p :: Pos) ->
    foreach (s1 :: PosSet) ->
    foreach (s2 :: PosSet) ->
    memberPos p (unionPosSet s1 s2) :~: (memberPos p s1 || memberPos p s2)
memberPosUnion p s1 s2 = case s1 of
    PSEmpty -> Refl
    PSNode _ l1 r1 -> case s2 of
        PSEmpty -> sym (orFalseR (memberPos p s1))
        PSNode _ l2 r2 -> case p of
            POne -> Refl
            PX0 p' -> memberPosUnion p' l1 l2
            PX1 p' -> memberPosUnion p' r1 r2

-- | Membership in 'interPosSet' equals Boolean conjunction of memberships.
memberPosInter ::
    foreach (p :: Pos) ->
    foreach (s1 :: PosSet) ->
    foreach (s2 :: PosSet) ->
    memberPos p (interPosSet s1 s2) :~: (memberPos p s1 && memberPos p s2)
memberPosInter p s1 s2 = case s1 of
    PSEmpty -> Refl
    PSNode b1 l1 r1 -> case s2 of
        PSEmpty -> sym (andFalseR (memberPos p s1))
        PSNode b2 l2 r2 -> case p of
            POne -> memberPosPSNode POne (b1 && b2) (interPosSet l1 l2) (interPosSet r1 r2)
            PX0 p' ->
                trans
                    (memberPosPSNode (PX0 p') (b1 && b2) (interPosSet l1 l2) (interPosSet r1 r2))
                    (memberPosInter p' l1 l2)
            PX1 p' ->
                trans
                    (memberPosPSNode (PX1 p') (b1 && b2) (interPosSet l1 l2) (interPosSet r1 r2))
                    (memberPosInter p' r1 r2)

-- | Membership in 'diffPosSet' equals @memberPos p s1 && not (memberPos p s2)@.
memberPosDiff ::
    foreach (p :: Pos) ->
    foreach (s1 :: PosSet) ->
    foreach (s2 :: PosSet) ->
    memberPos p (diffPosSet s1 s2) :~: (memberPos p s1 && not (memberPos p s2))
memberPosDiff p s1 s2 = case s1 of
    PSEmpty -> Refl
    PSNode b1 l1 r1 -> case s2 of
        PSEmpty -> sym (andTrueR (memberPos p s1))
        PSNode b2 l2 r2 -> case p of
            POne -> memberPosPSNode POne (b1 && not b2) (diffPosSet l1 l2) (diffPosSet r1 r2)
            PX0 p' ->
                trans
                    (memberPosPSNode (PX0 p') (b1 && not b2) (diffPosSet l1 l2) (diffPosSet r1 r2))
                    (memberPosDiff p' l1 l2)
            PX1 p' ->
                trans
                    (memberPosPSNode (PX1 p') (b1 && not b2) (diffPosSet l1 l2) (diffPosSet r1 r2))
                    (memberPosDiff p' r1 r2)

-- | No key belongs to the empty 'NatSet'.
memberBinEmpty :: foreach (k :: BinNat) -> memberBin k (MkNatSet False PSEmpty) :~: False
memberBinEmpty BZero = Refl
memberBinEmpty (BPos _) = Refl

-- | A key belongs to a 'NatSet' immediately after insertion.
memberBinInsertSame ::
    foreach (k :: BinNat) ->
    foreach (s :: NatSet) ->
    memberBin k (insertBinSet k s) :~: True
memberBinInsertSame k s = case s of
    MkNatSet _ ps -> case k of
        BZero -> Refl
        BPos p -> memberPosInsertSame p ps

-- | Inserting a distinct key leaves membership of @q@ unchanged in a 'NatSet'.
memberBinInsertOther ::
    foreach (q :: BinNat) ->
    foreach (k :: BinNat) ->
    Not (q :~: k) ->
    foreach (s :: NatSet) ->
    memberBin q (insertBinSet k s) :~: memberBin q s
memberBinInsertOther q k neq s = case s of
    MkNatSet _ ps -> case k of
        BZero -> case q of
            BZero -> absurd (neq Refl)
            BPos _ -> Refl
        BPos p -> case q of
            BZero -> Refl
            BPos q' -> memberPosInsertOther q' p (\eq -> neq (cong BPos eq)) ps

-- | A key is absent immediately after deletion from a 'NatSet'.
memberBinDeleteSame ::
    foreach (k :: BinNat) ->
    foreach (s :: NatSet) ->
    memberBin k (deleteBinSet k s) :~: False
memberBinDeleteSame k s = case s of
    MkNatSet _ ps -> case k of
        BZero -> Refl
        BPos p -> memberPosDeleteSame p ps

-- | Deleting a distinct key leaves membership of @q@ unchanged in a 'NatSet'.
memberBinDeleteOther ::
    foreach (q :: BinNat) ->
    foreach (k :: BinNat) ->
    Not (q :~: k) ->
    foreach (s :: NatSet) ->
    memberBin q (deleteBinSet k s) :~: memberBin q s
memberBinDeleteOther q k neq s = case s of
    MkNatSet _ ps -> case k of
        BZero -> case q of
            BZero -> absurd (neq Refl)
            BPos _ -> Refl
        BPos p -> case q of
            BZero -> Refl
            BPos q' -> memberPosDeleteOther q' p (\eq -> neq (cong BPos eq)) ps

-- | Membership in 'unionNatSet' equals Boolean disjunction of memberships.
memberBinUnion ::
    foreach (k :: BinNat) ->
    foreach (s1 :: NatSet) ->
    foreach (s2 :: NatSet) ->
    memberBin k (unionNatSet s1 s2) :~: (memberBin k s1 || memberBin k s2)
memberBinUnion k s1 s2 = case s1 of
    MkNatSet _ ps1 -> case s2 of
        MkNatSet _ ps2 -> case k of
            BZero -> Refl
            BPos p -> memberPosUnion p ps1 ps2

-- | Membership in 'interNatSet' equals Boolean conjunction of memberships.
memberBinInter ::
    foreach (k :: BinNat) ->
    foreach (s1 :: NatSet) ->
    foreach (s2 :: NatSet) ->
    memberBin k (interNatSet s1 s2) :~: (memberBin k s1 && memberBin k s2)
memberBinInter k s1 s2 = case s1 of
    MkNatSet _ ps1 -> case s2 of
        MkNatSet _ ps2 -> case k of
            BZero -> Refl
            BPos p -> memberPosInter p ps1 ps2

-- | Membership in 'diffNatSet' equals @memberBin k s1 && not (memberBin k s2)@.
memberBinDiff ::
    foreach (k :: BinNat) ->
    foreach (s1 :: NatSet) ->
    foreach (s2 :: NatSet) ->
    memberBin k (diffNatSet s1 s2) :~: (memberBin k s1 && not (memberBin k s2))
memberBinDiff k s1 s2 = case s1 of
    MkNatSet _ ps1 -> case s2 of
        MkNatSet _ ps2 -> case k of
            BZero -> Refl
            BPos p -> memberPosDiff p ps1 ps2
