{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Size-indexed 2-3 finger trees ('Seq', 'FingerTree') following Hinze and
Paterson, providing O(1) amortized cons/snoc and left/right views, total
head/tail/last/init on non-empty sequences, and O(log n) total bounds-checked
random access via 'Fin'.
-}
module Data.Sequence.Dependent (
    -- * Measured elements and finger trees
    Measured (..),
    Elem (..),
    Node (..),
    Digit (..),
    FingerTree (..),
    Seq,

    -- * Construction and views
    emptySeq,
    singletonSeq,
    lengthSeq,
    consSeq,
    snocSeq,
    appendSeq,
    reverseSeq,
    splitAtSeqNat,
    takeSeq,
    dropSeq,
    SeqViewL (..),
    SeqViewR (..),
    viewLSeq,
    viewRSeq,
    headSeq,
    tailSeq,
    lastSeq,
    initSeq,

    -- * Indexing, mapping, and conversions
    indexSeq,
    mapSeq,
    toListSeq,
    toVecSeq,
) where

import Data.Fin.Dependent (Fin (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusAssoc, plusComm, plusSucc, plusZero)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Type.Equality (type (~))
import Data.Type.Equality.Dependent (cong, sym, trans, (:~:) (Refl))
import Data.Vec.Dependent (Vec (..))
import Prelude (Either (..))

{- Note [Size-indexed 2-3 finger trees]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A 'FingerTree f n' stores @n@ leaves grouped into nested 2-3 'Node' trees
with 1-to-4-element 'Digit' buffers at both ends. Each 'Node' and 'Deep'
node retains its subtree size in a @foreach (s :: Nat)@ field. The size has
two purposes:
  1. Runtime O(1) size queries and O(log n) bounds-checked 'indexSeq'.
  2. Arguments to the 'plus' lemmas of "Data.Nat.Dependent.Properties" in
     the proofs for digit splits and merges.

'measure' returns the size as the dependent pair
@(some (m :: Nat) | m :~: n)@. A match on @Pair s Refl@ gives a retained
'Nat' @s@ that is equal to the index @n@.

The constructors 'Node2', 'Node3', and 'Deep' index the result directly by
their retained size @s@ while relating @s@ to the existential child sizes via
@s ~ plus ...@. The retained fields are lazy: a @foreach@ field cannot have a
strictness annotation.
-}

congPlusL :: forall (a :: Nat) -> forall {b :: Nat} {c :: Nat}. b :~: c -> plus a b :~: plus a c
congPlusL _ Refl = Refl

congPlusR :: forall (c :: Nat) -> forall {a :: Nat} {b :: Nat}. a :~: b -> plus a c :~: plus b c
congPlusR _ Refl = Refl

snocRightEq ::
    foreach (l :: Nat) ->
    foreach (m :: Nat) ->
    foreach (x :: Nat) ->
    foreach (y :: Nat) ->
    plus l (plus m (plus x y)) :~: plus (plus l (plus m x)) y
snocRightEq l m x y =
    trans
        (sym (plusAssoc l m (plus x y)))
        ( trans
            (sym (plusAssoc (plus l m) x y))
            (congPlusR y (plusAssoc l m x))
        )

-- | Size-indexed containers that report their size in O(1).
class Measured (f :: Nat -> Type) where
    -- | The size as a retained 'Nat' that is equal to the index @n@.
    measure :: forall {n :: Nat}. f n -> (some (m :: Nat) | m :~: n)

-- | Single leaf element of size @Succ Zero@.
data Elem (a :: Type) (n :: Nat) where
    MkElem :: a -> Elem a (Succ Zero)

instance Measured (Elem a) where
    {-# INLINE measure #-}
    measure (MkElem _) = Pair (Succ Zero) Refl

-- | Internal 2-3 node that retains its total leaf count.
data Node (f :: Nat -> Type) (n :: Nat) where
    Node2 ::
        forall {f :: Nat -> Type}.
        foreach (s :: Nat) ->
        forall (a :: Nat) (b :: Nat).
        (s ~ plus a b) =>
        !(f a) ->
        !(f b) ->
        Node f s
    Node3 ::
        forall {f :: Nat -> Type}.
        foreach (s :: Nat) ->
        forall (a :: Nat) (b :: Nat) (c :: Nat).
        (s ~ plus a (plus b c)) =>
        !(f a) ->
        !(f b) ->
        !(f c) ->
        Node f s

node2 ::
    forall {f :: Nat -> Type} {a :: Nat} {b :: Nat}.
    (Measured f) =>
    f a ->
    f b ->
    Node f (plus a b)
node2 x y = case measure x of
    Pair sx Refl -> case measure y of
        Pair sy Refl -> Node2 (plus sx sy) x y

node3 ::
    forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {c :: Nat}.
    (Measured f) =>
    f a ->
    f b ->
    f c ->
    Node f (plus a (plus b c))
node3 x y z = case measure x of
    Pair sx Refl -> case measure y of
        Pair sy Refl -> case measure z of
            Pair sz Refl -> Node3 (plus sx (plus sy sz)) x y z

instance Measured (Node f) where
    {-# INLINE measure #-}
    measure (Node2 s _ _) = Pair s Refl
    measure (Node3 s _ _ _) = Pair s Refl

-- | Buffer of one to four elements at the prefix or suffix of a finger tree.
data Digit (f :: Nat -> Type) (n :: Nat) where
    One :: forall {f :: Nat -> Type} {a :: Nat}. !(f a) -> Digit f a
    Two :: forall {f :: Nat -> Type} {a :: Nat} {b :: Nat}. !(f a) -> !(f b) -> Digit f (plus a b)
    Three ::
        forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {c :: Nat}.
        !(f a) ->
        !(f b) ->
        !(f c) ->
        Digit f (plus a (plus b c))
    Four ::
        forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {c :: Nat} {d :: Nat}.
        !(f a) ->
        !(f b) ->
        !(f c) ->
        !(f d) ->
        Digit f (plus a (plus b (plus c d)))

instance (Measured f) => Measured (Digit f) where
    {-# INLINE measure #-}
    measure (One a) = measure a
    measure (Two a b) = case measure a of
        Pair sa Refl -> case measure b of
            Pair sb Refl -> Pair (plus sa sb) Refl
    measure (Three a b c) = case measure a of
        Pair sa Refl -> case measure b of
            Pair sb Refl -> case measure c of
                Pair sc Refl -> Pair (plus sa (plus sb sc)) Refl
    measure (Four a b c d) = case measure a of
        Pair sa Refl -> case measure b of
            Pair sb Refl -> case measure c of
                Pair sc Refl -> case measure d of
                    Pair sd Refl -> Pair (plus sa (plus sb (plus sc sd))) Refl

-- | Size-indexed 2-3 finger tree storing @n@ leaves.
data FingerTree (f :: Nat -> Type) (n :: Nat) where
    Empty :: FingerTree f Zero
    Single :: forall {f :: Nat -> Type} {n :: Nat}. !(f n) -> FingerTree f n
    Deep ::
        forall {f :: Nat -> Type}.
        foreach (s :: Nat) ->
        forall (l :: Nat) (m :: Nat) (r :: Nat).
        (s ~ plus l (plus m r)) =>
        !(Digit f l) ->
        !(FingerTree (Node f) m) ->
        !(Digit f r) ->
        FingerTree f s

deep ::
    forall {f :: Nat -> Type} {l :: Nat} {m :: Nat} {r :: Nat}.
    (Measured f) =>
    Digit f l ->
    FingerTree (Node f) m ->
    Digit f r ->
    FingerTree f (plus l (plus m r))
deep pr m sf = case measure pr of
    Pair spr Refl -> case measure m of
        Pair sm Refl -> case measure sf of
            Pair ssf Refl -> Deep (plus spr (plus sm ssf)) pr m sf

instance (Measured f) => Measured (FingerTree f) where
    {-# INLINE measure #-}
    measure Empty = Pair Zero Refl
    measure (Single x) = measure x
    measure (Deep s _ _ _) = Pair s Refl

-- | Size-indexed finite sequence backed by a 2-3 finger tree.
type Seq (n :: Nat) (a :: Type) = FingerTree (Elem a) n

-- | Transport a 'FingerTree' along a size equality.
castFT :: forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}. m :~: n -> FingerTree f m -> FingerTree f n
castFT Refl t = t

-- | Prepend an element of size @k@ to a 'FingerTree' of size @n@ in O(1) amortized time.
consFT ::
    forall {f :: Nat -> Type} {k :: Nat} {n :: Nat}.
    (Measured f) =>
    f k ->
    FingerTree f n ->
    FingerTree f (plus k n)
consFT a Empty = case measure a of
    Pair sa Refl -> castFT (sym (plusZero sa)) (Single a)
consFT a (Single b) = case measure a of
    Pair sa Refl -> case measure b of
        Pair sb Refl -> Deep (plus sa (plus Zero sb)) (One a) Empty (One b)
consFT a (Deep _ pr m sf) = case measure a of
    Pair sa Refl -> case measure m of
        Pair sm Refl -> case measure sf of
            Pair ssf Refl ->
                let smr = plus sm ssf
                 in case pr of
                        One b -> case measure b of
                            Pair sb Refl ->
                                castFT
                                    (plusAssoc sa sb smr)
                                    (Deep (plus (plus sa sb) smr) (Two a b) m sf)
                        Two b c -> case measure pr of
                            Pair spr Refl ->
                                castFT
                                    (plusAssoc sa spr smr)
                                    (Deep (plus (plus sa spr) smr) (Three a b c) m sf)
                        Three b c d -> case measure pr of
                            Pair spr Refl ->
                                castFT
                                    (plusAssoc sa spr smr)
                                    (Deep (plus (plus sa spr) smr) (Four a b c d) m sf)
                        Four b c d e -> case measure b of
                            Pair sb Refl -> case measure c of
                                Pair sc Refl -> case measure d of
                                    Pair sd Refl -> case measure e of
                                        Pair se Refl ->
                                            let s3 = plus sc (plus sd se)
                                                n3 = Node3 s3 c d e
                                                eq1 = plusAssoc sa sb (plus (plus s3 sm) ssf)
                                                eq2 = congPlusL sa (congPlusL sb (plusAssoc s3 sm ssf))
                                                eq3 = congPlusL sa (sym (plusAssoc sb s3 smr))
                                             in castFT
                                                    (trans eq1 (trans eq2 eq3))
                                                    (Deep (plus (plus sa sb) (plus (plus s3 sm) ssf)) (Two a b) (consFT n3 m) sf)

-- | Append an element of size @k@ to a 'FingerTree' of size @n@ in O(1) amortized time.
snocFT ::
    forall {f :: Nat -> Type} {n :: Nat} {k :: Nat}.
    (Measured f) =>
    FingerTree f n ->
    f k ->
    FingerTree f (plus n k)
snocFT Empty a = Single a
snocFT (Single b) a = case measure b of
    Pair sb Refl -> case measure a of
        Pair sa Refl -> Deep (plus sb (plus Zero sa)) (One b) Empty (One a)
snocFT (Deep _ pr m sf) a = case measure pr of
    Pair spr Refl -> case measure m of
        Pair sm Refl -> case measure a of
            Pair sa Refl -> case sf of
                One b -> case measure b of
                    Pair sb Refl ->
                        castFT
                            (snocRightEq spr sm sb sa)
                            (Deep (plus spr (plus sm (plus sb sa))) pr m (Two b a))
                Two b c -> case measure b of
                    Pair sb Refl -> case measure c of
                        Pair sc Refl ->
                            let ssf = plus sb sc
                                eqDigit = sym (plusAssoc sb sc sa)
                             in castFT
                                    (trans (congPlusL spr (congPlusL sm eqDigit)) (snocRightEq spr sm ssf sa))
                                    (Deep (plus spr (plus sm (plus sb (plus sc sa)))) pr m (Three b c a))
                Three b c d -> case measure b of
                    Pair sb Refl -> case measure c of
                        Pair sc Refl -> case measure d of
                            Pair sd Refl ->
                                let ssf = plus sb (plus sc sd)
                                    eqDigit =
                                        trans
                                            (congPlusL sb (sym (plusAssoc sc sd sa)))
                                            (sym (plusAssoc sb (plus sc sd) sa))
                                 in castFT
                                        (trans (congPlusL spr (congPlusL sm eqDigit)) (snocRightEq spr sm ssf sa))
                                        (Deep (plus spr (plus sm (plus sb (plus sc (plus sd sa))))) pr m (Four b c d a))
                Four b c d e -> case measure b of
                    Pair sb Refl -> case measure c of
                        Pair sc Refl -> case measure d of
                            Pair sd Refl -> case measure e of
                                Pair se Refl ->
                                    let s3 = plus sb (plus sc sd)
                                        n3 = Node3 s3 b c d
                                        eqA = plusAssoc sm s3 (plus se sa)
                                        eqB = congPlusL sm (sym (plusAssoc s3 se sa))
                                        eqC = congPlusL spr (trans eqA eqB)
                                        eqNode =
                                            trans
                                                (plusAssoc sb (plus sc sd) se)
                                                (congPlusL sb (plusAssoc sc sd se))
                                        eqFin =
                                            trans
                                                eqC
                                                ( trans
                                                    (snocRightEq spr sm (plus s3 se) sa)
                                                    (congPlusR sa (congPlusL spr (congPlusL sm eqNode)))
                                                )
                                     in castFT
                                            eqFin
                                            (Deep (plus spr (plus (plus sm s3) (plus se sa))) pr (snocFT m n3) (Two e a))

-- | Size-indexed list of middle elements carried during O(log(min(m, n))) concatenation.
data MidList (f :: Nat -> Type) (n :: Nat) where
    MNil :: MidList f Zero
    MCons :: forall {f :: Nat -> Type} {a :: Nat} {b :: Nat}. f a -> MidList f b -> MidList f (plus a b)

instance (Measured f) => Measured (MidList f) where
    measure MNil = Pair Zero Refl
    measure (MCons x xs) = case measure x of
        Pair sx Refl -> case measure xs of
            Pair sxs Refl -> Pair (plus sx sxs) Refl

castMid :: forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}. m :~: n -> MidList f m -> MidList f n
castMid Refl xs = xs

catMid ::
    forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (Measured f) =>
    MidList f m ->
    MidList f n ->
    MidList f (plus m n)
catMid MNil ys = ys
catMid (MCons x xs) ys = case (measure x, measure xs, measure ys) of
    (Pair sx Refl, Pair sxs Refl, Pair sys Refl) ->
        castMid (sym (plusAssoc sx sxs sys)) (MCons x (catMid xs ys))

prependMid ::
    forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (Measured f) =>
    MidList f m ->
    FingerTree f n ->
    FingerTree f (plus m n)
prependMid MNil t = t
prependMid (MCons x xs) t = case (measure x, measure xs, measure t) of
    (Pair sx Refl, Pair sxs Refl, Pair st Refl) ->
        castFT (sym (plusAssoc sx sxs st)) (consFT x (prependMid xs t))

appendMid ::
    forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (Measured f) =>
    FingerTree f m ->
    MidList f n ->
    FingerTree f (plus m n)
appendMid t MNil = case measure t of
    Pair st Refl -> castFT (sym (plusZero st)) t
appendMid t (MCons x xs) = case (measure t, measure x, measure xs) of
    (Pair st Refl, Pair sx Refl, Pair sxs Refl) ->
        castFT (plusAssoc st sx sxs) (appendMid (snocFT t x) xs)

-- | Group a non-empty list of at least two elements into 2-3 'Node's while preserving exact total size.
nodesMid ::
    forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {r :: Nat}.
    (Measured f) =>
    f a ->
    f b ->
    MidList f r ->
    MidList (Node f) (plus a (plus b r))
nodesMid a b MNil = case (measure a, measure b) of
    (Pair sa Refl, Pair sb Refl) ->
        castMid
            (trans (plusZero (plus sa sb)) (congPlusL sa (sym (plusZero sb))))
            (MCons (node2 a b) MNil)
nodesMid a b (MCons c MNil) = case (measure a, measure b, measure c) of
    (Pair sa Refl, Pair sb Refl, Pair sc Refl) ->
        castMid
            ( trans
                (plusZero (plus sa (plus sb sc)))
                (congPlusL sa (congPlusL sb (sym (plusZero sc))))
            )
            (MCons (node3 a b c) MNil)
nodesMid a b (MCons c (MCons d MNil)) = case (measure a, measure b, measure c, measure d) of
    (Pair sa Refl, Pair sb Refl, Pair sc Refl, Pair sd Refl) ->
        let eq1 = plusAssoc sa sb (plus (plus sc sd) Zero)
            eq2 = congPlusL sa (congPlusL sb (plusZero (plus sc sd)))
            eq3 = congPlusL sa (congPlusL sb (congPlusL sc (sym (plusZero sd))))
         in castMid (trans eq1 (trans eq2 eq3)) (MCons (node2 a b) (MCons (node2 c d) MNil))
nodesMid a b (MCons c (MCons d (MCons e rest))) =
    case (measure a, measure b, measure c, measure d, measure e, measure rest) of
        (Pair sa Refl, Pair sb Refl, Pair sc Refl, Pair sd Refl, Pair se Refl, Pair srest Refl) ->
            let sRest = plus sd (plus se srest)
                eq1 = plusAssoc sa (plus sb sc) sRest
                eq2 = congPlusL sa (plusAssoc sb sc sRest)
             in castMid (trans eq1 eq2) (MCons (node3 a b c) (nodesMid d e rest))

-- | Non-empty middle element buffer (at least 1 element).
data Mid1 (f :: Nat -> Type) (n :: Nat) where
    MkMid1 :: forall {f :: Nat -> Type} {a :: Nat} {b :: Nat}. f a -> MidList f b -> Mid1 f (plus a b)

digitToMid1 :: forall {f :: Nat -> Type} {n :: Nat}. (Measured f) => Digit f n -> Mid1 f n
digitToMid1 (One a) = case measure a of
    Pair sa Refl -> case plusZero sa of
        Refl -> MkMid1 a MNil
digitToMid1 (Two a b) = case measure b of
    Pair sb Refl -> case plusZero sb of
        Refl -> MkMid1 a (MCons b MNil)
digitToMid1 (Three a b c) = case measure c of
    Pair sc Refl -> case plusZero sc of
        Refl -> MkMid1 a (MCons b (MCons c MNil))
digitToMid1 (Four a b c d) = case measure d of
    Pair sd Refl -> case plusZero sd of
        Refl -> MkMid1 a (MCons b (MCons c (MCons d MNil)))

catMidToMid1 ::
    forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}.
    (Measured f) =>
    MidList f m ->
    Mid1 f n ->
    Mid1 f (plus m n)
catMidToMid1 MNil ys = ys
catMidToMid1 (MCons x xs) (MkMid1 y ys) = case (measure x, measure xs, measure y, measure ys) of
    (Pair sx Refl, Pair sxs Refl, Pair sy Refl, Pair sys Refl) ->
        case plusAssoc sx sxs (plus sy sys) of
            Refl -> MkMid1 x (catMid xs (MCons y ys))

-- | Build the middle 2-3 node buffer from @sf1 ++ ts ++ pr2@ (statically >= 2 elements).
mergeMiddle ::
    forall {f :: Nat -> Type} {a :: Nat} {b :: Nat} {c :: Nat}.
    (Measured f) =>
    Digit f a ->
    MidList f b ->
    Digit f c ->
    MidList (Node f) (plus a (plus b c))
mergeMiddle sf1 ts pr2 = case digitToMid1 sf1 of
    MkMid1 x xs -> case catMidToMid1 xs (catMidToMid1 ts (digitToMid1 pr2)) of
        MkMid1 y rest -> case (measure x, measure xs, measure ts, measure pr2) of
            (Pair sx Refl, Pair sxs Refl, Pair sts Refl, Pair spr2 Refl) ->
                castMid (sym (plusAssoc sx sxs (plus sts spr2))) (nodesMid x y rest)

-- | Associativity transport for the 'Deep'-'Deep' case of 'app3'.
app3DeepEq ::
    foreach (p1 :: Nat) ->
    foreach (m1 :: Nat) ->
    foreach (s1 :: Nat) ->
    foreach (t :: Nat) ->
    foreach (p2 :: Nat) ->
    foreach (m2 :: Nat) ->
    foreach (s2 :: Nat) ->
    plus p1 (plus (plus m1 (plus (plus s1 (plus t p2)) m2)) s2)
        :~: plus (plus p1 (plus m1 s1)) (plus t (plus p2 (plus m2 s2)))
app3DeepEq p1 m1 s1 t p2 m2 s2 =
    let mid = plus s1 (plus t p2)
        r2 = plus p2 (plus m2 s2)
        tr2 = plus t r2
        eq3 = plusAssoc m1 (plus mid m2) s2
        eq4 = congPlusL m1 (plusAssoc mid m2 s2)
        eq5 = congPlusL m1 (plusAssoc s1 (plus t p2) (plus m2 s2))
        eq6 = congPlusL m1 (congPlusL s1 (plusAssoc t p2 (plus m2 s2)))
        eq7 = sym (plusAssoc m1 s1 tr2)
        eqMid = trans eq3 (trans eq4 (trans eq5 (trans eq6 eq7)))
     in trans
            (congPlusL p1 eqMid)
            (sym (plusAssoc p1 (plus m1 s1) tr2))

-- | Hinze-Paterson O(log(min(l, r))) three-way finger-tree concatenation.
app3 ::
    forall {f :: Nat -> Type} {l :: Nat} {m :: Nat} {r :: Nat}.
    (Measured f) =>
    FingerTree f l ->
    MidList f m ->
    FingerTree f r ->
    FingerTree f (plus l (plus m r))
app3 Empty ts xs = prependMid ts xs
app3 xs ts Empty = case (measure xs, measure ts) of
    (Pair sxs Refl, Pair sts Refl) ->
        castFT (congPlusL sxs (sym (plusZero sts))) (appendMid xs ts)
app3 (Single x) ts xs = consFT x (prependMid ts xs)
app3 xs ts (Single x) = case (measure xs, measure ts, measure x) of
    (Pair sxs Refl, Pair sts Refl, Pair sx Refl) ->
        castFT (plusAssoc sxs sts sx) (snocFT (appendMid xs ts) x)
app3 (Deep _ pr1 m1 sf1) ts (Deep _ pr2 m2 sf2) =
    case (measure pr1, measure m1, measure sf1, measure ts, measure pr2, measure m2, measure sf2) of
        (Pair sp1 Refl, Pair sm1 Refl, Pair ss1 Refl, Pair st Refl, Pair sp2 Refl, Pair sm2 Refl, Pair ss2 Refl) ->
            castFT
                (app3DeepEq sp1 sm1 ss1 st sp2 sm2 ss2)
                (deep pr1 (app3 m1 (mergeMiddle sf1 ts pr2) m2) sf2)

castNode :: forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}. m :~: n -> Node f m -> Node f n
castNode Refl x = x

castDigit :: forall {f :: Nat -> Type} {m :: Nat} {n :: Nat}. m :~: n -> Digit f m -> Digit f n
castDigit Refl x = x

rev3Eq ::
    foreach (a :: Nat) ->
    foreach (b :: Nat) ->
    foreach (c :: Nat) ->
    plus c (plus b a) :~: plus a (plus b c)
rev3Eq a b c =
    trans
        (plusComm c (plus b a))
        ( trans
            (congPlusR c (plusComm b a))
            (plusAssoc a b c)
        )

rev4Eq ::
    foreach (a :: Nat) ->
    foreach (b :: Nat) ->
    foreach (c :: Nat) ->
    foreach (d :: Nat) ->
    plus d (plus c (plus b a)) :~: plus a (plus b (plus c d))
rev4Eq a b c d =
    trans
        (plusComm d (plus c (plus b a)))
        ( trans
            (congPlusR d (rev3Eq a b c))
            ( trans
                (plusAssoc a (plus b c) d)
                (congPlusL a (plusAssoc b c d))
            )
        )

revNode ::
    forall {f :: Nat -> Type} {n :: Nat}.
    (Measured f) =>
    (forall {k :: Nat}. f k -> f k) ->
    Node f n ->
    Node f n
revNode rev (Node2 _ a b) = case (measure a, measure b) of
    (Pair sa Refl, Pair sb Refl) -> castNode (plusComm sb sa) (node2 (rev b) (rev a))
revNode rev (Node3 _ a b c) = case (measure a, measure b, measure c) of
    (Pair sa Refl, Pair sb Refl, Pair sc Refl) ->
        castNode (rev3Eq sa sb sc) (node3 (rev c) (rev b) (rev a))

revDigit ::
    forall {f :: Nat -> Type} {n :: Nat}.
    (Measured f) =>
    (forall {k :: Nat}. f k -> f k) ->
    Digit f n ->
    Digit f n
revDigit rev (One a) = One (rev a)
revDigit rev (Two a b) = case (measure a, measure b) of
    (Pair sa Refl, Pair sb Refl) -> castDigit (plusComm sb sa) (Two (rev b) (rev a))
revDigit rev (Three a b c) = case (measure a, measure b, measure c) of
    (Pair sa Refl, Pair sb Refl, Pair sc Refl) ->
        castDigit (rev3Eq sa sb sc) (Three (rev c) (rev b) (rev a))
revDigit rev (Four a b c d) = case (measure a, measure b, measure c, measure d) of
    (Pair sa Refl, Pair sb Refl, Pair sc Refl, Pair sd Refl) ->
        castDigit (rev4Eq sa sb sc sd) (Four (rev d) (rev c) (rev b) (rev a))

revFT ::
    forall {f :: Nat -> Type} {n :: Nat}.
    (Measured f) =>
    (forall {k :: Nat}. f k -> f k) ->
    FingerTree f n ->
    FingerTree f n
revFT _ Empty = Empty
revFT rev (Single x) = Single (rev x)
revFT rev (Deep _ pr m sf) = case (measure pr, measure m, measure sf) of
    (Pair spr Refl, Pair sm Refl, Pair ssf Refl) ->
        castFT
            (rev3Eq spr sm ssf)
            (deep (revDigit rev sf) (revFT (revNode rev) m) (revDigit rev pr))

-- | Concatenate two size-indexed sequences in O(log(min(m, n))) time.
appendSeq :: forall {m :: Nat} {n :: Nat} {a}. Seq m a -> Seq n a -> Seq (plus m n) a
appendSeq xs ys = app3 xs MNil ys

-- | Reverse a size-indexed sequence while preserving its exact length @n@.
reverseSeq :: forall {n :: Nat} {a}. Seq n a -> Seq n a
reverseSeq = revFT (\x -> x)

-- | Split a sequence at a runtime Peano index @m@.
splitAtSeqNat :: forall {n :: Nat} {a}. foreach (m :: Nat) -> Seq (plus m n) a -> (Seq m a, Seq n a)
splitAtSeqNat Zero s = (Empty, s)
splitAtSeqNat (Succ m') s = case viewLSeq s of
    SeqConsL x rest -> case splitAtSeqNat m' rest of
        (l, r) -> (consSeq x l, r)

-- | Take the first @m@ elements of a sequence of size @plus m n@.
takeSeq :: forall {n :: Nat} {a}. foreach (m :: Nat) -> Seq (plus m n) a -> Seq m a
takeSeq m s = case splitAtSeqNat m s :: (Seq m a, Seq n a) of
    (l, _) -> l

-- | Drop the first @m@ elements of a sequence of size @plus m n@.
dropSeq :: forall {n :: Nat} {a}. foreach (m :: Nat) -> Seq (plus m n) a -> Seq n a
dropSeq m s = case splitAtSeqNat m s :: (Seq m a, Seq n a) of
    (_, r) -> r

-- | Left view of a generic 'FingerTree'.
data ViewL (f :: Nat -> Type) (n :: Nat) where
    EmptyL :: ViewL f Zero
    ConsL :: forall {f :: Nat -> Type} {k :: Nat} {m :: Nat}. f k -> FingerTree f m -> ViewL f (plus k m)

nodeToDigit :: forall {f :: Nat -> Type} {n :: Nat}. Node f n -> Digit f n
nodeToDigit (Node2 _ a b) = Two a b
nodeToDigit (Node3 _ a b c) = Three a b c

-- | Decompose a 'FingerTree' from the left in O(1) amortized time.
viewLFT :: forall {f :: Nat -> Type} {n :: Nat}. (Measured f) => FingerTree f n -> ViewL f n
viewLFT Empty = EmptyL
viewLFT (Single a) = case measure a of
    Pair sa Refl -> case plusZero sa of
        Refl -> ConsL a Empty
viewLFT (Deep _ pr m sf) = case (measure m, measure sf) of
    (Pair sm Refl, Pair ssf Refl) ->
        let smr = plus sm ssf
         in case pr of
                One a -> ConsL a (deepL m sf)
                Two a b -> case (measure a, measure b) of
                    (Pair sa Refl, Pair sb Refl) -> case plusAssoc sa sb smr of
                        Refl -> ConsL a (deep (One b) m sf)
                Three a b c -> case (measure a, measure b, measure c) of
                    (Pair sa Refl, Pair sb Refl, Pair sc Refl) -> case plusAssoc sa (plus sb sc) smr of
                        Refl -> ConsL a (deep (Two b c) m sf)
                Four a b c d -> case (measure a, measure b, measure c, measure d) of
                    (Pair sa Refl, Pair sb Refl, Pair sc Refl, Pair sd Refl) ->
                        case plusAssoc sa (plus sb (plus sc sd)) smr of
                            Refl -> ConsL a (deep (Three b c d) m sf)

deepL ::
    forall {f :: Nat -> Type} {m :: Nat} {r :: Nat}.
    (Measured f) =>
    FingerTree (Node f) m ->
    Digit f r ->
    FingerTree f (plus m r)
deepL m sf = case viewLFT m of
    EmptyL -> digitToFT sf
    ConsL n m' -> case (measure n, measure m', measure sf) of
        (Pair sn Refl, Pair sm Refl, Pair ssf Refl) -> case plusAssoc sn sm ssf of
            Refl -> deep (nodeToDigit n) m' sf

digitToFT :: forall {f :: Nat -> Type} {n :: Nat}. (Measured f) => Digit f n -> FingerTree f n
digitToFT (One a) = Single a
digitToFT (Two a b) = deep (One a) Empty (One b)
digitToFT (Three a b c) = case (measure a, measure b, measure c) of
    (Pair sa Refl, Pair sb Refl, Pair sc Refl) -> case plusAssoc sa sb sc of
        Refl -> deep (Two a b) Empty (One c)
digitToFT (Four a b c d) = case (measure a, measure b, measure c, measure d) of
    (Pair sa Refl, Pair sb Refl, Pair sc Refl, Pair sd Refl) -> case plusAssoc sa sb (plus sc sd) of
        Refl -> deep (Two a b) Empty (Two c d)

-- | Right view of a generic 'FingerTree'.
data ViewR (f :: Nat -> Type) (n :: Nat) where
    EmptyR :: ViewR f Zero
    SnocR :: forall {f :: Nat -> Type} {m :: Nat} {k :: Nat}. FingerTree f m -> f k -> ViewR f (plus m k)

-- | Decompose a 'FingerTree' from the right in O(1) amortized time.
viewRFT :: forall {f :: Nat -> Type} {n :: Nat}. (Measured f) => FingerTree f n -> ViewR f n
viewRFT Empty = EmptyR
viewRFT (Single a) = SnocR Empty a
viewRFT (Deep _ pr m sf) = case (measure pr, measure m) of
    (Pair spr Refl, Pair sm Refl) -> case sf of
        One a -> case measure a of
            Pair sa Refl -> case plusAssoc spr sm sa of
                Refl -> SnocR (deepR pr m) a
        Two a b -> case (measure a, measure b) of
            (Pair sa Refl, Pair sb Refl) -> case snocRightEq spr sm sa sb of
                Refl -> SnocR (deep pr m (One a)) b
        Three a b c -> case (measure a, measure b, measure c) of
            (Pair sa Refl, Pair sb Refl, Pair sc Refl) ->
                let eqDigit = sym (plusAssoc sa sb sc)
                 in case trans (congPlusL spr (congPlusL sm eqDigit)) (snocRightEq spr sm (plus sa sb) sc) of
                        Refl -> SnocR (deep pr m (Two a b)) c
        Four a b c d -> case (measure a, measure b, measure c, measure d) of
            (Pair sa Refl, Pair sb Refl, Pair sc Refl, Pair sd Refl) ->
                let sbc = plus sb sc
                    eqDigit =
                        trans
                            (congPlusL sa (sym (plusAssoc sb sc sd)))
                            (sym (plusAssoc sa sbc sd))
                 in case trans (congPlusL spr (congPlusL sm eqDigit)) (snocRightEq spr sm (plus sa sbc) sd) of
                        Refl -> SnocR (deep pr m (Three a b c)) d

deepR ::
    forall {f :: Nat -> Type} {l :: Nat} {m :: Nat}.
    (Measured f) =>
    Digit f l ->
    FingerTree (Node f) m ->
    FingerTree f (plus l m)
deepR pr m = case viewRFT m of
    EmptyR -> case measure pr of
        Pair spr Refl -> case plusZero spr of
            Refl -> digitToFT pr
    SnocR m' n -> deep pr m' (nodeToDigit n)

-- | Split a 'Fin (plus m n)' into either a left 'Fin m' or a right 'Fin n'.
splitFin :: forall {n :: Nat}. foreach (m :: Nat) -> Fin (plus m n) -> Either (Fin m) (Fin n)
splitFin Zero i = Right i
splitFin (Succ _) FZ = Left FZ
splitFin (Succ m) (FS i) = case splitFin m i of
    Left j -> Left (FS j)
    Right j -> Right j

indexDigit ::
    forall {f :: Nat -> Type} {n :: Nat} {a}.
    (Measured f) =>
    (forall {k :: Nat}. Fin k -> f k -> a) ->
    Fin n ->
    Digit f n ->
    a
indexDigit idx i (One x) = idx i x
indexDigit idx i (Two x y) = case measure x of
    Pair sx Refl -> case splitFin sx i of
        Left j -> idx j x
        Right j -> idx j y
indexDigit idx i (Three x y z) = case (measure x, measure y) of
    (Pair sx Refl, Pair sy Refl) -> case splitFin sx i of
        Left j -> idx j x
        Right j -> case splitFin sy j of
            Left k -> idx k y
            Right k -> idx k z
indexDigit idx i (Four w x y z) = case (measure w, measure x, measure y) of
    (Pair sw Refl, Pair sx Refl, Pair sy Refl) -> case splitFin sw i of
        Left j -> idx j w
        Right j -> case splitFin sx j of
            Left k -> idx k x
            Right k -> case splitFin sy k of
                Left l -> idx l y
                Right l -> idx l z

indexNode ::
    forall {f :: Nat -> Type} {n :: Nat} {a}.
    (Measured f) =>
    (forall {k :: Nat}. Fin k -> f k -> a) ->
    Fin n ->
    Node f n ->
    a
indexNode idx i (Node2 _ x y) = case measure x of
    Pair sx Refl -> case splitFin sx i of
        Left j -> idx j x
        Right j -> idx j y
indexNode idx i (Node3 _ x y z) = case (measure x, measure y) of
    (Pair sx Refl, Pair sy Refl) -> case splitFin sx i of
        Left j -> idx j x
        Right j -> case splitFin sy j of
            Left k -> idx k y
            Right k -> idx k z

indexFT ::
    forall {f :: Nat -> Type} {n :: Nat} {a}.
    (Measured f) =>
    (forall {k :: Nat}. Fin k -> f k -> a) ->
    Fin n ->
    FingerTree f n ->
    a
indexFT _ i Empty = case i of {}
indexFT idx i (Single x) = idx i x
indexFT idx i (Deep _ pr m sf) = case (measure pr, measure m) of
    (Pair spr Refl, Pair sm Refl) -> case splitFin spr i of
        Left j -> indexDigit idx j pr
        Right j -> case splitFin sm j of
            Left k -> indexFT (indexNode idx) k m
            Right k -> indexDigit idx k sf

mapNode ::
    forall {f :: Nat -> Type} {g :: Nat -> Type} {n :: Nat}.
    (forall {k :: Nat}. f k -> g k) ->
    Node f n ->
    Node g n
mapNode h (Node2 s x y) = Node2 s (h x) (h y)
mapNode h (Node3 s x y z) = Node3 s (h x) (h y) (h z)

mapDigit ::
    forall {f :: Nat -> Type} {g :: Nat -> Type} {n :: Nat}.
    (forall {k :: Nat}. f k -> g k) ->
    Digit f n ->
    Digit g n
mapDigit h (One a) = One (h a)
mapDigit h (Two a b) = Two (h a) (h b)
mapDigit h (Three a b c) = Three (h a) (h b) (h c)
mapDigit h (Four a b c d) = Four (h a) (h b) (h c) (h d)

mapFT ::
    forall {f :: Nat -> Type} {g :: Nat -> Type} {n :: Nat}.
    (forall {k :: Nat}. f k -> g k) ->
    FingerTree f n ->
    FingerTree g n
mapFT _ Empty = Empty
mapFT h (Single x) = Single (h x)
mapFT h (Deep s pr m sf) = Deep s (mapDigit h pr) (mapFT (mapNode h) m) (mapDigit h sf)

-- | The empty sequence of size 'Zero'.
emptySeq :: forall a. Seq Zero a
emptySeq = Empty

-- | Construct a singleton sequence of size @Succ Zero@.
singletonSeq :: forall a. a -> Seq (Succ Zero) a
singletonSeq x = Single (MkElem x)

-- | Read the retained length of a sequence in O(1).
lengthSeq :: forall {n :: Nat} {a}. Seq n a -> Nat
lengthSeq s = case measure s of
    Pair n _ -> n

-- | Prepend an element to a sequence in O(1) amortized time.
consSeq :: forall {n :: Nat} {a}. a -> Seq n a -> Seq (Succ n) a
consSeq x s = consFT (MkElem x) s

-- | Append an element to a sequence in O(1) amortized time.
snocSeq :: forall {n :: Nat} {a}. Seq n a -> a -> Seq (Succ n) a
snocSeq s x = case measure s of
    Pair sn Refl -> case trans (plusSucc sn Zero) (cong Succ (plusZero sn)) of
        Refl -> snocFT s (MkElem x)

-- | Left view of a size-indexed sequence.
data SeqViewL (n :: Nat) (a :: Type) where
    SeqEmptyL :: SeqViewL Zero a
    SeqConsL :: forall {n :: Nat} {a}. a -> Seq n a -> SeqViewL (Succ n) a

-- | Right view of a size-indexed sequence.
data SeqViewR (n :: Nat) (a :: Type) where
    SeqEmptyR :: SeqViewR Zero a
    SeqSnocR :: forall {n :: Nat} {a}. Seq n a -> a -> SeqViewR (Succ n) a

-- | Inspect the left end of a sequence in O(1) amortized time.
viewLSeq :: forall {n :: Nat} {a}. Seq n a -> SeqViewL n a
viewLSeq s = case viewLFT s of
    EmptyL -> SeqEmptyL
    ConsL (MkElem x) rest -> SeqConsL x rest

-- | Inspect the right end of a sequence in O(1) amortized time.
viewRSeq :: forall {n :: Nat} {a}. Seq n a -> SeqViewR n a
viewRSeq s = case viewRFT s of
    EmptyR -> SeqEmptyR
    SnocR rest (MkElem x) -> case measure rest of
        Pair sn Refl -> case trans (plusSucc sn Zero) (cong Succ (plusZero sn)) of
            Refl -> SeqSnocR rest x

-- | Total first element of a non-empty sequence in O(1) amortized time.
headSeq :: forall {n :: Nat} {a}. Seq (Succ n) a -> a
headSeq s = case viewLSeq s of
    SeqConsL x _ -> x

-- | Total tail of a non-empty sequence in O(1) amortized time.
tailSeq :: forall {n :: Nat} {a}. Seq (Succ n) a -> Seq n a
tailSeq s = case viewLSeq s of
    SeqConsL _ rest -> rest

-- | Total last element of a non-empty sequence in O(1) amortized time.
lastSeq :: forall {n :: Nat} {a}. Seq (Succ n) a -> a
lastSeq s = case viewRSeq s of
    SeqSnocR _ x -> x

-- | Total initial prefix of a non-empty sequence in O(1) amortized time.
initSeq :: forall {n :: Nat} {a}. Seq (Succ n) a -> Seq n a
initSeq s = case viewRSeq s of
    SeqSnocR rest _ -> rest

-- | Total O(log n) bounds-checked random access using 'Fin n'.
indexSeq :: forall {n :: Nat} {a}. Fin n -> Seq n a -> a
indexSeq i s = indexFT (\j (MkElem x) -> case j of FZ -> x; FS z -> case z of {}) i s

-- | Map a function over a sequence while preserving its exact size @n@.
mapSeq :: forall {n :: Nat} {a} {b}. (a -> b) -> Seq n a -> Seq n b
mapSeq f s = mapFT (\(MkElem x) -> MkElem (f x)) s

-- | Convert a sequence to a length-indexed vector 'Vec a n'.
toVecSeq :: forall {n :: Nat} {a}. Seq n a -> Vec a n
toVecSeq s = case measure s of
    Pair n Refl -> go n s
  where
    go :: forall {b}. foreach (k :: Nat) -> Seq k b -> Vec b k
    go Zero _ = VNil
    go (Succ k) t = case viewLSeq t of
        SeqConsL x rest -> VCons x (go k rest)

foldrNode ::
    forall {f :: Nat -> Type} {n :: Nat} {b}.
    (forall {k :: Nat}. f k -> b -> b) ->
    b ->
    Node f n ->
    b
foldrNode h z (Node2 _ a b) = h a (h b z)
foldrNode h z (Node3 _ a b c) = h a (h b (h c z))

foldrDigit ::
    forall {f :: Nat -> Type} {n :: Nat} {b}.
    (forall {k :: Nat}. f k -> b -> b) ->
    b ->
    Digit f n ->
    b
foldrDigit h z (One a) = h a z
foldrDigit h z (Two a b) = h a (h b z)
foldrDigit h z (Three a b c) = h a (h b (h c z))
foldrDigit h z (Four a b c d) = h a (h b (h c (h d z)))

foldrFT ::
    forall {f :: Nat -> Type} {n :: Nat} {b}.
    (forall {k :: Nat}. f k -> b -> b) ->
    b ->
    FingerTree f n ->
    b
foldrFT _ z Empty = z
foldrFT h z (Single x) = h x z
foldrFT h z (Deep _ pr m sf) =
    foldrDigit h (foldrFT (\nd acc -> foldrNode h acc nd) (foldrDigit h z sf) m) pr

-- | Convert a sequence to an ordinary list in left-to-right order.
toListSeq :: forall {n :: Nat} {a}. Seq n a -> [a]
toListSeq = foldrFT (\(MkElem x) acc -> x : acc) []
