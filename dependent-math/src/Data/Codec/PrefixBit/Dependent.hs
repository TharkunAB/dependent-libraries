{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}

{- | Verified prefix-free bit codecs: wire bits ('Bit'), unary prefix 'Nat'
coding, compact @O(log n)@ bijective-base-2 'Nat' coding, prefix-coded lists,
exact bit-length proofs, and fuel-bounded round-trip theorems.
-}
module Data.Codec.PrefixBit.Dependent (
    -- * Wire bits and completion
    Bit (..),
    lenBits (..),
    decodeFinish (..),

    -- * Unary prefix Nat codec
    natUnaryLen (..),
    encodeNatUnaryAcc (..),
    encodeNatUnary (..),
    decodeNatUnaryStep (..),
    decodeNatUnaryAt (..),
    decodeNatUnary (..),
    lenEncodeNatUnaryAcc,
    decodeNatUnaryAtFuel,
    natUnaryRoundTrip,

    -- * Compact bijective-base-2 Nat codec
    divMod2Step (..),
    divMod2 (..),
    doubleNat (..),
    natBinLenStep (..),
    natBinLenAt (..),
    natBinLen (..),
    encodeNatBinStep (..),
    encodeNatBinAt (..),
    encodeNatBinAcc (..),
    encodeNatBin (..),
    decodeNatBinStep (..),
    decodeNatBinAt (..),
    decodeNatBin (..),
    DivMod2Spec (..),
    divMod2Spec,
    lenEncodeNatBinAt,
    lenEncodeNatBinAcc,
    decodeNatBinAtFuelGo,
    decodeNatBinAtFuel,
    natBinRoundTrip,

    -- * First-order bijective-base-2 Nat list codec
    natListBitLen (..),
    encodeNatListAcc (..),
    encodeNatList (..),
    decodeNatListCons2 (..),
    decodeNatListCons1 (..),
    decodeNatListAt (..),
    decodeNatList (..),
    lenEncodeNatListAcc,
    decodeNatListAtFuel,
    natListRoundTrip,

    -- * Generic prefix-coded list combinators
    listBitLen (..),
    encodeListAcc (..),
    decodeListCons2 (..),
    decodeListCons1 (..),
    decodeListAt (..),
    lenEncodeListAcc,
    decodeListAtFuel,
) where

import Data.Nat.Dependent (LE (..), Nat (..), plus (..))
import Data.Nat.Dependent.Properties (leRefl, leSuccR, leTrans, plusAssoc, plusZero)
import Data.Nat.Order.Dependent (leAddL, leAddR)
import Data.Type.Equality.Dependent (Inspect (..), U, cong, sym, trans, (:~:) (Refl))
import Prelude (Bool (..), Eq, Maybe (..), Show)

{- Note [Prefix-free bit codecs and fuel-bounded decoding]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every prefix encoder appends its bit stream onto an accumulator list @acc@ so
concatenation runs in linear time without repeated list appends. Each codec
pairs its accumulator encoder with an exact Peano bit-length measure and a
fuel-bounded decoder whose recursion decreases strictly on the @fuel :: Nat@
argument, making every decoder structurally total.

The unary 'Nat' codec encodes @n@ as @1^n 0@ (length @n + 1@). The compact
bijective-base-2 'Nat' codec encodes @0@ as @0@, @2q + 1@ as @10 ++ enc q@,
and @2q + 2@ as @11 ++ enc q@ (length @2 * floor(log2(n + 1)) + 1@). All unary,
bijective-base-2, and monomorphic @Nat@-list operations are strictly
first-order so their source equations reduce cleanly across module boundaries.
-}

-- | Single wire bit for prefix-free encodings.
data Bit
    = B0
    | B1
    deriving (Eq, Show)

-- | Certified bit-list length.
lenBits :: [Bit] -> Nat
lenBits [] = Zero
lenBits (_ : bs) = Succ (lenBits bs)

-- | Accept a decoded prefix only when zero trailing bits remain.
decodeFinish :: forall {a}. Maybe (a, [Bit]) -> Maybe a
decodeFinish Nothing = Nothing
decodeFinish (Just (x, [])) = Just x
decodeFinish (Just (_, _ : _)) = Nothing

-- ---------------------------------------------------------------------------
-- 1. Unary prefix Nat codec (0 -> 0, Succ n -> 1 ++ enc n)
-- ---------------------------------------------------------------------------

-- | Exact bit length of unary prefix-coded 'Nat' (@n + 1@).
natUnaryLen :: Nat -> Nat
natUnaryLen Zero = Succ Zero
natUnaryLen (Succ n) = Succ (natUnaryLen n)

-- | Append unary prefix code @1^n 0@ onto an accumulator bit list.
encodeNatUnaryAcc :: Nat -> [Bit] -> [Bit]
encodeNatUnaryAcc Zero acc = B0 : acc
encodeNatUnaryAcc (Succ n) acc = B1 : encodeNatUnaryAcc n acc

-- | Encode a 'Nat' to its complete unary prefix bit list.
encodeNatUnary :: Nat -> [Bit]
encodeNatUnary n = encodeNatUnaryAcc n []

-- | Increment a decoded unary 'Nat' by one successor.
decodeNatUnaryStep :: Maybe (Nat, [Bit]) -> Maybe (Nat, [Bit])
decodeNatUnaryStep Nothing = Nothing
decodeNatUnaryStep (Just (n, rest)) = Just (Succ n, rest)

-- | Fuel-bounded prefix decoder for unary 'Nat'.
decodeNatUnaryAt :: Nat -> [Bit] -> Maybe (Nat, [Bit])
decodeNatUnaryAt Zero _ = Nothing
decodeNatUnaryAt (Succ _) [] = Nothing
decodeNatUnaryAt (Succ _) (B0 : bs) = Just (Zero, bs)
decodeNatUnaryAt (Succ k) (B1 : bs) = decodeNatUnaryStep (decodeNatUnaryAt k bs)

-- | Decode a complete unary prefix bit list into a 'Nat'.
decodeNatUnary :: [Bit] -> Maybe Nat
decodeNatUnary bs = decodeFinish (decodeNatUnaryAt (lenBits bs) bs)

-- | Exact bit length of 'encodeNatUnaryAcc'.
lenEncodeNatUnaryAcc ::
    foreach (n :: Nat) ->
    foreach (acc :: [Bit]) ->
    lenBits (encodeNatUnaryAcc n acc) :~: plus (natUnaryLen n) (lenBits acc)
lenEncodeNatUnaryAcc Zero _ = Refl
lenEncodeNatUnaryAcc (Succ n) acc = case lenEncodeNatUnaryAcc n acc of Refl -> Refl

-- | Fuel-bounded prefix decoding of unary 'Nat' recovers @(n, rest)@.
decodeNatUnaryAtFuel ::
    foreach (n :: Nat) ->
    foreach (fuel :: Nat) ->
    foreach (rest :: [Bit]) ->
    LE (natUnaryLen n) fuel ->
    decodeNatUnaryAt fuel (encodeNatUnaryAcc n rest) :~: Just '(n, rest)
decodeNatUnaryAtFuel Zero Zero _ le = case le of {}
decodeNatUnaryAtFuel Zero (Succ _) _ _ = Refl
decodeNatUnaryAtFuel (Succ _) Zero _ le = case le of {}
decodeNatUnaryAtFuel (Succ n) (Succ k) rest (LESucc le) =
    case decodeNatUnaryAtFuel n k rest le of Refl -> Refl

-- | Complete lossless round-trip theorem for unary prefix 'Nat' coding.
natUnaryRoundTrip :: foreach (n :: Nat) -> decodeNatUnary (encodeNatUnary n) :~: Just n
natUnaryRoundTrip n = case lenEncodeNatUnaryAcc n [] of
    Refl -> case plusZero (natUnaryLen n) of
        Refl -> case decodeNatUnaryAtFuel n (natUnaryLen n) [] (leRefl (natUnaryLen n)) of
            Refl -> Refl

-- ---------------------------------------------------------------------------
-- 2. Compact O(log n) bijective-base-2 Nat codec
-- ---------------------------------------------------------------------------

-- | Advance a 'divMod2' result quotient by one.
divMod2Step :: (Nat, Bool) -> (Nat, Bool)
divMod2Step (q, b) = (Succ q, b)

-- | Compute @(q, b)@ such that @m == 2*q + (if b then 1 else 0)@.
divMod2 :: Nat -> (Nat, Bool)
divMod2 Zero = (Zero, False)
divMod2 (Succ Zero) = (Zero, True)
divMod2 (Succ (Succ m)) = divMod2Step (divMod2 m)

-- | Double a Peano natural number.
doubleNat :: Nat -> Nat
doubleNat Zero = Zero
doubleNat (Succ n) = Succ (Succ (doubleNat n))

-- | Step bit length for bijective-base-2 'Nat' from a 'divMod2' quotient.
natBinLenStep :: Nat -> (Nat, Bool) -> Nat
natBinLenStep fuel (q, _) = Succ (Succ (natBinLenAt fuel q))

-- | Fuel-bounded bit length of bijective-base-2 coded 'Nat'.
natBinLenAt :: Nat -> Nat -> Nat
natBinLenAt Zero _ = Succ Zero
natBinLenAt (Succ _) Zero = Succ Zero
natBinLenAt (Succ fuel) (Succ m) = natBinLenStep fuel (divMod2 m)

-- | Exact bit length of bijective-base-2 coded 'Nat'.
natBinLen :: Nat -> Nat
natBinLen n = natBinLenAt n n

-- | Emit one bijective-base-2 digit (@10@ for @2q+1@, @11@ for @2q+2@).
encodeNatBinStep :: Nat -> (Nat, Bool) -> [Bit] -> [Bit]
encodeNatBinStep fuel (q, False) acc = B1 : B0 : encodeNatBinAt fuel q acc
encodeNatBinStep fuel (q, True) acc = B1 : B1 : encodeNatBinAt fuel q acc

-- | Fuel-bounded bijective-base-2 prefix encoder for 'Nat'.
encodeNatBinAt :: Nat -> Nat -> [Bit] -> [Bit]
encodeNatBinAt Zero _ acc = B0 : acc
encodeNatBinAt (Succ _) Zero acc = B0 : acc
encodeNatBinAt (Succ fuel) (Succ m) acc = encodeNatBinStep fuel (divMod2 m) acc

-- | Append compact @O(log n)@ bijective-base-2 prefix code of 'Nat' onto @acc@.
encodeNatBinAcc :: Nat -> [Bit] -> [Bit]
encodeNatBinAcc n acc = encodeNatBinAt n n acc

-- | Encode a 'Nat' to its complete compact bijective-base-2 bit list.
encodeNatBin :: Nat -> [Bit]
encodeNatBin n = encodeNatBinAcc n []

-- | Reconstruct @2q + 1@ or @2q + 2@ from a decoded quotient @q@.
decodeNatBinStep :: Bool -> Maybe (Nat, [Bit]) -> Maybe (Nat, [Bit])
decodeNatBinStep _ Nothing = Nothing
decodeNatBinStep False (Just (q, rest)) = Just (Succ (doubleNat q), rest)
decodeNatBinStep True (Just (q, rest)) = Just (Succ (Succ (doubleNat q)), rest)

-- | Fuel-bounded prefix decoder for bijective-base-2 'Nat'.
decodeNatBinAt :: Nat -> [Bit] -> Maybe (Nat, [Bit])
decodeNatBinAt Zero _ = Nothing
decodeNatBinAt (Succ _) [] = Nothing
decodeNatBinAt (Succ _) (B0 : bs) = Just (Zero, bs)
decodeNatBinAt (Succ _) (B1 : []) = Nothing
decodeNatBinAt (Succ k) (B1 : B0 : bs) = decodeNatBinStep False (decodeNatBinAt k bs)
decodeNatBinAt (Succ k) (B1 : B1 : bs) = decodeNatBinStep True (decodeNatBinAt k bs)

-- | Decode a complete bijective-base-2 prefix bit list into a 'Nat'.
decodeNatBin :: [Bit] -> Maybe Nat
decodeNatBin bs = decodeFinish (decodeNatBinAt (lenBits bs) bs)

-- | Arithmetic specification witness for 'divMod2'.
data DivMod2Spec (m :: Nat) (p :: (Nat, Bool)) where
    DivMod2Even ::
        forall {m :: Nat}.
        foreach (q :: Nat) ->
        doubleNat q :~: m ->
        LE q m ->
        DivMod2Spec m '(q, False)
    DivMod2Odd ::
        forall {m :: Nat}.
        foreach (q :: Nat) ->
        Succ (doubleNat q) :~: m ->
        LE q m ->
        DivMod2Spec m '(q, True)

-- | Prove @m == 2*q + b@ and @q <= m@ for @divMod2 m@.
divMod2Spec :: foreach (m :: Nat) -> DivMod2Spec m (divMod2 m)
divMod2Spec Zero = DivMod2Even Zero Refl LEZero
divMod2Spec (Succ Zero) = DivMod2Odd Zero Refl LEZero
divMod2Spec (Succ (Succ m)) = case divMod2Spec m of
    DivMod2Even q Refl le -> DivMod2Even (Succ q) Refl (LESucc (leSuccR le))
    DivMod2Odd q Refl le -> DivMod2Odd (Succ q) Refl (LESucc (leSuccR le))

-- | Exact bit length of 'encodeNatBinAt'.
lenEncodeNatBinAt ::
    foreach (fuel :: Nat) ->
    foreach (n :: Nat) ->
    foreach (acc :: [Bit]) ->
    lenBits (encodeNatBinAt fuel n acc) :~: plus (natBinLenAt fuel n) (lenBits acc)
lenEncodeNatBinAt Zero _ _ = Refl
lenEncodeNatBinAt (Succ _) Zero _ = Refl
lenEncodeNatBinAt (Succ fuel) (Succ m) acc = case divMod2Spec m of
    DivMod2Even q _ _ -> case lenEncodeNatBinAt fuel q acc of Refl -> Refl
    DivMod2Odd q _ _ -> case lenEncodeNatBinAt fuel q acc of Refl -> Refl

-- | Exact bit length of 'encodeNatBinAcc'.
lenEncodeNatBinAcc ::
    foreach (n :: Nat) ->
    foreach (acc :: [Bit]) ->
    lenBits (encodeNatBinAcc n acc) :~: plus (natBinLen n) (lenBits acc)
lenEncodeNatBinAcc n acc = lenEncodeNatBinAt n n acc

-- | General fuel-bounded prefix decoding theorem for 'encodeNatBinAt'.
decodeNatBinAtFuelGo ::
    foreach (encFuel :: Nat) ->
    foreach (n :: Nat) ->
    foreach (decFuel :: Nat) ->
    foreach (rest :: [Bit]) ->
    LE n encFuel ->
    LE (natBinLenAt encFuel n) decFuel ->
    decodeNatBinAt decFuel (encodeNatBinAt encFuel n rest) :~: Just '(n, rest)
decodeNatBinAtFuelGo Zero Zero Zero _ _ leD = case leD of {}
decodeNatBinAtFuelGo Zero Zero (Succ _) _ _ _ = Refl
decodeNatBinAtFuelGo Zero (Succ _) _ _ leE _ = case leE of {}
decodeNatBinAtFuelGo (Succ _) Zero Zero _ _ leD = case leD of {}
decodeNatBinAtFuelGo (Succ _) Zero (Succ _) _ _ _ = Refl
decodeNatBinAtFuelGo (Succ _) (Succ _) Zero _ _ leD = case leD of {}
decodeNatBinAtFuelGo (Succ ef) (Succ m) (Succ df) rest (LESucc leE) (LESucc leD) =
    case divMod2Spec m of
        DivMod2Even q eqM leM ->
            let leQ = leTrans leM leE
                leDQ = leTrans (leSuccR (leRefl (natBinLenAt ef q))) leD
             in case decodeNatBinAtFuelGo ef q df rest leQ leDQ of
                    Refl -> case eqM of Refl -> Refl
        DivMod2Odd q eqM leM ->
            let leQ = leTrans leM leE
                leDQ = leTrans (leSuccR (leRefl (natBinLenAt ef q))) leD
             in case decodeNatBinAtFuelGo ef q df rest leQ leDQ of
                    Refl -> case eqM of Refl -> Refl

-- | Fuel-bounded prefix decoding of bijective-base-2 'Nat' recovers @(n, rest)@.
decodeNatBinAtFuel ::
    foreach (n :: Nat) ->
    foreach (fuel :: Nat) ->
    foreach (rest :: [Bit]) ->
    LE (natBinLen n) fuel ->
    decodeNatBinAt fuel (encodeNatBinAcc n rest) :~: Just '(n, rest)
decodeNatBinAtFuel n fuel rest le = decodeNatBinAtFuelGo n n fuel rest (leRefl n) le

-- | Complete lossless round-trip theorem for bijective-base-2 'Nat' coding.
natBinRoundTrip :: foreach (n :: Nat) -> decodeNatBin (encodeNatBin n) :~: Just n
natBinRoundTrip n = case lenEncodeNatBinAcc n [] of
    Refl -> case plusZero (natBinLen n) of
        Refl -> case decodeNatBinAtFuel n (natBinLen n) [] (leRefl (natBinLen n)) of
            Refl -> Refl

-- ---------------------------------------------------------------------------
-- 3. Monomorphic first-order bijective-base-2 Nat list codec
-- ---------------------------------------------------------------------------

-- | Exact bit length of prefix-coded @[Nat]@ using bijective-base-2 elements.
natListBitLen :: [Nat] -> Nat
natListBitLen [] = Succ Zero
natListBitLen (x : xs) = Succ (plus (natBinLen x) (natListBitLen xs))

-- | Append prefix-coded @[Nat]@ (@0@ for @[]@, @1 ++ x ++ xs@ for @x : xs@).
encodeNatListAcc :: [Nat] -> [Bit] -> [Bit]
encodeNatListAcc [] acc = B0 : acc
encodeNatListAcc (x : xs) acc = B1 : encodeNatBinAcc x (encodeNatListAcc xs acc)

-- | Encode a @[Nat]@ to its complete prefix bit list.
encodeNatList :: [Nat] -> [Bit]
encodeNatList xs = encodeNatListAcc xs []

-- | Combine a decoded 'Nat' head and decoded list tail.
decodeNatListCons2 :: Nat -> Maybe ([Nat], [Bit]) -> Maybe ([Nat], [Bit])
decodeNatListCons2 _ Nothing = Nothing
decodeNatListCons2 x (Just (xs, rest)) = Just (x : xs, rest)

-- | Continue decoding a @[Nat]@ after its head element.
decodeNatListCons1 :: Nat -> Maybe (Nat, [Bit]) -> Maybe ([Nat], [Bit])
decodeNatListCons1 _ Nothing = Nothing
decodeNatListCons1 k (Just (x, rest)) = decodeNatListCons2 x (decodeNatListAt k rest)

-- | Fuel-bounded prefix decoder for @[Nat]@ using bijective-base-2 elements.
decodeNatListAt :: Nat -> [Bit] -> Maybe ([Nat], [Bit])
decodeNatListAt Zero _ = Nothing
decodeNatListAt (Succ _) [] = Nothing
decodeNatListAt (Succ _) (B0 : bs) = Just ([], bs)
decodeNatListAt (Succ k) (B1 : bs) = decodeNatListCons1 k (decodeNatBinAt k bs)

-- | Decode a complete bit list into a @[Nat]@.
decodeNatList :: [Bit] -> Maybe [Nat]
decodeNatList bs = decodeFinish (decodeNatListAt (lenBits bs) bs)

-- | Exact bit length of 'encodeNatListAcc'.
lenEncodeNatListAcc ::
    foreach (xs :: [Nat]) ->
    foreach (acc :: [Bit]) ->
    lenBits (encodeNatListAcc xs acc) :~: plus (natListBitLen xs) (lenBits acc)
lenEncodeNatListAcc [] _ = Refl
lenEncodeNatListAcc (x : xs) acc =
    case lenEncodeNatBinAcc x (encodeNatListAcc xs acc) of
        Refl -> case lenEncodeNatListAcc xs acc of
            Refl -> case plusAssoc (natBinLen x) (natListBitLen xs) (lenBits acc) of Refl -> Refl

-- | Fuel-bounded prefix decoding of @[Nat]@ recovers @(xs, rest)@.
decodeNatListAtFuel ::
    foreach (xs :: [Nat]) ->
    foreach (fuel :: Nat) ->
    foreach (rest :: [Bit]) ->
    LE (natListBitLen xs) fuel ->
    decodeNatListAt fuel (encodeNatListAcc xs rest) :~: Just '(xs, rest)
decodeNatListAtFuel [] Zero _ le = case le of {}
decodeNatListAtFuel [] (Succ _) _ _ = Refl
decodeNatListAtFuel (_ : _) Zero _ le = case le of {}
decodeNatListAtFuel (x : xs) (Succ k) rest (LESucc le) =
    let leX = leTrans (leAddR @(natListBitLen xs) (natBinLen x)) le
        leXs = leTrans (leAddL (natBinLen x) (natListBitLen xs)) le
     in case decodeNatBinAtFuel x k (encodeNatListAcc xs rest) leX of
            Refl -> case decodeNatListAtFuel xs k rest leXs of Refl -> Refl

-- | Complete lossless round-trip theorem for bijective-base-2 @[Nat]@ coding.
natListRoundTrip :: foreach (xs :: [Nat]) -> decodeNatList (encodeNatList xs) :~: Just xs
natListRoundTrip xs = case lenEncodeNatListAcc xs [] of
    Refl -> case plusZero (natListBitLen xs) of
        Refl -> case decodeNatListAtFuel xs (natListBitLen xs) [] (leRefl (natListBitLen xs)) of
            Refl -> Refl

-- ---------------------------------------------------------------------------
-- 4. Generic prefix-coded list combinators
-- ---------------------------------------------------------------------------

-- | Exact bit length of a prefix-coded list given an element bit-length function.
listBitLen :: forall {a}. (a -> Nat) -> [a] -> Nat
listBitLen _ [] = Succ Zero
listBitLen lenA (x : xs) = Succ (plus (lenA x) (listBitLen lenA xs))

-- | Append a prefix-coded list (@0@ for @[]@, @1 ++ encA x ++ enc xs@ for @x : xs@).
encodeListAcc :: forall {a}. (a -> [Bit] -> [Bit]) -> [a] -> [Bit] -> [Bit]
encodeListAcc _ [] acc = B0 : acc
encodeListAcc encA (x : xs) acc = B1 : encA x (encodeListAcc encA xs acc)

-- | Combine a decoded head element and decoded list tail.
decodeListCons2 :: forall {a}. a -> Maybe ([a], [Bit]) -> Maybe ([a], [Bit])
decodeListCons2 _ Nothing = Nothing
decodeListCons2 x (Just (xs, rest)) = Just (x : xs, rest)

-- | Continue decoding a prefix-coded list after its head element.
decodeListCons1 ::
    forall {a}.
    (Nat -> [Bit] -> Maybe (a, [Bit])) ->
    Nat ->
    Maybe (a, [Bit]) ->
    Maybe ([a], [Bit])
decodeListCons1 _ _ Nothing = Nothing
decodeListCons1 decA k (Just (x, rest)) = decodeListCons2 x (decodeListAt decA k rest)

-- | Fuel-bounded prefix decoder for a generic list given an element decoder.
decodeListAt ::
    forall {a}.
    (Nat -> [Bit] -> Maybe (a, [Bit])) ->
    Nat ->
    [Bit] ->
    Maybe ([a], [Bit])
decodeListAt _ Zero _ = Nothing
decodeListAt _ (Succ _) [] = Nothing
decodeListAt _ (Succ _) (B0 : bs) = Just ([], bs)
decodeListAt decA (Succ k) (B1 : bs) = decodeListCons1 decA k (decA k bs)

evalListBitLen ::
    forall {a} (lenA :: a %U -> Nat).
    (foreach (x :: a) -> Inspect (lenA x)) ->
    foreach (xs :: [a]) ->
    Inspect (listBitLen lenA xs)
evalListBitLen _ [] = Reveal (Succ Zero) Refl
evalListBitLen evalL (x : xs) = case evalL x of
    Reveal lx Refl -> case evalListBitLen @lenA evalL xs of
        Reveal lxs Refl -> Reveal (Succ (plus lx lxs)) Refl

evalEncodeListAcc ::
    forall {a} (encA :: a %U -> [Bit] %U -> [Bit]).
    (foreach (x :: a) -> foreach (r :: [Bit]) -> Inspect (encA x r)) ->
    foreach (xs :: [a]) ->
    foreach (acc :: [Bit]) ->
    Inspect (encodeListAcc encA xs acc)
evalEncodeListAcc _ [] acc = Reveal (B0 : acc) Refl
evalEncodeListAcc evalE (x : xs) acc = case evalEncodeListAcc @encA evalE xs acc of
    Reveal rest Refl -> case evalE x rest of
        Reveal bs Refl -> Reveal (B1 : bs) Refl

-- | Exact bit length of 'encodeListAcc' given an element bit-length proof.
lenEncodeListAcc ::
    forall {a} (lenA :: a %U -> Nat) (encA :: a %U -> [Bit] %U -> [Bit]).
    (foreach (x :: a) -> Inspect (lenA x)) ->
    (foreach (x :: a) -> foreach (r :: [Bit]) -> Inspect (encA x r)) ->
    (foreach (x :: a) -> foreach (r :: [Bit]) -> lenBits (encA x r) :~: plus (lenA x) (lenBits r)) ->
    foreach (xs :: [a]) ->
    foreach (acc :: [Bit]) ->
    lenBits (encodeListAcc encA xs acc) :~: plus (listBitLen lenA xs) (lenBits acc)
lenEncodeListAcc _ _ _ [] _ = Refl
lenEncodeListAcc evalL evalE lenE (x : xs) acc =
    case evalEncodeListAcc @encA evalE xs acc of
        Reveal encRest eqRest ->
            case evalL x of
                Reveal lx eqLx -> case evalListBitLen @lenA evalL xs of
                    Reveal lxs eqLxs ->
                        case eqRest of
                            Refl ->
                                case eqLx of
                                    Refl ->
                                        case eqLxs of
                                            Refl ->
                                                trans
                                                    (cong Succ (lenE x encRest))
                                                    ( trans
                                                        (cong (\k -> Succ (plus lx k)) (lenEncodeListAcc @lenA @encA evalL evalE lenE xs acc))
                                                        (cong Succ (sym (plusAssoc lx lxs (lenBits acc))))
                                                    )

-- | Fuel-bounded prefix decoding of a generic list recovers @(xs, rest)@.
decodeListAtFuel ::
    forall
        {a}
        (lenA :: a %U -> Nat)
        (encA :: a %U -> [Bit] %U -> [Bit])
        (decA :: Nat %U -> [Bit] %U -> Maybe (a, [Bit])).
    (foreach (x :: a) -> Inspect (lenA x)) ->
    (foreach (x :: a) -> foreach (r :: [Bit]) -> Inspect (encA x r)) ->
    ( foreach (x :: a) ->
      foreach (k :: Nat) ->
      foreach (r :: [Bit]) ->
      LE (lenA x) k ->
      decA k (encA x r) :~: Just '(x, r)
    ) ->
    foreach (xs :: [a]) ->
    foreach (fuel :: Nat) ->
    foreach (rest :: [Bit]) ->
    LE (listBitLen lenA xs) fuel ->
    decodeListAt decA fuel (encodeListAcc encA xs rest) :~: Just '(xs, rest)
decodeListAtFuel _ _ _ [] Zero _ le = case le of {}
decodeListAtFuel _ _ _ [] (Succ _) _ _ = Refl
decodeListAtFuel _ _ _ (_ : _) Zero _ le = case le of {}
decodeListAtFuel evalL evalE decElem (x : xs) (Succ k) rest (LESucc le) =
    case evalL x of
        Reveal lx Refl -> case evalListBitLen @lenA evalL xs of
            Reveal lxs Refl ->
                let leX = leTrans (leAddR @lxs lx) le
                    leXs = leTrans (leAddL lx lxs) le
                 in case evalEncodeListAcc @encA evalE xs rest of
                        Reveal encRest eqRest -> case eqRest of
                            Refl ->
                                trans
                                    (cong (decodeListCons1 decA k) (decElem x k encRest leX))
                                    (cong (decodeListCons2 x) (decodeListAtFuel @lenA @encA @decA evalL evalE decElem xs k rest leXs))
