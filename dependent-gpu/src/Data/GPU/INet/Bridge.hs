{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure, total bridge from Lafont Interaction Combinators to flat 32-bit
structure-of-arrays (SoA) GPU buffers, plus a CPU reference reducer and
normal-form readout observer.

Depends only on @base@ and @dependent-base@ with zero external packages.
-}
module Data.GPU.INet.Bridge (
    -- * Flat SoA encoding constants (matching "Data.GPU.Kernel.Dependent")
    tagFree,
    tagRoot,
    tagEra,
    tagCon,
    tagNum,
    tagOp2,
    tagSwi,
    tagRef,
    tagClo,
    tagSc1,
    tagSc2,
    tagOp1Base,
    tagSc1CBase,
    tagDupBase,
    tagDup,
    tagFwd,
    epNone,
    epExt,
    packEp,
    epCell,
    epSlot,
    packRefPayload,
    refBase,
    refLen,

    -- * Unboxed 32-bit binary opcodes and fused scalar register bytecode
    opAdd,
    opSub,
    opMul,
    opXor,
    opAnd,
    opOr,
    opLt,
    opEq,
    opShr,
    opShl,
    opMin,
    opMax,
    opShrR,
    opShlR,
    opLtR,
    scLoadImm,
    scSelect,
    scMov,
    packScInst,
    execScalarCode,

    -- * Flat SoA net representation
    FlatINet (..),
    ReadoutTree (..),
    CPUResult (..),

    -- * Linear BCI combinator compiler and Lafont net builders
    BCITerm (..),
    compileBCIToFlat,
    netDupOfI,
    netEraOfBII,
    netDupOfChurch2,
    packBatchNets,

    -- * CPU reference Interaction Calculus reducer and normal-form readout
    reduceINetCPU,
    readoutAtRoot,
    readoutAllRoots,
) where

import Data.Nat.Dependent (Nat (..))
import GHC.Exts (
    and#,
    eqWord#,
    geWord#,
    ltWord#,
    minusWord#,
    neWord#,
    or#,
    plusWord#,
    timesWord#,
    uncheckedShiftL#,
    uncheckedShiftRL#,
    word32ToWord#,
    wordToWord32#,
    xor#,
 )
import GHC.List (List)
import GHC.Word (Word32 (W32#))
import Prelude (Bool (..), Eq, Show)

{- Note [Total Binary Trie for Flat SoA Buffers]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To keep this module 100% total (`Totality: total`) with zero dependencies
beyond `base` and `dependent-base`, flat 32-bit arrays are indexed during
CPU reduction and normal-form readout via a fixed-depth binary trie (`Trie`)
over 22-bit cell/port keys (up to 4,194,304 entries) using unboxed `Word#`
primops. Every operation recurses structurally on `Nat` or `List`, avoiding
partial list indexing (`!!`) and unchecked typeclass dictionaries.
-}

--------------------------------------------------------------------------------
-- Total Word32 Primop Helpers
--------------------------------------------------------------------------------

w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w16, w32, w64 :: Word32
w0 = W32# (wordToWord32# 0##)
w1 = W32# (wordToWord32# 1##)
w2 = W32# (wordToWord32# 2##)
w3 = W32# (wordToWord32# 3##)
w4 = W32# (wordToWord32# 4##)
w5 = W32# (wordToWord32# 5##)
w6 = W32# (wordToWord32# 6##)
w7 = W32# (wordToWord32# 7##)
w8 = W32# (wordToWord32# 8##)
w9 = W32# (wordToWord32# 9##)
w10 = W32# (wordToWord32# 10##)
w11 = W32# (wordToWord32# 11##)
w12 = W32# (wordToWord32# 12##)
w13 = W32# (wordToWord32# 13##)
w14 = W32# (wordToWord32# 14##)
w16 = W32# (wordToWord32# 16##)
w32 = W32# (wordToWord32# 32##)
w64 = W32# (wordToWord32# 64##)

addW32 :: Word32 -> Word32 -> Word32
addW32 (W32# a) (W32# b) = W32# (wordToWord32# (plusWord# (word32ToWord# a) (word32ToWord# b)))

subW32 :: Word32 -> Word32 -> Word32
subW32 (W32# a) (W32# b) = W32# (wordToWord32# (minusWord# (word32ToWord# a) (word32ToWord# b)))

mulW32 :: Word32 -> Word32 -> Word32
mulW32 (W32# a) (W32# b) = W32# (wordToWord32# (timesWord# (word32ToWord# a) (word32ToWord# b)))

xorW32 :: Word32 -> Word32 -> Word32
xorW32 (W32# a) (W32# b) = W32# (wordToWord32# (xor# (word32ToWord# a) (word32ToWord# b)))

andW32 :: Word32 -> Word32 -> Word32
andW32 (W32# a) (W32# b) = W32# (wordToWord32# (and# (word32ToWord# a) (word32ToWord# b)))

orW32 :: Word32 -> Word32 -> Word32
orW32 (W32# a) (W32# b) = W32# (wordToWord32# (or# (word32ToWord# a) (word32ToWord# b)))

shlVarW32 :: Word32 -> Word32 -> Word32
shlVarW32 (W32# a) (W32# b) =
    let s = word32ToWord# b
        x0 = word32ToWord# a
        x1 = case eqWord# (and# s 1##) 1## of
            1# -> uncheckedShiftL# x0 1#
            _ -> x0
        x2 = case eqWord# (and# s 2##) 2## of
            1# -> uncheckedShiftL# x1 2#
            _ -> x1
        x3 = case eqWord# (and# s 4##) 4## of
            1# -> uncheckedShiftL# x2 4#
            _ -> x2
        x4 = case eqWord# (and# s 8##) 8## of
            1# -> uncheckedShiftL# x3 8#
            _ -> x3
        x5 = case eqWord# (and# s 16##) 16## of
            1# -> uncheckedShiftL# x4 16#
            _ -> x4
     in W32# (wordToWord32# x5)

shrVarW32 :: Word32 -> Word32 -> Word32
shrVarW32 (W32# a) (W32# b) =
    let s = word32ToWord# b
        x0 = word32ToWord# a
        x1 = case eqWord# (and# s 1##) 1## of
            1# -> uncheckedShiftRL# x0 1#
            _ -> x0
        x2 = case eqWord# (and# s 2##) 2## of
            1# -> uncheckedShiftRL# x1 2#
            _ -> x1
        x3 = case eqWord# (and# s 4##) 4## of
            1# -> uncheckedShiftRL# x2 4#
            _ -> x2
        x4 = case eqWord# (and# s 8##) 8## of
            1# -> uncheckedShiftRL# x3 8#
            _ -> x3
        x5 = case eqWord# (and# s 16##) 16## of
            1# -> uncheckedShiftRL# x4 16#
            _ -> x4
     in W32# (wordToWord32# x5)

eqW32 :: Word32 -> Word32 -> Bool
eqW32 (W32# a) (W32# b) =
    case eqWord# (word32ToWord# a) (word32ToWord# b) of
        1# -> True
        _ -> False

neW32 :: Word32 -> Word32 -> Bool
neW32 (W32# a) (W32# b) =
    case neWord# (word32ToWord# a) (word32ToWord# b) of
        1# -> True
        _ -> False

ltW32 :: Word32 -> Word32 -> Bool
ltW32 (W32# a) (W32# b) =
    case ltWord# (word32ToWord# a) (word32ToWord# b) of
        1# -> True
        _ -> False

geW32 :: Word32 -> Word32 -> Bool
geW32 (W32# a) (W32# b) =
    case geWord# (word32ToWord# a) (word32ToWord# b) of
        1# -> True
        _ -> False

shl2W32 :: Word32 -> Word32
shl2W32 (W32# a) = W32# (wordToWord32# (uncheckedShiftL# (word32ToWord# a) 2#))

shr1W32 :: Word32 -> Word32
shr1W32 (W32# a) = W32# (wordToWord32# (uncheckedShiftRL# (word32ToWord# a) 1#))

lsbW32 :: Word32 -> Bool
lsbW32 (W32# a) =
    case eqWord# (and# (word32ToWord# a) 1##) 1## of
        1# -> True
        _ -> False

andB :: Bool -> Bool -> Bool
andB True b = b
andB False _ = False

orB :: Bool -> Bool -> Bool
orB True _ = True
orB False b = b

--------------------------------------------------------------------------------
-- Flat SoA Encoding Constants
--------------------------------------------------------------------------------

-- | Tag for an unallocated or cancelled cell (@0@).
tagFree :: Word32
tagFree = w0

-- | Tag for a free boundary interface port (@1@).
tagRoot :: Word32
tagRoot = w1

-- | Tag for an eraser combinator (@2@).
tagEra :: Word32
tagEra = w2

-- | Tag for a constructor combinator (@3@).
tagCon :: Word32
tagCon = w3

-- | Tag for an unboxed 32-bit unsigned integer cell (@4@; payload in slot 3).
tagNum :: Word32
tagNum = w4

-- | Tag for a binary 32-bit operator cell (@5@; opcode in slot 3).
tagOp2 :: Word32
tagOp2 = w5

-- | Tag for a zero/nonzero conditional switch cell (@6@).
tagSwi :: Word32
tagSwi = w6

-- | Tag for a closed recursive template reference (@7@; @(len << 20) | base@ in slot 3).
tagRef :: Word32
tagRef = w7

-- | Tag for a lazy 1-ary closure (@8@; slot 1 = captured env, slot 3 = template ref).
tagClo :: Word32
tagClo = w8

-- | Tag for a 1-ary fused register-only scalar supercombinator (@9@; @(len << 20) | pc@ in slot 3).
tagSc1 :: Word32
tagSc1 = w9

-- | Tag for a 2-ary fused register-only scalar supercombinator (@10@; directory @fnId@ in slot 3).
tagSc2 :: Word32
tagSc2 = w10

-- | Base tag for curried unary operators (@16 + op@; curried lhs in slot 3).
tagOp1Base :: Word32
tagOp1Base = w16

-- | Base tag for curried 2-ary fused scalar supercombinators (@32 + fnId@; curried lhs in slot 3).
tagSc1CBase :: Word32
tagSc1CBase = w32

-- | Base tag for level-tagged duplicators (@64 + level@).
tagDupBase :: Word32
tagDupBase = w64

-- | Tag for a Phase-1 forwarding tombstone (@0xFFFFFFFE@).
tagFwd :: Word32
tagFwd = W32# (wordToWord32# 0xFFFFFFFE##)

-- | Sentinel for an unwired endpoint (@0xFFFFFFFF@).
epNone :: Word32
epNone = W32# (wordToWord32# 0xFFFFFFFF##)

-- | Template-only placeholder for the external partner wire of a @REF@ (@0xFFFFFFFE@).
epExt :: Word32
epExt = W32# (wordToWord32# 0xFFFFFFFE##)

-- | Level-tagged duplicator combinator tag (@64 + level@).
tagDup :: Word32 -> Word32
tagDup lvl = addW32 w64 lvl

-- | Pack @(tmplBase, tmplLen)@ into a @REF@ cell's 32-bit payload @(len << 20) | base@.
packRefPayload :: Word32 -> Word32 -> Word32
packRefPayload (W32# base) (W32# len) =
    W32# (wordToWord32# (or# (uncheckedShiftL# (word32ToWord# len) 20#) (and# (word32ToWord# base) 0x000FFFFF##)))

-- | Extract the template base cell index from a @REF@ payload.
refBase :: Word32 -> Word32
refBase (W32# pl) = W32# (wordToWord32# (and# (word32ToWord# pl) 0x000FFFFF##))

-- | Extract the template cell count from a @REF@ payload.
refLen :: Word32 -> Word32
refLen (W32# pl) = W32# (wordToWord32# (uncheckedShiftRL# (word32ToWord# pl) 20#))

-- | Binary 32-bit operator opcodes stored in @OP2@ and curried @OP1@ cells.
opAdd, opSub, opMul, opXor, opAnd, opOr, opLt, opEq, opShr, opShl, opMin, opMax :: Word32
opAdd = w0
opSub = w1
opMul = w2
opXor = w3
opAnd = w4
opOr = w5
opLt = w6
opEq = w7
opShr = w8
opShl = w9
opMin = w10
opMax = w11

-- | Right-immediate @OP1@ opcodes (@arg op imm@) for non-commutative operators.
opShrR, opShlR, opLtR :: Word32
opShrR = w12
opShlR = w13
opLtR = w14

-- | Scalar register-machine bytecode opcodes beyond binary ALU @0..11@.
scLoadImm, scSelect, scMov :: Word32
scLoadImm = w12
scSelect = w13
scMov = w14

{- | Pack a 4-register scalar bytecode instruction word.

Bit layout: @op:4 | isImm:1 | dst:2 | srcA:2 | srcB:2 | srcC:2@.
-}
packScInst :: Word32 -> Word32 -> Word32 -> Word32 -> Word32 -> Word32 -> Word32
packScInst (W32# op) (W32# imm) (W32# dst) (W32# sa) (W32# sb) (W32# sc) =
    let b0 = and# (word32ToWord# op) 15##
        b1 = uncheckedShiftL# (and# (word32ToWord# imm) 1##) 4#
        b2 = uncheckedShiftL# (and# (word32ToWord# dst) 3##) 5#
        b3 = uncheckedShiftL# (and# (word32ToWord# sa) 3##) 7#
        b4 = uncheckedShiftL# (and# (word32ToWord# sb) 3##) 9#
        b5 = uncheckedShiftL# (and# (word32ToWord# sc) 3##) 11#
     in W32# (wordToWord32# (or# (or# (or# b0 b1) (or# b2 b3)) (or# b4 b5)))

-- | Pack @(cellId, slot)@ into a 32-bit endpoint @(cellId << 2) | slot@.
packEp :: Word32 -> Word32 -> Word32
packEp (W32# c) (W32# s) =
    W32# (wordToWord32# (or# (uncheckedShiftL# (word32ToWord# c) 2#) (and# (word32ToWord# s) 3##)))

-- | Extract the cell identifier from a packed endpoint.
epCell :: Word32 -> Word32
epCell (W32# ep) = W32# (wordToWord32# (uncheckedShiftRL# (word32ToWord# ep) 2#))

-- | Extract the 2-bit port slot (@0 = SPrin@, @1 = SAux1@, @2 = SAux2@) from a packed endpoint.
epSlot :: Word32 -> Word32
epSlot (W32# ep) = W32# (wordToWord32# (and# (word32ToWord# ep) 3##))

--------------------------------------------------------------------------------
-- Total Fixed-Depth Binary Trie (Depth 22 -> up to 4,194,304 Port Entries)
--------------------------------------------------------------------------------

data Trie a
    = TEmpty
    | TLeaf a
    | TNode (Trie a) (Trie a)

trieDepth :: Nat
trieDepth =
    Succ
        ( Succ
            ( Succ
                ( Succ
                    ( Succ
                        ( Succ
                            ( Succ
                                ( Succ
                                    ( Succ
                                        ( Succ
                                            ( Succ
                                                (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

trieInsert :: forall a. Nat -> Word32 -> a -> Trie a -> Trie a
trieInsert Zero _ v _ = TLeaf v
trieInsert (Succ d) k v TEmpty =
    case lsbW32 k of
        False -> TNode (trieInsert d (shr1W32 k) v TEmpty) TEmpty
        True -> TNode TEmpty (trieInsert d (shr1W32 k) v TEmpty)
trieInsert (Succ d) k v (TLeaf _) =
    case lsbW32 k of
        False -> TNode (trieInsert d (shr1W32 k) v TEmpty) TEmpty
        True -> TNode TEmpty (trieInsert d (shr1W32 k) v TEmpty)
trieInsert (Succ d) k v (TNode l r) =
    case lsbW32 k of
        False -> TNode (trieInsert d (shr1W32 k) v l) r
        True -> TNode l (trieInsert d (shr1W32 k) v r)

trieLookup :: forall a. Nat -> Word32 -> a -> Trie a -> a
trieLookup _ _ def TEmpty = def
trieLookup _ _ _ (TLeaf v) = v
trieLookup Zero _ def (TNode _ _) = def
trieLookup (Succ d) k def (TNode l r) =
    case lsbW32 k of
        False -> trieLookup d (shr1W32 k) def l
        True -> trieLookup d (shr1W32 k) def r

trieFromList :: forall a. Word32 -> List a -> Trie a -> Trie a
trieFromList _ [] tr = tr
trieFromList idx (x : xs) tr = trieFromList (addW32 idx w1) xs (trieInsert trieDepth idx x tr)

trieToList :: forall a. Nat -> Word32 -> a -> Trie a -> List a
trieToList Zero _ _ _ = []
trieToList (Succ n) idx def tr =
    trieLookup trieDepth idx def tr : trieToList n (addW32 idx w1) def tr

--------------------------------------------------------------------------------
-- Total List Helpers
--------------------------------------------------------------------------------

revAppend :: forall a. List a -> List a -> List a
revAppend [] acc = acc
revAppend (x : xs) acc = revAppend xs (x : acc)

reverseL :: forall a. List a -> List a
reverseL xs = revAppend xs []

appendL :: forall a. List a -> List a -> List a
appendL [] ys = ys
appendL (x : xs) ys = x : appendL xs ys

concatL :: forall a. List (List a) -> List a
concatL [] = []
concatL (xs : xss) = appendL xs (concatL xss)

mapL :: forall a b. (a -> b) -> List a -> List b
mapL _ [] = []
mapL f (x : xs) = f x : mapL f xs

lengthNat :: forall a. List a -> Nat
lengthNat [] = Zero
lengthNat (_ : xs) = Succ (lengthNat xs)

addNat :: Nat -> Nat -> Nat
addNat Zero n = n
addNat (Succ m) n = Succ (addNat m n)

mul4Nat :: Nat -> Nat
mul4Nat Zero = Zero
mul4Nat (Succ n) = Succ (Succ (Succ (Succ (mul4Nat n))))

natToW32 :: Nat -> Word32
natToW32 Zero = w0
natToW32 (Succ n) = addW32 w1 (natToW32 n)

--------------------------------------------------------------------------------
-- Flat SoA Net Representation & Builders
--------------------------------------------------------------------------------

-- | Flat 32-bit SoA Interaction Net ready for GPU upload or CPU reduction.
data FlatINet = FlatINet
    { fiNumRoots :: Nat
    , fiRootCells :: List Word32
    , fiBookEnd :: Nat
    , fiMaxTmpl :: Nat
    , fiNumCells :: Nat
    , fiTags :: List Word32
    , fiPorts :: List Word32
    , fiActive :: List Word32
    , fiScalarCode :: List Word32
    }
    deriving (Eq, Show)

-- | Observable normal-form tree readout from a boundary port.
data ReadoutTree
    = RTFree Word32
    | RTCon ReadoutTree ReadoutTree
    | RTDup Word32 ReadoutTree ReadoutTree
    | RTEra
    | RTNum Word32
    | RTRef Word32
    | RTBack Word32
    | RTBlocked
    deriving (Eq, Show)

-- | Closed linear BCI combinator terms matching @compileBCIToINet@.
data BCITerm
    = TI
    | TB
    | TC
    | TApp BCITerm BCITerm
    deriving (Eq, Show)

data BuildState = BuildState
    { bsNextNat :: Nat
    , bsNextW32 :: Word32
    , bsTags :: Trie Word32
    , bsPorts :: Trie Word32
    }

emptyBuild :: BuildState
emptyBuild = BuildState Zero w0 TEmpty TEmpty

data AllocRes = AllocRes Word32 BuildState

allocCell :: Word32 -> BuildState -> AllocRes
allocCell tag st =
    let cid = bsNextW32 st
        st' =
            BuildState
                { bsNextNat = Succ (bsNextNat st)
                , bsNextW32 = addW32 cid w1
                , bsTags = trieInsert trieDepth cid tag (bsTags st)
                , bsPorts = bsPorts st
                }
     in AllocRes cid st'

connect :: Word32 -> Word32 -> BuildState -> BuildState
connect a b st =
    st
        { bsPorts =
            trieInsert trieDepth b a (trieInsert trieDepth a b (bsPorts st))
        }

discoverActiveTrie :: Nat -> Word32 -> Trie Word32 -> Trie Word32 -> List Word32 -> List Word32
discoverActiveTrie Zero _ _ _ acc = reverseL acc
discoverActiveTrie (Succ remN) c tagTr portTr acc =
    let t = trieLookup trieDepth c tagFree tagTr
        nextAcc =
            case andB (geW32 t tagEra) (neW32 t tagFwd) of
                False -> acc
                True ->
                    let p = trieLookup trieDepth (shl2W32 c) epNone portTr
                     in case andB (neW32 p epNone) (eqW32 (epSlot p) w0) of
                            False -> acc
                            True ->
                                let partner = epCell p
                                    pt = trieLookup trieDepth partner tagFree tagTr
                                 in case andB (ltW32 c partner) (andB (geW32 pt tagEra) (neW32 pt tagFwd)) of
                                        True -> partner : c : acc
                                        False -> acc
     in discoverActiveTrie remN (addW32 c w1) tagTr portTr nextAcc

nat4B :: Nat
nat4B = Succ (Succ (Succ (Succ Zero)))

finalizeBuild :: List Word32 -> BuildState -> FlatINet
finalizeBuild roots st =
    let nNat = bsNextNat st
        tags = trieToList nNat w0 tagFree (bsTags st)
        ports = trieToList (mul4Nat nNat) w0 epNone (bsPorts st)
        active = discoverActiveTrie nNat w0 (bsTags st) (bsPorts st) []
     in FlatINet
            { fiNumRoots = lengthNat roots
            , fiRootCells = roots
            , fiBookEnd = Zero
            , fiMaxTmpl = nat4B
            , fiNumCells = nNat
            , fiTags = tags
            , fiPorts = ports
            , fiActive = active
            , fiScalarCode = []
            }

compileBCIAt :: Word32 -> BCITerm -> BuildState -> BuildState
compileBCIAt outEp TI st0 =
    let AllocRes p st1 = allocCell tagCon st0
     in connect (packEp p w1) (packEp p w2) (connect outEp (packEp p w0) st1)
compileBCIAt outEp TB st0 =
    let AllocRes c0 st1 = allocCell tagCon st0
        AllocRes c1 st2 = allocCell tagCon st1
        AllocRes c2 st3 = allocCell tagCon st2
        AllocRes c3 st4 = allocCell tagCon st3
        AllocRes c4 st5 = allocCell tagCon st4
     in connect
            (packEp c3 w2)
            (packEp c2 w2)
            ( connect
                (packEp c4 w2)
                (packEp c3 w1)
                ( connect
                    (packEp c2 w1)
                    (packEp c4 w1)
                    ( connect
                        (packEp c1 w1)
                        (packEp c4 w0)
                        ( connect
                            (packEp c0 w1)
                            (packEp c3 w0)
                            ( connect
                                (packEp c1 w2)
                                (packEp c2 w0)
                                ( connect
                                    (packEp c0 w2)
                                    (packEp c1 w0)
                                    (connect outEp (packEp c0 w0) st5)
                                )
                            )
                        )
                    )
                )
            )
compileBCIAt outEp TC st0 =
    let AllocRes c0 st1 = allocCell tagCon st0
        AllocRes c1 st2 = allocCell tagCon st1
        AllocRes c2 st3 = allocCell tagCon st2
        AllocRes c3 st4 = allocCell tagCon st3
        AllocRes c4 st5 = allocCell tagCon st4
     in connect
            (packEp c4 w2)
            (packEp c2 w2)
            ( connect
                (packEp c1 w1)
                (packEp c4 w1)
                ( connect
                    (packEp c3 w2)
                    (packEp c4 w0)
                    ( connect
                        (packEp c2 w1)
                        (packEp c3 w1)
                        ( connect
                            (packEp c0 w1)
                            (packEp c3 w0)
                            ( connect
                                (packEp c1 w2)
                                (packEp c2 w0)
                                ( connect
                                    (packEp c0 w2)
                                    (packEp c1 w0)
                                    (connect outEp (packEp c0 w0) st5)
                                )
                            )
                        )
                    )
                )
            )
compileBCIAt outEp (TApp f a) st0 =
    let AllocRes appId st1 = allocCell tagCon st0
        st2 = connect outEp (packEp appId w2) st1
        st3 = compileBCIAt (packEp appId w0) f st2
     in compileBCIAt (packEp appId w1) a st3

-- | Compile a closed linear BCI term into a flat SoA Interaction Net rooted at cell @0@.
compileBCIToFlat :: BCITerm -> FlatINet
compileBCIToFlat term =
    let AllocRes r0 st1 = allocCell tagRoot emptyBuild
        st2 = compileBCIAt (packEp r0 w0) term st1
     in finalizeBuild (r0 : []) st2

-- | @DUP_0(I)@: duplicates the identity combinator across two roots (@CON-DUP@ + @DUP_0-DUP_0@).
netDupOfI :: FlatINet
netDupOfI =
    let AllocRes r0 st1 = allocCell tagRoot emptyBuild
        AllocRes r1 st2 = allocCell tagRoot st1
        AllocRes d0 st3 = allocCell (tagDup w0) st2
        st4 = connect (packEp r0 w0) (packEp d0 w1) (connect (packEp r1 w0) (packEp d0 w2) st3)
        st5 = compileBCIAt (packEp d0 w0) TI st4
     in finalizeBuild (r0 : r1 : []) st5

-- | @ERA(B I I)@: erases a compiled @B I I@ graph via cascading @ERA-CON@ rules.
netEraOfBII :: FlatINet
netEraOfBII =
    let AllocRes r0 st1 = allocCell tagRoot emptyBuild
        AllocRes e0 st2 = allocCell tagEra st1
        AllocRes eRoot st3 = allocCell tagEra st2
        st4 = connect (packEp r0 w0) (packEp eRoot w0) st3
        st5 = compileBCIAt (packEp e0 w0) (TApp (TApp TB TI) TI) st4
     in finalizeBuild (r0 : []) st5

buildChurch2At :: Word32 -> BuildState -> BuildState
buildChurch2At outEp st0 =
    let AllocRes lamF st1 = allocCell tagCon st0
        AllocRes lamX st2 = allocCell tagCon st1
        AllocRes dupF st3 = allocCell (tagDup w1) st2
        AllocRes app1 st4 = allocCell tagCon st3
        AllocRes app2 st5 = allocCell tagCon st4
     in connect
            outEp
            (packEp lamF w0)
            ( connect
                (packEp lamF w1)
                (packEp dupF w0)
                ( connect
                    (packEp lamF w2)
                    (packEp lamX w0)
                    ( connect
                        (packEp dupF w1)
                        (packEp app1 w0)
                        ( connect
                            (packEp dupF w2)
                            (packEp app2 w0)
                            ( connect
                                (packEp lamX w1)
                                (packEp app2 w1)
                                ( connect
                                    (packEp app2 w2)
                                    (packEp app1 w1)
                                    (connect (packEp app1 w2) (packEp lamX w2) st5)
                                )
                            )
                        )
                    )
                )
            )

{- | @DUP_0(Church2)@: duplicates Church numeral 2 across two roots, exercising
@CON-DUP@, distinct-level @DUP_0-DUP_1@ commutation, and same-level @DUP_0-DUP_0@ annihilation.
-}
netDupOfChurch2 :: FlatINet
netDupOfChurch2 =
    let AllocRes r0 st1 = allocCell tagRoot emptyBuild
        AllocRes r1 st2 = allocCell tagRoot st1
        AllocRes d0 st3 = allocCell (tagDup w0) st2
        st4 = connect (packEp r0 w0) (packEp d0 w1) (connect (packEp r1 w0) (packEp d0 w2) st3)
        st5 = buildChurch2At (packEp d0 w0) st4
     in finalizeBuild (r0 : r1 : []) st5

shiftEp :: Word32 -> Word32 -> Word32
shiftEp off ep =
    case orB (eqW32 ep epNone) (eqW32 ep epExt) of
        True -> ep
        False -> packEp (addW32 (epCell ep) off) (epSlot ep)

shiftPorts :: Word32 -> List Word32 -> List Word32
shiftPorts off (p0 : p1 : p2 : p3 : rest) =
    shiftEp off p0 : shiftEp off p1 : shiftEp off p2 : p3 : shiftPorts off rest
shiftPorts _ rest = rest

packBatchGo ::
    Nat ->
    Word32 ->
    List (List Word32) ->
    List (List Word32) ->
    List (List Word32) ->
    List (List Word32) ->
    List FlatINet ->
    FlatINet
packBatchGo cellNat _ rootAcc tagAcc portAcc actAcc [] =
    let roots = concatL (reverseL rootAcc)
     in FlatINet
            { fiNumRoots = lengthNat roots
            , fiRootCells = roots
            , fiBookEnd = Zero
            , fiMaxTmpl = nat4B
            , fiNumCells = cellNat
            , fiTags = concatL (reverseL tagAcc)
            , fiPorts = concatL (reverseL portAcc)
            , fiActive = concatL (reverseL actAcc)
            , fiScalarCode = []
            }
packBatchGo cellNat cellOff rootAcc tagAcc portAcc actAcc (net : rest) =
    let roots' = mapL (addW32 cellOff) (fiRootCells net)
        ports' = shiftPorts cellOff (fiPorts net)
        act' = mapL (addW32 cellOff) (fiActive net)
        nextNat = addNat cellNat (fiNumCells net)
        nextOff = addW32 cellOff (natToW32 (fiNumCells net))
     in packBatchGo nextNat nextOff (roots' : rootAcc) (fiTags net : tagAcc) (ports' : portAcc) (act' : actAcc) rest

-- | Pack independent @FlatINet@s into one contiguous flat SoA arena for parallel GPU reduction.
packBatchNets :: List FlatINet -> FlatINet
packBatchNets nets = packBatchGo Zero w0 [] [] [] [] nets

--------------------------------------------------------------------------------
-- Total CPU Reference Lafont Reducer (Exact Match to GPU Two-Phase Kernels)
--------------------------------------------------------------------------------

-- | Result of pure CPU reference Lafont reduction.
data CPUResult = CPUResult
    { cpuTags :: List Word32
    , cpuPorts :: List Word32
    , cpuFinalCells :: Nat
    , cpuSupersteps :: Nat
    , cpuInteractions :: Nat
    }
    deriving (Eq, Show)

data Phase1State = Phase1State
    { p1CellsNat :: Nat
    , p1CellsW32 :: Word32
    , p1Tags :: Trie Word32
    , p1Ports :: Trie Word32
    , p1Fwd :: Trie Word32
    , p1Scalar :: Trie Word32
    , p1Fired :: Nat
    }

isOp1TagW32 :: Word32 -> Bool
isOp1TagW32 t = andB (geW32 t tagOp1Base) (ltW32 t tagSc1CBase)

isSc1CTagW32 :: Word32 -> Bool
isSc1CTagW32 t = andB (geW32 t tagSc1CBase) (ltW32 t tagDupBase)

isUnaryTagW32 :: Word32 -> Bool
isUnaryTagW32 t =
    orB
        (orB (isOp1TagW32 t) (isSc1CTagW32 t))
        (orB (eqW32 t tagClo) (eqW32 t tagSc1))

getReg4 :: Word32 -> Word32 -> Word32 -> Word32 -> Word32 -> Word32
getReg4 idx r0 r1 r2 r3 =
    case eqW32 idx w0 of
        True -> r0
        False -> case eqW32 idx w1 of
            True -> r1
            False -> case eqW32 idx w2 of
                True -> r2
                False -> r3

execScalarTrie ::
    Nat ->
    Trie Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32
execScalarTrie Zero _ _ _ r0 _ _ _ = r0
execScalarTrie (Succ fuel) codeTr pc scEnd r0 r1 r2 r3 =
    case ltW32 pc scEnd of
        False -> r0
        True ->
            let ins = trieLookup trieDepth pc w0 codeTr
                pc1 = addW32 pc w1
                op = andW32 ins (W32# (wordToWord32# 15##))
                isImm = andW32 (shrVarW32 ins w4) w1
                dst = andW32 (shrVarW32 ins w5) w3
                srcA = andW32 (shrVarW32 ins w7) w3
                srcB = andW32 (shrVarW32 ins w9) w3
                srcC = andW32 (shrVarW32 ins w11) w3
                va = getReg4 srcA r0 r1 r2 r3
                vbReg = getReg4 srcB r0 r1 r2 r3
                vc = getReg4 srcC r0 r1 r2 r3
                immWord = trieLookup trieDepth pc1 w0 codeTr
                pc2 = addW32 pc1 w1
                stepRes =
                    case eqW32 op scLoadImm of
                        True -> immWord
                        False -> case eqW32 op scSelect of
                            True -> case neW32 vc w0 of
                                True -> va
                                False -> vbReg
                            False -> case eqW32 op scMov of
                                True -> va
                                False ->
                                    let vb = case neW32 isImm w0 of
                                            True -> immWord
                                            False -> vbReg
                                     in evalOpW32 op va vb
                nextPc =
                    case orB (eqW32 op scLoadImm) (andB (ltW32 op scLoadImm) (neW32 isImm w0)) of
                        True -> pc2
                        False -> pc1
                r0' = case eqW32 dst w0 of
                    True -> stepRes
                    False -> r0
                r1' = case eqW32 dst w1 of
                    True -> stepRes
                    False -> r1
                r2' = case eqW32 dst w2 of
                    True -> stepRes
                    False -> r2
                r3' = case eqW32 dst w3 of
                    True -> stepRes
                    False -> r3
             in execScalarTrie fuel codeTr nextPc scEnd r0' r1' r2' r3'

-- | Execute a slice @[pc, pc + len)@ of scalar register bytecode on @(arg0, arg1)@.
execScalarCode :: List Word32 -> Word32 -> Word32 -> Word32 -> Word32 -> Word32
execScalarCode code pc len arg0 arg1 =
    let codeTr = trieFromList w0 code TEmpty
     in execScalarTrie maxTmplFuel codeTr pc (addW32 pc len) arg0 arg1 w0 w0

evalOpW32 :: Word32 -> Word32 -> Word32 -> Word32
evalOpW32 op x y =
    case eqW32 op opAdd of
        True -> addW32 x y
        False -> case eqW32 op opSub of
            True -> subW32 x y
            False -> case eqW32 op opMul of
                True -> mulW32 x y
                False -> case eqW32 op opXor of
                    True -> xorW32 x y
                    False -> case eqW32 op opAnd of
                        True -> andW32 x y
                        False -> case eqW32 op opOr of
                            True -> orW32 x y
                            False -> case eqW32 op opLt of
                                True -> case ltW32 x y of
                                    True -> w1
                                    False -> w0
                                False -> case eqW32 op opEq of
                                    True -> case eqW32 x y of
                                        True -> w1
                                        False -> w0
                                    False -> case eqW32 op opShr of
                                        True -> shrVarW32 x y
                                        False -> case eqW32 op opShl of
                                            True -> shlVarW32 x y
                                            False -> case eqW32 op opMin of
                                                True -> case ltW32 x y of
                                                    True -> x
                                                    False -> y
                                                False -> case eqW32 op opMax of
                                                    True -> case ltW32 x y of
                                                        True -> y
                                                        False -> x
                                                    False -> case eqW32 op opShrR of
                                                        True -> shrVarW32 y x
                                                        False -> case eqW32 op opShlR of
                                                            True -> shlVarW32 y x
                                                            False -> case ltW32 y x of
                                                                True -> w1
                                                                False -> w0

w32ToNatFuel :: Nat -> Word32 -> Nat
w32ToNatFuel Zero _ = Zero
w32ToNatFuel (Succ fuel) w =
    case eqW32 w w0 of
        True -> Zero
        False -> Succ (w32ToNatFuel fuel (subW32 w w1))

subNat :: Nat -> Nat -> Nat
subNat m Zero = m
subNat Zero (Succ _) = Zero
subNat (Succ m) (Succ n) = subNat m n

applyEraBin :: Word32 -> Word32 -> Phase1State -> Phase1State
applyEraBin eC bC st =
    let eL = p1CellsW32 st
        eR = addW32 eL w1
        b1 = trieLookup trieDepth (packEp bC w1) epNone (p1Ports st)
        b2 = trieLookup trieDepth (packEp bC w2) epNone (p1Ports st)
        t1 = trieInsert trieDepth eL tagEra (p1Tags st)
        t2 = trieInsert trieDepth eR tagEra t1
        t3 = trieInsert trieDepth eC tagFree t2
        t4 = trieInsert trieDepth bC tagFwd t3
        p1 = trieInsert trieDepth (packEp eL w0) b1 (p1Ports st)
        p2 = trieInsert trieDepth (packEp eL w1) epNone p1
        p3 = trieInsert trieDepth (packEp eL w2) epNone p2
        p4 = trieInsert trieDepth (packEp eL w3) w0 p3
        p5 = trieInsert trieDepth (packEp eR w0) b2 p4
        p6 = trieInsert trieDepth (packEp eR w1) epNone p5
        p7 = trieInsert trieDepth (packEp eR w2) epNone p6
        p8 = trieInsert trieDepth (packEp eR w3) w0 p7
        f1 = trieInsert trieDepth (packEp bC w1) (packEp eL w0) (p1Fwd st)
        f2 = trieInsert trieDepth (packEp bC w2) (packEp eR w0) f1
     in st
            { p1CellsNat = Succ (Succ (p1CellsNat st))
            , p1CellsW32 = addW32 eL w2
            , p1Tags = t4
            , p1Ports = p8
            , p1Fwd = f2
            , p1Fired = Succ (p1Fired st)
            }

applyEraAny :: Word32 -> Word32 -> Word32 -> Phase1State -> Phase1State
applyEraAny eC oC oT st =
    case orB (eqW32 oT tagNum) (eqW32 oT tagRef) of
        True ->
            st
                { p1Tags = trieInsert trieDepth oC tagFree (trieInsert trieDepth eC tagFree (p1Tags st))
                , p1Fired = Succ (p1Fired st)
                }
        False ->
            case isUnaryTagW32 oT of
                True ->
                    let e1 = p1CellsW32 st
                        o1 = trieLookup trieDepth (packEp oC w1) epNone (p1Ports st)
                        t1 = trieInsert trieDepth e1 tagEra (p1Tags st)
                        t2 = trieInsert trieDepth eC tagFree t1
                        t3 = trieInsert trieDepth oC tagFwd t2
                        p1 = trieInsert trieDepth (packEp e1 w0) o1 (p1Ports st)
                        p2 = trieInsert trieDepth (packEp e1 w1) epNone p1
                        p3 = trieInsert trieDepth (packEp e1 w2) epNone p2
                        p4 = trieInsert trieDepth (packEp e1 w3) w0 p3
                        f1 = trieInsert trieDepth (packEp oC w1) (packEp e1 w0) (p1Fwd st)
                     in st
                            { p1CellsNat = Succ (p1CellsNat st)
                            , p1CellsW32 = addW32 e1 w1
                            , p1Tags = t3
                            , p1Ports = p4
                            , p1Fwd = f1
                            , p1Fired = Succ (p1Fired st)
                            }
                False -> applyEraBin eC oC st

applyDupNullary :: Word32 -> Word32 -> Phase1State -> Phase1State
applyDupNullary dupC nullC st =
    let tNull = trieLookup trieDepth nullC tagFree (p1Tags st)
        pNull = trieLookup trieDepth (packEp nullC w3) w0 (p1Ports st)
        cL = p1CellsW32 st
        cR = addW32 cL w1
        d1 = trieLookup trieDepth (packEp dupC w1) epNone (p1Ports st)
        d2 = trieLookup trieDepth (packEp dupC w2) epNone (p1Ports st)
        t1 = trieInsert trieDepth cL tNull (p1Tags st)
        t2 = trieInsert trieDepth cR tNull t1
        t3 = trieInsert trieDepth nullC tagFree t2
        t4 = trieInsert trieDepth dupC tagFwd t3
        p1 = trieInsert trieDepth (packEp cL w0) d1 (p1Ports st)
        p2 = trieInsert trieDepth (packEp cL w1) epNone p1
        p3 = trieInsert trieDepth (packEp cL w2) epNone p2
        p4 = trieInsert trieDepth (packEp cL w3) pNull p3
        p5 = trieInsert trieDepth (packEp cR w0) d2 p4
        p6 = trieInsert trieDepth (packEp cR w1) epNone p5
        p7 = trieInsert trieDepth (packEp cR w2) epNone p6
        p8 = trieInsert trieDepth (packEp cR w3) pNull p7
        f1 = trieInsert trieDepth (packEp dupC w1) (packEp cL w0) (p1Fwd st)
        f2 = trieInsert trieDepth (packEp dupC w2) (packEp cR w0) f1
     in st
            { p1CellsNat = Succ (Succ (p1CellsNat st))
            , p1CellsW32 = addW32 cL w2
            , p1Tags = t4
            , p1Ports = p8
            , p1Fwd = f2
            , p1Fired = Succ (p1Fired st)
            }

applyDupUnary :: Word32 -> Word32 -> Word32 -> Phase1State -> Phase1State
applyDupUnary dupC op1C op1T st =
    let p1Pay = trieLookup trieDepth (packEp op1C w3) w0 (p1Ports st)
        tDup = trieLookup trieDepth dupC tagFree (p1Tags st)
        d1 = trieLookup trieDepth (packEp dupC w1) epNone (p1Ports st)
        d2 = trieLookup trieDepth (packEp dupC w2) epNone (p1Ports st)
        o1 = trieLookup trieDepth (packEp op1C w1) epNone (p1Ports st)
        oL = p1CellsW32 st
        oR = addW32 oL w1
        dRes = addW32 oL w2
        t1 = trieInsert trieDepth oL op1T (p1Tags st)
        t2 = trieInsert trieDepth oR op1T t1
        t3 = trieInsert trieDepth dRes tDup t2
        t4 = trieInsert trieDepth dupC tagFwd t3
        t5 = trieInsert trieDepth op1C tagFwd t4
        p0 = p1Ports st
        p1 = trieInsert trieDepth (packEp oL w0) d1 p0
        p2 = trieInsert trieDepth (packEp oL w1) (packEp dRes w1) p1
        p3 = trieInsert trieDepth (packEp oL w2) epNone p2
        p4 = trieInsert trieDepth (packEp oL w3) p1Pay p3
        p5 = trieInsert trieDepth (packEp oR w0) d2 p4
        p6 = trieInsert trieDepth (packEp oR w1) (packEp dRes w2) p5
        p7 = trieInsert trieDepth (packEp oR w2) epNone p6
        p8 = trieInsert trieDepth (packEp oR w3) p1Pay p7
        p9 = trieInsert trieDepth (packEp dRes w0) o1 p8
        p10 = trieInsert trieDepth (packEp dRes w1) (packEp oL w1) p9
        p11 = trieInsert trieDepth (packEp dRes w2) (packEp oR w1) p10
        p12 = trieInsert trieDepth (packEp dRes w3) w0 p11
        f1 = trieInsert trieDepth (packEp dupC w1) (packEp oL w0) (p1Fwd st)
        f2 = trieInsert trieDepth (packEp dupC w2) (packEp oR w0) f1
        f3 = trieInsert trieDepth (packEp op1C w1) (packEp dRes w0) f2
     in st
            { p1CellsNat = Succ (Succ (Succ (p1CellsNat st)))
            , p1CellsW32 = addW32 oL w3
            , p1Tags = t5
            , p1Ports = p12
            , p1Fwd = f3
            , p1Fired = Succ (p1Fired st)
            }

copyRefSlot ::
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Trie Word32 ->
    Trie Word32 ->
    Phase1State ->
    Phase1State
copyRefSlot refC otherC allocBase src dst slot origPorts _ st =
    let tp = trieLookup trieDepth (packEp src slot) epNone origPorts
     in case eqW32 tp epNone of
            True -> st{p1Ports = trieInsert trieDepth (packEp dst slot) epNone (p1Ports st)}
            False ->
                case eqW32 tp epExt of
                    True ->
                        st
                            { p1Ports = trieInsert trieDepth (packEp dst slot) (packEp otherC w0) (p1Ports st)
                            , p1Fwd = trieInsert trieDepth (packEp refC w0) (packEp dst slot) (p1Fwd st)
                            }
                    False ->
                        let reloc = packEp (addW32 allocBase (epCell tp)) (epSlot tp)
                         in st{p1Ports = trieInsert trieDepth (packEp dst slot) reloc (p1Ports st)}

copyRefCells ::
    Nat ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Trie Word32 ->
    Trie Word32 ->
    Phase1State ->
    Phase1State
copyRefCells Zero _ _ _ _ _ _ _ st = st
copyRefCells (Succ remN) i tBase allocBase refC otherC origTags origPorts st =
    let src = addW32 tBase i
        dst = addW32 allocBase i
        st0 =
            st
                { p1Tags = trieInsert trieDepth dst (trieLookup trieDepth src tagFree origTags) (p1Tags st)
                , p1Ports = trieInsert trieDepth (packEp dst w3) (trieLookup trieDepth (packEp src w3) w0 origPorts) (p1Ports st)
                }
        st1 = copyRefSlot refC otherC allocBase src dst w0 origPorts origTags st0
        st2 = copyRefSlot refC otherC allocBase src dst w1 origPorts origTags st1
        st3 = copyRefSlot refC otherC allocBase src dst w2 origPorts origTags st2
     in copyRefCells remN (addW32 i w1) tBase allocBase refC otherC origTags origPorts st3

maxTmplFuel :: Nat
maxTmplFuel =
    let n16 = Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))))))))))
        n64 = addNat (addNat n16 n16) (addNat n16 n16)
        n256 = addNat (addNat n64 n64) (addNat n64 n64)
     in addNat n256 n256

applyRefUnfold :: Word32 -> Word32 -> Phase1State -> Phase1State
applyRefUnfold refC otherC st =
    let pl = trieLookup trieDepth (packEp refC w3) w0 (p1Ports st)
        tBase = refBase pl
        tLenW = refLen pl
        tLenN = w32ToNatFuel maxTmplFuel tLenW
        allocBase = p1CellsW32 st
        st1 = copyRefCells tLenN w0 tBase allocBase refC otherC (p1Tags st) (p1Ports st) st
     in st1
            { p1CellsNat = addNat (p1CellsNat st) tLenN
            , p1CellsW32 = addW32 allocBase tLenW
            , p1Tags = trieInsert trieDepth refC tagFwd (p1Tags st1)
            , p1Fired = Succ (p1Fired st)
            }

copyCloSlot ::
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Trie Word32 ->
    Phase1State ->
    Phase1State
copyCloSlot appEnv allocBase src dst slot origPorts st =
    let tp = trieLookup trieDepth (packEp src slot) epNone origPorts
     in case eqW32 tp epNone of
            True -> st{p1Ports = trieInsert trieDepth (packEp dst slot) epNone (p1Ports st)}
            False ->
                case eqW32 tp epExt of
                    True ->
                        let p1 = trieInsert trieDepth (packEp dst slot) (packEp appEnv w0) (p1Ports st)
                            p2 = trieInsert trieDepth (packEp appEnv w0) (packEp dst slot) p1
                         in st{p1Ports = p2}
                    False ->
                        let reloc = packEp (addW32 allocBase (epCell tp)) (epSlot tp)
                         in st{p1Ports = trieInsert trieDepth (packEp dst slot) reloc (p1Ports st)}

copyCloCells ::
    Nat ->
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    Trie Word32 ->
    Trie Word32 ->
    Phase1State ->
    Phase1State
copyCloCells Zero _ _ _ _ _ _ st = st
copyCloCells (Succ remN) i tBase allocBase appEnv origTags origPorts st =
    let src = addW32 tBase i
        dst = addW32 allocBase i
        st0 =
            st
                { p1Tags = trieInsert trieDepth dst (trieLookup trieDepth src tagFree origTags) (p1Tags st)
                , p1Ports = trieInsert trieDepth (packEp dst w3) (trieLookup trieDepth (packEp src w3) w0 origPorts) (p1Ports st)
                }
        st1 = copyCloSlot appEnv allocBase src dst w0 origPorts st0
        st2 = copyCloSlot appEnv allocBase src dst w1 origPorts st1
        st3 = copyCloSlot appEnv allocBase src dst w2 origPorts st2
     in copyCloCells remN (addW32 i w1) tBase allocBase appEnv origTags origPorts st3

applyCloUnfold :: Word32 -> Word32 -> Phase1State -> Phase1State
applyCloUnfold cloC otherC st =
    let pl = trieLookup trieDepth (packEp cloC w3) w0 (p1Ports st)
        envEp = trieLookup trieDepth (packEp cloC w1) epNone (p1Ports st)
        tBase = refBase pl
        tLenW = refLen pl
        tLenN = w32ToNatFuel maxTmplFuel tLenW
        allocBase = p1CellsW32 st
        appEnv = addW32 allocBase tLenW
        st0 =
            st
                { p1Tags = trieInsert trieDepth appEnv tagCon (p1Tags st)
                , p1Ports =
                    trieInsert
                        trieDepth
                        (packEp appEnv w3)
                        w0
                        ( trieInsert
                            trieDepth
                            (packEp appEnv w2)
                            (packEp otherC w0)
                            ( trieInsert
                                trieDepth
                                (packEp appEnv w1)
                                envEp
                                (trieInsert trieDepth (packEp appEnv w0) epNone (p1Ports st))
                            )
                        )
                }
        st1 = copyCloCells tLenN w0 tBase allocBase appEnv (p1Tags st) (p1Ports st) st0
        f1 = trieInsert trieDepth (packEp cloC w0) (packEp appEnv w2) (p1Fwd st1)
        f2 = trieInsert trieDepth (packEp cloC w1) (packEp appEnv w1) f1
     in st1
            { p1CellsNat = Succ (addNat (p1CellsNat st) tLenN)
            , p1CellsW32 = addW32 appEnv w1
            , p1Tags = trieInsert trieDepth cloC tagFwd (p1Tags st1)
            , p1Fwd = f2
            , p1Fired = Succ (p1Fired st)
            }

applyNumOp2 :: Word32 -> Word32 -> Phase1State -> Phase1State
applyNumOp2 numC op2C st =
    let vx = trieLookup trieDepth (packEp numC w3) w0 (p1Ports st)
        op = trieLookup trieDepth (packEp op2C w3) w0 (p1Ports st)
        y = trieLookup trieDepth (packEp op2C w1) epNone (p1Ports st)
        res = trieLookup trieDepth (packEp op2C w2) epNone (p1Ports st)
        c = p1CellsW32 st
        t1 = trieInsert trieDepth c (addW32 tagOp1Base op) (p1Tags st)
        t2 = trieInsert trieDepth numC tagFree t1
        t3 = trieInsert trieDepth op2C tagFwd t2
        p1 = trieInsert trieDepth (packEp c w0) y (p1Ports st)
        p2 = trieInsert trieDepth (packEp c w1) res p1
        p3 = trieInsert trieDepth (packEp c w2) epNone p2
        p4 = trieInsert trieDepth (packEp c w3) vx p3
        f1 = trieInsert trieDepth (packEp op2C w1) (packEp c w0) (p1Fwd st)
        f2 = trieInsert trieDepth (packEp op2C w2) (packEp c w1) f1
     in st
            { p1CellsNat = Succ (p1CellsNat st)
            , p1CellsW32 = addW32 c w1
            , p1Tags = t3
            , p1Ports = p4
            , p1Fwd = f2
            , p1Fired = Succ (p1Fired st)
            }

applyNumOp1 :: Word32 -> Word32 -> Word32 -> Phase1State -> Phase1State
applyNumOp1 numC op1C op1T st =
    let vx = trieLookup trieDepth (packEp op1C w3) w0 (p1Ports st)
        vy = trieLookup trieDepth (packEp numC w3) w0 (p1Ports st)
        op = subW32 op1T tagOp1Base
        outVal = evalOpW32 op vx vy
        resEp = trieLookup trieDepth (packEp op1C w1) epNone (p1Ports st)
        c = p1CellsW32 st
        t1 = trieInsert trieDepth c tagNum (p1Tags st)
        t2 = trieInsert trieDepth numC tagFree t1
        t3 = trieInsert trieDepth op1C tagFwd t2
        p1 = trieInsert trieDepth (packEp c w0) resEp (p1Ports st)
        p2 = trieInsert trieDepth (packEp c w1) epNone p1
        p3 = trieInsert trieDepth (packEp c w2) epNone p2
        p4 = trieInsert trieDepth (packEp c w3) outVal p3
        f1 = trieInsert trieDepth (packEp op1C w1) (packEp c w0) (p1Fwd st)
     in st
            { p1CellsNat = Succ (p1CellsNat st)
            , p1CellsW32 = addW32 c w1
            , p1Tags = t3
            , p1Ports = p4
            , p1Fwd = f1
            , p1Fired = Succ (p1Fired st)
            }

applyNumSc1 :: Word32 -> Word32 -> Phase1State -> Phase1State
applyNumSc1 numC scC st =
    let arg0 = trieLookup trieDepth (packEp numC w3) w0 (p1Ports st)
        desc = trieLookup trieDepth (packEp scC w3) w0 (p1Ports st)
        pc = refBase desc
        len = refLen desc
        outVal = execScalarTrie maxTmplFuel (p1Scalar st) pc (addW32 pc len) arg0 w0 w0 w0
        resEp = trieLookup trieDepth (packEp scC w1) epNone (p1Ports st)
        c = p1CellsW32 st
        t1 = trieInsert trieDepth c tagNum (p1Tags st)
        t2 = trieInsert trieDepth numC tagFree t1
        t3 = trieInsert trieDepth scC tagFwd t2
        p1 = trieInsert trieDepth (packEp c w0) resEp (p1Ports st)
        p2 = trieInsert trieDepth (packEp c w1) epNone p1
        p3 = trieInsert trieDepth (packEp c w2) epNone p2
        p4 = trieInsert trieDepth (packEp c w3) outVal p3
        f1 = trieInsert trieDepth (packEp scC w1) (packEp c w0) (p1Fwd st)
     in st
            { p1CellsNat = Succ (p1CellsNat st)
            , p1CellsW32 = addW32 c w1
            , p1Tags = t3
            , p1Ports = p4
            , p1Fwd = f1
            , p1Fired = Succ (p1Fired st)
            }

applyNumSc2 :: Word32 -> Word32 -> Phase1State -> Phase1State
applyNumSc2 numC sc2C st =
    let vx = trieLookup trieDepth (packEp numC w3) w0 (p1Ports st)
        fnId = trieLookup trieDepth (packEp sc2C w3) w0 (p1Ports st)
        y = trieLookup trieDepth (packEp sc2C w1) epNone (p1Ports st)
        res = trieLookup trieDepth (packEp sc2C w2) epNone (p1Ports st)
        c = p1CellsW32 st
        t1 = trieInsert trieDepth c (addW32 tagSc1CBase fnId) (p1Tags st)
        t2 = trieInsert trieDepth numC tagFree t1
        t3 = trieInsert trieDepth sc2C tagFwd t2
        p1 = trieInsert trieDepth (packEp c w0) y (p1Ports st)
        p2 = trieInsert trieDepth (packEp c w1) res p1
        p3 = trieInsert trieDepth (packEp c w2) epNone p2
        p4 = trieInsert trieDepth (packEp c w3) vx p3
        f1 = trieInsert trieDepth (packEp sc2C w1) (packEp c w0) (p1Fwd st)
        f2 = trieInsert trieDepth (packEp sc2C w2) (packEp c w1) f1
     in st
            { p1CellsNat = Succ (p1CellsNat st)
            , p1CellsW32 = addW32 c w1
            , p1Tags = t3
            , p1Ports = p4
            , p1Fwd = f2
            , p1Fired = Succ (p1Fired st)
            }

applyNumSc1C :: Word32 -> Word32 -> Word32 -> Phase1State -> Phase1State
applyNumSc1C numC sc1cC sc1cT st =
    let vx = trieLookup trieDepth (packEp sc1cC w3) w0 (p1Ports st)
        vy = trieLookup trieDepth (packEp numC w3) w0 (p1Ports st)
        fnId = subW32 sc1cT tagSc1CBase
        desc = trieLookup trieDepth fnId w0 (p1Scalar st)
        pc = refBase desc
        len = refLen desc
        outVal = execScalarTrie maxTmplFuel (p1Scalar st) pc (addW32 pc len) vx vy w0 w0
        resEp = trieLookup trieDepth (packEp sc1cC w1) epNone (p1Ports st)
        c = p1CellsW32 st
        t1 = trieInsert trieDepth c tagNum (p1Tags st)
        t2 = trieInsert trieDepth numC tagFree t1
        t3 = trieInsert trieDepth sc1cC tagFwd t2
        p1 = trieInsert trieDepth (packEp c w0) resEp (p1Ports st)
        p2 = trieInsert trieDepth (packEp c w1) epNone p1
        p3 = trieInsert trieDepth (packEp c w2) epNone p2
        p4 = trieInsert trieDepth (packEp c w3) outVal p3
        f1 = trieInsert trieDepth (packEp sc1cC w1) (packEp c w0) (p1Fwd st)
     in st
            { p1CellsNat = Succ (p1CellsNat st)
            , p1CellsW32 = addW32 c w1
            , p1Tags = t3
            , p1Ports = p4
            , p1Fwd = f1
            , p1Fired = Succ (p1Fired st)
            }

applyNumSwi :: Word32 -> Word32 -> Phase1State -> Phase1State
applyNumSwi numC swiC st =
    let vk = trieLookup trieDepth (packEp numC w3) w0 (p1Ports st)
        br = trieLookup trieDepth (packEp swiC w1) epNone (p1Ports st)
        out = trieLookup trieDepth (packEp swiC w2) epNone (p1Ports st)
     in case eqW32 vk w0 of
            True ->
                let sel = p1CellsW32 st
                    er = addW32 sel w1
                    t1 = trieInsert trieDepth sel tagCon (p1Tags st)
                    t2 = trieInsert trieDepth er tagEra t1
                    t3 = trieInsert trieDepth numC tagFree t2
                    t4 = trieInsert trieDepth swiC tagFwd t3
                    p0 = p1Ports st
                    p1 = trieInsert trieDepth (packEp sel w0) br p0
                    p2 = trieInsert trieDepth (packEp sel w1) out p1
                    p3 = trieInsert trieDepth (packEp sel w2) (packEp er w0) p2
                    p4 = trieInsert trieDepth (packEp sel w3) w0 p3
                    p5 = trieInsert trieDepth (packEp er w0) (packEp sel w2) p4
                    p6 = trieInsert trieDepth (packEp er w1) epNone p5
                    p7 = trieInsert trieDepth (packEp er w2) epNone p6
                    p8 = trieInsert trieDepth (packEp er w3) w0 p7
                    f1 = trieInsert trieDepth (packEp swiC w1) (packEp sel w0) (p1Fwd st)
                    f2 = trieInsert trieDepth (packEp swiC w2) (packEp sel w1) f1
                 in st
                        { p1CellsNat = Succ (Succ (p1CellsNat st))
                        , p1CellsW32 = addW32 sel w2
                        , p1Tags = t4
                        , p1Ports = p8
                        , p1Fwd = f2
                        , p1Fired = Succ (p1Fired st)
                        }
            False ->
                let sel = p1CellsW32 st
                    er = addW32 sel w1
                    app = addW32 sel w2
                    pr = addW32 sel w3
                    t1 = trieInsert trieDepth sel tagCon (p1Tags st)
                    t2 = trieInsert trieDepth er tagEra t1
                    t3 = trieInsert trieDepth app tagCon t2
                    t4 = trieInsert trieDepth pr tagNum t3
                    t5 = trieInsert trieDepth numC tagFree t4
                    t6 = trieInsert trieDepth swiC tagFwd t5
                    p0 = p1Ports st
                    p1 = trieInsert trieDepth (packEp sel w0) br p0
                    p2 = trieInsert trieDepth (packEp sel w1) (packEp er w0) p1
                    p3 = trieInsert trieDepth (packEp sel w2) (packEp app w0) p2
                    p4 = trieInsert trieDepth (packEp sel w3) w0 p3
                    p5 = trieInsert trieDepth (packEp er w0) (packEp sel w1) p4
                    p6 = trieInsert trieDepth (packEp er w1) epNone p5
                    p7 = trieInsert trieDepth (packEp er w2) epNone p6
                    p8 = trieInsert trieDepth (packEp er w3) w0 p7
                    p9 = trieInsert trieDepth (packEp app w0) (packEp sel w2) p8
                    p10 = trieInsert trieDepth (packEp app w1) (packEp pr w0) p9
                    p11 = trieInsert trieDepth (packEp app w2) out p10
                    p12 = trieInsert trieDepth (packEp app w3) w0 p11
                    p13 = trieInsert trieDepth (packEp pr w0) (packEp app w1) p12
                    p14 = trieInsert trieDepth (packEp pr w1) epNone p13
                    p15 = trieInsert trieDepth (packEp pr w2) epNone p14
                    p16 = trieInsert trieDepth (packEp pr w3) (subW32 vk w1) p15
                    f1 = trieInsert trieDepth (packEp swiC w1) (packEp sel w0) (p1Fwd st)
                    f2 = trieInsert trieDepth (packEp swiC w2) (packEp app w2) f1
                 in st
                        { p1CellsNat = Succ (Succ (Succ (Succ (p1CellsNat st))))
                        , p1CellsW32 = addW32 sel w4
                        , p1Tags = t6
                        , p1Ports = p16
                        , p1Fwd = f2
                        , p1Fired = Succ (p1Fired st)
                        }

applyNumInteract :: Word32 -> Word32 -> Word32 -> Phase1State -> Phase1State
applyNumInteract numC otherC otherT st =
    case geW32 otherT tagDupBase of
        True -> applyDupNullary otherC numC st
        False ->
            case eqW32 otherT tagOp2 of
                True -> applyNumOp2 numC otherC st
                False ->
                    case isOp1TagW32 otherT of
                        True -> applyNumOp1 numC otherC otherT st
                        False ->
                            case eqW32 otherT tagSc1 of
                                True -> applyNumSc1 numC otherC st
                                False ->
                                    case eqW32 otherT tagSc2 of
                                        True -> applyNumSc2 numC otherC st
                                        False ->
                                            case isSc1CTagW32 otherT of
                                                True -> applyNumSc1C numC otherC otherT st
                                                False ->
                                                    case eqW32 otherT tagSwi of
                                                        True -> applyNumSwi numC otherC st
                                                        False ->
                                                            st
                                                                { p1Tags = trieInsert trieDepth otherC tagFree (trieInsert trieDepth numC tagFree (p1Tags st))
                                                                , p1Fired = Succ (p1Fired st)
                                                                }

applyRewritePair :: Word32 -> Word32 -> Phase1State -> Phase1State
applyRewritePair u v st =
    let tU = trieLookup trieDepth u tagFree (p1Tags st)
        tV = trieLookup trieDepth v tagFree (p1Tags st)
        u1 = trieLookup trieDepth (packEp u w1) epNone (p1Ports st)
        u2 = trieLookup trieDepth (packEp u w2) epNone (p1Ports st)
        v1 = trieLookup trieDepth (packEp v w1) epNone (p1Ports st)
        v2 = trieLookup trieDepth (packEp v w2) epNone (p1Ports st)
        pU = trieLookup trieDepth (packEp u w3) w0 (p1Ports st)
        pV = trieLookup trieDepth (packEp v w3) w0 (p1Ports st)
     in case eqW32 tU tV of
            True ->
                case orB (eqW32 tU tagEra) (eqW32 tU tagNum) of
                    True ->
                        st
                            { p1Tags = trieInsert trieDepth v tagFree (trieInsert trieDepth u tagFree (p1Tags st))
                            , p1Fired = Succ (p1Fired st)
                            }
                    False ->
                        case eqW32 tU tagRef of
                            True -> applyRefUnfold u v st
                            False ->
                                case eqW32 tU tagClo of
                                    True -> applyCloUnfold u v st
                                    False ->
                                        let f1 = trieInsert trieDepth (packEp u w1) v1 (p1Fwd st)
                                            f2 = trieInsert trieDepth (packEp v w1) u1 f1
                                            f3 = trieInsert trieDepth (packEp u w2) v2 f2
                                            f4 = trieInsert trieDepth (packEp v w2) u2 f3
                                            t1 = trieInsert trieDepth v tagFwd (trieInsert trieDepth u tagFwd (p1Tags st))
                                         in st{p1Tags = t1, p1Fwd = f4, p1Fired = Succ (p1Fired st)}
            False ->
                case eqW32 tU tagEra of
                    True -> applyEraAny u v tV st
                    False ->
                        case eqW32 tV tagEra of
                            True -> applyEraAny v u tU st
                            False ->
                                case eqW32 tU tagRef of
                                    True ->
                                        case geW32 tV tagDupBase of
                                            True -> applyDupNullary v u st
                                            False -> applyRefUnfold u v st
                                    False ->
                                        case eqW32 tV tagRef of
                                            True ->
                                                case geW32 tU tagDupBase of
                                                    True -> applyDupNullary u v st
                                                    False -> applyRefUnfold v u st
                                            False ->
                                                case eqW32 tU tagClo of
                                                    True ->
                                                        case geW32 tV tagDupBase of
                                                            True -> applyDupUnary v u tU st
                                                            False -> applyCloUnfold u v st
                                                    False ->
                                                        case eqW32 tV tagClo of
                                                            True ->
                                                                case geW32 tU tagDupBase of
                                                                    True -> applyDupUnary u v tV st
                                                                    False -> applyCloUnfold v u st
                                                            False ->
                                                                case eqW32 tU tagNum of
                                                                    True -> applyNumInteract u v tV st
                                                                    False ->
                                                                        case eqW32 tV tagNum of
                                                                            True -> applyNumInteract v u tU st
                                                                            False ->
                                                                                case andB (isUnaryTagW32 tU) (geW32 tV tagDupBase) of
                                                                                    True -> applyDupUnary v u tU st
                                                                                    False ->
                                                                                        case andB (isUnaryTagW32 tV) (geW32 tU tagDupBase) of
                                                                                            True -> applyDupUnary u v tV st
                                                                                            False ->
                                                                                                let uL = p1CellsW32 st
                                                                                                    uR = addW32 uL w1
                                                                                                    vL = addW32 uL w2
                                                                                                    vR = addW32 uL w3
                                                                                                    t1 = trieInsert trieDepth uL tV (p1Tags st)
                                                                                                    t2 = trieInsert trieDepth uR tV t1
                                                                                                    t3 = trieInsert trieDepth vL tU t2
                                                                                                    t4 = trieInsert trieDepth vR tU t3
                                                                                                    t5 = trieInsert trieDepth u tagFwd t4
                                                                                                    t6 = trieInsert trieDepth v tagFwd t5
                                                                                                    p0 = p1Ports st
                                                                                                    p1 = trieInsert trieDepth (packEp uL w0) u1 p0
                                                                                                    p2 = trieInsert trieDepth (packEp uL w1) (packEp vL w1) p1
                                                                                                    p3 = trieInsert trieDepth (packEp uL w2) (packEp vR w1) p2
                                                                                                    p4 = trieInsert trieDepth (packEp uL w3) pV p3
                                                                                                    p5 = trieInsert trieDepth (packEp uR w0) u2 p4
                                                                                                    p6 = trieInsert trieDepth (packEp uR w1) (packEp vL w2) p5
                                                                                                    p7 = trieInsert trieDepth (packEp uR w2) (packEp vR w2) p6
                                                                                                    p8 = trieInsert trieDepth (packEp uR w3) pV p7
                                                                                                    p9 = trieInsert trieDepth (packEp vL w0) v1 p8
                                                                                                    p10 = trieInsert trieDepth (packEp vL w1) (packEp uL w1) p9
                                                                                                    p11 = trieInsert trieDepth (packEp vL w2) (packEp uR w1) p10
                                                                                                    p12 = trieInsert trieDepth (packEp vL w3) pU p11
                                                                                                    p13 = trieInsert trieDepth (packEp vR w0) v2 p12
                                                                                                    p14 = trieInsert trieDepth (packEp vR w1) (packEp uL w2) p13
                                                                                                    p15 = trieInsert trieDepth (packEp vR w2) (packEp uR w2) p14
                                                                                                    p16 = trieInsert trieDepth (packEp vR w3) pU p15
                                                                                                    f1 = trieInsert trieDepth (packEp u w1) (packEp uL w0) (p1Fwd st)
                                                                                                    f2 = trieInsert trieDepth (packEp u w2) (packEp uR w0) f1
                                                                                                    f3 = trieInsert trieDepth (packEp v w1) (packEp vL w0) f2
                                                                                                    f4 = trieInsert trieDepth (packEp v w2) (packEp vR w0) f3
                                                                                                 in st
                                                                                                        { p1CellsNat = Succ (Succ (Succ (Succ (p1CellsNat st))))
                                                                                                        , p1CellsW32 = addW32 uL w4
                                                                                                        , p1Tags = t6
                                                                                                        , p1Ports = p16
                                                                                                        , p1Fwd = f4
                                                                                                        , p1Fired = Succ (p1Fired st)
                                                                                                        }

rewriteAllPairs :: List Word32 -> Phase1State -> Phase1State
rewriteAllPairs (u : v : rest) st = rewriteAllPairs rest (applyRewritePair u v st)
rewriteAllPairs _ st = st

chaseFwd :: Nat -> Trie Word32 -> Trie Word32 -> Word32 -> Word32
chaseFwd Zero _ _ ep = ep
chaseFwd (Succ fuel) tagTr fwdTr ep =
    case eqW32 ep epNone of
        True -> epNone
        False ->
            case eqW32 (trieLookup trieDepth (epCell ep) tagFree tagTr) tagFwd of
                False -> ep
                True -> chaseFwd fuel tagTr fwdTr (trieLookup trieDepth ep epNone fwdTr)

resolveCellPorts :: Nat -> Word32 -> Nat -> Trie Word32 -> Trie Word32 -> Trie Word32 -> Trie Word32
resolveCellPorts Zero _ _ _ _ portTr = portTr
resolveCellPorts (Succ remN) c chaseFuel tagTr fwdTr portTr =
    let t = trieLookup trieDepth c tagFree tagTr
        portTr' =
            case andB (geW32 t tagRoot) (neW32 t tagFwd) of
                False -> portTr
                True ->
                    let r0 = chaseFwd chaseFuel tagTr fwdTr (trieLookup trieDepth (packEp c w0) epNone portTr)
                        r1 = chaseFwd chaseFuel tagTr fwdTr (trieLookup trieDepth (packEp c w1) epNone portTr)
                        r2 = chaseFwd chaseFuel tagTr fwdTr (trieLookup trieDepth (packEp c w2) epNone portTr)
                     in trieInsert
                            trieDepth
                            (packEp c w2)
                            r2
                            (trieInsert trieDepth (packEp c w1) r1 (trieInsert trieDepth (packEp c w0) r0 portTr))
     in resolveCellPorts remN (addW32 c w1) chaseFuel tagTr fwdTr portTr'

reduceLoop ::
    Nat ->
    Nat ->
    Nat ->
    Nat ->
    Word32 ->
    Nat ->
    Word32 ->
    Trie Word32 ->
    Trie Word32 ->
    Trie Word32 ->
    List Word32 ->
    CPUResult
reduceLoop Zero steps inter _ _ nNat _ tagTr portTr _ _ =
    CPUResult
        { cpuTags = trieToList nNat w0 tagFree tagTr
        , cpuPorts = trieToList (mul4Nat nNat) w0 epNone portTr
        , cpuFinalCells = nNat
        , cpuSupersteps = steps
        , cpuInteractions = inter
        }
reduceLoop (Succ _) steps inter bookN bookW nNat nW32 tagTr portTr scTr [] =
    reduceLoop Zero steps inter bookN bookW nNat nW32 tagTr portTr scTr []
reduceLoop (Succ fuel) steps inter bookN bookW nNat nW32 tagTr portTr scTr active =
    let st1 =
            rewriteAllPairs
                active
                ( Phase1State
                    { p1CellsNat = nNat
                    , p1CellsW32 = nW32
                    , p1Tags = tagTr
                    , p1Ports = portTr
                    , p1Fwd = TEmpty
                    , p1Scalar = scTr
                    , p1Fired = Zero
                    }
                )
        nNat' = p1CellsNat st1
        nW32' = p1CellsW32 st1
        liveSpan = subNat nNat' bookN
        tags' = p1Tags st1
        ports' = resolveCellPorts liveSpan bookW (mul4Nat nNat') tags' (p1Fwd st1) (p1Ports st1)
        nextAct = discoverActiveTrie liveSpan bookW tags' ports' []
     in reduceLoop fuel (Succ steps) (addNat inter (p1Fired st1)) bookN bookW nNat' nW32' tags' ports' scTr nextAct

-- | Fuel-bounded total CPU reference Interaction Calculus reducer matching the GPU kernels.
reduceINetCPU :: Nat -> FlatINet -> CPUResult
reduceINetCPU maxSteps net =
    let tagTr = trieFromList w0 (fiTags net) TEmpty
        portTr = trieFromList w0 (fiPorts net) TEmpty
        scTr = trieFromList w0 (fiScalarCode net) TEmpty
        bookN = fiBookEnd net
        bookW = natToW32 bookN
     in reduceLoop maxSteps Zero Zero bookN bookW (fiNumCells net) (natToW32 (fiNumCells net)) tagTr portTr scTr (fiActive net)

--------------------------------------------------------------------------------
-- Total Normal-Form Tree Readout
--------------------------------------------------------------------------------

readoutStep :: Nat -> Trie Word32 -> Trie Word32 -> Word32 -> ReadoutTree
readoutStep Zero _ _ _ = RTBlocked
readoutStep (Succ fuel) tagTr portTr ep =
    let partner = trieLookup trieDepth ep epNone portTr
     in case eqW32 partner epNone of
            True -> RTBlocked
            False ->
                let c = epCell partner
                    s = epSlot partner
                    t = trieLookup trieDepth c tagFree tagTr
                 in case eqW32 t tagRoot of
                        True -> RTFree c
                        False ->
                            case neW32 s w0 of
                                True -> RTBack s
                                False ->
                                    case eqW32 t tagCon of
                                        True ->
                                            RTCon
                                                (readoutStep fuel tagTr portTr (packEp c w1))
                                                (readoutStep fuel tagTr portTr (packEp c w2))
                                        False ->
                                            case eqW32 t tagEra of
                                                True -> RTEra
                                                False ->
                                                    case eqW32 t tagNum of
                                                        True -> RTNum (trieLookup trieDepth (packEp c w3) w0 portTr)
                                                        False ->
                                                            case eqW32 t tagRef of
                                                                True -> RTRef (trieLookup trieDepth (packEp c w3) w0 portTr)
                                                                False ->
                                                                    case andB (geW32 t tagDupBase) (neW32 t tagFwd) of
                                                                        True ->
                                                                            RTDup
                                                                                (subW32 t tagDupBase)
                                                                                (readoutStep fuel tagTr portTr (packEp c w1))
                                                                                (readoutStep fuel tagTr portTr (packEp c w2))
                                                                        False -> RTBlocked

-- | Read out the observable normal-form tree for all given boundary root cells.
readoutAllRoots :: Nat -> List Word32 -> List Word32 -> List Word32 -> List ReadoutTree
readoutAllRoots fuel tags ports roots =
    let tagTr = trieFromList w0 tags TEmpty
        portTr = trieFromList w0 ports TEmpty
     in mapL (\r -> readoutStep fuel tagTr portTr (packEp r w0)) roots

-- | Read out the observable normal-form tree starting from a single boundary root cell.
readoutAtRoot :: Nat -> List Word32 -> List Word32 -> Word32 -> ReadoutTree
readoutAtRoot fuel tags ports rootCell =
    let tagTr = trieFromList w0 tags TEmpty
        portTr = trieFromList w0 ports TEmpty
     in readoutStep fuel tagTr portTr (packEp rootCell w0)
