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
    tagDup,
    tagFwd,
    epNone,
    packEp,
    epCell,
    epSlot,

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

    -- * CPU reference Lafont reducer and normal-form readout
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
    uncheckedShiftL#,
    uncheckedShiftRL#,
    word32ToWord#,
    wordToWord32#,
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

w0, w1, w2, w3, w4 :: Word32
w0 = W32# (wordToWord32# 0##)
w1 = W32# (wordToWord32# 1##)
w2 = W32# (wordToWord32# 2##)
w3 = W32# (wordToWord32# 3##)
w4 = W32# (wordToWord32# 4##)

addW32 :: Word32 -> Word32 -> Word32
addW32 (W32# a) (W32# b) = W32# (wordToWord32# (plusWord# (word32ToWord# a) (word32ToWord# b)))

subW32 :: Word32 -> Word32 -> Word32
subW32 (W32# a) (W32# b) = W32# (wordToWord32# (minusWord# (word32ToWord# a) (word32ToWord# b)))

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

-- | Tag for a Phase-1 forwarding tombstone (@0xFFFFFFFE@).
tagFwd :: Word32
tagFwd = W32# (wordToWord32# 0xFFFFFFFE##)

-- | Sentinel for an unwired endpoint (@0xFFFFFFFF@).
epNone :: Word32
epNone = W32# (wordToWord32# 0xFFFFFFFF##)

-- | Level-tagged duplicator combinator tag (@4 + level@).
tagDup :: Word32 -> Word32
tagDup lvl = addW32 w4 lvl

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
    , fiNumCells :: Nat
    , fiTags :: List Word32
    , fiPorts :: List Word32
    , fiActive :: List Word32
    }
    deriving (Eq, Show)

-- | Observable normal-form tree readout from a boundary port.
data ReadoutTree
    = RTFree Word32
    | RTCon ReadoutTree ReadoutTree
    | RTDup Word32 ReadoutTree ReadoutTree
    | RTEra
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

finalizeBuild :: List Word32 -> BuildState -> FlatINet
finalizeBuild roots st =
    let nNat = bsNextNat st
        tags = trieToList nNat w0 tagFree (bsTags st)
        ports = trieToList (mul4Nat nNat) w0 epNone (bsPorts st)
        active = discoverActiveTrie nNat w0 (bsTags st) (bsPorts st) []
     in FlatINet
            { fiNumRoots = lengthNat roots
            , fiRootCells = roots
            , fiNumCells = nNat
            , fiTags = tags
            , fiPorts = ports
            , fiActive = active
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
    case eqW32 ep epNone of
        True -> epNone
        False -> packEp (addW32 (epCell ep) off) (epSlot ep)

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
            , fiNumCells = cellNat
            , fiTags = concatL (reverseL tagAcc)
            , fiPorts = concatL (reverseL portAcc)
            , fiActive = concatL (reverseL actAcc)
            }
packBatchGo cellNat cellOff rootAcc tagAcc portAcc actAcc (net : rest) =
    let roots' = mapL (addW32 cellOff) (fiRootCells net)
        ports' = mapL (shiftEp cellOff) (fiPorts net)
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
    , p1Fired :: Nat
    }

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
        p4 = trieInsert trieDepth (packEp eR w0) b2 p3
        p5 = trieInsert trieDepth (packEp eR w1) epNone p4
        p6 = trieInsert trieDepth (packEp eR w2) epNone p5
        f1 = trieInsert trieDepth (packEp bC w1) (packEp eL w0) (p1Fwd st)
        f2 = trieInsert trieDepth (packEp bC w2) (packEp eR w0) f1
     in Phase1State
            { p1CellsNat = Succ (Succ (p1CellsNat st))
            , p1CellsW32 = addW32 eL w2
            , p1Tags = t4
            , p1Ports = p6
            , p1Fwd = f2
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
     in case eqW32 tU tV of
            True ->
                case eqW32 tU tagEra of
                    True ->
                        st
                            { p1Tags = trieInsert trieDepth v tagFree (trieInsert trieDepth u tagFree (p1Tags st))
                            , p1Fired = Succ (p1Fired st)
                            }
                    False ->
                        let f1 = trieInsert trieDepth (packEp u w1) v1 (p1Fwd st)
                            f2 = trieInsert trieDepth (packEp v w1) u1 f1
                            f3 = trieInsert trieDepth (packEp u w2) v2 f2
                            f4 = trieInsert trieDepth (packEp v w2) u2 f3
                            t1 = trieInsert trieDepth v tagFwd (trieInsert trieDepth u tagFwd (p1Tags st))
                         in st{p1Tags = t1, p1Fwd = f4, p1Fired = Succ (p1Fired st)}
            False ->
                case eqW32 tU tagEra of
                    True -> applyEraBin u v st
                    False ->
                        case eqW32 tV tagEra of
                            True -> applyEraBin v u st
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
                                    p4 = trieInsert trieDepth (packEp uR w0) u2 p3
                                    p5 = trieInsert trieDepth (packEp uR w1) (packEp vL w2) p4
                                    p6 = trieInsert trieDepth (packEp uR w2) (packEp vR w2) p5
                                    p7 = trieInsert trieDepth (packEp vL w0) v1 p6
                                    p8 = trieInsert trieDepth (packEp vL w1) (packEp uL w1) p7
                                    p9 = trieInsert trieDepth (packEp vL w2) (packEp uR w1) p8
                                    p10 = trieInsert trieDepth (packEp vR w0) v2 p9
                                    p11 = trieInsert trieDepth (packEp vR w1) (packEp uL w2) p10
                                    p12 = trieInsert trieDepth (packEp vR w2) (packEp uR w2) p11
                                    f1 = trieInsert trieDepth (packEp u w1) (packEp uL w0) (p1Fwd st)
                                    f2 = trieInsert trieDepth (packEp u w2) (packEp uR w0) f1
                                    f3 = trieInsert trieDepth (packEp v w1) (packEp vL w0) f2
                                    f4 = trieInsert trieDepth (packEp v w2) (packEp vR w0) f3
                                 in Phase1State
                                        { p1CellsNat = Succ (Succ (Succ (Succ (p1CellsNat st))))
                                        , p1CellsW32 = addW32 uL w4
                                        , p1Tags = t6
                                        , p1Ports = p12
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
    Trie Word32 ->
    Trie Word32 ->
    List Word32 ->
    CPUResult
reduceLoop Zero steps inter nNat _ tagTr portTr _ =
    CPUResult
        { cpuTags = trieToList nNat w0 tagFree tagTr
        , cpuPorts = trieToList (mul4Nat nNat) w0 epNone portTr
        , cpuFinalCells = nNat
        , cpuSupersteps = steps
        , cpuInteractions = inter
        }
reduceLoop (Succ _) steps inter nNat nW32 tagTr portTr [] =
    reduceLoop Zero steps inter nNat nW32 tagTr portTr []
reduceLoop (Succ fuel) steps inter nNat nW32 tagTr portTr active =
    let st1 =
            rewriteAllPairs
                active
                ( Phase1State
                    { p1CellsNat = nNat
                    , p1CellsW32 = nW32
                    , p1Tags = tagTr
                    , p1Ports = portTr
                    , p1Fwd = TEmpty
                    , p1Fired = Zero
                    }
                )
        nNat' = p1CellsNat st1
        nW32' = p1CellsW32 st1
        tags' = p1Tags st1
        ports' = resolveCellPorts nNat' w0 (mul4Nat nNat') tags' (p1Fwd st1) (p1Ports st1)
        nextAct = discoverActiveTrie nNat' w0 tags' ports' []
     in reduceLoop fuel (Succ steps) (addNat inter (p1Fired st1)) nNat' nW32' tags' ports' nextAct

-- | Fuel-bounded total CPU reference Lafont reducer matching the GPU two-phase kernels.
reduceINetCPU :: Nat -> FlatINet -> CPUResult
reduceINetCPU maxSteps net =
    let tagTr = trieFromList w0 (fiTags net) TEmpty
        portTr = trieFromList w0 (fiPorts net) TEmpty
     in reduceLoop maxSteps Zero Zero (fiNumCells net) (natToW32 (fiNumCells net)) tagTr portTr (fiActive net)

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
                                                    case andB (geW32 t w4) (neW32 t tagFwd) of
                                                        True ->
                                                            RTDup
                                                                (subW32 t w4)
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
