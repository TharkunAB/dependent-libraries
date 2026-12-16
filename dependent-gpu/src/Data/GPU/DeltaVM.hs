{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure, total flat-buffer reference and compiler for the certified hybrid
Looped Transformer + orthogonal-key DeltaNet fast-weight RAM virtual machine
('DeltaLoopedTP') executing general-graph Geometry of Interaction / Lafont
Interaction Combinators.

Depends only on @base@ and @dependent-base@ with zero external packages so it
compiles identically on native GHC and WebAssembly GHC.
-}
module Data.GPU.DeltaVM (
    -- * GoI Interaction Combinator graph and VM types
    PortRole (..),
    VMStatus (..),
    StackTag (..),
    encodePortRole,
    decodePortRole,
    encodeVMStatus,
    decodeVMStatus,
    encodeStackTag,
    decodeStackTag,
    GoIPortFlat (..),
    GoIGraphFlat (..),
    GoIVMStateFlat (..),
    goiGraphSize,

    -- * Reference general-graph GoI VM
    stepGoIVMRef,
    runGoIVMRef,

    -- * Analytical 6-layer LoopedTProgram weights and DeltaNet state
    DeltaVMWeights (..),
    CompiledDeltaWeights,
    DeltaVMState (..),
    minDeltaAlphabet,
    compileDeltaVMWeights,
    prepareDeltaVMWeights,
    loadDeltaVMState,
    stepDeltaLoopedTPRef,
    evalDeltaLoopedTPRef,
    evalDeltaLoopedTPCompiled,
    deltaVMStatus,
    deltaVMPort,
    deltaVMSp,
    readDeltaVMStack,

    -- * SoA batch packing for deltaLoopedVMKernel
    packDeltaVMBatch,
    unpackDeltaVMBatch,

    -- * Lossless FlatINet -> GoIGraphFlat bridge
    flatINetToGoIGraph,

    -- * Certified BCI, DUP/ERA, and cyclic GoI nets
    goiNetI,
    goiNetII,
    goiNetB,
    goiNetC,
    goiNetBIII,
    goiNetDupEra,
    goiNetCycle,
) where

import Data.GPU.INet.Bridge (
    FlatINet (..),
    epCell,
    epNone,
    epSlot,
    tagCon,
    tagDupBase,
    tagEra,
    tagFree,
    tagFwd,
    tagRoot,
 )
import Data.Nat.Dependent (Nat (..))
import GHC.Exts (
    and#,
    eqWord#,
    geWord#,
    ltWord#,
    minusWord#,
    neWord#,
    plusWord#,
    timesWord#,
    uncheckedShiftRL#,
    word32ToWord#,
    wordToWord32#,
 )
import GHC.List (List)
import GHC.Word (Word32 (W32#))
import Prelude (Bool (..), Char, Either (..), Eq, Show)

{- Note [Flat DeltaNet Looped Transformer Reference and GoI Bridge]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module mirrors the exact certified 6-layer `LoopedTProgram` controller
and orthogonal-key `DeltaNetMem` fast-weight RAM semantics on flat 32-bit
arrays so that:

  1. The CPU reference (`evalDeltaLoopedTPRef`) and the GPU compute kernel
     (`Data.GPU.Kernel.Dependent.deltaLoopedVMKernel`, emitted via both
     `emitWGSL` and `emitCUDA`) consume the exact same analytically compiled
     `wRoleTag`, `wSpCheck`, and `wStatusAct` `dk x dk` lookup matrices and
     execute the exact same gated rank-1 DeltaNet rule
       `S' = (1 - beta) * S + beta * (S + (v - S k) k^T)`.
  2. Every pure single-root Lafont Interaction Net (`ROOT`, `CON`, `DUP`, `ERA`
     only) converts losslessly via `flatINetToGoIGraph` into a `GoIGraphFlat`
     that runs on both the `DeltaLoopedTP` backend and the Interaction Calculus
     GPU reducer.
  3. All value bindings use structural recursion on `Nat`, `List`, and fixed-
     depth binary tries over unboxed `Word#` primops, keeping the module 100%
     `Totality: total`.
-}

--------------------------------------------------------------------------------
-- Total Word32 Primop Helpers
--------------------------------------------------------------------------------

w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 :: Word32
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
w15 = W32# (wordToWord32# 15##)

w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33 :: Word32
w16 = W32# (wordToWord32# 16##)
w17 = W32# (wordToWord32# 17##)
w18 = W32# (wordToWord32# 18##)
w19 = W32# (wordToWord32# 19##)
w20 = W32# (wordToWord32# 20##)
w21 = W32# (wordToWord32# 21##)
w22 = W32# (wordToWord32# 22##)
w23 = W32# (wordToWord32# 23##)
w24 = W32# (wordToWord32# 24##)
w25 = W32# (wordToWord32# 25##)
w26 = W32# (wordToWord32# 26##)
w27 = W32# (wordToWord32# 27##)
w28 = W32# (wordToWord32# 28##)
w29 = W32# (wordToWord32# 29##)
w30 = W32# (wordToWord32# 30##)
w31 = W32# (wordToWord32# 31##)
w32 = W32# (wordToWord32# 32##)
w33 = W32# (wordToWord32# 33##)

wSignBit :: Word32
wSignBit = W32# (wordToWord32# 0x80000000##)

addW32 :: Word32 -> Word32 -> Word32
addW32 (W32# a) (W32# b) = W32# (wordToWord32# (plusWord# (word32ToWord# a) (word32ToWord# b)))

subW32 :: Word32 -> Word32 -> Word32
subW32 (W32# a) (W32# b) = W32# (wordToWord32# (minusWord# (word32ToWord# a) (word32ToWord# b)))

mulW32 :: Word32 -> Word32 -> Word32
mulW32 (W32# a) (W32# b) = W32# (wordToWord32# (timesWord# (word32ToWord# a) (word32ToWord# b)))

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

selW32 :: Bool -> Word32 -> Word32 -> Word32
selW32 True t _ = t
selW32 False _ f = f

--------------------------------------------------------------------------------
-- Total List and Fixed-Depth Binary Trie Helpers
--------------------------------------------------------------------------------

appendL :: forall a. List a -> List a -> List a
appendL [] ys = ys
appendL (x : xs) ys = x : appendL xs ys

reverseAcc :: forall a. List a -> List a -> List a
reverseAcc [] acc = acc
reverseAcc (x : xs) acc = reverseAcc xs (x : acc)

reverseL :: forall a. List a -> List a
reverseL xs = reverseAcc xs []

lengthW32Acc :: forall a. Word32 -> List a -> Word32
lengthW32Acc acc [] = acc
lengthW32Acc acc (_ : xs) = lengthW32Acc (addW32 acc w1) xs

lengthW32 :: forall a. List a -> Word32
lengthW32 = lengthW32Acc w0

lengthNat :: forall a. List a -> Nat
lengthNat [] = Zero
lengthNat (_ : xs) = Succ (lengthNat xs)

addNat :: Nat -> Nat -> Nat
addNat Zero b = b
addNat (Succ a) b = Succ (addNat a b)

-- | Convert a 'Word32' to Peano 'Nat' with one step of depth per input bit.
w32ToNat :: Nat -> Word32 -> Nat
w32ToNat Zero _ = Zero
w32ToNat (Succ d) n =
    case eqW32 n w0 of
        True -> Zero
        False ->
            let half = w32ToNat d (shr1W32 n)
                dbl = addNat half half
             in case lsbW32 n of
                    True -> Succ dbl
                    False -> dbl

-- | One level for each bit of a 'Word32' key.
word32Depth :: Nat
word32Depth =
    let four = Succ (Succ (Succ (Succ Zero)))
        eight = addNat four four
        sixteen = addNat eight eight
     in addNat sixteen sixteen

{- Note [Exact DeltaVM Trie Keys]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Each node consumes one low bit of the key. A leaf holds the remaining key.
Compare the entire remainder on lookup. Split a leaf only when two distinct
keys reach it. This keeps small tables shallow and prevents an address above
the old depth bound from replacing an unrelated entry.

Insertion starts with all 32 key bits available. At depth zero all bits
have been consumed, so adding a value replaces the entry for that key.
-}

-- | Sparse binary trie for full 32-bit keys.
data DTrie a
    = DTEmpty
    | DTLeaf Word32 a
    | DTNode (DTrie a) (DTrie a)

dtInsert :: forall a. Nat -> Word32 -> a -> DTrie a -> DTrie a
dtInsert _ k v DTEmpty = DTLeaf k v
dtInsert Zero k v _ = DTLeaf k v
dtInsert (Succ d) k v (DTLeaf oldKey oldValue) =
    case eqW32 k oldKey of
        True -> DTLeaf k v
        False ->
            let old = DTLeaf (shr1W32 oldKey) oldValue
                key = shr1W32 k
             in case lsbW32 oldKey of
                    False -> case lsbW32 k of
                        False -> DTNode (dtInsert d key v old) DTEmpty
                        True -> DTNode old (DTLeaf key v)
                    True -> case lsbW32 k of
                        False -> DTNode (DTLeaf key v) old
                        True -> DTNode DTEmpty (dtInsert d key v old)
dtInsert (Succ d) k v (DTNode l r) =
    case lsbW32 k of
        False -> DTNode (dtInsert d (shr1W32 k) v l) r
        True -> DTNode l (dtInsert d (shr1W32 k) v r)

dtLookup :: forall a. Word32 -> a -> DTrie a -> a
dtLookup _ def DTEmpty = def
dtLookup k def (DTLeaf leafKey v) =
    case eqW32 k leafKey of
        False -> def
        True -> v
dtLookup k def (DTNode l r) =
    case lsbW32 k of
        False -> dtLookup (shr1W32 k) def l
        True -> dtLookup (shr1W32 k) def r

listToTrie :: forall a. Nat -> Word32 -> List a -> DTrie a -> DTrie a
listToTrie _ _ [] tr = tr
listToTrie d idx (x : xs) tr = listToTrie d (addW32 idx w1) xs (dtInsert d idx x tr)

-- | Generate a half-open range by binary splitting, with depth for its key width.
genRange :: Nat -> Word32 -> Word32 -> List Word32
genRange Zero lo hi =
    case ltW32 lo hi of
        True -> lo : []
        False -> []
genRange (Succ d) lo hi =
    case ltW32 lo hi of
        False -> []
        True ->
            let spanLen = subW32 hi lo
             in case eqW32 spanLen w1 of
                    True -> lo : []
                    False ->
                        let mid = addW32 lo (shr1W32 spanLen)
                         in appendL (genRange d lo mid) (genRange d mid hi)

--------------------------------------------------------------------------------
-- GoI Interaction Combinator Graph and VM Types
--------------------------------------------------------------------------------

{- | Port role of one node in a port-addressed Lafont Interaction Combinator
wiring graph (@CON@, @DUP@, @ERA@, and free boundary 'RExit').
-}
data PortRole
    = RExit
    | REra
    | RConPrin
    | RConAux1
    | RConAux2
    | RDupPrin
    | RDupAux1
    | RDupAux2
    deriving (Eq, Show)

-- | Execution status of the GoI Interaction Combinator VM.
data VMStatus
    = VMRun
    | VMExit
    | VMStuck
    deriving (Eq, Show)

-- | Multiplicative (@CON@) and exponential (@DUP@) LIFO token stack tags.
data StackTag
    = TagConL
    | TagConR
    | TagDupL
    | TagDupR
    deriving (Eq, Show)

-- | Encode a 'PortRole' as a categorical code in @0..7@.
encodePortRole :: PortRole -> Word32
encodePortRole RExit = w0
encodePortRole REra = w1
encodePortRole RConPrin = w2
encodePortRole RConAux1 = w3
encodePortRole RConAux2 = w4
encodePortRole RDupPrin = w5
encodePortRole RDupAux1 = w6
encodePortRole RDupAux2 = w7

-- | Decode a categorical code in @0..7@ into a 'PortRole' (clamping out-of-range values to 'REra').
decodePortRole :: Word32 -> PortRole
decodePortRole r =
    case eqW32 r w0 of
        True -> RExit
        False -> case eqW32 r w1 of
            True -> REra
            False -> case eqW32 r w2 of
                True -> RConPrin
                False -> case eqW32 r w3 of
                    True -> RConAux1
                    False -> case eqW32 r w4 of
                        True -> RConAux2
                        False -> case eqW32 r w5 of
                            True -> RDupPrin
                            False -> case eqW32 r w6 of
                                True -> RDupAux1
                                False -> case eqW32 r w7 of
                                    True -> RDupAux2
                                    False -> REra

-- | Encode a 'VMStatus' as a categorical code in @0..2@.
encodeVMStatus :: VMStatus -> Word32
encodeVMStatus VMRun = w0
encodeVMStatus VMExit = w1
encodeVMStatus VMStuck = w2

-- | Decode a categorical code in @0..2@ into a 'VMStatus'.
decodeVMStatus :: Word32 -> VMStatus
decodeVMStatus s =
    case eqW32 s w0 of
        True -> VMRun
        False -> case eqW32 s w1 of
            True -> VMExit
            False -> VMStuck

-- | Encode a 'StackTag' as a non-zero categorical code in @1..4@.
encodeStackTag :: StackTag -> Word32
encodeStackTag TagConL = w1
encodeStackTag TagConR = w2
encodeStackTag TagDupL = w3
encodeStackTag TagDupR = w4

-- | Decode a non-zero categorical code in @1..4@ into a 'StackTag'.
decodeStackTag :: Word32 -> StackTag
decodeStackTag t =
    case eqW32 t w1 of
        True -> TagConL
        False -> case eqW32 t w2 of
            True -> TagConR
            False -> case eqW32 t w3 of
                True -> TagDupL
                False -> TagDupR

-- | One port entry in a port-addressed Interaction Combinator graph.
data GoIPortFlat = MkGoIPortFlat
    { gpRole :: PortRole
    , gpWire1 :: Word32
    , gpWire2 :: Word32
    }
    deriving (Eq, Show)

-- | Flat arbitrary-topology Interaction Combinator graph with its boundary entry port.
data GoIGraphFlat = GoIGraphFlat
    { ggPorts :: List GoIPortFlat
    , ggEntryPort :: Word32
    }
    deriving (Eq, Show)

-- | Abstract configuration of the reference GoI Interaction Combinator VM.
data GoIVMStateFlat = MkGoIVMStateFlat
    { gvsStatus :: VMStatus
    , gvsPort :: Word32
    , gvsStack :: List StackTag
    }
    deriving (Eq, Show)

-- | Number of addressable ports in a 'GoIGraphFlat'.
goiGraphSize :: GoIGraphFlat -> Word32
goiGraphSize g = lengthW32 (ggPorts g)

--------------------------------------------------------------------------------
-- Reference General-Graph GoI VM
--------------------------------------------------------------------------------

stepGoIPopRef :: Bool -> Word32 -> Word32 -> Word32 -> List StackTag -> GoIVMStateFlat
stepGoIPopRef _ p _ _ [] = MkGoIVMStateFlat VMStuck p []
stepGoIPopRef True _ w1P _ (TagConL : rest) = MkGoIVMStateFlat VMRun w1P rest
stepGoIPopRef True _ _ w2P (TagConR : rest) = MkGoIVMStateFlat VMRun w2P rest
stepGoIPopRef True p _ _ (TagDupL : rest) = MkGoIVMStateFlat VMStuck p (TagDupL : rest)
stepGoIPopRef True p _ _ (TagDupR : rest) = MkGoIVMStateFlat VMStuck p (TagDupR : rest)
stepGoIPopRef False _ w1P _ (TagDupL : rest) = MkGoIVMStateFlat VMRun w1P rest
stepGoIPopRef False _ _ w2P (TagDupR : rest) = MkGoIVMStateFlat VMRun w2P rest
stepGoIPopRef False p _ _ (TagConL : rest) = MkGoIVMStateFlat VMStuck p (TagConL : rest)
stepGoIPopRef False p _ _ (TagConR : rest) = MkGoIVMStateFlat VMStuck p (TagConR : rest)

stepGoIPushRef :: Bool -> Word32 -> Word32 -> StackTag -> List StackTag -> GoIVMStateFlat
stepGoIPushRef True _ w1P tag stk = MkGoIVMStateFlat VMRun w1P (tag : stk)
stepGoIPushRef False p _ _ stk = MkGoIVMStateFlat VMStuck p stk

stepGoIRoleRef :: Word32 -> Word32 -> GoIPortFlat -> List StackTag -> GoIVMStateFlat
stepGoIRoleRef _ p (MkGoIPortFlat RExit _ _) stk = MkGoIVMStateFlat VMExit p stk
stepGoIRoleRef _ p (MkGoIPortFlat REra _ _) stk = MkGoIVMStateFlat VMStuck p stk
stepGoIRoleRef _ p (MkGoIPortFlat RConPrin w1P w2P) stk = stepGoIPopRef True p w1P w2P stk
stepGoIRoleRef _ p (MkGoIPortFlat RDupPrin w1P w2P) stk = stepGoIPopRef False p w1P w2P stk
stepGoIRoleRef cap p (MkGoIPortFlat RConAux1 w1P _) stk = stepGoIPushRef (ltW32 (lengthW32 stk) cap) p w1P TagConL stk
stepGoIRoleRef cap p (MkGoIPortFlat RConAux2 w1P _) stk = stepGoIPushRef (ltW32 (lengthW32 stk) cap) p w1P TagConR stk
stepGoIRoleRef cap p (MkGoIPortFlat RDupAux1 w1P _) stk = stepGoIPushRef (ltW32 (lengthW32 stk) cap) p w1P TagDupL stk
stepGoIRoleRef cap p (MkGoIPortFlat RDupAux2 w1P _) stk = stepGoIPushRef (ltW32 (lengthW32 stk) cap) p w1P TagDupR stk

stepGoIVMWithTrie :: Word32 -> DTrie GoIPortFlat -> GoIVMStateFlat -> GoIVMStateFlat
stepGoIVMWithTrie _ _ (MkGoIVMStateFlat VMExit p stk) = MkGoIVMStateFlat VMExit p stk
stepGoIVMWithTrie _ _ (MkGoIVMStateFlat VMStuck p stk) = MkGoIVMStateFlat VMStuck p stk
stepGoIVMWithTrie cap portTr (MkGoIVMStateFlat VMRun p stk) =
    stepGoIRoleRef cap p (dtLookup p (MkGoIPortFlat REra w0 w0) portTr) stk

-- | Execute one step of the reference GoI Interaction Combinator VM with stack capacity @cap@.
stepGoIVMRef :: Word32 -> GoIGraphFlat -> GoIVMStateFlat -> GoIVMStateFlat
stepGoIVMRef cap graph st =
    stepGoIVMWithTrie cap (listToTrie word32Depth w0 (ggPorts graph) DTEmpty) st

runGoIVMWithTrie :: Nat -> Word32 -> DTrie GoIPortFlat -> GoIVMStateFlat -> GoIVMStateFlat
runGoIVMWithTrie Zero _ _ st = st
runGoIVMWithTrie (Succ t) cap portTr st =
    runGoIVMWithTrie t cap portTr (stepGoIVMWithTrie cap portTr st)

-- | Run the reference GoI Interaction Combinator VM for exactly @t@ steps.
runGoIVMRef :: Nat -> Word32 -> GoIGraphFlat -> GoIVMStateFlat -> GoIVMStateFlat
runGoIVMRef ticks cap graph st =
    runGoIVMWithTrie ticks cap (listToTrie word32Depth w0 (ggPorts graph) DTEmpty) st

--------------------------------------------------------------------------------
-- Analytical 6-Layer LoopedTProgram Weight Compiler & DeltaNet Fast-Weight RAM
--------------------------------------------------------------------------------

-- | Analytically compiled @TCatMLP2@ weight bundle for the 6-layer GoI VM controller.
data DeltaVMWeights = DeltaVMWeights
    { dwAlphabet :: Word32
    , dwStackBase :: Word32
    , dwStackCap :: Word32
    , dwTableStride :: Word32
    , dwFlatWeights :: List Word32
    }
    deriving (Eq, Show)

-- | Pre-indexed weight lookup handle for fast repeated CPU reference execution.
data CompiledDeltaWeights = CompiledDeltaWeights
    { cdwAlphabet :: Word32
    , cdwTableStride :: Word32
    , cdwTrie :: DTrie Word32
    }

-- | Flat hybrid state: 8-slot persistent register bus paired with @3 x dk@ DeltaNet matrix @S@.
data DeltaVMState = DeltaVMState
    { dvsAlphabet :: Word32
    , dvsRegs :: List Word32
    , dvsMem :: List Word32
    }
    deriving (Eq, Show)

{- | Minimum VM alphabet size @dk = max 9 (g + s + 2)@ guaranteeing
@g + s + 1 <= dk - 1@ so @bosTok = dk - 1@ stays strictly above all graph and
stack addresses.
-}
minDeltaAlphabet :: Word32 -> Word32 -> Word32
minDeltaAlphabet g s =
    let req = addW32 (addW32 g s) w2
     in selW32 (ltW32 req w9) w9 req

roleTagW32 :: Word32 -> Word32 -> Word32
roleTagW32 pRole tag =
    case eqW32 pRole w0 of
        True -> w0
        False -> case eqW32 pRole w1 of
            True -> w1
            False -> case eqW32 pRole w2 of
                True -> selW32 (eqW32 tag w1) w2 (selW32 (eqW32 tag w2) w3 w1)
                False -> case orB (eqW32 pRole w3) (eqW32 pRole w4) of
                    True -> w4
                    False -> case eqW32 pRole w5 of
                        True -> selW32 (eqW32 tag w3) w2 (selW32 (eqW32 tag w4) w3 w1)
                        False -> case orB (eqW32 pRole w6) (eqW32 pRole w7) of
                            True -> w4
                            False -> w1

spCheckW32 :: Word32 -> Word32 -> Word32 -> Word32 -> Word32
spCheckW32 stackBase stackMax mode sp =
    case eqW32 mode w0 of
        True -> w1
        False -> case eqW32 mode w1 of
            True -> w2
            False -> case eqW32 mode w2 of
                True -> selW32 (ltW32 stackBase sp) w4 w2
                False -> case eqW32 mode w3 of
                    True -> selW32 (ltW32 stackBase sp) w5 w2
                    False -> case eqW32 mode w4 of
                        True -> selW32 (ltW32 sp stackMax) w3 w2
                        False -> w2

statusActW32 :: Word32 -> Word32 -> Word32
statusActW32 st rawAct = selW32 (eqW32 st w0) rawAct w0

tabulateRowW32 :: (Word32 -> Word32 -> Word32) -> Word32 -> List Word32 -> List Word32
tabulateRowW32 _ _ [] = []
tabulateRowW32 f r (c : cs) = f r c : tabulateRowW32 f r cs

tabulateMatW32 :: (Word32 -> Word32 -> Word32) -> List Word32 -> List Word32 -> List Word32
tabulateMatW32 _ [] _ = []
tabulateMatW32 f (r : rs) cols = appendL (tabulateRowW32 f r cols) (tabulateMatW32 f rs cols)

{- | Analytically compile all three @dk x dk@ controller lookup matrices
(@wRoleTag@, @wSpCheck@, @wStatusAct@) for graph size @g@, stack capacity @s@,
and alphabet size @dk@ (zero gradient descent).
-}
compileDeltaVMWeights :: Word32 -> Word32 -> Word32 -> DeltaVMWeights
compileDeltaVMWeights g s dkIn =
    let minDk = minDeltaAlphabet g s
        dk = selW32 (ltW32 dkIn minDk) minDk dkIn
        stackMax = addW32 g s
        idxList = genRange word32Depth w0 dk
        wRole = tabulateMatW32 roleTagW32 idxList idxList
        wSp = tabulateMatW32 (spCheckW32 g stackMax) idxList idxList
        wSt = tabulateMatW32 statusActW32 idxList idxList
        flat = appendL wRole (appendL wSp wSt)
     in DeltaVMWeights
            { dwAlphabet = dk
            , dwStackBase = g
            , dwStackCap = s
            , dwTableStride = mulW32 dk dk
            , dwFlatWeights = flat
            }

-- | Index a compiled 'DeltaVMWeights' table for repeated CPU evaluation.
prepareDeltaVMWeights :: DeltaVMWeights -> CompiledDeltaWeights
prepareDeltaVMWeights w =
    CompiledDeltaWeights
        { cdwAlphabet = dwAlphabet w
        , cdwTableStride = dwTableStride w
        , cdwTrie = listToTrie word32Depth w0 (dwFlatWeights w) DTEmpty
        }

clampFinW32 :: Word32 -> Word32 -> Word32
clampFinW32 x dk =
    let bos = subW32 dk w1
     in selW32 (geW32 x wSignBit) w0 (selW32 (geW32 x dk) bos x)

clampTagW32 :: Word32 -> Word32
clampTagW32 x =
    selW32 (geW32 x wSignBit) w0 (selW32 (geW32 x w4) w4 x)

roleToTagW32 :: Word32 -> Word32
roleToTagW32 r =
    selW32
        (eqW32 r w3)
        w1
        (selW32 (eqW32 r w4) w2 (selW32 (eqW32 r w6) w3 (selW32 (eqW32 r w7) w4 w0)))

-- | Write one 3-word column into a 3-row matrix trie at column @col@.
loadColTrie :: Word32 -> Word32 -> Word32 -> Word32 -> Word32 -> DTrie Word32 -> DTrie Word32
loadColTrie dk col v0 v1 v2 tr0 =
    let tr1 = dtInsert word32Depth col v0 tr0
        tr2 = dtInsert word32Depth (addW32 dk col) v1 tr1
     in dtInsert word32Depth (addW32 (addW32 dk dk) col) v2 tr2

loadGraphToTrie :: Word32 -> Word32 -> List GoIPortFlat -> DTrie Word32 -> DTrie Word32
loadGraphToTrie _ _ [] tr = tr
loadGraphToTrie dk idx (MkGoIPortFlat r a b : rest) tr =
    loadGraphToTrie
        dk
        (addW32 idx w1)
        rest
        (loadColTrie dk idx (encodePortRole r) (clampFinW32 a dk) (clampFinW32 b dk) tr)

loadStackToTrie :: Word32 -> Word32 -> List StackTag -> DTrie Word32 -> DTrie Word32
loadStackToTrie _ _ [] tr = tr
loadStackToTrie dk base (tag : rest) tr =
    let trBelow = loadStackToTrie dk base rest tr
        col = addW32 base (lengthW32 rest)
     in loadColTrie dk col (encodeStackTag tag) w0 w0 trBelow

readTrieRange :: List Word32 -> DTrie Word32 -> List Word32
readTrieRange [] _ = []
readTrieRange (i : is) tr = dtLookup i w0 tr : readTrieRange is tr

-- | Construct the initial 'DeltaVMState' loading both a 'GoIGraphFlat' and initial stack into @DeltaNetMem@.
loadDeltaVMState :: Word32 -> GoIGraphFlat -> GoIVMStateFlat -> DeltaVMState
loadDeltaVMState dk graph (MkGoIVMStateFlat st curPort stk) =
    let g = goiGraphSize graph
        bos = subW32 dk w1
        depth = lengthW32 stk
        sp = clampFinW32 (addW32 g depth) dk
        regs = bos : clampFinW32 curPort dk : w0 : w0 : encodeVMStatus st : sp : w0 : w0 : []
        trG = loadGraphToTrie dk w0 (ggPorts graph) DTEmpty
        trAll = loadStackToTrie dk g stk trG
        totalMem = mulW32 w3 dk
        mem = readTrieRange (genRange word32Depth w0 totalMem) trAll
     in DeltaVMState
            { dvsAlphabet = dk
            , dvsRegs = regs
            , dvsMem = mem
            }

-- | Split a @3 * dk@ row-major matrix list into its three rows of length @dk@.
data ThreeRows = ThreeRows (List Word32) (List Word32) (List Word32)

data SplitRes = SplitRes (List Word32) (List Word32)

splitTake :: List Word32 -> List Word32 -> List Word32 -> SplitRes
splitTake [] xs acc = SplitRes (reverseL acc) xs
splitTake (_ : cs) (x : xs) acc = splitTake cs xs (x : acc)
splitTake (_ : _) [] acc = SplitRes (reverseL acc) []

splitThreeRows :: Word32 -> List Word32 -> ThreeRows
splitThreeRows dk mem =
    let idx = genRange word32Depth w0 dk
        SplitRes r0 rest1 = splitTake idx mem []
        SplitRes r1 rest2 = splitTake idx rest1 []
        SplitRes r2 _ = splitTake idx rest2 []
     in ThreeRows r0 r1 r2

data DeltaReads = DeltaReads Word32 Word32 Word32 Word32 Word32 Word32 Word32

-- | Exact orthogonal-key DeltaNet matrix-vector retrieval @S e_{cur}@, @S e_{spPrev}@, @S e_{sp}@.
dotThreeRows ::
    Word32 ->
    Word32 ->
    Word32 ->
    Word32 ->
    List Word32 ->
    List Word32 ->
    List Word32 ->
    DeltaReads ->
    DeltaReads
dotThreeRows _ _ _ _ [] _ _ acc = acc
dotThreeRows _ _ _ _ _ [] _ acc = acc
dotThreeRows _ _ _ _ _ _ [] acc = acc
dotThreeRows cur spPrev sp col (s0 : r0) (s1 : r1) (s2 : r2) (DeltaReads c0 c1 c2 sk0 o0 o1 o2) =
    let kc = selW32 (eqW32 col cur) w1 w0
        ks = selW32 (eqW32 col spPrev) w1 w0
        kw = selW32 (eqW32 col sp) w1 w0
        acc' =
            DeltaReads
                (addW32 c0 (mulW32 s0 kc))
                (addW32 c1 (mulW32 s1 kc))
                (addW32 c2 (mulW32 s2 kc))
                (addW32 sk0 (mulW32 s0 ks))
                (addW32 o0 (mulW32 s0 kw))
                (addW32 o1 (mulW32 s1 kw))
                (addW32 o2 (mulW32 s2 kw))
     in dotThreeRows cur spPrev sp (addW32 col w1) r0 r1 r2 acc'

-- | Exact gated rank-1 DeltaNet row update: @r'[c] = (1 - beta) * r[c] + beta * (r[c] + d * k[c])@.
deltaUpdateRow :: Word32 -> Word32 -> Word32 -> Word32 -> Word32 -> List Word32 -> List Word32
deltaUpdateRow _ _ _ _ _ [] = []
deltaUpdateRow sp beta oneMinusBeta d col (m : ms) =
    let kw = selW32 (eqW32 col sp) w1 w0
        v' = addW32 (mulW32 oneMinusBeta m) (mulW32 beta (addW32 m (mulW32 d kw)))
     in v' : deltaUpdateRow sp beta oneMinusBeta d (addW32 col w1) ms

data RegTriple = RegTriple Word32 Word32 Word32

unpackRegs :: List Word32 -> RegTriple
unpackRegs (_ : cur : _ : _ : st : sp : _) = RegTriple cur st sp
unpackRegs _ = RegTriple w0 w2 w0

data StepRes = StepRes RegTriple ThreeRows

stepDeltaRows :: CompiledDeltaWeights -> RegTriple -> ThreeRows -> StepRes
stepDeltaRows cw (RegTriple curPort st sp) (ThreeRows r0 r1 r2) =
    let dk = cdwAlphabet cw
        wStride = cdwTableStride cw
        w2Off = addW32 wStride wStride
        wTr = cdwTrie cw
        bos = subW32 dk w1
        spPrev = selW32 (ltW32 w0 sp) (subW32 sp w1) w0
        DeltaReads cell0 cell1 cell2 stk0 old0 old1 old2 =
            dotThreeRows curPort spPrev sp w0 r0 r1 r2 (DeltaReads w0 w0 w0 w0 w0 w0 w0)
        w1V = clampFinW32 cell1 dk
        w2V = clampFinW32 cell2 dk
        pRole = clampFinW32 cell0 dk
        topTag = clampTagW32 stk0
        -- 6-layer LoopedTProgram controller: 3 PosPrev shifts + 3 TCatMLP2 lookups
        km = dtLookup (addW32 (mulW32 pRole dk) topTag) w1 wTr
        rawAct = dtLookup (addW32 wStride (addW32 (mulW32 km dk) sp)) w2 wTr
        act = dtLookup (addW32 w2Off (addW32 (mulW32 st dk) rawAct)) w0 wTr
        nextPort =
            selW32
                (orB (eqW32 act w3) (eqW32 act w4))
                w1V
                (selW32 (eqW32 act w5) w2V curPort)
        nextSt =
            selW32
                (eqW32 act w1)
                w1
                (selW32 (eqW32 act w2) w2 (selW32 (andB (geW32 act w3) (ltW32 act w6)) w0 st))
        spSucc = selW32 (ltW32 (addW32 sp w1) dk) (addW32 sp w1) bos
        nextSp =
            selW32
                (eqW32 act w3)
                spSucc
                (selW32 (orB (eqW32 act w4) (eqW32 act w5)) spPrev sp)
        -- Gated rank-1 DeltaNet update: S' = (1 - beta) * S + beta * (S + (v - S k) k^T)
        beta = selW32 (eqW32 act w3) w1 w0
        oneMinusBeta = subW32 w1 beta
        wTag = roleToTagW32 pRole
        d0 = subW32 wTag old0
        d1 = subW32 w0 old1
        d2 = subW32 w0 old2
        r0' = deltaUpdateRow sp beta oneMinusBeta d0 w0 r0
        r1' = deltaUpdateRow sp beta oneMinusBeta d1 w0 r1
        r2' = deltaUpdateRow sp beta oneMinusBeta d2 w0 r2
     in StepRes (RegTriple nextPort nextSt nextSp) (ThreeRows r0' r1' r2')

evalDeltaRows :: Nat -> CompiledDeltaWeights -> RegTriple -> ThreeRows -> StepRes
evalDeltaRows Zero _ regs rows = StepRes regs rows
evalDeltaRows (Succ t) cw regs rows =
    let StepRes regs' rows' = stepDeltaRows cw regs rows
     in evalDeltaRows t cw regs' rows'

-- | Execute @t@ ticks of the hybrid 'DeltaLoopedTP' using pre-indexed weights.
evalDeltaLoopedTPCompiled :: Nat -> CompiledDeltaWeights -> DeltaVMState -> DeltaVMState
evalDeltaLoopedTPCompiled ticks cw st =
    let dk = cdwAlphabet cw
        bos = subW32 dk w1
        StepRes (RegTriple cur' st' sp') (ThreeRows r0' r1' r2') =
            evalDeltaRows ticks cw (unpackRegs (dvsRegs st)) (splitThreeRows dk (dvsMem st))
     in DeltaVMState
            { dvsAlphabet = dk
            , dvsRegs = bos : cur' : w0 : w0 : st' : sp' : w0 : w0 : []
            , dvsMem = appendL r0' (appendL r1' r2')
            }

-- | Execute one tick of the hybrid 'DeltaLoopedTP' CPU reference.
stepDeltaLoopedTPRef :: DeltaVMWeights -> DeltaVMState -> DeltaVMState
stepDeltaLoopedTPRef w st = evalDeltaLoopedTPCompiled (Succ Zero) (prepareDeltaVMWeights w) st

-- | Execute @t@ ticks of the hybrid 'DeltaLoopedTP' CPU reference.
evalDeltaLoopedTPRef :: Nat -> DeltaVMWeights -> DeltaVMState -> DeltaVMState
evalDeltaLoopedTPRef ticks w st = evalDeltaLoopedTPCompiled ticks (prepareDeltaVMWeights w) st

-- | Extract the architectural 'VMStatus' from a 'DeltaVMState'.
deltaVMStatus :: DeltaVMState -> VMStatus
deltaVMStatus st =
    let RegTriple _ s _ = unpackRegs (dvsRegs st)
     in decodeVMStatus s

-- | Extract the active port address from a 'DeltaVMState'.
deltaVMPort :: DeltaVMState -> Word32
deltaVMPort st =
    let RegTriple p _ _ = unpackRegs (dvsRegs st)
     in p

-- | Extract the stack pointer register from a 'DeltaVMState'.
deltaVMSp :: DeltaVMState -> Word32
deltaVMSp st =
    let RegTriple _ _ sp = unpackRegs (dvsRegs st)
     in sp

-- | Read back the LIFO tag stack from DeltaNet RAM columns @g .. sp - 1@ (head = top).
readDeltaVMStack :: Word32 -> DeltaVMState -> List StackTag
readDeltaVMStack g st =
    let sp = deltaVMSp st
        tr = listToTrie word32Depth w0 (dvsMem st) DTEmpty
        readCols [] acc = acc
        readCols (col : cols) acc =
            readCols cols (decodeStackTag (dtLookup col w0 tr) : acc)
     in readCols (genRange word32Depth g sp) []

--------------------------------------------------------------------------------
-- SoA Batch Packing for deltaLoopedVMKernel
--------------------------------------------------------------------------------

stateToFlatRows :: DeltaVMState -> List Word32
stateToFlatRows st = appendL (dvsRegs st) (dvsMem st)

data HeadsTails = HeadsTails (List Word32) (List (List Word32))

-- | Transpose a rectangular list of rows (instances x rows) into SoA (rows x instances).
transposeRowHeads :: List (List Word32) -> HeadsTails
transposeRowHeads [] = HeadsTails [] []
transposeRowHeads ([] : rest) = transposeRowHeads rest
transposeRowHeads ((x : xs) : rest) =
    let HeadsTails hs ts = transposeRowHeads rest
     in HeadsTails (x : hs) (xs : ts)

transposeByCount :: Nat -> List (List Word32) -> List Word32
transposeByCount Zero _ = []
transposeByCount (Succ r) mat =
    let HeadsTails hs ts = transposeRowHeads mat
     in appendL hs (transposeByCount r ts)

{- | Pack @B@ 'DeltaVMState' instances sharing alphabet @dk@ into the coalesced
SoA buffer layout @state[row * B + b]@ of length @(8 + 3 * dk) * B@.
-}
packDeltaVMBatch :: List DeltaVMState -> List Word32
packDeltaVMBatch [] = []
packDeltaVMBatch (s0 : rest) =
    let nRows = lengthNat (stateToFlatRows s0)
        mapFlat [] = []
        mapFlat (s : ss) = stateToFlatRows s : mapFlat ss
     in transposeByCount nRows (mapFlat (s0 : rest))

takeChunk :: Nat -> List Word32 -> SplitRes
takeChunk Zero xs = SplitRes [] xs
takeChunk (Succ _) [] = SplitRes [] []
takeChunk (Succ n) (x : xs) =
    let SplitRes hd tl = takeChunk n xs
     in SplitRes (x : hd) tl

chunkIntoRows :: Nat -> Nat -> List Word32 -> List (List Word32)
chunkIntoRows Zero _ _ = []
chunkIntoRows (Succ r) bNat xs =
    let SplitRes row rest = takeChunk bNat xs
     in row : chunkIntoRows r bNat rest

extractInstances :: Nat -> Word32 -> List (List Word32) -> List DeltaVMState
extractInstances Zero _ _ = []
extractInstances (Succ remB) dk rowMat =
    let HeadsTails vals restMat = transposeRowHeads rowMat
        SplitRes regs mem = takeChunk (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) vals
     in DeltaVMState dk regs mem : extractInstances remB dk restMat

{- | Unpack a coalesced SoA buffer of length @(8 + 3 * dk) * B@ back into @B@
'DeltaVMState' instances.
-}
unpackDeltaVMBatch :: Word32 -> Word32 -> List Word32 -> List DeltaVMState
unpackDeltaVMBatch batch dk flat =
    let nRows = w32ToNat word32Depth (addW32 w8 (mulW32 w3 dk))
        bNat = w32ToNat word32Depth batch
        rows = chunkIntoRows nRows bNat flat
     in extractInstances bNat dk rows

--------------------------------------------------------------------------------
-- Lossless FlatINet -> GoIGraphFlat Bridge
--------------------------------------------------------------------------------

data PortAssign = PortAssign Word32 (DTrie Word32)

assignCellPorts ::
    Word32 ->
    Word32 ->
    List Word32 ->
    PortAssign ->
    Either (List Char) PortAssign
assignCellPorts _ _ [] pa = Right pa
assignCellPorts rootCell c (t : ts) (PortAssign nextP baseTr) =
    case eqW32 c rootCell of
        True ->
            case eqW32 t tagRoot of
                True -> assignCellPorts rootCell (addW32 c w1) ts (PortAssign nextP (dtInsert word32Depth c w0 baseTr))
                False -> Left "flatINetToGoIGraph: root cell does not carry tagRoot"
        False ->
            case eqW32 t tagFree of
                True -> assignCellPorts rootCell (addW32 c w1) ts (PortAssign nextP baseTr)
                False ->
                    case eqW32 t tagCon of
                        True ->
                            assignCellPorts
                                rootCell
                                (addW32 c w1)
                                ts
                                (PortAssign (addW32 nextP w3) (dtInsert word32Depth c nextP baseTr))
                        False ->
                            case andB (geW32 t tagDupBase) (neW32 t tagFwd) of
                                True ->
                                    assignCellPorts
                                        rootCell
                                        (addW32 c w1)
                                        ts
                                        (PortAssign (addW32 nextP w3) (dtInsert word32Depth c nextP baseTr))
                                False ->
                                    case eqW32 t tagEra of
                                        True ->
                                            assignCellPorts
                                                rootCell
                                                (addW32 c w1)
                                                ts
                                                (PortAssign (addW32 nextP w1) (dtInsert word32Depth c nextP baseTr))
                                        False ->
                                            Left "flatINetToGoIGraph: net contains non-GoI hardware/template cell"

epToGoIPort :: Word32 -> DTrie Word32 -> Word32 -> Word32
epToGoIPort rootCell baseTr ep =
    case eqW32 ep epNone of
        True -> w0
        False ->
            let c = epCell ep
                s = epSlot ep
             in case eqW32 c rootCell of
                    True -> w0
                    False -> addW32 (dtLookup c w0 baseTr) s

buildGoIPorts ::
    Word32 ->
    DTrie Word32 ->
    Word32 ->
    List Word32 ->
    List Word32 ->
    List GoIPortFlat ->
    List GoIPortFlat
buildGoIPorts _ _ _ [] _ acc = reverseL acc
buildGoIPorts rootCell baseTr c (t : ts) (p0 : p1 : p2 : _ : ps) acc =
    case eqW32 c rootCell of
        True -> buildGoIPorts rootCell baseTr (addW32 c w1) ts ps acc
        False ->
            case eqW32 t tagCon of
                True ->
                    let wp = epToGoIPort rootCell baseTr p0
                        w1E = epToGoIPort rootCell baseTr p1
                        w2E = epToGoIPort rootCell baseTr p2
                        gP = MkGoIPortFlat RConPrin w1E w2E
                        gA1 = MkGoIPortFlat RConAux1 wp wp
                        gA2 = MkGoIPortFlat RConAux2 wp wp
                     in buildGoIPorts rootCell baseTr (addW32 c w1) ts ps (gA2 : gA1 : gP : acc)
                False ->
                    case andB (geW32 t tagDupBase) (neW32 t tagFwd) of
                        True ->
                            let wp = epToGoIPort rootCell baseTr p0
                                w1E = epToGoIPort rootCell baseTr p1
                                w2E = epToGoIPort rootCell baseTr p2
                                gP = MkGoIPortFlat RDupPrin w1E w2E
                                gA1 = MkGoIPortFlat RDupAux1 wp wp
                                gA2 = MkGoIPortFlat RDupAux2 wp wp
                             in buildGoIPorts rootCell baseTr (addW32 c w1) ts ps (gA2 : gA1 : gP : acc)
                        False ->
                            case eqW32 t tagEra of
                                True ->
                                    let wp = epToGoIPort rootCell baseTr p0
                                        gE = MkGoIPortFlat REra wp wp
                                     in buildGoIPorts rootCell baseTr (addW32 c w1) ts ps (gE : acc)
                                False -> buildGoIPorts rootCell baseTr (addW32 c w1) ts ps acc
buildGoIPorts _ _ _ (_ : _) _ acc = reverseL acc

findRootWire :: Word32 -> Word32 -> List Word32 -> Word32
findRootWire target c (p0 : _ : _ : _ : ps) =
    case eqW32 c target of
        True -> p0
        False -> findRootWire target (addW32 c w1) ps
findRootWire _ _ _ = epNone

{- | Losslessly convert any single-root pure Lafont 'FlatINet' (@ROOT@, @CON@,
@DUP@, @ERA@ only) into a port-addressed 'GoIGraphFlat'.
-}
flatINetToGoIGraph :: FlatINet -> Either (List Char) GoIGraphFlat
flatINetToGoIGraph net =
    case fiRootCells net of
        (rootCell : []) ->
            case assignCellPorts rootCell w0 (fiTags net) (PortAssign w1 DTEmpty) of
                Left err -> Left err
                Right (PortAssign _ baseTr) ->
                    let bodyPorts = buildGoIPorts rootCell baseTr w0 (fiTags net) (fiPorts net) []
                        exitPort = MkGoIPortFlat RExit w0 w0
                        rootEp = findRootWire rootCell w0 (fiPorts net)
                        entryPort = epToGoIPort rootCell baseTr rootEp
                     in Right (GoIGraphFlat (exitPort : bodyPorts) entryPort)
        _ -> Left "flatINetToGoIGraph: requires exactly one root boundary cell"

--------------------------------------------------------------------------------
-- Certified BCI, DUP/ERA, and Non-1D Cyclic GoI Combinator Nets
--------------------------------------------------------------------------------

-- | Identity combinator @I@ (4 ports; entry 1, cap 3, halts at port 0 in 3 steps).
goiNetI :: GoIGraphFlat
goiNetI =
    GoIGraphFlat
        ( MkGoIPortFlat RExit w0 w0
            : MkGoIPortFlat RConPrin w3 w2
            : MkGoIPortFlat RConAux1 w0 w0
            : MkGoIPortFlat RConAux2 w0 w0
            : []
        )
        w1

-- | Application @I I@ (10 ports; entry 3, cap 4, halts at port 0 in 11 steps).
goiNetII :: GoIGraphFlat
goiNetII =
    GoIGraphFlat
        ( MkGoIPortFlat RExit w0 w0
            : MkGoIPortFlat RConPrin w7 w0
            : MkGoIPortFlat RConAux1 w4 w4
            : MkGoIPortFlat RConAux2 w4 w4
            : MkGoIPortFlat RConPrin w6 w5
            : MkGoIPortFlat RConAux1 w1 w1
            : MkGoIPortFlat RConAux2 w1 w1
            : MkGoIPortFlat RConPrin w9 w8
            : MkGoIPortFlat RConAux1 w2 w2
            : MkGoIPortFlat RConAux2 w2 w2
            : []
        )
        w3

-- | Composition combinator @B@ (5 @CON@ cells + @Exit@ = 16 ports; entry 1, cap 6).
goiNetB :: GoIGraphFlat
goiNetB =
    GoIGraphFlat
        ( MkGoIPortFlat RExit w0 w0
            : MkGoIPortFlat RConPrin w10 w4
            : MkGoIPortFlat RConAux1 w0 w0
            : MkGoIPortFlat RConAux2 w0 w0
            : MkGoIPortFlat RConPrin w13 w7
            : MkGoIPortFlat RConAux1 w3 w3
            : MkGoIPortFlat RConAux2 w3 w3
            : MkGoIPortFlat RConPrin w14 w12
            : MkGoIPortFlat RConAux1 w6 w6
            : MkGoIPortFlat RConAux2 w6 w6
            : MkGoIPortFlat RConPrin w15 w9
            : MkGoIPortFlat RConAux1 w2 w2
            : MkGoIPortFlat RConAux2 w2 w2
            : MkGoIPortFlat RConPrin w8 w11
            : MkGoIPortFlat RConAux1 w5 w5
            : MkGoIPortFlat RConAux2 w5 w5
            : []
        )
        w1

-- | Exchange combinator @C@ (5 @CON@ cells + @Exit@ = 16 ports; entry 1, cap 6).
goiNetC :: GoIGraphFlat
goiNetC =
    GoIGraphFlat
        ( MkGoIPortFlat RExit w0 w0
            : MkGoIPortFlat RConPrin w10 w4
            : MkGoIPortFlat RConAux1 w0 w0
            : MkGoIPortFlat RConAux2 w0 w0
            : MkGoIPortFlat RConPrin w14 w7
            : MkGoIPortFlat RConAux1 w3 w3
            : MkGoIPortFlat RConAux2 w3 w3
            : MkGoIPortFlat RConPrin w11 w15
            : MkGoIPortFlat RConAux1 w6 w6
            : MkGoIPortFlat RConAux2 w6 w6
            : MkGoIPortFlat RConPrin w8 w13
            : MkGoIPortFlat RConAux1 w2 w2
            : MkGoIPortFlat RConAux2 w2 w2
            : MkGoIPortFlat RConPrin w5 w9
            : MkGoIPortFlat RConAux1 w12 w12
            : MkGoIPortFlat RConAux2 w12 w12
            : []
        )
        w1

-- | Full 11-cell combinator application @((B I) I) I@ (34 ports; entry 3, cap 8, 67 steps).
goiNetBIII :: GoIGraphFlat
goiNetBIII =
    GoIGraphFlat
        ( MkGoIPortFlat RExit w0 w0
            : MkGoIPortFlat RConPrin w31 w0
            : MkGoIPortFlat RConAux1 w6 w6
            : MkGoIPortFlat RConAux2 w6 w6
            : MkGoIPortFlat RConPrin w28 w1
            : MkGoIPortFlat RConAux1 w9 w9
            : MkGoIPortFlat RConAux2 w9 w9
            : MkGoIPortFlat RConPrin w25 w4
            : MkGoIPortFlat RConAux1 w10 w10
            : MkGoIPortFlat RConAux2 w10 w10
            : MkGoIPortFlat RConPrin w19 w13
            : MkGoIPortFlat RConAux1 w7 w7
            : MkGoIPortFlat RConAux2 w7 w7
            : MkGoIPortFlat RConPrin w22 w16
            : MkGoIPortFlat RConAux1 w12 w12
            : MkGoIPortFlat RConAux2 w12 w12
            : MkGoIPortFlat RConPrin w23 w21
            : MkGoIPortFlat RConAux1 w15 w15
            : MkGoIPortFlat RConAux2 w15 w15
            : MkGoIPortFlat RConPrin w24 w18
            : MkGoIPortFlat RConAux1 w11 w11
            : MkGoIPortFlat RConAux2 w11 w11
            : MkGoIPortFlat RConPrin w17 w20
            : MkGoIPortFlat RConAux1 w14 w14
            : MkGoIPortFlat RConAux2 w14 w14
            : MkGoIPortFlat RConPrin w27 w26
            : MkGoIPortFlat RConAux1 w8 w8
            : MkGoIPortFlat RConAux2 w8 w8
            : MkGoIPortFlat RConPrin w30 w29
            : MkGoIPortFlat RConAux1 w5 w5
            : MkGoIPortFlat RConAux2 w5 w5
            : MkGoIPortFlat RConPrin w33 w32
            : MkGoIPortFlat RConAux1 w2 w2
            : MkGoIPortFlat RConAux2 w2 w2
            : []
        )
        w3

-- | @DUP@ + @CON(I)@ + @ERA@ + @Exit@ net (8 ports; entry 1, cap 4).
goiNetDupEra :: GoIGraphFlat
goiNetDupEra =
    GoIGraphFlat
        ( MkGoIPortFlat RExit w0 w0
            : MkGoIPortFlat RDupPrin w4 w7
            : MkGoIPortFlat RDupAux1 w0 w0
            : MkGoIPortFlat RDupAux2 w0 w0
            : MkGoIPortFlat RConPrin w6 w5
            : MkGoIPortFlat RConAux1 w2 w2
            : MkGoIPortFlat RConAux2 w2 w2
            : MkGoIPortFlat REra w3 w3
            : []
        )
        w1

-- | Non-1D cyclic wiring negative control (6 ports; entry 1, cap 3, period-4 oscillation 1->4->5->2->1).
goiNetCycle :: GoIGraphFlat
goiNetCycle =
    GoIGraphFlat
        ( MkGoIPortFlat RExit w0 w0
            : MkGoIPortFlat RConPrin w4 w0
            : MkGoIPortFlat RConAux1 w1 w1
            : MkGoIPortFlat RExit w3 w3
            : MkGoIPortFlat RConAux1 w5 w5
            : MkGoIPortFlat RConPrin w2 w0
            : []
        )
        w1
