{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure, total symbolic core for hybrid neural + verified 'DeltaLoopedTP'
execution.

This module defines a small language of linear and affine Boolean combinator
circuits ('GateOp', 'Circuit') that compile directly — with zero @DUP@ nodes
and zero hardware ALU cells — into static Geometry of Interaction graphs
('GoIGraphFlat') and orthogonal-key DeltaNet fast-weight states
('DeltaVMState') executable by the certified 6-layer looped transformer VM
("Data.GPU.DeltaVM").

All definitions in this module depend only on @base@ and @dependent-base@ and
verify strictly total (@Totality: total@).
-}
module Data.GPU.Hybrid (
    -- * Symbolic Boolean combinator circuit AST
    GateOp (..),
    Circuit (..),
    encodeGateOp,
    decodeGateOp,
    evalGateHs,
    evalCircuitHs,

    -- * Pure functional and direct total GoI / DeltaVM lowering
    circuitToFExpr,
    circuitToFlatINet,
    circuitToGoIGraph,
    padGoIGraph,
    circuitToPaddedGoIGraph,
    circuitGraphPortCount,
    circuitToDeltaVMState,
    decodeHybridDeltaVM,
    evalHybridDeltaVMRef,
) where

import Data.GPU.DeltaVM (
    CompiledDeltaWeights,
    DeltaVMState (..),
    GoIGraphFlat (..),
    GoIPortFlat (..),
    GoIVMStateFlat (..),
    PortRole (..),
    StackTag (..),
    VMStatus (..),
    deltaVMPort,
    deltaVMStatus,
    evalDeltaLoopedTPCompiled,
    flatINetToGoIGraph,
    goiGraphSize,
    loadDeltaVMState,
    readDeltaVMStack,
 )
import Data.GPU.INet.Bridge (
    FlatINet (..),
    epNone,
    packEp,
    tagCon,
    tagEra,
    tagRoot,
 )
import Data.GPU.INet.Compile (FExpr (..))
import Data.Nat.Dependent (Nat (..))
import GHC.Exts (Word#, eqWord#, plusWord#, word32ToWord#, wordToWord32#)
import GHC.List (List)
import GHC.Word (Word32 (..))

{- Note [Linear-Affine Scott Boolean Gadgets for DeltaLoopedTP]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Every `GateOp` compiles into a pure `CON`/`ERA` Lafont gadget over Scott
Booleans (`False = \f t -> f`, `True = \f t -> t`) with zero `DUP` nodes:

  GateId     ~> (\x -> x) prev                               ( 2 cells,  6 ports)
  GateNot    ~> \f t -> (prev t) f                           ( 4 cells, 12 ports)
  GateAnd a  ~> ((a (\x f t -> f) (\x -> x)) prev)           (12 cells, 30 ports)
  GateOr  a  ~> ((a (\x -> x) (\x f t -> t)) prev)           (12 cells, 30 ports)
  GateXor a  ~> ((a (\x -> x) (\x f t -> (x t) f)) prev)     (12 cells, 34 ports)

Because each variable occurs at most once and every binary gate dispatches
linearly on the auxiliary bit `a` before traversing `prev`, arbitrary-depth
compositions execute in strictly `O(depth)` GoI ticks with `O(1)` stack depth
(`<= 6` tags) on the certified 6-layer `DeltaLoopedTP` fast-weight RAM without
`CON-DUP` commutation and with zero hardware ALU cells.

`circuitToFlatINet` emits cells top-down from `ROOT` (cell 0) in one linear
pass without wire patching or lookup maps, keeping the entire lowering strictly
total and `O(depth)` in time and memory.
-}

--------------------------------------------------------------------------------
-- Total Word32 Primop Helpers
--------------------------------------------------------------------------------

wLit :: Word# -> Word32
wLit x = W32# (wordToWord32# x)

w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12 :: Word32
w0 = wLit 0##
w1 = wLit 1##
w2 = wLit 2##
w3 = wLit 3##
w4 = wLit 4##
w5 = wLit 5##
w6 = wLit 6##
w7 = wLit 7##
w8 = wLit 8##
w9 = wLit 9##
w10 = wLit 10##
w11 = wLit 11##
w12 = wLit 12##

addW32 :: Word32 -> Word32 -> Word32
addW32 (W32# a) (W32# b) = W32# (wordToWord32# (plusWord# (word32ToWord# a) (word32ToWord# b)))

eqW32 :: Word32 -> Word32 -> Bool
eqW32 (W32# a) (W32# b) =
    case eqWord# (word32ToWord# a) (word32ToWord# b) of
        0# -> False
        _ -> True

reverseL :: List a -> List a
reverseL xs = go xs []
  where
    go [] acc = acc
    go (y : ys) acc = go ys (y : acc)

appendL :: List a -> List a -> List a
appendL [] ys = ys
appendL (x : xs) ys = x : appendL xs ys

--------------------------------------------------------------------------------
-- Symbolic Boolean Combinator Circuit AST
--------------------------------------------------------------------------------

{- | Pure linear/affine Boolean combinator step predicted by a neural encoder
and executed exactly inside the certified 6-layer 'DeltaLoopedTP' VM.
-}
data GateOp
    = -- | Identity combinator @\b -> b@.
      GateId
    | -- | Negation combinator @\b f t -> b t f@.
      GateNot
    | -- | Conjunction with auxiliary Scott Boolean @a@.
      GateAnd !Bool
    | -- | Disjunction with auxiliary Scott Boolean @a@.
      GateOr !Bool
    | -- | Exclusive-or with auxiliary Scott Boolean @a@.
      GateXor !Bool
    deriving (Eq, Show)

-- | A symbolic Boolean circuit: initial bit followed by an ordered gate chain.
data Circuit = MkCircuit
    { circInit :: !Bool
    -- ^ Initial Boolean input value.
    , circOps :: !(List GateOp)
    -- ^ Ordered sequence of combinator gates applied left to right.
    }
    deriving (Eq, Show)

-- | Encode a 'GateOp' into its 8-class neural token index (@0..7@).
encodeGateOp :: GateOp -> Word32
encodeGateOp GateId = w0
encodeGateOp GateNot = w1
encodeGateOp (GateAnd False) = w2
encodeGateOp (GateAnd True) = w3
encodeGateOp (GateOr False) = w4
encodeGateOp (GateOr True) = w5
encodeGateOp (GateXor False) = w6
encodeGateOp (GateXor True) = w7

-- | Decode an 8-class neural token index (@0..7@) into its 'GateOp'.
decodeGateOp :: Word32 -> GateOp
decodeGateOp tok
    | eqW32 tok w0 = GateId
    | eqW32 tok w1 = GateNot
    | eqW32 tok w2 = GateAnd False
    | eqW32 tok w3 = GateAnd True
    | eqW32 tok w4 = GateOr False
    | eqW32 tok w5 = GateOr True
    | eqW32 tok w6 = GateXor False
    | otherwise = GateXor True

-- | Exact reference semantics of one 'GateOp'.
evalGateHs :: GateOp -> Bool -> Bool
evalGateHs GateId b = b
evalGateHs GateNot b = not b
evalGateHs (GateAnd a) b = b && a
evalGateHs (GateOr a) b = b || a
evalGateHs (GateXor a) b =
    case a of
        False -> b
        True -> not b

-- | Exact reference semantics of a 'Circuit'.
evalCircuitHs :: Circuit -> Bool
evalCircuitHs (MkCircuit b0 ops) = go b0 ops
  where
    go acc [] = acc
    go acc (op : rest) = go (evalGateHs op acc) rest

--------------------------------------------------------------------------------
-- Pure FExpr Lowering (for Cross-Checking Against Data.GPU.DeltaVM.Comb)
--------------------------------------------------------------------------------

scottBoolF :: Bool -> FExpr
scottBoolF False = FLam "f" (FLam "t" (FVar "f"))
scottBoolF True = FLam "f" (FLam "t" (FVar "t"))

applyGateF :: GateOp -> FExpr -> FExpr
applyGateF GateId prev = FApp (FLam "x" (FVar "x")) prev
applyGateF GateNot prev =
    FLam "f" (FLam "t" (FApp (FApp prev (FVar "t")) (FVar "f")))
applyGateF (GateAnd a) prev =
    let constFalseF = FLam "x" (FLam "f" (FLam "t" (FVar "f")))
        idF = FLam "x" (FVar "x")
     in FApp (FApp (FApp (scottBoolF a) constFalseF) idF) prev
applyGateF (GateOr a) prev =
    let idF = FLam "x" (FVar "x")
        constTrueF = FLam "x" (FLam "f" (FLam "t" (FVar "t")))
     in FApp (FApp (FApp (scottBoolF a) idF) constTrueF) prev
applyGateF (GateXor a) prev =
    let idF = FLam "x" (FVar "x")
        notF = FLam "x" (FLam "f" (FLam "t" (FApp (FApp (FVar "x") (FVar "t")) (FVar "f"))))
     in FApp (FApp (FApp (scottBoolF a) idF) notF) prev

-- | Lower a 'Circuit' into a pure zero-ALU, zero-@DUP@ Scott-Boolean 'FExpr'.
circuitToFExpr :: Circuit -> FExpr
circuitToFExpr (MkCircuit b0 ops) = go (scottBoolF b0) ops
  where
    go acc [] = acc
    go acc (op : rest) = go (applyGateF op acc) rest

--------------------------------------------------------------------------------
-- Direct Strictly Total O(L) FlatINet and GoIGraphFlat Lowering
--------------------------------------------------------------------------------

data EmitChunk = MkEmitChunk (List Word32) (List Word32)

mkCell :: Word32 -> Word32 -> Word32 -> Word32 -> EmitChunk
mkCell tg p0 p1 p2 = MkEmitChunk (tg : []) (p0 : p1 : p2 : w0 : [])

catChunks :: EmitChunk -> EmitChunk -> EmitChunk
catChunks (MkEmitChunk t1 p1) (MkEmitChunk t2 p2) = MkEmitChunk (appendL t1 t2) (appendL p1 p2)

headOutEp :: Word32 -> List GateOp -> Word32
headOutEp c [] = packEp c w0
headOutEp c (GateId : _) = packEp c w2
headOutEp c (GateNot : _) = packEp c w0
headOutEp c (GateAnd _ : _) = packEp c w2
headOutEp c (GateOr _ : _) = packEp c w2
headOutEp c (GateXor _ : _) = packEp c w2

emitBoolCells :: Word32 -> Word32 -> Bool -> EmitChunk
emitBoolCells c outEp False =
    let c1 = addW32 c w1
        c2 = addW32 c w2
     in catChunks
            (mkCell tagCon outEp (packEp c1 w2) (packEp c1 w0))
            ( catChunks
                (mkCell tagCon (packEp c w2) (packEp c2 w0) (packEp c w1))
                (mkCell tagEra (packEp c1 w1) epNone epNone)
            )
emitBoolCells c outEp True =
    let c1 = addW32 c w1
        c2 = addW32 c w2
     in catChunks
            (mkCell tagCon outEp (packEp c2 w0) (packEp c1 w0))
            ( catChunks
                (mkCell tagCon (packEp c w2) (packEp c1 w2) (packEp c1 w1))
                (mkCell tagEra (packEp c w1) epNone epNone)
            )

emitRevChain :: Word32 -> Word32 -> Bool -> List GateOp -> EmitChunk
emitRevChain c outEp b0 [] = emitBoolCells c outEp b0
emitRevChain c outEp b0 (GateId : rest) =
    let c1 = addW32 c w1
        nextC = addW32 c w2
        prevOut = headOutEp nextC rest
        here =
            catChunks
                (mkCell tagCon (packEp c1 w0) prevOut outEp)
                (mkCell tagCon (packEp c w0) (packEp c1 w2) (packEp c1 w1))
     in catChunks here (emitRevChain nextC (packEp c w1) b0 rest)
emitRevChain c outEp b0 (GateNot : rest) =
    let c1 = addW32 c w1
        c2 = addW32 c w2
        c3 = addW32 c w3
        nextC = addW32 c w4
        prevOut = headOutEp nextC rest
        here =
            catChunks
                (mkCell tagCon outEp (packEp c3 w1) (packEp c1 w0))
                ( catChunks
                    (mkCell tagCon (packEp c w2) (packEp c2 w1) (packEp c3 w2))
                    ( catChunks
                        (mkCell tagCon prevOut (packEp c1 w1) (packEp c3 w0))
                        (mkCell tagCon (packEp c2 w2) (packEp c w1) (packEp c1 w2))
                    )
                )
     in catChunks here (emitRevChain nextC (packEp c2 w0) b0 rest)
emitRevChain c outEp b0 (GateAnd a : rest) =
    let c1 = addW32 c w1
        c2 = addW32 c w2
        c3 = addW32 c w3
        c4 = addW32 c w4
        c7 = addW32 c w7
        c8 = addW32 c w8
        c9 = addW32 c w9
        c10 = addW32 c w10
        c11 = addW32 c w11
        nextC = addW32 c w12
        prevOut = headOutEp nextC rest
        appsAndId =
            catChunks
                (mkCell tagCon (packEp c1 w2) prevOut outEp)
                ( catChunks
                    (mkCell tagCon (packEp c2 w2) (packEp c3 w0) (packEp c w0))
                    ( catChunks
                        (mkCell tagCon (packEp c4 w0) (packEp c7 w0) (packEp c1 w0))
                        (mkCell tagCon (packEp c1 w1) (packEp c3 w2) (packEp c3 w1))
                    )
                )
        constFalseLam =
            catChunks
                (mkCell tagCon (packEp c2 w1) (packEp c10 w0) (packEp c8 w0))
                ( catChunks
                    (mkCell tagCon (packEp c7 w2) (packEp c9 w2) (packEp c9 w0))
                    ( catChunks
                        (mkCell tagCon (packEp c8 w2) (packEp c11 w0) (packEp c8 w1))
                        ( catChunks
                            (mkCell tagEra (packEp c7 w1) epNone epNone)
                            (mkCell tagEra (packEp c9 w1) epNone epNone)
                        )
                    )
                )
        here = catChunks appsAndId (catChunks (emitBoolCells c4 (packEp c2 w0) a) constFalseLam)
     in catChunks here (emitRevChain nextC (packEp c w1) b0 rest)
emitRevChain c outEp b0 (GateOr a : rest) =
    let c1 = addW32 c w1
        c2 = addW32 c w2
        c3 = addW32 c w3
        c4 = addW32 c w4
        c7 = addW32 c w7
        c8 = addW32 c w8
        c9 = addW32 c w9
        c10 = addW32 c w10
        c11 = addW32 c w11
        nextC = addW32 c w12
        prevOut = headOutEp nextC rest
        appsAndId =
            catChunks
                (mkCell tagCon (packEp c1 w2) prevOut outEp)
                ( catChunks
                    (mkCell tagCon (packEp c2 w2) (packEp c7 w0) (packEp c w0))
                    ( catChunks
                        (mkCell tagCon (packEp c4 w0) (packEp c3 w0) (packEp c1 w0))
                        (mkCell tagCon (packEp c2 w1) (packEp c3 w2) (packEp c3 w1))
                    )
                )
        constTrueLam =
            catChunks
                (mkCell tagCon (packEp c1 w1) (packEp c10 w0) (packEp c8 w0))
                ( catChunks
                    (mkCell tagCon (packEp c7 w2) (packEp c11 w0) (packEp c9 w0))
                    ( catChunks
                        (mkCell tagCon (packEp c8 w2) (packEp c9 w2) (packEp c9 w1))
                        ( catChunks
                            (mkCell tagEra (packEp c7 w1) epNone epNone)
                            (mkCell tagEra (packEp c8 w1) epNone epNone)
                        )
                    )
                )
        here = catChunks appsAndId (catChunks (emitBoolCells c4 (packEp c2 w0) a) constTrueLam)
     in catChunks here (emitRevChain nextC (packEp c w1) b0 rest)
emitRevChain c outEp b0 (GateXor a : rest) =
    let c1 = addW32 c w1
        c2 = addW32 c w2
        c3 = addW32 c w3
        c4 = addW32 c w4
        c7 = addW32 c w7
        c8 = addW32 c w8
        c9 = addW32 c w9
        c10 = addW32 c w10
        c11 = addW32 c w11
        nextC = addW32 c w12
        prevOut = headOutEp nextC rest
        appsAndId =
            catChunks
                (mkCell tagCon (packEp c1 w2) prevOut outEp)
                ( catChunks
                    (mkCell tagCon (packEp c2 w2) (packEp c7 w0) (packEp c w0))
                    ( catChunks
                        (mkCell tagCon (packEp c4 w0) (packEp c3 w0) (packEp c1 w0))
                        (mkCell tagCon (packEp c2 w1) (packEp c3 w2) (packEp c3 w1))
                    )
                )
        notLam =
            catChunks
                (mkCell tagCon (packEp c1 w1) (packEp c10 w0) (packEp c8 w0))
                ( catChunks
                    (mkCell tagCon (packEp c7 w2) (packEp c11 w1) (packEp c9 w0))
                    ( catChunks
                        (mkCell tagCon (packEp c8 w2) (packEp c10 w1) (packEp c11 w2))
                        ( catChunks
                            (mkCell tagCon (packEp c7 w1) (packEp c9 w1) (packEp c11 w0))
                            (mkCell tagCon (packEp c10 w2) (packEp c8 w1) (packEp c9 w2))
                        )
                    )
                )
        here = catChunks appsAndId (catChunks (emitBoolCells c4 (packEp c2 w0) a) notLam)
     in catChunks here (emitRevChain nextC (packEp c w1) b0 rest)

lengthNatL :: List a -> Nat
lengthNatL [] = Zero
lengthNatL (_ : xs) = Succ (lengthNatL xs)

{- | Compile a 'Circuit' directly into a pure @CON@/@ERA@ 'FlatINet' in @O(L)@
time with zero @DUP@ nodes and zero hardware ALU cells.
-}
circuitToFlatINet :: Circuit -> FlatINet
circuitToFlatINet (MkCircuit b0 ops) =
    let revOps = reverseL ops
        topOut = headOutEp w1 revOps
        rootChunk = mkCell tagRoot topOut epNone epNone
        MkEmitChunk tags ports = catChunks rootChunk (emitRevChain w1 (packEp w0 w0) b0 revOps)
     in FlatINet
            { fiNumRoots = Succ Zero
            , fiRootCells = w0 : []
            , fiBookEnd = Zero
            , fiMaxTmpl = Zero
            , fiNumCells = lengthNatL tags
            , fiTags = tags
            , fiPorts = ports
            , fiActive = []
            , fiScalarCode = []
            }

-- | Lower a 'Circuit' directly into a static 'GoIGraphFlat' for 'DeltaLoopedTP'.
circuitToGoIGraph :: Circuit -> Either (List Char) GoIGraphFlat
circuitToGoIGraph c = flatINetToGoIGraph (circuitToFlatINet c)

{- | Pad a 'GoIGraphFlat' with unreachable 'RExit' columns up to @targetPorts@ so
heterogeneous circuits share one stack base @g@ in a single 'DeltaLoopedTP' batch.
-}
padGoIGraph :: Nat -> GoIGraphFlat -> GoIGraphFlat
padGoIGraph targetPorts (GoIGraphFlat ports entry) =
    GoIGraphFlat (padList targetPorts ports) entry
  where
    padList :: Nat -> List GoIPortFlat -> List GoIPortFlat
    padList Zero xs = xs
    padList (Succ k) [] = MkGoIPortFlat RExit w0 w0 : padList k []
    padList (Succ k) (x : xs) = x : padList k xs

-- | Lower a 'Circuit' into a padded 'GoIGraphFlat' of fixed port count @targetPorts@.
circuitToPaddedGoIGraph :: Nat -> Circuit -> Either (List Char) GoIGraphFlat
circuitToPaddedGoIGraph targetPorts c =
    case circuitToGoIGraph c of
        Left err -> Left err
        Right g -> Right (padGoIGraph targetPorts g)

-- | Compute the exact number of GoI ports produced by 'circuitToGoIGraph'.
circuitGraphPortCount :: Circuit -> Word32
circuitGraphPortCount (MkCircuit _ ops) = go (addW32 w1 w7) ops
  where
    go acc [] = acc
    go acc (GateId : rest) = go (addW32 acc w6) rest
    go acc (GateNot : rest) = go (addW32 acc w12) rest
    go acc (GateAnd _ : rest) = go (addW32 acc (addW32 w12 (addW32 w12 w6))) rest
    go acc (GateOr _ : rest) = go (addW32 acc (addW32 w12 (addW32 w12 w6))) rest
    go acc (GateXor _ : rest) = go (addW32 acc (addW32 w12 (addW32 w12 w10))) rest

-- | Write a padded 'Circuit' into the orthogonal-key DeltaNet fast-weight matrix of a 'DeltaVMState'.
circuitToDeltaVMState :: Nat -> Word32 -> Circuit -> Either (List Char) DeltaVMState
circuitToDeltaVMState targetPorts dk c =
    case circuitToPaddedGoIGraph targetPorts c of
        Left err -> Left err
        Right g ->
            Right
                ( loadDeltaVMState
                    dk
                    g
                    (MkGoIVMStateFlat VMRun (ggEntryPort g) (TagConR : TagConR : []))
                )

-- | Decode the exact Boolean output from a halted 'DeltaVMState' given its graph size @g@.
decodeHybridDeltaVM :: Word32 -> DeltaVMState -> Maybe Bool
decodeHybridDeltaVM g st =
    case deltaVMStatus st of
        VMExit ->
            if eqW32 (deltaVMPort st) w0
                then case readDeltaVMStack g st of
                    (TagConL : []) -> Just False
                    (TagConR : TagConL : []) -> Just True
                    _ -> Nothing
                else Nothing
        _ -> Nothing

-- | Execute a padded 'Circuit' end to end on the pure CPU 'DeltaLoopedTP' reference.
evalHybridDeltaVMRef :: Nat -> Nat -> CompiledDeltaWeights -> Word32 -> Circuit -> Either (List Char) Bool
evalHybridDeltaVMRef targetPorts ticks cw dk c =
    case circuitToPaddedGoIGraph targetPorts c of
        Left err -> Left err
        Right g ->
            let st0 =
                    loadDeltaVMState
                        dk
                        g
                        (MkGoIVMStateFlat VMRun (ggEntryPort g) (TagConR : TagConR : []))
                stEnd = evalDeltaLoopedTPCompiled ticks cw st0
             in case decodeHybridDeltaVM (goiGraphSize g) stEnd of
                    Just b -> Right b
                    Nothing -> Left "Data.GPU.Hybrid: DeltaVM did not halt in a valid Scott Bool state"
