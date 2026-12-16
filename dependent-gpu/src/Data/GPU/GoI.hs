{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Plugin-free typed higher-order abstract syntax (HOAS) execution interface
for Geometry of Interaction and Lafont Interaction Nets.

Programs written with the typed HOAS combinators from "Data.GPU.GoI.Core"
compile to either the parallel Lafont Interaction Calculus engine ('INet',
supporting 'CUDA', 'AVX512', 'WebGPU', and pure 'CPU') or a 6-layer
Looped Transformer with DeltaNet memory ('DeltaVM'). The indexed VM
simulation theorem relates its typed controller to the reference token
machine for bounded initial states. This interface handles lowering,
execution, and result decoding separately.

Also exports compact 'FProg' serialization ('serializeFProg' /
'deserializeFProg') and static-program runners ('runSerializedFProgWith' /
'runSerializedFProgBatchWith') so compile-time Core plugins can splice
validated programs with zero runtime re-compilation.
-}
module Data.GPU.GoI (
    -- * Re-exported pure total HOAS EDSL and configuration
    module Data.GPU.GoI.Core,

    -- * Host-to-GoI marshaling
    GoICodec (..),

    -- * High-level HOAS execution entry points
    runViaGoI,
    runViaGoIBatch,
    runViaGoIWith,
    runViaGoIBatchWith,
    runViaGoIProgramsWith,

    -- * Reusable execution sessions (amortized kernel compile)
    GoISession,
    withGoISession,
    runGoISession,
    runGoISessionBatch,
    runGoISessionPrograms,

    -- * Static FProg execution and compact serialization (plugin bridge)
    runFProgWith,
    runFProgBatchWith,
    runSerializedFProgWith,
    runSerializedFProgBatchWith,
    serializeFProg,
    deserializeFProg,
) where

import Control.Exception (SomeException, try)
import Data.Char (isDigit, isSpace)
import Data.GPU.DeltaVM (
    GoIGraphFlat (..),
    GoIVMStateFlat (..),
    StackTag,
    VMStatus (..),
    compileDeltaVMWeights,
    deltaVMPort,
    deltaVMStatus,
    evalDeltaLoopedTPCompiled,
    goiGraphSize,
    loadDeltaVMState,
    prepareDeltaVMWeights,
    readDeltaVMStack,
 )
import Data.GPU.DeltaVM.Comb (
    decodeGoIScottBool,
    decodeGoIScottNatAt,
    fprogToGoIGraph,
    goiProbeScottBool,
    goiProbeScottNatAt,
 )
import Data.GPU.GoI.Core
import Data.GPU.INet.Bridge (
    CPUResult (..),
    FlatINet (..),
    epCell,
    epNone,
    reduceINetCPU,
    tagCon,
    tagEra,
    tagNum,
 )
import Data.GPU.INet.Compile (
    CombLoweringMode (..),
    FExpr (..),
    FOp (..),
    FProg (..),
    compileBatchProgramsWith,
 )
import Data.GPU.Runtime.Native (
    Backend (..),
    DeltaVMProg,
    DeltaVMRunResult (..),
    GpuCtx,
    INetProg,
    INetRootResult (..),
    INetRunResult (..),
    execDeltaVMBatch,
    execINetRoots,
    runINetGPU,
    supportedBackends,
    withDeltaVMProg,
    withGpuCtx,
    withINetProg,
 )
import Data.Int (Int32)
import Data.Nat.Dependent (Nat (..))
import Data.Proxy (Proxy (..))
import Data.Word (Word32)

{- Note [Pure vs Primops Observation and Readback]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In `Primops` mode, scalar outputs (`Word32`, `Int`, `Bool`, `Nat`) wrap the
result expression so the final root reduces to a single hardware `NUM` cell.
`runViaGoIBatchWith` then uses `execINetRoots` to gather one 32-bit word per
batch lane with minimal host transfer.

In `Pure` mode (zero hardware ALU cells) and for structured outputs (`(a, b)`,
`[a]`, `GoITree a`), no `NUM` observer is injected when `Pure` is selected; the
runtime reads back the reduced `FlatINet` and inspects the pure Lafont
`CON`/`ERA`/`APP` normal form directly.

In `DeltaVM` mode, each batch item lowers via `fprogToGoIGraph` into a static
`GoIGraphFlat` embedded in `DeltaNetMem` and probes the 6-layer Looped
Transformer. Bool uses one probe. Nat requires a zero probe and a
successor result for each smaller index. Stack capacity and the tick
limit bound which results the host can read.
-}

--------------------------------------------------------------------------------
-- Helper Conversions and Graph Inspection
--------------------------------------------------------------------------------

natFromInt :: Int -> Nat
natFromInt n
    | n <= 0 = Zero
    | otherwise = Succ (natFromInt (n - 1))

hasHwPrimExpr :: FExpr -> Bool
hasHwPrimExpr (FNum _) = True
hasHwPrimExpr (FOp2 _ _ _) = True
hasHwPrimExpr (FSwitch _ _ _ _) = True
hasHwPrimExpr (FIf _ _ _) = True
hasHwPrimExpr (FLam _ b) = hasHwPrimExpr b
hasHwPrimExpr (FApp f a) = hasHwPrimExpr f || hasHwPrimExpr a
hasHwPrimExpr (FLet _ r b) = hasHwPrimExpr r || hasHwPrimExpr b
hasHwPrimExpr (FPair a b) = hasHwPrimExpr a || hasHwPrimExpr b
hasHwPrimExpr (FLetPair _ _ r b) = hasHwPrimExpr r || hasHwPrimExpr b
hasHwPrimExpr (FVar _) = False
hasHwPrimExpr (FRef _) = False

hasHwPrimProg :: FProg -> Bool
hasHwPrimProg (FProg defs e) = hasHwPrimExpr e || any (hasHwPrimExpr . snd) defs

toLoweringMode :: GoIMode -> CombLoweringMode
toLoweringMode Primops = HardwarePrimops
toLoweringMode Pure = PureCombinators

cellAt :: [Word32] -> Int -> Word32
cellAt xs i =
    case drop i xs of
        (v : _) -> v
        [] -> epNone

portOf :: [Word32] -> Int -> Int -> Word32
portOf ports c s = cellAt ports (c * 4 + s)

tagOf :: [Word32] -> Int -> Word32
tagOf tags c = cellAt tags c

isEraEp :: [Word32] -> Word32 -> Bool
isEraEp tags ep
    | ep == epNone = False
    | otherwise = tagOf tags (fromIntegral (epCell ep)) == tagEra

decodePureScottBool :: [Word32] -> [Word32] -> Word32 -> Either String Bool
decodePureScottBool tags ports ep
    | ep == epNone = Left "Pure Bool decode: dangling root endpoint"
    | otherwise =
        let c1 = fromIntegral (epCell ep)
         in if tagOf tags c1 /= tagCon
                then Left ("Pure Bool decode: expected CON lambda, got tag " ++ show (tagOf tags c1))
                else
                    let p1 = portOf ports c1 1
                        p2 = portOf ports c1 2
                     in -- Constructor 0: False = \f t -> f (c1.p1 /= ERA, c2.p1 == ERA)
                        -- Constructor 1: True  = \f t -> t (c1.p1 == ERA)
                        if isEraEp tags p1
                            then Right True
                            else
                                if p2 == epNone
                                    then Left "Pure Bool decode: missing inner lambda"
                                    else
                                        let c2 = fromIntegral (epCell p2)
                                         in if tagOf tags c2 == tagCon && isEraEp tags (portOf ports c2 1)
                                                then Right False
                                                else Left "Pure Bool decode: unexpected normal form"

decodePureScottNat :: Int -> [Word32] -> [Word32] -> Word32 -> Either String Nat
decodePureScottNat fuel tags ports ep
    | fuel <= 0 = Left "Pure Nat decode: exceeded depth limit"
    | ep == epNone = Left "Pure Nat decode: dangling endpoint"
    | otherwise =
        let c1 = fromIntegral (epCell ep)
         in if tagOf tags c1 /= tagCon
                then Left ("Pure Nat decode: expected CON cell, got tag " ++ show (tagOf tags c1))
                else
                    let p1 = portOf ports c1 1
                        p2 = portOf ports c1 2
                     in -- First check forced pure CON spine: FPair False _ = Zero, FPair True rest = Succ rest
                        case decodePureScottBool tags ports p1 of
                            Right False -> Right Zero
                            Right True -> Succ <$> decodePureScottNat (fuel - 1) tags ports p2
                            Left _ ->
                                -- Fallback: unforced Scott Nat lambda (\z s -> z | s n)
                                if not (isEraEp tags p1)
                                    then Right Zero
                                    else
                                        let c2 = fromIntegral (epCell p2)
                                            bodyEp = portOf ports c2 2
                                            appCell = fromIntegral (epCell bodyEp)
                                         in if tagOf tags c2 /= tagCon || tagOf tags appCell /= tagCon
                                                then Left "Pure Nat decode: malformed Succ body"
                                                else do
                                                    rest <- decodePureScottNat (fuel - 1) tags ports (portOf ports appCell 1)
                                                    pure (Succ rest)

decodePureScottList ::
    Int ->
    ([Word32] -> [Word32] -> Word32 -> Either String a) ->
    [Word32] ->
    [Word32] ->
    Word32 ->
    Either String [a]
decodePureScottList fuel decElem tags ports ep
    | fuel <= 0 = Left "Scott List decode: exceeded length limit"
    | ep == epNone = Left "Scott List decode: dangling endpoint"
    | otherwise =
        let c1 = fromIntegral (epCell ep)
         in if tagOf tags c1 /= tagCon
                then Left ("Scott List decode: expected CON lambda, got tag " ++ show (tagOf tags c1))
                else
                    let p1 = portOf ports c1 1
                        p2 = portOf ports c1 2
                     in if not (isEraEp tags p1)
                            then Right []
                            else
                                let c2 = fromIntegral (epCell p2)
                                    app2Cell = fromIntegral (epCell (portOf ports c2 2))
                                    app1Cell = fromIntegral (epCell (portOf ports app2Cell 0))
                                 in if tagOf tags c2 /= tagCon
                                        || tagOf tags app2Cell /= tagCon
                                        || tagOf tags app1Cell /= tagCon
                                        then Left "Scott List decode: malformed Cons normal form"
                                        else do
                                            hd <- decElem tags ports (portOf ports app1Cell 1)
                                            tl <- decodePureScottList (fuel - 1) decElem tags ports (portOf ports app2Cell 1)
                                            pure (hd : tl)

decodePureScottTree ::
    Int ->
    ([Word32] -> [Word32] -> Word32 -> Either String a) ->
    [Word32] ->
    [Word32] ->
    Word32 ->
    Either String (GoITree a)
decodePureScottTree fuel decLeaf tags ports ep
    | fuel <= 0 = Left "Scott Tree decode: exceeded depth limit"
    | ep == epNone = Left "Scott Tree decode: dangling endpoint"
    | otherwise =
        let c1 = fromIntegral (epCell ep)
         in if tagOf tags c1 /= tagCon
                then Left ("Scott Tree decode: expected CON lambda, got tag " ++ show (tagOf tags c1))
                else
                    let p1 = portOf ports c1 1
                        p2 = portOf ports c1 2
                     in if not (isEraEp tags p1)
                            then
                                -- GLeaf x = \fl fn -> fl x
                                let c2 = fromIntegral (epCell p2)
                                    appCell = fromIntegral (epCell (portOf ports c2 2))
                                 in if tagOf tags c2 /= tagCon || tagOf tags appCell /= tagCon
                                        then Left "Scott Tree decode: malformed GLeaf normal form"
                                        else GLeaf <$> decLeaf tags ports (portOf ports appCell 1)
                            else
                                -- GNode l r = \fl fn -> (fn l) r
                                let c2 = fromIntegral (epCell p2)
                                    app2Cell = fromIntegral (epCell (portOf ports c2 2))
                                    app1Cell = fromIntegral (epCell (portOf ports app2Cell 0))
                                 in if tagOf tags c2 /= tagCon
                                        || tagOf tags app2Cell /= tagCon
                                        || tagOf tags app1Cell /= tagCon
                                        then Left "Scott Tree decode: malformed GNode normal form"
                                        else do
                                            l <- decodePureScottTree (fuel - 1) decLeaf tags ports (portOf ports app1Cell 1)
                                            r <- decodePureScottTree (fuel - 1) decLeaf tags ports (portOf ports app2Cell 1)
                                            pure (GNode l r)

decodeNumEp :: [Word32] -> [Word32] -> Word32 -> Either String Word32
decodeNumEp tags ports ep
    | ep == epNone = Left "NUM decode: dangling endpoint"
    | otherwise =
        let c = fromIntegral (epCell ep)
         in if tagOf tags c == tagNum
                then Right (portOf ports c 3)
                else Left ("NUM decode: expected tagNum (4), got tag " ++ show (tagOf tags c))

--------------------------------------------------------------------------------
-- DeltaVM Probe Helpers
--------------------------------------------------------------------------------

-- | Effective stack capacity shared by the VM and its probe generators.
deltaStackCap :: GoIConfig -> Int
deltaStackCap cfg = max 4 (goiDeltaCap cfg)

-- | Run only probes whose initial stack and controller fit the flat encoding.
runDeltaProbes ::
    GoIConfig ->
    Maybe DeltaVMProg ->
    GoIGraphFlat ->
    [[StackTag]] ->
    IO (Either String [(VMStatus, Word32, [StackTag])])
runDeltaProbes cfg mProg graph probes
    | toInteger ticks > maxWord32 =
        pure (Left "DeltaVM probe: tick count exceeds Word32")
    | 3 * alphabet * alphabet > maxWord32 =
        pure (Left "DeltaVM probe: controller dimensions exceed Word32")
    | any ((> cap) . length) probes =
        pure (Left "DeltaVM probe: initial stack exceeds capacity")
    | otherwise = do
        let dk = fromInteger alphabet
            w = compileDeltaVMWeights g (fromIntegral cap) dk
            inits =
                [ loadDeltaVMState dk graph (MkGoIVMStateFlat VMRun (ggEntryPort graph) p)
                | p <- probes
                ]
        finals <- case mProg of
            Nothing -> do
                let cw = prepareDeltaVMWeights w
                pure (map (evalDeltaLoopedTPCompiled (natFromInt ticks) cw) inits)
            Just dvmProg -> dvrStates <$> execDeltaVMBatch dvmProg w (fromIntegral ticks) inits
        pure (Right [(deltaVMStatus s, deltaVMPort s, readDeltaVMStack g s) | s <- finals])
  where
    g = goiGraphSize graph
    cap = deltaStackCap cfg
    ticks = max 1 (goiDeltaTicks cfg)
    maxWord32 = toInteger (maxBound :: Word32)
    -- Use wide arithmetic before converting the capacity or the alphabet.
    -- The controller has three square tables indexed by Word32.
    alphabet = max 9 (toInteger g + toInteger cap + 2)

--------------------------------------------------------------------------------
-- Typed Host-to-GoI Marshaling Class
--------------------------------------------------------------------------------

-- | Typed marshaling between host Haskell values and GoI / Interaction Net representations.
class GoICodec a where
    -- | Embed a host Haskell value as a typed 'GoIExpr'.
    encodeGoI :: a -> GoIExpr a

    -- | Whether this result reduces to a single hardware @NUM@ root in the given mode.
    isScalarOutput :: Proxy a -> GoIMode -> Bool

    -- | Wrap an output expression with a scalar observer when required by the lowering mode.
    observeResultExpr :: Proxy a -> GoIMode -> ([(String, FExpr)], FExpr) -> ([(String, FExpr)], FExpr)

    -- | Decode a scalar @NUM@ 32-bit word into the host Haskell type.
    decodeScalarNum :: Proxy a -> Word32 -> Either String a

    -- | Decode a value rooted at endpoint @ep@ in a reduced 'FlatINet'.
    decodeFlatINetEp :: Proxy a -> GoIMode -> [Word32] -> [Word32] -> Word32 -> Either String a

    -- | Execute and decode a compiled static 'GoIGraphFlat' on the certified 'DeltaVM' engine.
    decodeDeltaVMGraph ::
        Proxy a ->
        GoIConfig ->
        Maybe DeltaVMProg ->
        GoIGraphFlat ->
        IO (Either String a)

instance GoICodec Word32 where
    encodeGoI = gWord32
    isScalarOutput _ Primops = True
    isScalarOutput _ Pure = False
    observeResultExpr _ _ p = p
    decodeScalarNum _ w = Right w
    decodeFlatINetEp _ Primops tags ports ep = decodeNumEp tags ports ep
    decodeFlatINetEp _ Pure _ _ _ =
        Left "Word32 requires GoIMode = Primops (Pure mode permits only CON/DUP/ERA combinators)"
    decodeDeltaVMGraph _ _ _ _ =
        pure (Left "DeltaVM supports Pure Bool and Nat outputs (use goiEngine = INet for Word32)")

instance GoICodec Int where
    encodeGoI = gInt
    isScalarOutput _ Primops = True
    isScalarOutput _ Pure = False
    observeResultExpr _ _ p = p
    decodeScalarNum _ w = Right (fromIntegral (fromIntegral w :: Int32))
    decodeFlatINetEp _ Primops tags ports ep = do
        w <- decodeNumEp tags ports ep
        pure (fromIntegral (fromIntegral w :: Int32))
    decodeFlatINetEp _ Pure _ _ _ =
        Left "Int requires GoIMode = Primops (Pure mode permits only CON/DUP/ERA combinators)"
    decodeDeltaVMGraph _ _ _ _ =
        pure (Left "DeltaVM supports Pure Bool and Nat outputs (use goiEngine = INet for Int)")

instance GoICodec Bool where
    encodeGoI = gBool
    isScalarOutput _ Primops = True
    isScalarOutput _ Pure = False
    observeResultExpr _ Primops (defs, e) = (defs, FApp (FApp e (FNum 0)) (FNum 1))
    observeResultExpr _ Pure (defs, e) =
        let pF = FLam "$bf" (FLam "$bt" (FVar "$bf"))
            pT = FLam "$bf" (FLam "$bt" (FVar "$bt"))
         in (defs, FApp (FApp e pF) pT)
    decodeScalarNum _ w = Right (w /= 0)
    decodeFlatINetEp _ Primops tags ports ep
        | ep /= epNone && tagOf tags (fromIntegral (epCell ep)) == tagNum = (/= 0) <$> decodeNumEp tags ports ep
        | otherwise = decodePureScottBool tags ports ep
    decodeFlatINetEp _ Pure tags ports ep = decodePureScottBool tags ports ep
    decodeDeltaVMGraph _ cfg mProg graph = do
        res <- runDeltaProbes cfg mProg graph [goiProbeScottBool]
        pure $ case res of
            Left err -> Left err
            Right [(st, pt, stk)] ->
                case decodeGoIScottBool st pt stk of
                    Just b -> Right b
                    Nothing ->
                        Left ("DeltaVM Bool decode: non-halting or unexpected stack (" ++ show st ++ ", " ++ show stk ++ ")")
            Right _ -> Left "DeltaVM Bool decode: unexpected batch size"

addObsNatDef :: [(String, FExpr)] -> [(String, FExpr)]
addObsNatDef defs
    | any ((== "$goi_obs_nat") . fst) defs = defs
    | otherwise =
        ( "$goi_obs_nat"
        , FLam "$n" $
            FApp
                (FApp (FVar "$n") (FNum 0))
                (FLam "$p" (FOp2 FAdd (FNum 1) (FApp (FRef "$goi_obs_nat") (FVar "$p"))))
        )
            : defs

addPureObsNatDef :: [(String, FExpr)] -> [(String, FExpr)]
addPureObsNatDef defs
    | any ((== "$goi_pure_nat") . fst) defs = defs
    | otherwise =
        let pF = FLam "$bf" (FLam "$bt" (FVar "$bf"))
            pT = FLam "$bf" (FLam "$bt" (FVar "$bt"))
         in ( "$goi_pure_nat"
            , FLam "$n" $
                FApp
                    (FApp (FVar "$n") (FPair pF pF))
                    (FLam "$p" (FPair pT (FApp (FRef "$goi_pure_nat") (FVar "$p"))))
            )
                : defs

instance GoICodec Nat where
    encodeGoI = gNat
    isScalarOutput _ Primops = True
    isScalarOutput _ Pure = False
    observeResultExpr _ Primops (defs, e) = (addObsNatDef defs, FApp (FRef "$goi_obs_nat") e)
    observeResultExpr _ Pure (defs, e) = (addPureObsNatDef defs, FApp (FRef "$goi_pure_nat") e)
    decodeScalarNum _ w = Right (natFromInt (fromIntegral w))
    decodeFlatINetEp _ Primops tags ports ep
        | ep /= epNone && tagOf tags (fromIntegral (epCell ep)) == tagNum = natFromInt . fromIntegral <$> decodeNumEp tags ports ep
        | otherwise = decodePureScottNat 4096 tags ports ep
    decodeFlatINetEp _ Pure tags ports ep = decodePureScottNat 4096 tags ports ep
    decodeDeltaVMGraph _ cfg mProg graph = do
        let -- Probe k starts with 3*k+2 tags. Its zero result needs 3*k+1.
            -- Each smaller probe i needs 3*i+3 for its successor result.
            -- The VM can still get stuck on an intermediate push.
            maxProbe = min 32 ((deltaStackCap cfg - 2) `div` 3)
            probes = [goiProbeScottNatAt k | k <- [0 .. maxProbe]]
        res <- runDeltaProbes cfg mProg graph probes
        pure $ do
            outcomes <- res
            if length outcomes /= length probes
                then Left "DeltaVM Nat decode: unexpected batch size"
                else do
                    let decoded =
                            [ decodeGoIScottNatAt k st pt stk
                            | (k, (st, pt, stk)) <- zip [0 .. maxProbe] outcomes
                            ]
                    case break (== Just True) decoded of
                        (prior, Just True : later)
                            | Just True `elem` later -> Left "DeltaVM Nat decode: ambiguous matches"
                            | all (== Just False) prior -> Right (natFromInt (length prior))
                            | otherwise -> Left "DeltaVM Nat decode: incomplete successor evidence"
                        _ -> Left ("DeltaVM Nat decode: no Scott Nat probe matched in 0.." ++ show maxProbe)

instance (GoICodec a, GoICodec b) => GoICodec (a, b) where
    encodeGoI (x, y) = gPair (encodeGoI x) (encodeGoI y)
    isScalarOutput _ _ = False
    observeResultExpr _ mode (defs0, e) =
        let (defs1, o1) = observeResultExpr (Proxy :: Proxy a) mode (defs0, FVar "$goi_p0")
            (defs2, o2) = observeResultExpr (Proxy :: Proxy b) mode (defs1, FVar "$goi_p1")
         in if o1 == FVar "$goi_p0" && o2 == FVar "$goi_p1"
                then (defs2, e)
                else (defs2, FLetPair "$goi_p0" "$goi_p1" e (FPair o1 o2))
    decodeScalarNum _ _ = Left "Pair output is structured and cannot be decoded from a single NUM"
    decodeFlatINetEp _ mode tags ports ep
        | ep == epNone = Left "Pair decode: dangling endpoint"
        | otherwise =
            let c = fromIntegral (epCell ep)
             in if tagOf tags c /= tagCon
                    then Left ("Pair decode: expected CON pair cell, got tag " ++ show (tagOf tags c))
                    else do
                        a <- decodeFlatINetEp (Proxy :: Proxy a) mode tags ports (portOf ports c 1)
                        b <- decodeFlatINetEp (Proxy :: Proxy b) mode tags ports (portOf ports c 2)
                        pure (a, b)
    decodeDeltaVMGraph _ _ _ _ =
        pure (Left "DeltaVM supports Pure Bool and Nat outputs (use goiEngine = INet for pairs)")

instance (GoICodec a) => GoICodec [a] where
    encodeGoI = gList encodeGoI
    isScalarOutput _ _ = False
    observeResultExpr _ _ p = p
    decodeScalarNum _ _ = Left "List output is structured and cannot be decoded from a single NUM"
    decodeFlatINetEp _ mode tags ports ep =
        decodePureScottList 4096 (decodeFlatINetEp (Proxy :: Proxy a) mode) tags ports ep
    decodeDeltaVMGraph _ _ _ _ =
        pure (Left "DeltaVM supports Pure Bool and Nat outputs (use goiEngine = INet for lists)")

instance (GoICodec a) => GoICodec (GoITree a) where
    encodeGoI = gTree encodeGoI
    isScalarOutput _ _ = False
    observeResultExpr _ _ p = p
    decodeScalarNum _ _ = Left "GoITree output is structured and cannot be decoded from a single NUM"
    decodeFlatINetEp _ mode tags ports ep =
        decodePureScottTree 4096 (decodeFlatINetEp (Proxy :: Proxy a) mode) tags ports ep
    decodeDeltaVMGraph _ _ _ _ =
        pure (Left "DeltaVM supports Pure Bool and Nat outputs (use goiEngine = INet for trees)")

--------------------------------------------------------------------------------
-- Backend Resolution and Reusable Session
--------------------------------------------------------------------------------

probeBackend :: Backend -> IO Bool
probeBackend b
    | b `notElem` supportedBackends = pure False
    | otherwise = do
        res <- try (withGpuCtx b (\_ _ -> pure ())) :: IO (Either SomeException ())
        pure (either (const False) (const True) res)

resolveBackend :: GoIBackend -> IO (Maybe Backend)
resolveBackend CPU = pure Nothing
resolveBackend CUDA =
    if BackendCUDA `elem` supportedBackends
        then pure (Just BackendCUDA)
        else error "Data.GPU.GoI: requested GoIBackend = CUDA, but dependent-gpu was built without -f+cuda"
resolveBackend AVX512 =
    if BackendAVX512 `elem` supportedBackends
        then pure (Just BackendAVX512)
        else error "Data.GPU.GoI: requested GoIBackend = AVX512, but dependent-gpu was built without -f+avx512"
resolveBackend WebGPU =
    if BackendWGSL `elem` supportedBackends
        then pure (Just BackendWGSL)
        else error "Data.GPU.GoI: requested GoIBackend = WebGPU, but dependent-gpu was built without -f+wgpu"
resolveBackend Auto = go [BackendCUDA, BackendAVX512, BackendWGSL]
  where
    go [] = pure Nothing
    go (b : bs) = do
        ok <- probeBackend b
        if ok then pure (Just b) else go bs

-- | Reusable execution session holding compiled native kernels across multiple dispatches.
data GoISession = GoISession
    { gsConfig :: !GoIConfig
    , gsBackend :: !(Maybe Backend)
    , gsCtx :: !(Maybe GpuCtx)
    , gsINetProg :: !(Maybe INetProg)
    , gsDeltaProg :: !(Maybe DeltaVMProg)
    }

-- | Open a reusable execution session for the chosen 'GoIConfig', cleanly releasing resources on exit.
withGoISession :: GoIConfig -> (GoISession -> IO a) -> IO a
withGoISession cfg action = do
    mBackend <- resolveBackend (goiBackend cfg)
    case mBackend of
        Nothing -> action (GoISession cfg Nothing Nothing Nothing Nothing)
        Just b -> withGpuCtx b $ \ctx _ ->
            case goiEngine cfg of
                INet ->
                    withINetProg ctx $ \inetProg _ ->
                        action (GoISession cfg (Just b) (Just ctx) (Just inetProg) Nothing)
                DeltaVM ->
                    withDeltaVMProg ctx $ \dvmProg _ ->
                        action (GoISession cfg (Just b) (Just ctx) Nothing (Just dvmProg))

--------------------------------------------------------------------------------
-- Core Execution Engine (INet & DeltaVM)
--------------------------------------------------------------------------------

prepareFProg :: GoIConfig -> FProg -> FProg
prepareFProg cfg fp =
    if goiSuperopt cfg
        then superoptFProg fp
        else fp

-- | Execute a precompiled 'FProg' (representing a function @a -> b@) on a batch of inputs in an open session.
execFProgSessionBatch ::
    forall a b.
    (GoICodec a, GoICodec b) =>
    GoISession ->
    FProg ->
    [a] ->
    IO [b]
execFProgSessionBatch _ _ [] = pure []
execFProgSessionBatch sess rawFp inputs = do
    let cfg = gsConfig sess
        mode = goiMode cfg
        fp@(FProg fnDefs fnExpr) = prepareFProg cfg rawFp
    case goiEngine cfg of
        DeltaVM ->
            mapM (execDeltaOne cfg (gsDeltaProg sess) fp) inputs
        INet -> do
            let (baseDefs, appliedExprs) = buildBatchApps mode fnDefs fnExpr inputs
            if mode == Pure && (hasHwPrimProg (FProg baseDefs (FVar "$ok")) || any hasHwPrimExpr appliedExprs)
                then error "Data.GPU.GoI: GoIMode = Pure rejects hardware Word32/Int primops (use Primops mode or pure Scott Nat/Bool)"
                else do
                    let net = compileBatchProgramsWith (toLoweringMode mode) baseDefs appliedExprs
                        nItems = length inputs
                        initCells = length (fiTags net)
                        maxCells = max 65536 (min 16000000 (initCells * 32 + nItems * 512))
                        maxPairs = max 32768 (min 4000000 (initCells * 16 + nItems * 256))
                        maxSteps = max 64 (goiMaxSupersteps cfg)
                    case gsBackend sess of
                        Nothing -> do
                            let cpuRes = reduceINetCPU (natFromInt maxSteps) net
                                tags = cpuTags cpuRes
                                ports = cpuPorts cpuRes
                            decodeRootsFromNet (Proxy :: Proxy b) mode tags ports (fiRootCells net)
                        Just _ ->
                            if isScalarOutput (Proxy :: Proxy b) mode
                                then case gsINetProg sess of
                                    Just prog -> do
                                        r <- execINetRoots prog net maxCells maxPairs maxSteps
                                        decodeScalarRoots (Proxy :: Proxy b) (irrRootTags r) (irrRootVals r)
                                    Nothing -> error "Data.GPU.GoI: missing INetProg in session"
                                else case gsCtx sess of
                                    Just ctx -> do
                                        r <- runINetGPU ctx net maxCells maxSteps
                                        decodeRootsFromNet (Proxy :: Proxy b) mode (irTags r) (irPorts r) (fiRootCells net)
                                    Nothing -> error "Data.GPU.GoI: missing GpuCtx in session"
  where
    buildBatchApps :: GoIMode -> [(String, FExpr)] -> FExpr -> [a] -> ([(String, FExpr)], [FExpr])
    buildBatchApps mode defs0 fnE xs =
        let defsWithFn = ("$goi_fn", fnE) : defs0
            step (accDefs, accExprs) x =
                let FProg argDefs argE = reifyGoIExpr (encodeGoI x)
                    appE = FApp (FRef "$goi_fn") argE
                    (defs1, obsE) = observeResultExpr (Proxy :: Proxy b) mode (accDefs ++ argDefs, appE)
                 in (dedupDefs defs1, obsE : accExprs)
            (finalDefs, revExprs) = foldl step (defsWithFn, []) xs
         in (finalDefs, reverse revExprs)

    dedupDefs :: [(String, FExpr)] -> [(String, FExpr)]
    dedupDefs = go []
      where
        go _ [] = []
        go seen ((k, v) : rest)
            | k `elem` seen = go seen rest
            | otherwise = (k, v) : go (k : seen) rest

    decodeScalarRoots :: Proxy b -> [Word32] -> [Word32] -> IO [b]
    decodeScalarRoots px rTags rVals =
        mapM
            ( \(t, v) ->
                if t /= tagNum
                    then error ("Data.GPU.GoI: expected scalar NUM root (tag 4), got tag " ++ show t)
                    else case decodeScalarNum px v of
                        Right val -> pure val
                        Left err -> error ("Data.GPU.GoI: " ++ err)
            )
            (zip rTags rVals)

    decodeRootsFromNet :: Proxy b -> GoIMode -> [Word32] -> [Word32] -> [Word32] -> IO [b]
    decodeRootsFromNet px mode tags ports roots =
        mapM
            ( \rc ->
                let ep = portOf ports (fromIntegral rc) 0
                 in case decodeFlatINetEp px mode tags ports ep of
                        Right val -> pure val
                        Left err -> error ("Data.GPU.GoI: " ++ err)
            )
            roots

    execDeltaOne :: GoIConfig -> Maybe DeltaVMProg -> FProg -> a -> IO b
    execDeltaOne cfg mDvm (FProg defs0 fnE) x = do
        let FProg argDefs argE = reifyGoIExpr (encodeGoI x)
            appProg = prepareFProg cfg (FProg (defs0 ++ argDefs) (FApp fnE argE))
        case fprogToGoIGraph 8 appProg of
            Left err -> error ("Data.GPU.GoI (DeltaVM): " ++ err)
            Right graph -> do
                dec <- decodeDeltaVMGraph (Proxy :: Proxy b) cfg mDvm graph
                case dec of
                    Right val -> pure val
                    Left err -> error ("Data.GPU.GoI (DeltaVM): " ++ err)

--------------------------------------------------------------------------------
-- Public High-Level Entry Points
--------------------------------------------------------------------------------

-- | Execute a typed HOAS function on a single input inside an open 'GoISession'.
runGoISession :: (GoICodec a, GoICodec b) => GoISession -> (GoIExpr a -> GoIExpr b) -> a -> IO b
runGoISession sess f x = do
    ys <- runGoISessionBatch sess f [x]
    case ys of
        [y] -> pure y
        _ -> error "Data.GPU.GoI.runGoISession: unexpected batch size"

-- | Execute a typed HOAS function on a batch of inputs inside an open 'GoISession'.
runGoISessionBatch :: (GoICodec a, GoICodec b) => GoISession -> (GoIExpr a -> GoIExpr b) -> [a] -> IO [b]
runGoISessionBatch sess f = execFProgSessionBatch sess (reifyGoIFun f)

-- | Execute a heterogeneous batch of distinct closed HOAS programs in a single dispatch inside an open 'GoISession'.
runGoISessionPrograms :: forall b. (GoICodec b) => GoISession -> [GoIExpr b] -> IO [b]
runGoISessionPrograms _ [] = pure []
runGoISessionPrograms sess progs = do
    let cfg = gsConfig sess
        mode = goiMode cfg
        reified = map (prepareFProg cfg . reifyGoIExpr) progs
        (sharedDefsRev, localDefsRev, obsExprs) = foldl step ([], [], []) (zip [(0 :: Int) ..] reified)
        step (accShared, accLocal, accEs) (idx, FProg ds e) =
            let isShared (nm, _) = case nm of
                    ('$' : _) -> True
                    _ -> False
                sharedDs = filter isShared ds
                localDs = filter (not . isShared) ds
                pfx = "$p" ++ show idx ++ "_"
                rnMap = [(nm, pfx ++ nm) | (nm, _) <- localDs]
                localDs' = [(pfx ++ nm, renameRefs rnMap rhs) | (nm, rhs) <- localDs]
                e' = renameRefs rnMap e
                accShared1 = foldl addShared accShared sharedDs
                (obsShared, oe) = observeResultExpr (Proxy :: Proxy b) mode ([], e')
                accShared2 = foldl addShared accShared1 obsShared
             in (accShared2, reverse localDs' ++ accLocal, oe : accEs)
        addShared seen kv@(k, _)
            | any ((== k) . fst) seen = seen
            | otherwise = kv : seen
        allDefs = reverse sharedDefsRev ++ reverse localDefsRev
        renameRefs [] expr = expr
        renameRefs mp expr = goR expr
          where
            goR (FRef nm) = maybe (FRef nm) FRef (lookup nm mp)
            goR (FLam v b) = FLam v (goR b)
            goR (FApp f a) = FApp (goR f) (goR a)
            goR (FLet v r b) = FLet v (goR r) (goR b)
            goR (FPair a b) = FPair (goR a) (goR b)
            goR (FLetPair x y r b) = FLetPair x y (goR r) (goR b)
            goR (FOp2 op a b) = FOp2 op (goR a) (goR b)
            goR (FSwitch s z p nz) = FSwitch (goR s) (goR z) p (goR nz)
            goR (FIf c t f) = FIf (goR c) (goR t) (goR f)
            goR other = other
        finalExprs = reverse obsExprs
    case goiEngine cfg of
        DeltaVM ->
            mapM
                ( \fp -> case fprogToGoIGraph 8 fp of
                    Left err -> error ("Data.GPU.GoI (DeltaVM): " ++ err)
                    Right graph -> do
                        dec <- decodeDeltaVMGraph (Proxy :: Proxy b) cfg (gsDeltaProg sess) graph
                        case dec of
                            Right val -> pure val
                            Left err -> error ("Data.GPU.GoI (DeltaVM): " ++ err)
                )
                reified
        INet ->
            if mode == Pure && (hasHwPrimProg (FProg allDefs (FVar "$ok")) || any hasHwPrimExpr finalExprs)
                then error "Data.GPU.GoI: GoIMode = Pure rejects hardware Word32/Int primops"
                else do
                    let net = compileBatchProgramsWith (toLoweringMode mode) allDefs finalExprs
                        nItems = length finalExprs
                        initCells = length (fiTags net)
                        isWgsl = gsBackend sess == Just BackendWGSL
                        capCells = if isWgsl then 7500000 else 48000000
                        capPairs = if isWgsl then 3500000 else 16000000
                        maxCells = max 65536 (min capCells (initCells * 12 + nItems * 256))
                        maxPairs = max 32768 (min capPairs (initCells * 6 + nItems * 128))
                        maxSteps = max 64 (goiMaxSupersteps cfg)
                    case gsBackend sess of
                        Nothing -> do
                            let cpuRes = reduceINetCPU (natFromInt maxSteps) net
                                tags = cpuTags cpuRes
                                ports = cpuPorts cpuRes
                            mapM
                                ( \rc ->
                                    case decodeFlatINetEp (Proxy :: Proxy b) mode tags ports (portOf ports (fromIntegral rc) 0) of
                                        Right v -> pure v
                                        Left err -> error ("Data.GPU.GoI: " ++ err)
                                )
                                (fiRootCells net)
                        Just _ ->
                            if isScalarOutput (Proxy :: Proxy b) mode
                                then case gsINetProg sess of
                                    Just prog -> do
                                        r <- execINetRoots prog net maxCells maxPairs maxSteps
                                        mapM
                                            ( \(t, v) ->
                                                if t /= tagNum
                                                    then error ("Data.GPU.GoI: expected scalar NUM root (tag 4), got tag " ++ show t)
                                                    else case decodeScalarNum (Proxy :: Proxy b) v of
                                                        Right val -> pure val
                                                        Left err -> error ("Data.GPU.GoI: " ++ err)
                                            )
                                            (zip (irrRootTags r) (irrRootVals r))
                                    Nothing -> error "Data.GPU.GoI: missing INetProg in session"
                                else case gsCtx sess of
                                    Just ctx -> do
                                        r <- runINetGPU ctx net maxCells maxSteps
                                        mapM
                                            ( \rc ->
                                                case decodeFlatINetEp (Proxy :: Proxy b) mode (irTags r) (irPorts r) (portOf (irPorts r) (fromIntegral rc) 0) of
                                                    Right v -> pure v
                                                    Left err -> error ("Data.GPU.GoI: " ++ err)
                                            )
                                            (fiRootCells net)
                                    Nothing -> error "Data.GPU.GoI: missing GpuCtx in session"

-- | Execute a heterogeneous batch of distinct closed HOAS programs in one parallel dispatch.
runViaGoIProgramsWith :: (GoICodec b) => GoIConfig -> [GoIExpr b] -> IO [b]
runViaGoIProgramsWith cfg progs = withGoISession cfg (\sess -> runGoISessionPrograms sess progs)

-- | Execute a typed HOAS function on a single input using 'defaultGoIConfig'.
runViaGoI :: (GoICodec a, GoICodec b) => (GoIExpr a -> GoIExpr b) -> a -> IO b
runViaGoI = runViaGoIWith defaultGoIConfig

-- | Execute a typed HOAS function on a batch of inputs using 'defaultGoIConfig'.
runViaGoIBatch :: (GoICodec a, GoICodec b) => (GoIExpr a -> GoIExpr b) -> [a] -> IO [b]
runViaGoIBatch = runViaGoIBatchWith defaultGoIConfig

-- | Execute a typed HOAS function on a single input with an explicit 'GoIConfig'.
runViaGoIWith :: (GoICodec a, GoICodec b) => GoIConfig -> (GoIExpr a -> GoIExpr b) -> a -> IO b
runViaGoIWith cfg f x = runFProgWith cfg (reifyGoIFun f) x

-- | Execute a typed HOAS function on a batch of inputs with an explicit 'GoIConfig'.
runViaGoIBatchWith :: (GoICodec a, GoICodec b) => GoIConfig -> (GoIExpr a -> GoIExpr b) -> [a] -> IO [b]
runViaGoIBatchWith cfg f xs = runFProgBatchWith cfg (reifyGoIFun f) xs

-- | Execute a static 'FProg' function on a single input with an explicit 'GoIConfig'.
runFProgWith :: (GoICodec a, GoICodec b) => GoIConfig -> FProg -> a -> IO b
runFProgWith cfg fp x = do
    ys <- runFProgBatchWith cfg fp [x]
    case ys of
        [y] -> pure y
        _ -> error "Data.GPU.GoI.runFProgWith: unexpected batch size"

-- | Execute a static 'FProg' function on a batch of inputs with an explicit 'GoIConfig'.
runFProgBatchWith :: (GoICodec a, GoICodec b) => GoIConfig -> FProg -> [a] -> IO [b]
runFProgBatchWith cfg fp xs = withGoISession cfg (\sess -> execFProgSessionBatch sess fp xs)

-- | Execute a compile-time serialized 'FProg' string on a single input with an explicit 'GoIConfig'.
runSerializedFProgWith :: (GoICodec a, GoICodec b) => GoIConfig -> String -> a -> IO b
runSerializedFProgWith cfg raw x =
    case deserializeFProg raw of
        Left err -> error ("Data.GPU.GoI.runSerializedFProgWith: corrupt serialized FProg: " ++ err)
        Right fp -> runFProgWith cfg fp x

-- | Execute a compile-time serialized 'FProg' string on a batch of inputs with an explicit 'GoIConfig'.
runSerializedFProgBatchWith :: (GoICodec a, GoICodec b) => GoIConfig -> String -> [a] -> IO [b]
runSerializedFProgBatchWith cfg raw xs =
    case deserializeFProg raw of
        Left err -> error ("Data.GPU.GoI.runSerializedFProgBatchWith: corrupt serialized FProg: " ++ err)
        Right fp -> runFProgBatchWith cfg fp xs

--------------------------------------------------------------------------------
-- Compact Zero-Dependency FProg Serialization (Compile-Time Plugin Bridge)
--------------------------------------------------------------------------------

opToTag :: FOp -> String
opToTag FAdd = "+"
opToTag FSub = "-"
opToTag FMul = "*"
opToTag FXor = "^"
opToTag FAnd = "&"
opToTag FOr = "|"
opToTag FLt = "<"
opToTag FEq = "="
opToTag FShr = ">>"
opToTag FShl = "<<"
opToTag FMin = "mn"
opToTag FMax = "mx"

tagToOp :: String -> Maybe FOp
tagToOp "+" = Just FAdd
tagToOp "-" = Just FSub
tagToOp "*" = Just FMul
tagToOp "^" = Just FXor
tagToOp "&" = Just FAnd
tagToOp "|" = Just FOr
tagToOp "<" = Just FLt
tagToOp "=" = Just FEq
tagToOp ">>" = Just FShr
tagToOp "<<" = Just FShl
tagToOp "mn" = Just FMin
tagToOp "mx" = Just FMax
tagToOp _ = Nothing

encIdent :: String -> ShowS
encIdent s = shows (length s) . (':' :) . showString s

serExpr :: FExpr -> ShowS
serExpr (FVar v) = showString "(V " . encIdent v . (')' :)
serExpr (FLam v b) = showString "(L " . encIdent v . (' ' :) . serExpr b . (')' :)
serExpr (FApp f a) = showString "(A " . serExpr f . (' ' :) . serExpr a . (')' :)
serExpr (FLet v r b) = showString "(E " . encIdent v . (' ' :) . serExpr r . (' ' :) . serExpr b . (')' :)
serExpr (FPair a b) = showString "(P " . serExpr a . (' ' :) . serExpr b . (')' :)
serExpr (FLetPair x y r b) =
    showString "(Q " . encIdent x . (' ' :) . encIdent y . (' ' :) . serExpr r . (' ' :) . serExpr b . (')' :)
serExpr (FNum n) = showString "(N " . shows n . (')' :)
serExpr (FOp2 op a b) = showString "(O " . showString (opToTag op) . (' ' :) . serExpr a . (' ' :) . serExpr b . (')' :)
serExpr (FSwitch s z p nz) =
    showString "(S " . serExpr s . (' ' :) . serExpr z . (' ' :) . encIdent p . (' ' :) . serExpr nz . (')' :)
serExpr (FIf c t f) = showString "(I " . serExpr c . (' ' :) . serExpr t . (' ' :) . serExpr f . (')' :)
serExpr (FRef nm) = showString "(R " . encIdent nm . (')' :)

-- | Serialize an 'FProg' into a compact self-contained ASCII representation.
serializeFProg :: FProg -> String
serializeFProg (FProg defs mainE) =
    let serDef (nm, rhs) = ('(' :) . encIdent nm . (' ' :) . serExpr rhs . (')' :)
        serDefs [] = id
        serDefs (d : ds) = (' ' :) . serDef d . serDefs ds
     in (showString "(FP " . shows (length defs) . serDefs defs . (' ' :) . serExpr mainE . (')' :)) ""

skipWs :: String -> String
skipWs = dropWhile isSpace

expectChar :: Char -> String -> Either String String
expectChar c s = case skipWs s of
    (x : xs) | x == c -> Right xs
    rest -> Left ("expected '" ++ [c] ++ "' near: " ++ take 24 rest)

parseWord :: String -> Either String (String, String)
parseWord s =
    let s1 = skipWs s
        (tok, rest) = break (\c -> isSpace c || c == '(' || c == ')') s1
     in if null tok then Left ("expected token near: " ++ take 24 s1) else Right (tok, rest)

parseIntTok :: String -> Either String (Int, String)
parseIntTok s =
    let s1 = skipWs s
        (ds, rest) = span isDigit s1
     in if null ds then Left ("expected integer near: " ++ take 24 s1) else Right (read ds, rest)

parseW32Tok :: String -> Either String (Word32, String)
parseW32Tok s =
    let s1 = skipWs s
        (ds, rest) = span isDigit s1
     in if null ds then Left ("expected Word32 near: " ++ take 24 s1) else Right (read ds, rest)

parseIdent :: String -> Either String (String, String)
parseIdent s = do
    (len, s1) <- parseIntTok s
    case s1 of
        (':' : s2) ->
            let (nm, rest) = splitAt len s2
             in if length nm == len
                    then Right (nm, rest)
                    else Left "truncated identifier in serialized FProg"
        _ -> Left ("expected ':' after identifier length near: " ++ take 24 s1)

parseExpr :: String -> Either String (FExpr, String)
parseExpr s0 = do
    s1 <- expectChar '(' s0
    (tag, s2) <- parseWord s1
    case tag of
        "V" -> do
            (v, s3) <- parseIdent s2
            s4 <- expectChar ')' s3
            Right (FVar v, s4)
        "L" -> do
            (v, s3) <- parseIdent s2
            (b, s4) <- parseExpr s3
            s5 <- expectChar ')' s4
            Right (FLam v b, s5)
        "A" -> do
            (f, s3) <- parseExpr s2
            (a, s4) <- parseExpr s3
            s5 <- expectChar ')' s4
            Right (FApp f a, s5)
        "E" -> do
            (v, s3) <- parseIdent s2
            (r, s4) <- parseExpr s3
            (b, s5) <- parseExpr s4
            s6 <- expectChar ')' s5
            Right (FLet v r b, s6)
        "P" -> do
            (a, s3) <- parseExpr s2
            (b, s4) <- parseExpr s3
            s5 <- expectChar ')' s4
            Right (FPair a b, s5)
        "Q" -> do
            (x, s3) <- parseIdent s2
            (y, s4) <- parseIdent s3
            (r, s5) <- parseExpr s4
            (b, s6) <- parseExpr s5
            s7 <- expectChar ')' s6
            Right (FLetPair x y r b, s7)
        "N" -> do
            (w, s3) <- parseW32Tok s2
            s4 <- expectChar ')' s3
            Right (FNum w, s4)
        "O" -> do
            (opTok, s3) <- parseWord s2
            op <- maybe (Left ("unknown FOp token: " ++ opTok)) Right (tagToOp opTok)
            (a, s4) <- parseExpr s3
            (b, s5) <- parseExpr s4
            s6 <- expectChar ')' s5
            Right (FOp2 op a b, s6)
        "S" -> do
            (sc, s3) <- parseExpr s2
            (z, s4) <- parseExpr s3
            (p, s5) <- parseIdent s4
            (nz, s6) <- parseExpr s5
            s7 <- expectChar ')' s6
            Right (FSwitch sc z p nz, s7)
        "I" -> do
            (c, s3) <- parseExpr s2
            (t, s4) <- parseExpr s3
            (f, s5) <- parseExpr s4
            s6 <- expectChar ')' s5
            Right (FIf c t f, s6)
        "R" -> do
            (nm, s3) <- parseIdent s2
            s4 <- expectChar ')' s3
            Right (FRef nm, s4)
        other -> Left ("unknown FExpr tag: " ++ other)

parseDefs :: Int -> String -> Either String ([(String, FExpr)], String)
parseDefs 0 s = Right ([], s)
parseDefs !k s0 = do
    s1 <- expectChar '(' s0
    (nm, s2) <- parseIdent s1
    (rhs, s3) <- parseExpr s2
    s4 <- expectChar ')' s3
    (rest, s5) <- parseDefs (k - 1) s4
    Right ((nm, rhs) : rest, s5)

-- | Deserialize an 'FProg' produced by 'serializeFProg'.
deserializeFProg :: String -> Either String FProg
deserializeFProg s0 = do
    s1 <- expectChar '(' s0
    (hdr, s2) <- parseWord s1
    if hdr /= "FP"
        then Left ("expected FP header, got " ++ hdr)
        else do
            (nDefs, s3) <- parseIntTok s2
            (defs, s4) <- parseDefs nDefs s3
            (mainE, s5) <- parseExpr s4
            s6 <- expectChar ')' s5
            if null (skipWs s6)
                then Right (FProg defs mainE)
                else Left ("trailing input after FProg: " ++ take 24 (skipWs s6))
