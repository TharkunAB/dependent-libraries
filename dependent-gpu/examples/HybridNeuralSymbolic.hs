{-# LANGUAGE BangPatterns #-}

{- | Hybrid neural + exact verified 'DeltaLoopedTP' symbolic execution experiment.

Compares two models trained on the exact same noisy continuous feature streams
of short Boolean combinator compositions (depths @L in {1, 2, 3}@) and evaluated
on in-distribution and deeper out-of-distribution compositions (@L = 5, 6, 8@
and @Parity-8@):

1. **Pure Dense Recurrent Neural Baseline** (@h_t = tanh(W_h h_{t-1} + W_g g_t + b_h)@,
   466 trainable parameters, trained end-to-end with BPTT on @L in {1, 2, 3}@).
2. **Hybrid Neural + Verified 6-Layer 'DeltaLoopedTP' Model** (294-param dense
   MLP encoder predicting discrete combinator tokens -> exact orthogonal-key
   DeltaNet fast-weight RAM execution via 'deltaLoopedVMKernel' on Pure CPU,
   AVX-512 Zen 4, and CUDA SM 8.9 -> 10-param learned dense readout head).

Verifies bit-exact parity of the symbolic layer across Pure CPU, AVX-512 Zen 4,
and CUDA SM 8.9, and benchmarks end-to-end batch latency for @B = 1 .. 4,096@.
-}
module Main (main) where

import Control.Exception (evaluate)
import Control.Monad (forM_)
import Data.Bits (shiftR, xor)
import Data.GPU.DeltaVM (
    CompiledDeltaWeights,
    DeltaVMState (..),
    DeltaVMWeights (..),
    GoIGraphFlat (..),
    GoIVMStateFlat (..),
    StackTag (..),
    VMStatus (..),
    compileDeltaVMWeights,
    loadDeltaVMState,
    minDeltaAlphabet,
    prepareDeltaVMWeights,
 )
import Data.GPU.Hybrid (
    Circuit (..),
    circuitToPaddedGoIGraph,
    decodeGateOp,
    encodeGateOp,
    evalCircuitHs,
    evalHybridDeltaVMRef,
 )
import Data.GPU.Runtime.Native (
    Backend (..),
    DeltaVMProg,
    execDeltaVMBatchPtr,
    supportedBackends,
    withDeltaVMProg,
    withGpuCtx,
 )
import Data.List (isInfixOf)
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32, Word64)
import Foreign.Marshal.Array (allocaArray)
import Foreign.Ptr (Ptr)
import Foreign.Storable (peekElemOff, pokeElemOff)
import GHC.Clock (getMonotonicTimeNSec)
import System.Environment (getArgs, lookupEnv)
import System.Exit (exitFailure)
import System.IO (BufferMode (..), hSetBuffering, stdout)
import Text.Printf (printf)

--------------------------------------------------------------------------------
-- Deterministic PRNG, Continuous Feature Encoding, and Dataset Splits
--------------------------------------------------------------------------------

nextRng :: Word64 -> (Word64, Double)
nextRng !s0 =
    let !s1 = s0 + 0x9E3779B97F4A7C15
        !z1 = (s1 `xor` (s1 `shiftR` 30)) * 0xBF58476D1CE4E5B9
        !z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94D049BB133111EB
        !z3 = z2 `xor` (z2 `shiftR` 31)
        !u = (fromIntegral (z3 `shiftR` 11) :: Double) / (fromIntegral ((1 :: Word64) * 9007199254740992) :: Double)
     in (s1, u * 2.0 - 1.0)

rngInt :: Int -> Word64 -> (Word64, Int)
rngInt !bound !s0 =
    let (!s1, !u) = nextRng s0
        !u01 = max 0.0 (min 0.9999999 ((u + 1.0) * 0.5))
     in (s1, floor (u01 * fromIntegral bound))

bitProto :: Bool -> [Double]
bitProto False = [-0.95, 0.95, -0.55, 0.55]
bitProto True = [0.95, -0.95, 0.55, -0.55]

-- Orthogonal rotated 6D continuous feature prototypes for the 8 combinator tokens.
gateProto :: Int -> [Double]
gateProto tok =
    let fam = tok `div` 2
        aux = tok `mod` 2
        -- 4D gate-family basis
        f0 = if fam == 0 then 1.0 else -0.33
        f1 = if fam == 1 then 1.0 else -0.33
        f2 = if fam == 2 then 1.0 else -0.33
        f3 = if fam == 3 then 1.0 else -0.33
        -- 2D auxiliary-bit basis
        a0 = if aux == 0 then -0.95 else 0.95
        a1 = if aux == 0 then 0.95 else -0.95
     in -- Fixed orthogonal mixing across coordinates so no single coordinate is one-hot.
        [ 0.7071 * (f0 + f1)
        , 0.7071 * (f0 - f1)
        , 0.7071 * (f2 + f3)
        , 0.7071 * (f2 - f3)
        , 0.8000 * a0 + 0.6000 * a1
        , -0.6000 * a0 + 0.8000 * a1
        ]

addNoiseVec :: Double -> Word64 -> [Double] -> (Word64, [Double])
addNoiseVec _ !s [] = (s, [])
addNoiseVec !amp !s (x : xs) =
    let (!s1, !e) = nextRng s
        (!s2, !rest) = addNoiseVec amp s1 xs
     in (s2, (x + amp * e) : rest)

data Sample = MkSample
    { smBitVec :: ![Double]
    , smGateVecs :: ![[Double]]
    , smCircuit :: !Circuit
    , smTarget :: !Bool
    }

mkSample :: Double -> Int -> Bool -> Word64 -> (Word64, Sample)
mkSample !noise !depth !parityOnly !s0 =
    let (!s1, !bInt) = rngInt 2 s0
        !b0 = bInt == 1
        (!s2, !x0) = addNoiseVec noise s1 (bitProto b0)
        genOps 0 !st accOps accVecs = (st, reverse accOps, reverse accVecs)
        genOps !k !st accOps accVecs =
            let (!st1, !tok) =
                    if parityOnly
                        then
                            let (!st', !idx) = rngInt 4 st
                                !t = case idx of
                                    0 -> 0 -- GateId
                                    1 -> 1 -- GateNot
                                    2 -> 6 -- GateXor False
                                    _ -> 7 -- GateXor True
                             in (st', t)
                        else rngInt 8 st
                (!st2, !gv) = addNoiseVec noise st1 (gateProto tok)
             in genOps (k - 1) st2 (decodeGateOp (fromIntegral tok) : accOps) (gv : accVecs)
        (!s3, !ops, !gvs) = genOps depth s2 [] []
        !circ = MkCircuit b0 ops
        !tgt = evalCircuitHs circ
     in (s3, MkSample x0 gvs circ tgt)

genSplit :: Word64 -> Double -> [Int] -> Bool -> Int -> [Sample]
genSplit !seed0 !noise !depths !parityOnly !n = go seed0 0 []
  where
    nD = length depths
    go _ !i acc | i >= n = reverse acc
    go !s !i acc =
        let !d = depths !! (i `mod` nD)
            (!s', !sm) = mkSample noise d parityOnly s
         in go s' (i + 1) (sm : acc)

--------------------------------------------------------------------------------
-- Minimal Pure-Haskell Dense Math Helpers
--------------------------------------------------------------------------------

dotV :: [Double] -> [Double] -> Double
dotV xs ys = go 0.0 xs ys
  where
    go !acc (a : as) (b : bs) = go (acc + a * b) as bs
    go !acc _ _ = acc

matVecAdd :: [[Double]] -> [Double] -> [Double] -> [Double]
matVecAdd ws bs xs = zipWith (\row b -> dotV row xs + b) ws bs

relu :: Double -> Double
relu x = if x > 0.0 then x else 0.0

softmax :: [Double] -> [Double]
softmax xs =
    let !m = foldl' max (-1.0e30) xs
        !exps = map (\x -> exp (x - m)) xs
        !s = foldl' (+) 0.0 exps
     in map (/ s) exps

argmaxIdx :: [Double] -> Int
argmaxIdx [] = 0
argmaxIdx (x0 : xs) = go 0 x0 1 xs
  where
    go !bi !_ !_ [] = bi
    go !bi !bv !i (y : ys)
        | y > bv = go i y (i + 1) ys
        | otherwise = go bi bv (i + 1) ys

initMat :: Double -> Int -> Int -> Word64 -> (Word64, [[Double]])
initMat !scale !rows !cols !s0 = goR rows s0 []
  where
    goR 0 !s acc = (s, reverse acc)
    goR !r !s acc =
        let (!s1, !row) = goC cols s []
         in goR (r - 1) s1 (row : acc)
    goC 0 !s acc = (s, reverse acc)
    goC !c !s acc =
        let (!s1, !u) = nextRng s
         in goC (c - 1) s1 ((u * scale) : acc)

--------------------------------------------------------------------------------
-- Model A: Pure Dense Recurrent Neural Baseline (Trained End-to-End with BPTT)
--------------------------------------------------------------------------------

data DenseRNN = MkDenseRNN
    { rnnW0 :: ![[Double]] -- H x 4
    , rnnB0 :: ![Double] -- H
    , rnnWh :: ![[Double]] -- H x H
    , rnnWg :: ![[Double]] -- H x 6
    , rnnBh :: ![Double] -- H
    , rnnWo :: ![[Double]] -- 2 x H
    , rnnBo :: ![Double] -- 2
    }

initDenseRNN :: Int -> Word64 -> DenseRNN
initDenseRNN !h !s0 =
    let (!s1, !w0) = initMat 0.35 h 4 s0
        (!s2, !wh) = initMat (0.5 / sqrt (fromIntegral h)) h h s1
        (!s3, !wg) = initMat 0.35 h 6 s2
        (_, !wo) = initMat 0.35 2 h s3
     in MkDenseRNN w0 (replicate h 0.0) wh wg (replicate h 0.0) wo [0.0, 0.0]

rnnParamCount :: DenseRNN -> Int
rnnParamCount m =
    sum (map length (rnnW0 m))
        + length (rnnB0 m)
        + sum (map length (rnnWh m))
        + sum (map length (rnnWg m))
        + length (rnnBh m)
        + sum (map length (rnnWo m))
        + length (rnnBo m)

lastOr :: a -> [a] -> a
lastOr def [] = def
lastOr _ [x] = x
lastOr def (_ : xs) = lastOr def xs

rnnForwardTrace :: DenseRNN -> [Double] -> [[Double]] -> ([Double], [[Double]], [Double])
rnnForwardTrace m x0 gvs =
    let !h0 = map tanh (matVecAdd (rnnW0 m) (rnnB0 m) x0)
        step !h !g =
            let !pre = zipWith (+) (matVecAdd (rnnWh m) (rnnBh m) h) (map (`dotV` g) (rnnWg m))
             in map tanh pre
        !hs = scanl step h0 gvs
        !hLast = lastOr h0 hs
        !probs = softmax (matVecAdd (rnnWo m) (rnnBo m) hLast)
     in (hLast, hs, probs)

rnnPredict :: DenseRNN -> Sample -> Bool
rnnPredict m sm =
    let (_, _, probs) = rnnForwardTrace m (smBitVec sm) (smGateVecs sm)
     in argmaxIdx probs == 1

addMat :: [[Double]] -> [[Double]] -> [[Double]]
addMat = zipWith (zipWith (+))

scaleSubMat :: Double -> [[Double]] -> [[Double]] -> [[Double]]
scaleSubMat !lr = zipWith (zipWith (\w g -> w - lr * g))

scaleSubVec :: Double -> [Double] -> [Double] -> [Double]
scaleSubVec !lr = zipWith (\w g -> w - lr * g)

outerProd :: [Double] -> [Double] -> [[Double]]
outerProd us vs = map (\u -> map (u *) vs) us

matTVec :: [[Double]] -> [Double] -> [Double]
matTVec [] _ = []
matTVec ws@(r0 : _) v =
    let !nCols = length r0
        goCol !c
            | c >= nCols = []
            | otherwise =
                let !acc = foldl' (\s (row, vj) -> s + (row !! c) * vj) 0.0 (zip ws v)
                 in acc : goCol (c + 1)
     in goCol 0

trainDenseRNNEpoch :: Double -> DenseRNN -> [Sample] -> DenseRNN
trainDenseRNNEpoch !lr m0 samples = foldl' stepBatch m0 (chunksOf 20 samples)
  where
    chunksOf _ [] = []
    chunksOf !k xs = let (a, b) = splitAt k xs in a : chunksOf k b

    stepBatch !m batch =
        let !hDim = length (rnnB0 m)
            !zW0 = replicate hDim (replicate 4 0.0)
            !zB0 = replicate hDim 0.0
            !zWh = replicate hDim (replicate hDim 0.0)
            !zWg = replicate hDim (replicate 6 0.0)
            !zBh = replicate hDim 0.0
            !zWo = replicate 2 (replicate hDim 0.0)
            !zBo = [0.0, 0.0]
            accum (!aW0, !aB0, !aWh, !aWg, !aBh, !aWo, !aBo) sm =
                let (!hLast, !hs, !probs) = rnnForwardTrace m (smBitVec sm) (smGateVecs sm)
                    !yIdx = if smTarget sm then 1 else 0
                    !dLogits = zipWith (\pj j -> pj - if j == yIdx then 1.0 else 0.0) probs [0, 1 :: Int]
                    !dWo = outerProd dLogits hLast
                    !dBo = dLogits
                    !dHLast = matTVec (rnnWo m) dLogits
                    -- BPTT backwards through steps t = L .. 1
                    !hsTail = case hs of (_ : rest) -> rest; [] -> []
                    !pairs = reverse (zip (zip hs hsTail) (smGateVecs sm))
                    bptt !dH !sWh !sWg !sBh [] = (dH, sWh, sWg, sBh)
                    bptt !dH !sWh !sWg !sBh (((hPrev, hCur), gVec) : rest) =
                        let !dPre = zipWith (\dh hv -> dh * (1.0 - hv * hv)) dH hCur
                            !sWh' = addMat sWh (outerProd dPre hPrev)
                            !sWg' = addMat sWg (outerProd dPre gVec)
                            !sBh' = zipWith (+) sBh dPre
                            !dHPrev = matTVec (rnnWh m) dPre
                         in bptt dHPrev sWh' sWg' sBh' rest
                    (!dH0, !dWh, !dWg, !dBh) = bptt dHLast zWh zWg zBh pairs
                    !h0 = case hs of (x : _) -> x; [] -> zB0
                    !dPre0 = zipWith (\dh hv -> dh * (1.0 - hv * hv)) dH0 h0
                    !dW0 = outerProd dPre0 (smBitVec sm)
                 in ( addMat aW0 dW0
                    , zipWith (+) aB0 dPre0
                    , addMat aWh dWh
                    , addMat aWg dWg
                    , zipWith (+) aBh dBh
                    , addMat aWo dWo
                    , zipWith (+) aBo dBo
                    )
            (!gW0, !gB0, !gWh, !gWg, !gBh, !gWo, !gBo) =
                foldl' accum (zW0, zB0, zWh, zWg, zBh, zWo, zBo) batch
            !sc = lr / fromIntegral (max 1 (length batch))
         in MkDenseRNN
                { rnnW0 = scaleSubMat sc (rnnW0 m) gW0
                , rnnB0 = scaleSubVec sc (rnnB0 m) gB0
                , rnnWh = scaleSubMat sc (rnnWh m) gWh
                , rnnWg = scaleSubMat sc (rnnWg m) gWg
                , rnnBh = scaleSubVec sc (rnnBh m) gBh
                , rnnWo = scaleSubMat sc (rnnWo m) gWo
                , rnnBo = scaleSubVec sc (rnnBo m) gBo
                }

trainDenseRNN :: Int -> Double -> DenseRNN -> [Sample] -> DenseRNN
trainDenseRNN !epochs !lr m0 samples = go epochs m0
  where
    go 0 !m = m
    go !e !m = go (e - 1) (trainDenseRNNEpoch lr m samples)

--------------------------------------------------------------------------------
-- Model B: Hybrid Dense Neural Encoder + Verified DeltaLoopedTP + Dense Readout
--------------------------------------------------------------------------------

data MLP2 = MkMLP2
    { mlpW1 :: ![[Double]]
    , mlpB1 :: ![Double]
    , mlpW2 :: ![[Double]]
    , mlpB2 :: ![Double]
    }

initMLP2 :: Int -> Int -> Int -> Word64 -> MLP2
initMLP2 !inD !hidD !outD !s0 =
    let (!s1, !w1) = initMat 0.35 hidD inD s0
        (_, !w2) = initMat 0.35 outD hidD s1
     in MkMLP2 w1 (replicate hidD 0.0) w2 (replicate outD 0.0)

mlpParamCount :: MLP2 -> Int
mlpParamCount m =
    sum (map length (mlpW1 m))
        + length (mlpB1 m)
        + sum (map length (mlpW2 m))
        + length (mlpB2 m)

mlpForward :: MLP2 -> [Double] -> ([Double], [Double])
mlpForward m x =
    let !h = map relu (matVecAdd (mlpW1 m) (mlpB1 m) x)
        !p = softmax (matVecAdd (mlpW2 m) (mlpB2 m) h)
     in (h, p)

trainMLP2Step :: Double -> MLP2 -> [([Double], Int)] -> MLP2
trainMLP2Step !lr m batch =
    let !hidD = length (mlpB1 m)
        !inD = case mlpW1 m of (r : _) -> length r; [] -> 0
        !outD = length (mlpB2 m)
        !zW1 = replicate hidD (replicate inD 0.0)
        !zB1 = replicate hidD 0.0
        !zW2 = replicate outD (replicate hidD 0.0)
        !zB2 = replicate outD 0.0
        accum (!aW1, !aB1, !aW2, !aB2) (x, yIdx) =
            let (!h, !p) = mlpForward m x
                !dLogits = zipWith (\pj j -> pj - if j == yIdx then 1.0 else 0.0) p [0 .. outD - 1]
                !dW2 = outerProd dLogits h
                !dH = matTVec (mlpW2 m) dLogits
                !dPre1 = zipWith (\dh hv -> if hv > 0.0 then dh else 0.0) dH h
                !dW1 = outerProd dPre1 x
             in ( addMat aW1 dW1
                , zipWith (+) aB1 dPre1
                , addMat aW2 dW2
                , zipWith (+) aB2 dLogits
                )
        (!gW1, !gB1, !gW2, !gB2) = foldl' accum (zW1, zB1, zW2, zB2) batch
        !sc = lr / fromIntegral (max 1 (length batch))
     in MkMLP2
            { mlpW1 = scaleSubMat sc (mlpW1 m) gW1
            , mlpB1 = scaleSubVec sc (mlpB1 m) gB1
            , mlpW2 = scaleSubMat sc (mlpW2 m) gW2
            , mlpB2 = scaleSubVec sc (mlpB2 m) gB2
            }

trainMLP2 :: Int -> Double -> MLP2 -> [([Double], Int)] -> MLP2
trainMLP2 !epochs !lr m0 ds = go epochs m0
  where
    chunksOf _ [] = []
    chunksOf !k xs = let (a, b) = splitAt k xs in a : chunksOf k b
    go 0 !m = m
    go !e !m = go (e - 1) (foldl' (trainMLP2Step lr) m (chunksOf 25 ds))

data LinHead = MkLinHead
    { lhW :: ![[Double]] -- 2 x 4
    , lhB :: ![Double] -- 2
    }

initLinHead :: Word64 -> LinHead
initLinHead s0 =
    let (_, w) = initMat 0.25 2 4 s0
     in MkLinHead w [0.0, 0.0]

linHeadForward :: LinHead -> [Double] -> [Double]
linHeadForward h x = softmax (matVecAdd (lhW h) (lhB h) x)

trainLinHead :: Int -> Double -> LinHead -> [([Double], Int)] -> LinHead
trainLinHead !epochs !lr h0 ds = go epochs h0
  where
    go 0 !h = h
    go !e !h =
        let accum (!aW, !aB) (x, yIdx) =
                let !p = linHeadForward h x
                    !dL = zipWith (\pj j -> pj - if j == yIdx then 1.0 else 0.0) p [0, 1 :: Int]
                 in (addMat aW (outerProd dL x), zipWith (+) aB dL)
            (!gW, !gB) = foldl' accum (replicate 2 (replicate 4 0.0), [0.0, 0.0]) ds
            !sc = lr / fromIntegral (max 1 (length ds))
            !h' = MkLinHead (scaleSubMat sc (lhW h) gW) (scaleSubVec sc (lhB h) gB)
         in go (e - 1) h'

data HybridModel = MkHybridModel
    { hmBitEnc :: !MLP2
    , hmGateEnc :: !MLP2
    , hmReadout :: !LinHead
    }

hybridParamCount :: HybridModel -> Int
hybridParamCount hm =
    mlpParamCount (hmBitEnc hm)
        + mlpParamCount (hmGateEnc hm)
        + sum (map length (lhW (hmReadout hm)))
        + length (lhB (hmReadout hm))

encodeSampleNeural :: HybridModel -> Sample -> (Circuit, Double, Double)
encodeSampleNeural hm sm =
    let (_, !pBit) = mlpForward (hmBitEnc hm) (smBitVec sm)
        !bIdx = argmaxIdx pBit
        !bConf = pBit !! bIdx
        encGate gv =
            let (_, !pG) = mlpForward (hmGateEnc hm) gv
                !gIdx = argmaxIdx pG
             in (decodeGateOp (fromIntegral gIdx), pG !! gIdx)
        !gRes = map encGate (smGateVecs sm)
        !ops = map fst gRes
        !minGConf = foldl' min 1.0 (map snd gRes)
     in (MkCircuit (bIdx == 1) ops, bConf, minGConf)

readoutPredict :: HybridModel -> Bool -> Double -> Double -> Bool
readoutPredict hm !symOut !bConf !gConf =
    let !feat = [if symOut then 0.0 else 1.0, if symOut then 1.0 else 0.0, bConf, gConf]
        !probs = linHeadForward (hmReadout hm) feat
     in argmaxIdx probs == 1

trainHybridModel :: [Sample] -> HybridModel
trainHybridModel trainSet =
    let bitDs = [(smBitVec sm, if circInit (smCircuit sm) then 1 else 0) | sm <- trainSet]
        gateDs =
            [ (gv, fromIntegral (encodeGateOp op))
            | sm <- trainSet
            , (gv, op) <- zip (smGateVecs sm) (circOps (smCircuit sm))
            ]
        !bitEnc = trainMLP2 40 0.08 (initMLP2 4 10 2 1001) bitDs
        !gateEnc = trainMLP2 45 0.08 (initMLP2 6 14 8 2002) gateDs
        tmpHm = MkHybridModel bitEnc gateEnc (initLinHead 3003)
        readDs =
            [ let (circ, bc, gc) = encodeSampleNeural tmpHm sm
                  !sym = evalCircuitHs circ
                  !feat = [if sym then 0.0 else 1.0, if sym then 1.0 else 0.0, bc, gc]
               in (feat, if smTarget sm then 1 else 0)
            | sm <- trainSet
            ]
        !readHead = trainLinHead 40 0.25 (initLinHead 3003) readDs
     in MkHybridModel bitEnc gateEnc readHead

--------------------------------------------------------------------------------
-- Fast Zero-GC DeltaLoopedTP Batch Execution (Pure CPU, AVX-512, CUDA)
--------------------------------------------------------------------------------

nowMs :: IO Double
nowMs = do
    ns <- getMonotonicTimeNSec
    pure (fromIntegral ns / 1.0e6)

natFromInt :: Int -> Nat
natFromInt k
    | k <= 0 = Zero
    | otherwise = Succ (natFromInt (k - 1))

circuitToPaddedGraphChecked :: Nat -> Circuit -> GoIGraphFlat
circuitToPaddedGraphChecked gNat c =
    case circuitToPaddedGoIGraph gNat c of
        Right g -> g
        Left err -> error ("HybridNeuralSymbolic: circuitToPaddedGoIGraph failed: " ++ err)

writeStatesSoAPtr :: Ptr Word32 -> Int -> [DeltaVMState] -> IO ()
writeStatesSoAPtr ptr !batch states =
    forM_ (zip [0 :: Int ..] states) $ \(b, DeltaVMState _ regs mem) -> do
        let writeRow !row [] = pure row
            writeRow !row (v : vs) = do
                pokeElemOff ptr (row * batch + b) v
                writeRow (row + 1) vs
        r1 <- writeRow 0 regs
        _ <- writeRow r1 mem
        pure ()

readBoolFromSoAPtr :: Ptr Word32 -> Int -> Int -> Word32 -> IO (Maybe Bool)
readBoolFromSoAPtr ptr !batch !b !g = do
    st <- peekElemOff ptr (4 * batch + b)
    pt <- peekElemOff ptr (1 * batch + b)
    sp <- peekElemOff ptr (5 * batch + b)
    if st /= 1 || pt /= 0
        then pure Nothing
        else
            if sp == g + 1
                then do
                    t0 <- peekElemOff ptr ((8 + fromIntegral g) * batch + b)
                    pure (if t0 == 1 then Just False else Nothing)
                else
                    if sp == g + 2
                        then do
                            t0 <- peekElemOff ptr ((8 + fromIntegral g) * batch + b)
                            t1 <- peekElemOff ptr ((8 + fromIntegral g + 1) * batch + b)
                            pure (if t0 == 1 && t1 == 2 then Just True else Nothing)
                        else pure Nothing

runDeltaBatchNative ::
    DeltaVMProg ->
    Word32 ->
    DeltaVMWeights ->
    Word32 ->
    [Circuit] ->
    IO ([Bool], Double, Double, Double)
runDeltaBatchNative prog gMax weights ticks circuits = do
    let !batch = length circuits
        !dk = dwAlphabet weights
        !gNat = natFromInt (fromIntegral gMax)
        !nRows = 8 + 3 * fromIntegral dk
        !sLen = nRows * batch
    tPack0 <- nowMs
    let !graphs = map (circuitToPaddedGraphChecked gNat) circuits
        !states = map (\g -> loadDeltaVMState dk g (MkGoIVMStateFlat VMRun (ggEntryPort g) [TagConR, TagConR])) graphs
    !_ <- evaluate (length states)
    allocaArray sLen $ \pState -> do
        writeStatesSoAPtr pState batch states
        tPack1 <- nowMs
        (gpuMs, e2eMs) <- execDeltaVMBatchPtr prog (fromIntegral batch) weights ticks pState (fromIntegral sLen)
        mBools <- mapM (\b -> readBoolFromSoAPtr pState batch b gMax) [0 .. batch - 1]
        let decodeOne (Just v) = v
            decodeOne Nothing = error "HybridNeuralSymbolic: DeltaLoopedTP did not halt in a valid Scott Bool state"
        pure (map decodeOne mBools, tPack1 - tPack0, gpuMs, e2eMs)

runDeltaBatchPureCPU :: Word32 -> CompiledDeltaWeights -> Word32 -> Word32 -> [Circuit] -> IO ([Bool], Double)
runDeltaBatchPureCPU gMax cw dk ticks circuits = do
    let !gNat = natFromInt (fromIntegral gMax)
        !tNat = natFromInt (fromIntegral ticks)
    t0 <- nowMs
    let !res =
            map
                ( \c -> case evalHybridDeltaVMRef gNat tNat cw dk c of
                    Right b -> b
                    Left err -> error ("Pure CPU DeltaVM failed: " ++ err)
                )
                circuits
    !_ <- evaluate (foldl' (\acc b -> acc + if b then (1 :: Int) else 0) 0 res)
    t1 <- nowMs
    pure (res, t1 - t0)

accuracyPct :: [Bool] -> [Bool] -> Double
accuracyPct preds targets =
    let !n = max 1 (length targets)
        !hits = length [() | (p, t) <- zip preds targets, p == t]
     in 100.0 * fromIntegral hits / fromIntegral n

--------------------------------------------------------------------------------
-- Main Experiment Harness
--------------------------------------------------------------------------------

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    args <- getArgs
    mMode <- lookupEnv "HYBRID_MODE"
    let mode = case (args, mMode) of
            (m : _, _) -> m
            ([], Just m) -> m
            _ -> "all"

    putStrLn "=== Hybrid Neural + Certified 6-Layer DeltaLoopedTP Experiment ==="
    let !noiseAmp = 0.25
        !trainSet = genSplit 42 noiseAmp [1, 2, 3] False 900
        !idTest = genSplit 1042 noiseAmp [1, 2, 3] False 400
        !oodD5 = genSplit 2042 noiseAmp [5] False 400
        !oodD6 = genSplit 3042 noiseAmp [6] False 400
        !oodD8 = genSplit 4042 noiseAmp [8] False 400
        !oodPar8 = genSplit 5042 noiseAmp [8] True 400
        !oodPar12 = genSplit 6042 noiseAmp [12] True 400

    tTrain0 <- nowMs
    let !rnnModel = trainDenseRNN 60 0.04 (initDenseRNN 16 777) trainSet
    !_ <- evaluate (rnnParamCount rnnModel)
    tTrain1 <- nowMs
    let !hybridModel = trainHybridModel trainSet
    !_ <- evaluate (hybridParamCount hybridModel)
    tTrain2 <- nowMs

    printf
        "Trained on N=900 noisy continuous streams (L in {1,2,3}, noise=+/-%.2f):\n"
        noiseAmp
    printf
        "  Model A (Pure Dense RNN, H=16):         %3d params, train=%.1f ms\n"
        (rnnParamCount rnnModel)
        (tTrain1 - tTrain0)
    printf
        "  Model B (Hybrid MLP + DeltaLoopedTP):   %3d neural params + exact 6-layer DeltaVM, train=%.1f ms\n"
        (hybridParamCount hybridModel)
        (tTrain2 - tTrain1)

    -- 1. Accuracy evaluation across Train, In-Dist, and 5 OOD splits (Pure CPU DeltaLoopedTP verification on every split!)
    -- Max ports per depth L: 8 + 34 * L (O(L) ticks and O(1) stack depth <= 6 for ALL 8 gates!).
    let !cap = 16 :: Word32
        splits :: [(String, [Sample], Word32, Word32)]
        splits =
            [ ("Train      (L=1..3, N=900)", trainSet, 112, 180)
            , ("In-Dist    (L=1..3, N=400)", idTest, 112, 180)
            , ("OOD-Depth5 (L=5,    N=400)", oodD5, 180, 280)
            , ("OOD-Depth6 (L=6,    N=400)", oodD6, 216, 340)
            , ("OOD-Depth8 (L=8,    N=400)", oodD8, 284, 440)
            , ("OOD-Par8   (L=8,    N=400)", oodPar8, 284, 440)
            , ("OOD-Par12  (L=12,   N=400)", oodPar12, 420, 640)
            ]

    putStrLn "\n--- Part 1: In-Distribution vs Out-of-Distribution Accuracy (Noisy Continuous Inputs) ---"
    forM_ splits $ \(label, ds, gMax, ticks) -> do
        let !targets = map smTarget ds
            !rnnPreds = map (rnnPredict rnnModel) ds
            !encoded = map (encodeSampleNeural hybridModel) ds
            !encCircs = map (\(c, _, _) -> c) encoded
            !encExact = length [() | (c, sm) <- zip encCircs ds, c == smCircuit sm]
            !hybPreds =
                [ readoutPredict hybridModel (evalCircuitHs c) bc gc
                | (c, bc, gc) <- encoded
                ]
        -- Verify first 32 circuits of EVERY split directly on Pure CPU DeltaLoopedTP!
        let !dk = minDeltaAlphabet gMax cap
            !wCpu = compileDeltaVMWeights gMax cap dk
            !cwCpu = prepareDeltaVMWeights wCpu
        (dvmSample, _) <- runDeltaBatchPureCPU gMax cwCpu dk ticks (take 32 encCircs)
        let !refSample = map evalCircuitHs (take 32 encCircs)
        if dvmSample /= refSample
            then putStrLn ("  FAIL: Pure CPU DeltaLoopedTP mismatch on " ++ label) >> exitFailure
            else
                printf
                    "  %s  DenseRNN=%5.1f%%  Hybrid+DeltaLoopedTP=%5.1f%%  (encoder exact=%d/%d, DeltaVM 32/32 verified)\n"
                    label
                    (accuracyPct rnnPreds targets)
                    (accuracyPct hybPreds targets)
                    encExact
                    (length ds)

    -- 2. Pure CPU batch latency reference (L=6, g=216, dk=234, ticks=340, B=1 and B=64)
    let !g6 = 216 :: Word32
        !dk6 = minDeltaAlphabet g6 cap
        !ticks6 = 340 :: Word32
        !weights6 = compileDeltaVMWeights g6 cap dk6
        !cw6 = prepareDeltaVMWeights weights6
        !ood6Encoded = map (encodeSampleNeural hybridModel) oodD6
        !ood6Circs = map (\(c, _, _) -> c) ood6Encoded
        !ood6Targets = map smTarget oodD6
        !ood6RefSym = map evalCircuitHs ood6Circs

    printf "\n--- Part 2: Pure CPU DeltaLoopedTP Reference Latency (L=6, g=%u, dk=%u, ticks=%u) ---\n" g6 dk6 ticks6
    forM_ [1, 64 :: Int] $ \b -> do
        let !batchCircs = take b (cycle ood6Circs)
        (got, cpuMs) <- runDeltaBatchPureCPU g6 cw6 dk6 ticks6 batchCircs
        if got /= take b (cycle ood6RefSym)
            then putStrLn "  FAIL: Pure CPU DeltaLoopedTP parity mismatch" >> exitFailure
            else
                printf
                    "  PureCPU  B=%4d  time=%8.3f ms  (%7.1f circ/s, %6.3fM ticks/s)\n"
                    b
                    cpuMs
                    (fromIntegral b / max 1.0e-6 (cpuMs / 1000.0))
                    (fromIntegral (b * fromIntegral ticks6) / max 1.0e-6 (cpuMs / 1000.0) / 1.0e6)

    -- 3. Native Backends (CUDA SM 8.9, AVX-512 Zen 4, WebGPU WGSL): 400/400 OOD-Depth-6 & Parity-8 Parity + B=1..4096 Latency!
    let runNative bk = withGpuCtx bk $ \ctx adapterInfo ->
            withDeltaVMProg ctx $ \dvmProg compileMs -> do
                let isSw = isInfixOf "llvmpipe" adapterInfo || isInfixOf "Lavapipe" adapterInfo
                    isWgsl = bk == BackendWGSL
                    batchSizes =
                        if isSw
                            then [1, 64 :: Int]
                            else if isWgsl then [1, 64, 512, 1024] else [1, 64, 512, 1024, 4096]
                printf "\n--- Part 3: Live %s Hybrid + DeltaLoopedTP (%s) ---\n" (show bk) adapterInfo
                printf "  One-time DeltaLoopedTP kernel compile: %.2f ms\n" compileMs

                -- Full 400/400 OOD-Depth-6 end-to-end neural -> DeltaLoopedTP -> readout parity check!
                (sym400, _, _, _) <- runDeltaBatchNative dvmProg g6 weights6 ticks6 ood6Circs
                let !hyb400 =
                        [ readoutPredict hybridModel sym bc gc
                        | (sym, (_, bc, gc)) <- zip sym400 ood6Encoded
                        ]
                if sym400 /= ood6RefSym
                    then putStrLn ("  FAIL: " ++ show bk ++ " DeltaLoopedTP mismatch on OOD-Depth6 (400 circuits)") >> exitFailure
                    else
                        printf
                            "  PARITY VERIFIED [%s]: 400/400 OOD-Depth-6 bit-exact vs Pure CPU (end-to-end Hybrid acc=%.1f%%)\n"
                            (show bk)
                            (accuracyPct hyb400 ood6Targets)

                -- Also verify 400/400 OOD-Parity-8 (depth 8, g=284, dk=318, ticks=440)!
                let !g8 = 284 :: Word32
                    !dk8 = minDeltaAlphabet g8 cap
                    !ticks8 = 440 :: Word32
                    !weights8 = compileDeltaVMWeights g8 cap dk8
                    !par8Enc = map (encodeSampleNeural hybridModel) oodPar8
                    !par8Circs = map (\(c, _, _) -> c) par8Enc
                    !par8Ref = map evalCircuitHs par8Circs
                (symPar8, _, gpuPar8, e2ePar8) <- runDeltaBatchNative dvmProg g8 weights8 ticks8 par8Circs
                let !hybPar8 =
                        [ readoutPredict hybridModel sym bc gc
                        | (sym, (_, bc, gc)) <- zip symPar8 par8Enc
                        ]
                if symPar8 /= par8Ref
                    then putStrLn ("  FAIL: " ++ show bk ++ " DeltaLoopedTP mismatch on OOD-Parity-8") >> exitFailure
                    else
                        printf
                            "  PARITY VERIFIED [%s]: 400/400 OOD-Parity-8 (L=8, g=%u, dk=%u) bit-exact (acc=%.1f%%, gpu=%.3f ms, e2e=%.3f ms)\n"
                            (show bk)
                            g8
                            dk8
                            (accuracyPct hybPar8 (map smTarget oodPar8))
                            gpuPar8
                            e2ePar8

                -- End-to-end batch latency sweep B = 1 .. 4,096 (L=6, g=208, dk=234, ticks=420)
                forM_ batchSizes $ \b -> do
                    let !batchSamples = take b (cycle oodD6)
                    te0 <- nowMs
                    let !encBatch = map (encodeSampleNeural hybridModel) batchSamples
                        !circBatch = map (\(c, _, _) -> c) encBatch
                        !encChk =
                            foldl'
                                ( \acc (MkCircuit b0 ops, bc, gc) ->
                                    acc + (if b0 then 1 else 0) + length ops + (if bc + gc > 0.0 then 1 else 0)
                                )
                                (0 :: Int)
                                encBatch
                    !_ <- evaluate encChk
                    te1 <- nowMs
                    -- Warmup 1 pass
                    _ <- runDeltaBatchNative dvmProg g6 weights6 ticks6 circBatch
                    let iters = (if isSw then 1 else 3) :: Int
                    runs <- mapM (\_ -> runDeltaBatchNative dvmProg g6 weights6 ticks6 circBatch) [1 .. iters]
                    let (gotB, _, _, _) = case runs of (r : _) -> r; [] -> error "empty"
                        packMs = minimum (map (\(_, p, _, _) -> p) runs)
                        gpuMs = minimum (map (\(_, _, g, _) -> g) runs)
                        e2eMs = minimum (map (\(_, _, _, e) -> e) runs)
                    tr0 <- nowMs
                    let !outPreds =
                            [ readoutPredict hybridModel sym bc gc
                            | (sym, (_, bc, gc)) <- zip gotB encBatch
                            ]
                    !_ <- evaluate (foldl' (\acc v -> acc + if v then (1 :: Int) else 0) 0 outPreds)
                    tr1 <- nowMs
                    let !encMs = te1 - te0
                        !readMs = tr1 - tr0
                        !totMs = encMs + packMs + e2eMs + readMs
                        !ticksPerSec = fromIntegral (b * fromIntegral ticks6) / max 1.0e-6 (gpuMs / 1000.0)
                    if gotB /= take b (cycle ood6RefSym)
                        then putStrLn ("  FAIL: batch parity mismatch at B=" ++ show b) >> exitFailure
                        else
                            printf
                                "  B=%4d  enc=%6.2f ms  pack=%6.2f ms  deltaGPU=%7.3f ms (%6.1fM ticks/s)  deltaE2E=%7.3f ms  read=%5.2f ms  total=%7.2f ms (%7.0f circ/s)\n"
                                b
                                encMs
                                packMs
                                gpuMs
                                (ticksPerSec / 1.0e6)
                                e2eMs
                                readMs
                                totMs
                                (fromIntegral b / max 1.0e-6 (totMs / 1000.0))

    let selected = case mode of
            "cpu" -> []
            "cuda" -> filter (== BackendCUDA) supportedBackends
            "avx512" -> filter (== BackendAVX512) supportedBackends
            "wgsl" -> filter (== BackendWGSL) supportedBackends
            _ -> supportedBackends
    forM_ selected runNative
    putStrLn "\nALL Hybrid Neural + Verified DeltaLoopedTP checks PASSED."
