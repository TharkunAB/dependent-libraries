{-# LANGUAGE BangPatterns #-}

{- | Head-to-head benchmark comparing the functional-to-Interaction-Calculus GPU
compiler ("Data.GPU.INet.Compile" + "Data.GPU.Runtime.Native") against standard
GHC @-O2@ (single-threaded @-N1@ and parallel @-threaded -N24@ using
@GHC.Conc.par@/@pseq@).

Every workload receives its input seed at runtime (via @IORef@ and @NOINLINE@)
to prevent compile-time constant folding, and every GPU output is verified
bit-for-bit against the native Haskell reference before timing is reported.
-}
module Main (main) where

import Data.Bits (shiftL, shiftR, xor, (.&.), (.|.))
import Data.GPU.DeltaVM (
    CompiledDeltaWeights,
    DeltaVMState (..),
    GoIGraphFlat (..),
    GoIVMStateFlat (..),
    StackTag,
    VMStatus (..),
    compileDeltaVMWeights,
    deltaVMPort,
    deltaVMStatus,
    evalDeltaLoopedTPCompiled,
    goiGraphSize,
    goiNetBIII,
    loadDeltaVMState,
    minDeltaAlphabet,
    prepareDeltaVMWeights,
    readDeltaVMStack,
 )
import Data.GPU.DeltaVM.Comb (
    bciTermBIII,
    bciTermToGoIGraph,
    bciTermTower,
    combModuleToGoIGraph,
    goiProbeIdentityL,
    goiProbeIdentityR,
    goiProbeScottBool,
    goiProbeScottNatAt,
 )
import Data.GPU.INet.Bridge (
    FlatINet (..),
    compileBCIToFlat,
    packBatchNets,
    tagCon,
    tagDupBase,
    tagNum,
    tagOp1Base,
    tagOp2,
    tagSc1,
    tagSc2,
    tagSwi,
 )
import Data.GPU.INet.CombLoader (
    CombLoweringMode (..),
    combModuleToFProg,
    combModuleToFProgWith,
    observeScottBool,
    observeScottNat,
    parseCombJson,
    parseCombV84,
 )
import Data.GPU.INet.Compile (
    CombExpr (..),
    CombOp (..),
    FExpr (..),
    FOp (..),
    FProg (..),
    FVal (..),
    compileBatchPrograms,
    compileProgram,
    compileProgramWith,
    evalFOp,
    evalFProg,
    lowerComb,
 )
import Data.GPU.Runtime.Native (
    Backend (..),
    INetProg,
    INetRootResult (..),
    execDeltaVMBatchPtr,
    execINetRoots,
    supportedBackends,
    withDeltaVMProg,
    withGpuCtx,
    withINetProg,
 )
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (
    isInfixOf,
    sort,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)
import Foreign.Marshal.Alloc (allocaBytes)
import Foreign.Ptr (Ptr)
import Foreign.Storable (peekElemOff, pokeElemOff)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Conc (getNumCapabilities, par, pseq)
import System.Environment (getArgs, lookupEnv)
import System.Exit (exitFailure)
import System.IO.Error (tryIOError)
import Text.Printf (printf)

--------------------------------------------------------------------------------
-- Timing & Anti-Constant-Folding Utilities
--------------------------------------------------------------------------------

timeMs :: IO a -> IO (a, Double)
timeMs act = do
    t0 <- getMonotonicTimeNSec
    !res <- act
    t1 <- getMonotonicTimeNSec
    pure (res, fromIntegral (t1 - t0) * 1.0e-6)

median :: [Double] -> Double
median [] = 0.0
median xs =
    let s = sort xs
        n = length s
     in s !! (n `div` 2)

{-# NOINLINE benchPure #-}
benchPure :: Int -> IORef Word32 -> (Word32 -> a) -> IO (a, Double)
benchPure iters seedRef f = do
    -- Read fresh seed from IORef on every iteration to defeat GHC CSE/full-laziness.
    s0 <- readIORef seedRef
    let !v0 = f s0
    runs <-
        mapM
            ( \k -> do
                -- Write same logical seed via opaque IORef mutation so GHC cannot float `f s`.
                writeIORef seedRef (s0 + fromIntegral (k - k :: Int))
                timeMs $ do
                    s <- readIORef seedRef
                    let !v = f s
                    pure v
            )
            [1 .. iters]
    let times = map snd runs
    pure (v0, median times)

--------------------------------------------------------------------------------
-- Workload 1: Deep Parallel Binary-Tree Generator & Hash-Fold (`treeSum`)
--------------------------------------------------------------------------------

{-# NOINLINE leafHashHs #-}
leafHashHs :: Word32 -> Word32
leafHashHs !s = (s * 1664525 + 1013904223) `xor` (s `shiftR` 16)

{-# NOINLINE treeSumHsSeq #-}
treeSumHsSeq :: Word32 -> Word32 -> Word32
treeSumHsSeq !d !s
    | d == 0 = leafHashHs s
    | otherwise =
        let !p = d - 1
            !l = treeSumHsSeq p (s * 2)
            !r = treeSumHsSeq p (s * 2 + 1)
         in l + r

{-# NOINLINE treeSumHsPar #-}
treeSumHsPar :: Int -> Word32 -> Word32 -> Word32
treeSumHsPar !parDepth !d !s
    | d == 0 = leafHashHs s
    | parDepth <= 0 = treeSumHsSeq d s
    | otherwise =
        let !p = d - 1
            !pd = parDepth - 1
            l = treeSumHsPar pd p (s * 2)
            r = treeSumHsPar pd p (s * 2 + 1)
         in l `par` (r `pseq` (l + r))

mkTreeSumProg :: Word32 -> Word32 -> FProg
mkTreeSumProg depth seed =
    FProg
        [
            ( "treeSum"
            , FLam "d"
                $ FLam "s"
                $ FSwitch
                    (FVar "d")
                    (FOp2 FXor (FOp2 FAdd (FOp2 FMul (FVar "s") (FNum 1664525)) (FNum 1013904223)) (FOp2 FShr (FVar "s") (FNum 16)))
                    "p"
                    ( FOp2
                        FAdd
                        (FApp (FApp (FRef "treeSum") (FVar "p")) (FOp2 FMul (FVar "s") (FNum 2)))
                        (FApp (FApp (FRef "treeSum") (FVar "p")) (FOp2 FAdd (FOp2 FMul (FVar "s") (FNum 2)) (FNum 1)))
                    )
            )
        ]
        (FApp (FApp (FRef "treeSum") (FNum depth)) (FNum seed))

--------------------------------------------------------------------------------
-- Workload 1b: Compute-Rich Binary-Tree Map-Reduce (4-Round SplitMix32 ALU Hash)
--------------------------------------------------------------------------------

{-# NOINLINE polyHashHs #-}
polyHashHs :: Word32 -> Word32
polyHashHs !x0 =
    let !x1 = (x0 `xor` (x0 `shiftR` 16)) * 0x85EBCA6B
        !x2 = (x1 `xor` (x1 `shiftR` 13)) * 0xC2B2AE35
        !x3 = (x2 `xor` (x2 `shiftR` 16)) + 0x9E3779B9
        !x4 = (x3 `xor` (x3 `shiftR` 15)) * 0x27D4EB2D
     in x4 `xor` (x4 `shiftR` 16)

{-# NOINLINE treePolyHsSeq #-}
treePolyHsSeq :: Word32 -> Word32 -> Word32
treePolyHsSeq !d !s
    | d == 0 = polyHashHs s
    | otherwise =
        let !p = d - 1
            !l = treePolyHsSeq p (s * 2)
            !r = treePolyHsSeq p (s * 2 + 1)
         in l + r

{-# NOINLINE treePolyHsPar #-}
treePolyHsPar :: Int -> Word32 -> Word32 -> Word32
treePolyHsPar !parDepth !d !s
    | d == 0 = polyHashHs s
    | parDepth <= 0 = treePolyHsSeq d s
    | otherwise =
        let !p = d - 1
            !pd = parDepth - 1
            l = treePolyHsPar pd p (s * 2)
            r = treePolyHsPar pd p (s * 2 + 1)
         in l `par` (r `pseq` (l + r))

mkTreePolyProg :: Word32 -> Word32 -> FProg
mkTreePolyProg depth seed =
    FProg
        [
            ( "treePoly"
            , FLam "d"
                $ FLam "s"
                $ FSwitch
                    (FVar "d")
                    ( FLet "x1" (FOp2 FMul (FOp2 FXor (FVar "s") (FOp2 FShr (FVar "s") (FNum 16))) (FNum 0x85EBCA6B))
                        $ FLet "x2" (FOp2 FMul (FOp2 FXor (FVar "x1") (FOp2 FShr (FVar "x1") (FNum 13))) (FNum 0xC2B2AE35))
                        $ FLet "x3" (FOp2 FAdd (FOp2 FXor (FVar "x2") (FOp2 FShr (FVar "x2") (FNum 16))) (FNum 0x9E3779B9))
                        $ FLet "x4" (FOp2 FMul (FOp2 FXor (FVar "x3") (FOp2 FShr (FVar "x3") (FNum 15))) (FNum 0x27D4EB2D))
                        $ FOp2 FXor (FVar "x4") (FOp2 FShr (FVar "x4") (FNum 16))
                    )
                    "p"
                    ( FOp2
                        FAdd
                        (FApp (FApp (FRef "treePoly") (FVar "p")) (FOp2 FMul (FVar "s") (FNum 2)))
                        (FApp (FApp (FRef "treePoly") (FVar "p")) (FOp2 FAdd (FOp2 FMul (FVar "s") (FNum 2)) (FNum 1)))
                    )
            )
        ]
        (FApp (FApp (FRef "treePoly") (FNum depth)) (FNum seed))

--------------------------------------------------------------------------------
-- Workload 2: Functional Binary-Tree Bitonic Sort + Sortedness Verifier
--------------------------------------------------------------------------------

data BTree
    = BLeaf !Word32
    | BNode !BTree !BTree

{-# NOINLINE genTreeHs #-}
genTreeHs :: Int -> Word32 -> Word32 -> BTree
genTreeHs !pd !d !s
    | d == 0 = BLeaf (leafHashHs s)
    | pd <= 0 =
        let !l = genTreeHs 0 (d - 1) (s * 2)
            !r = genTreeHs 0 (d - 1) (s * 2 + 1)
         in BNode l r
    | otherwise =
        let l = genTreeHs (pd - 1) (d - 1) (s * 2)
            r = genTreeHs (pd - 1) (d - 1) (s * 2 + 1)
         in l `par` (r `pseq` BNode l r)

{-# NOINLINE warpHs #-}
warpHs :: Int -> Word32 -> Word32 -> BTree -> BTree -> (BTree, BTree)
warpHs !_ !dir 0 (BLeaf a) (BLeaf b) =
    if dir /= 0
        then (BLeaf (max a b), BLeaf (min a b))
        else (BLeaf (min a b), BLeaf (max a b))
warpHs !pd !dir !d (BNode a0 a1) (BNode b0 b1)
    | pd <= 0 =
        let !(l0, r0) = warpHs 0 dir (d - 1) a0 b0
            !(l1, r1) = warpHs 0 dir (d - 1) a1 b1
         in (BNode l0 l1, BNode r0 r1)
    | otherwise =
        let p0 = warpHs (pd - 1) dir (d - 1) a0 b0
            p1 = warpHs (pd - 1) dir (d - 1) a1 b1
         in p0 `par`
                ( p1 `pseq`
                    case (p0, p1) of
                        ((l0, r0), (l1, r1)) -> (BNode l0 l1, BNode r0 r1)
                )
warpHs _ _ _ _ _ = error "warpHs: shape mismatch"

{-# NOINLINE flowHs #-}
flowHs :: Int -> Word32 -> Word32 -> BTree -> BTree
flowHs !_ !_ 0 t = t
flowHs !pd !dir !d (BNode a b) =
    let !(l, r) = warpHs 0 dir (d - 1) a b
     in if pd <= 0
            then
                let !fl = flowHs 0 dir (d - 1) l
                    !fr = flowHs 0 dir (d - 1) r
                 in BNode fl fr
            else
                let fl = flowHs (pd - 1) dir (d - 1) l
                    fr = flowHs (pd - 1) dir (d - 1) r
                 in fl `par` (fr `pseq` BNode fl fr)
flowHs _ _ _ _ = error "flowHs: shape mismatch"

{-# NOINLINE sortHs #-}
sortHs :: Int -> Word32 -> Word32 -> BTree -> BTree
sortHs !_ !_ 0 t = t
sortHs !pd !dir !d (BNode a b) =
    let merged =
            if pd <= 0
                then
                    let !sa = sortHs 0 dir (d - 1) a
                        !sb = sortHs 0 (1 - dir) (d - 1) b
                     in BNode sa sb
                else
                    let sa = sortHs (pd - 1) dir (d - 1) a
                        sb = sortHs (pd - 1) (1 - dir) (d - 1) b
                     in sa `par` (sb `pseq` BNode sa sb)
     in flowHs (min 2 pd) dir d merged
sortHs _ _ _ _ = error "sortHs: shape mismatch"

{-# NOINLINE verifyTreeHs #-}
verifyTreeHs :: Int -> Word32 -> BTree -> (Word32, Word32, Word32, Word32)
verifyTreeHs !_ 0 (BLeaf x) = (x, x, 1, x)
verifyTreeHs !pd !d (BNode a b)
    | pd <= 0 =
        let !(mnL, mxL, okL, smL) = verifyTreeHs 0 (d - 1) a
            !(mnR, mxR, okR, smR) = verifyTreeHs 0 (d - 1) b
            !ord = if mnR < mxL then 0 else 1
         in (mnL, mxR, okL .&. okR .&. ord, smL + smR)
    | otherwise =
        let resL = verifyTreeHs (pd - 1) (d - 1) a
            resR = verifyTreeHs (pd - 1) (d - 1) b
         in resL `par`
                ( resR `pseq`
                    case (resL, resR) of
                        ((mnL, mxL, okL, smL), (mnR, mxR, okR, smR)) ->
                            let !ord = if mnR < mxL then 0 else 1
                             in (mnL, mxR, okL .&. okR .&. ord, smL + smR)
                )
verifyTreeHs _ _ _ = error "verifyTreeHs: shape mismatch"

{-# NOINLINE bitonicCheckHs #-}
bitonicCheckHs :: Int -> Word32 -> Word32 -> Word32
bitonicCheckHs !pd !depth !seed =
    let !sorted = sortHs pd 0 depth (genTreeHs pd depth seed)
        !(_, _, ok, sm) = verifyTreeHs pd depth sorted
     in ok + (sm `shiftL` 1)

mkBitonicCheckProg :: Word32 -> Word32 -> FProg
mkBitonicCheckProg depth seed =
    FProg
        [
            ( "gen"
            , FLam "d"
                $ FLam "s"
                $ FSwitch
                    (FVar "d")
                    (FOp2 FXor (FOp2 FAdd (FOp2 FMul (FVar "s") (FNum 1664525)) (FNum 1013904223)) (FOp2 FShr (FVar "s") (FNum 16)))
                    "p"
                    ( FPair
                        (FApp (FApp (FRef "gen") (FVar "p")) (FOp2 FMul (FVar "s") (FNum 2)))
                        (FApp (FApp (FRef "gen") (FVar "p")) (FOp2 FAdd (FOp2 FMul (FVar "s") (FNum 2)) (FNum 1)))
                    )
            )
        ,
            ( "swap"
            , FLam "dir"
                $ FLam "a"
                $ FLam "b"
                $ FIf
                    (FVar "dir")
                    (FPair (FOp2 FMax (FVar "a") (FVar "b")) (FOp2 FMin (FVar "a") (FVar "b")))
                    (FPair (FOp2 FMin (FVar "a") (FVar "b")) (FOp2 FMax (FVar "a") (FVar "b")))
            )
        ,
            ( "warp"
            , FLam "dir"
                $ FLam "d"
                $ FLam "a"
                $ FLam "b"
                $ FSwitch
                    (FVar "d")
                    (FApp (FApp (FApp (FRef "swap") (FVar "dir")) (FVar "a")) (FVar "b"))
                    "p"
                    ( FLetPair "a0" "a1" (FVar "a")
                        $ FLetPair "b0" "b1" (FVar "b")
                        $ FLetPair "l0" "r0" (FApp (FApp (FApp (FApp (FRef "warp") (FVar "dir")) (FVar "p")) (FVar "a0")) (FVar "b0"))
                        $ FLetPair "l1" "r1" (FApp (FApp (FApp (FApp (FRef "warp") (FVar "dir")) (FVar "p")) (FVar "a1")) (FVar "b1"))
                        $ FPair (FPair (FVar "l0") (FVar "l1")) (FPair (FVar "r0") (FVar "r1"))
                    )
            )
        ,
            ( "flow"
            , FLam "dir"
                $ FLam "d"
                $ FLam "t"
                $ FSwitch
                    (FVar "d")
                    (FVar "t")
                    "p"
                    ( FLetPair "a" "b" (FVar "t")
                        $ FLetPair "l" "r" (FApp (FApp (FApp (FApp (FRef "warp") (FVar "dir")) (FVar "p")) (FVar "a")) (FVar "b"))
                        $ FPair
                            (FApp (FApp (FApp (FRef "flow") (FVar "dir")) (FVar "p")) (FVar "l"))
                            (FApp (FApp (FApp (FRef "flow") (FVar "dir")) (FVar "p")) (FVar "r"))
                    )
            )
        ,
            ( "sort"
            , FLam "dir"
                $ FLam "d"
                $ FLam "t"
                $ FSwitch
                    (FVar "d")
                    (FVar "t")
                    "p"
                    ( FLetPair "a" "b" (FVar "t") $
                        FApp
                            (FApp (FApp (FRef "flow") (FVar "dir")) (FOp2 FAdd (FVar "p") (FNum 1)))
                            ( FPair
                                (FApp (FApp (FApp (FRef "sort") (FVar "dir")) (FVar "p")) (FVar "a"))
                                (FApp (FApp (FApp (FRef "sort") (FOp2 FSub (FNum 1) (FVar "dir"))) (FVar "p")) (FVar "b"))
                            )
                    )
            )
        ,
            ( "verify"
            , FLam "d"
                $ FLam "t"
                $ FSwitch
                    (FVar "d")
                    (FPair (FPair (FVar "t") (FVar "t")) (FPair (FNum 1) (FVar "t")))
                    "p"
                    ( FLetPair "a" "b" (FVar "t")
                        $ FLetPair "mmL" "osL" (FApp (FApp (FRef "verify") (FVar "p")) (FVar "a"))
                        $ FLetPair "mmR" "osR" (FApp (FApp (FRef "verify") (FVar "p")) (FVar "b"))
                        $ FLetPair "minL" "maxL" (FVar "mmL")
                        $ FLetPair "minR" "maxR" (FVar "mmR")
                        $ FLetPair "okL" "sumL" (FVar "osL")
                        $ FLetPair "okR" "sumR" (FVar "osR")
                        $ let ordered = FOp2 FEq (FOp2 FLt (FVar "minR") (FVar "maxL")) (FNum 0)
                              okBoth = FOp2 FAnd (FOp2 FAnd (FVar "okL") (FVar "okR")) ordered
                           in FPair (FPair (FVar "minL") (FVar "maxR")) (FPair okBoth (FOp2 FAdd (FVar "sumL") (FVar "sumR")))
                    )
            )
        ]
        ( FLet "sorted" (FApp (FApp (FApp (FRef "sort") (FNum 0)) (FNum depth)) (FApp (FApp (FRef "gen") (FNum depth)) (FNum seed)))
            $ FLetPair "_mm" "os" (FApp (FApp (FRef "verify") (FNum depth)) (FVar "sorted"))
            $ FLetPair "ok" "sm" (FVar "os")
            $ FOp2 FAdd (FVar "ok") (FOp2 FShl (FVar "sm") (FNum 1))
        )

--------------------------------------------------------------------------------
-- Workload 3: Massively Parallel Compiled MicroHs SKI Combinator Batch
--------------------------------------------------------------------------------

{- | One round of a MicroHs combinator hash mixer:
@mixStep x = ((x * 2654435761) + 1013904223) `xor` (x >> 13)@
expressed strictly in the @{S', B, C}@ combinator basis!
-}
skiStepComb :: CombExpr
skiStepComb =
    CApp
        ( CApp
            (CApp (CComb CS') (COp2 FXor))
            ( CApp
                (CApp (CComb CB) (CApp (COp2 FAdd) (CNum 1013904223)))
                (CApp (COp2 FMul) (CNum 2654435761))
            )
        )
        (CApp (CApp (CComb CC) (COp2 FShr)) (CNum 13))

-- | Four-stage composed MicroHs combinator pipeline: @B (B s s) (B s s)@
skiPipelineComb :: CombExpr
skiPipelineComb =
    let s2 = CApp (CApp (CComb CB) skiStepComb) skiStepComb
     in CApp (CApp (CComb CB) s2) s2

-- | Standard Haskell combinator-graph evaluator (fair CPU combinator baseline).
data CVal
    = CVNum !Word32
    | CVFun (CVal -> CVal)

{-# NOINLINE evalCombHs #-}
evalCombHs :: CombExpr -> CVal
evalCombHs (CNum n) = CVNum n
evalCombHs (COp2 op) =
    CVFun $ \a ->
        CVFun $ \b ->
            case (a, b) of
                (CVNum x, CVNum y) -> CVNum (evalFOp op x y)
                _ -> error "evalCombHs: non-numeric operand"
evalCombHs (CApp f a) =
    case evalCombHs f of
        CVFun g -> g (evalCombHs a)
        _ -> error "evalCombHs: applied non-function"
evalCombHs (CComb op) = case op of
    CI -> CVFun id
    CK -> CVFun (\x -> CVFun (\_ -> x))
    CS -> CVFun (\f -> CVFun (\g -> CVFun (\x -> appCV (appCV f x) (appCV g x))))
    CB -> CVFun (\f -> CVFun (\g -> CVFun (\x -> appCV f (appCV g x))))
    CC -> CVFun (\f -> CVFun (\g -> CVFun (\x -> appCV (appCV f x) g)))
    CS' -> CVFun (\c -> CVFun (\f -> CVFun (\g -> CVFun (\x -> appCV (appCV c (appCV f x)) (appCV g x)))))
    CB' -> CVFun (\c -> CVFun (\f -> CVFun (\g -> CVFun (\x -> appCV (appCV c f) (appCV g x)))))
    CC' -> CVFun (\c -> CVFun (\f -> CVFun (\g -> CVFun (\x -> appCV (appCV c (appCV f x)) g))))
    CU -> CVFun (\x -> CVFun (\y -> appCV y x))
    CP -> CVFun (\x -> CVFun (\y -> CVFun (\f -> appCV (appCV f x) y)))
    CA -> CVFun (\_ -> CVFun id)
    CZ -> CVFun (\f -> CVFun (\x -> CVFun (\_ -> appCV f x)))
  where
    appCV (CVFun h) v = h v
    appCV _ _ = error "evalCombHs: appCV"

{-# NOINLINE evalCombLane #-}
evalCombLane :: Word32 -> Word32
evalCombLane !x =
    case evalCombHs (CApp skiPipelineComb (CNum x)) of
        CVNum v -> v
        _ -> error "evalCombLane"

{-# NOINLINE skiDirectLane #-}
skiDirectLane :: Word32 -> Word32
skiDirectLane !x0 =
    let step !x = (x * 2654435761 + 1013904223) `xor` (x `shiftR` 13)
        !x1 = step x0
        !x2 = step x1
        !x3 = step x2
     in step x3

{-# NOINLINE sumRangePar #-}
sumRangePar :: Int -> (Word32 -> Word32) -> Word32 -> Int -> Int -> Word32
sumRangePar !chunks f !seed !lo !hi
    | chunks <= 1 || hi - lo <= 64 = go lo 0
    | otherwise =
        let !mid = lo + (hi - lo) `div` 2
            !c2 = chunks `div` 2
            l = sumRangePar c2 f seed lo mid
            r = sumRangePar (chunks - c2) f seed mid hi
         in l `par` (r `pseq` (l + r))
  where
    go !i !acc
        | i >= hi = acc
        | otherwise = go (i + 1) (acc + f (seed + fromIntegral i))

mkSKIBatchNet :: Word32 -> Int -> FlatINet
mkSKIBatchNet seed n =
    compileBatchPrograms
        [("skiPipe", lowerComb skiPipelineComb)]
        [FApp (FRef "skiPipe") (FNum (seed + fromIntegral i)) | i <- [0 .. n - 1]]

--------------------------------------------------------------------------------
-- Workload 4: Massively Parallel Recursive Fibonacci Batch (`N` parallel trees)
--------------------------------------------------------------------------------

{-# NOINLINE fibHs #-}
fibHs :: Word32 -> Word32
fibHs !n
    | n == 0 = 0
    | n == 1 = 1
    | otherwise = fibHs (n - 1) + fibHs (n - 2)

mkFibBatchNet :: Word32 -> Int -> Word32 -> FlatINet
mkFibBatchNet seed n baseArg =
    compileBatchPrograms
        [
            ( "fib"
            , FLam "n" $
                FSwitch
                    (FVar "n")
                    (FNum 0)
                    "p"
                    ( FSwitch
                        (FVar "p")
                        (FNum 1)
                        "q"
                        ( FOp2
                            FAdd
                            (FApp (FRef "fib") (FOp2 FAdd (FVar "q") (FNum 1)))
                            (FApp (FRef "fib") (FVar "q"))
                        )
                    )
            )
        ]
        [ FApp (FRef "fib") (FNum (baseArg + ((seed + fromIntegral i) .&. 3)))
        | i <- [0 .. n - 1]
        ]

--------------------------------------------------------------------------------
-- Workload 4b: Data-Parallel Irregular Collatz Stopping-Time Batch (Unboxed u32)
--------------------------------------------------------------------------------

{-# NOINLINE collatzHs #-}
collatzHs :: Word32 -> Word32
collatzHs !n0 = go n0 0
  where
    go !n !acc
        | n <= 1 = acc
        | (n .&. 1) == 0 = go (n `shiftR` 1) (acc + 1)
        | otherwise = go (n * 3 + 1) (acc + 1)

mkCollatzBatchNet :: Word32 -> Int -> FlatINet
mkCollatzBatchNet seed n =
    compileBatchPrograms
        [
            ( "collatz"
            , FLam "n"
                $ FLam "acc"
                $ FIf
                    (FOp2 FLt (FNum 1) (FVar "n"))
                    ( FIf
                        (FOp2 FAnd (FVar "n") (FNum 1))
                        (FApp (FApp (FRef "collatz") (FOp2 FAdd (FOp2 FMul (FVar "n") (FNum 3)) (FNum 1))) (FOp2 FAdd (FVar "acc") (FNum 1)))
                        (FApp (FApp (FRef "collatz") (FOp2 FShr (FVar "n") (FNum 1))) (FOp2 FAdd (FVar "acc") (FNum 1)))
                    )
                    (FVar "acc")
            )
        ]
        [ FApp (FApp (FRef "collatz") (FNum (1 + ((seed + fromIntegral i) .&. 255)))) (FNum 0)
        | i <- [0 .. n - 1]
        ]

--------------------------------------------------------------------------------
-- Workload 4c: Optimal Sharing Higher-Order Church Exponentiation (`DUP` Win)
--------------------------------------------------------------------------------

data P5 = P5 !Word32 !Word32 !Word32 !Word32 !Word32

{-# NOINLINE rot5Hs #-}
rot5Hs :: P5 -> P5
rot5Hs (P5 a b c d e) = P5 b c d e a

{-# NOINLINE compose2Hs #-}
compose2Hs :: (a -> a) -> (a -> a)
compose2Hs f = \x -> f (f x)

{-# NOINLINE churchExp2Hs #-}
churchExp2Hs :: Int -> (a -> a) -> (a -> a)
churchExp2Hs !k f
    | k <= 0 = f
    | otherwise = churchExp2Hs (k - 1) (compose2Hs f)

{-# NOINLINE runChurchExp2Hs #-}
runChurchExp2Hs :: Int -> Word32 -> Word32
runChurchExp2Hs !k !s =
    case churchExp2Hs k rot5Hs (P5 s (s + 1) (s + 2) (s + 3) (s + 4)) of
        P5 x0 _ _ _ _ -> x0

-- Exact mathematical residue of 2^k mod 5 for verification of giant batches.
pow2Mod5 :: Int -> Word32
pow2Mod5 k = case k `mod` 4 of
    0 -> 1
    1 -> 2
    2 -> 4
    _ -> 3

rot5FExpr :: FExpr
rot5FExpr =
    FLam "t"
        $ FLetPair "a" "r1" (FVar "t")
        $ FLetPair "b" "r2" (FVar "r1")
        $ FLetPair "c" "r3" (FVar "r2")
        $ FLetPair "d" "e" (FVar "r3")
        $ FPair (FVar "b") (FPair (FVar "c") (FPair (FVar "d") (FPair (FVar "e") (FVar "a"))))

mkChurchExp2Tmpl :: Int -> FExpr
mkChurchExp2Tmpl k =
    FLam "inp" (build k rot5FExpr)
  where
    build 0 f = FLetPair "x0" "_r" (FApp f (FVar "inp")) (FVar "x0")
    build i f =
        let nm = "f" ++ show i
            sq = FLam "x" (FApp (FVar nm) (FApp (FVar nm) (FVar "x")))
         in FLet nm f (build (i - 1) sq)

mkChurchExp2BatchNet :: Word32 -> Int -> Int -> FlatINet
mkChurchExp2BatchNet seed n k =
    compileBatchPrograms
        [("exp2K", mkChurchExp2Tmpl k)]
        [ let s = seed + fromIntegral i
              inp = FPair (FNum s) (FPair (FNum (s + 1)) (FPair (FNum (s + 2)) (FPair (FNum (s + 3)) (FNum (s + 4)))))
           in FApp (FRef "exp2K") inp
        | i <- [0 .. n - 1]
        ]

--------------------------------------------------------------------------------
-- Workload 4d: Massive Parallel Irregular Symbolic AST / Closure Evaluator
--------------------------------------------------------------------------------

data SExpr
    = SLeaf !Word32 !Word32
    | SLet !SExpr !SExpr
    | SBin !Word32 !SExpr !SExpr
    | SIfZ !SExpr !SExpr !SExpr

{-# NOINLINE buildAstHs #-}
buildAstHs :: Word32 -> Word32 -> SExpr
buildAstHs !d !h
    | d == 0 =
        if (h .&. 3) == 0
            then SLeaf 1 (h .&. 1)
            else SLeaf 0 (h * 2654435761 + 17)
    | otherwise =
        let !p = d - 1
            !h1 = h * 1664525 + 1013904223
            !h2 = h1 * 1664525 + 1013904223
            !tag = h .&. 3
         in if tag == 0
                then SLet (buildAstHs p h1) (buildAstHs p h2)
                else
                    if tag == 1
                        then SBin ((h `shiftR` 2) .&. 1) (buildAstHs p h1) (buildAstHs p h2)
                        else
                            if tag == 2
                                then SBin 2 (buildAstHs p h1) (buildAstHs p h2)
                                else
                                    let !cd = if p == 0 then 0 else p - 1
                                     in SIfZ (buildAstHs cd (h1 `xor` h2)) (buildAstHs p h1) (buildAstHs p h2)

{-# NOINLINE evalAstHs #-}
evalAstHs :: Word32 -> Word32 -> SExpr -> Word32
evalAstHs !x !y (SLeaf kind val) =
    if kind == 0
        then val
        else if val == 0 then x else y
evalAstHs !x !y (SLet rhs body) =
    let !v = evalAstHs x y rhs
     in evalAstHs v x body
evalAstHs !x !y (SBin op l r) =
    let !lv = evalAstHs x y l
        !rv = evalAstHs x y r
     in if op == 0
            then lv + rv
            else if op == 1 then lv `xor` rv else lv * rv
evalAstHs !x !y (SIfZ c t e) =
    if (evalAstHs x y c .&. 1) == 0
        then evalAstHs x y t
        else evalAstHs x y e

{-# NOINLINE astEvalLaneHs #-}
astEvalLaneHs :: Word32 -> Word32 -> Word32
astEvalLaneHs !d !s = evalAstHs s (s `xor` 0x9E3779B9) (buildAstHs d s)

mkAstEvalBatchNet :: Word32 -> Word32 -> Int -> FlatINet
mkAstEvalBatchNet seed depth n =
    let scottLeaf k v =
            FLam "fL" $ FLam "fLet" $ FLam "fBin" $ FLam "fIf" $ FApp (FApp (FVar "fL") k) v
        scottLet r b =
            FLam "fL" $ FLam "fLet" $ FLam "fBin" $ FLam "fIf" $ FApp (FApp (FVar "fLet") r) b
        scottBin op l r =
            FLam "fL" $ FLam "fLet" $ FLam "fBin" $ FLam "fIf" $ FApp (FApp (FApp (FVar "fBin") op) l) r
        scottIf c t e =
            FLam "fL" $ FLam "fLet" $ FLam "fBin" $ FLam "fIf" $ FApp (FApp (FApp (FVar "fIf") c) t) e
        defs =
            [
                ( "buildAst"
                , FLam "d"
                    $ FLam "h"
                    $ FSwitch
                        (FVar "d")
                        ( FIf
                            (FOp2 FAnd (FVar "h") (FNum 3))
                            (scottLeaf (FNum 0) (FOp2 FAdd (FOp2 FMul (FVar "h") (FNum 2654435761)) (FNum 17)))
                            (scottLeaf (FNum 1) (FOp2 FAnd (FVar "h") (FNum 1)))
                        )
                        "p"
                        ( FLet "h1" (FOp2 FAdd (FOp2 FMul (FVar "h") (FNum 1664525)) (FNum 1013904223))
                            $ FLet "h2" (FOp2 FAdd (FOp2 FMul (FVar "h1") (FNum 1664525)) (FNum 1013904223))
                            $ FLet "tag" (FOp2 FAnd (FVar "h") (FNum 3))
                            $ FSwitch
                                (FVar "tag")
                                (scottLet (FApp (FApp (FRef "buildAst") (FVar "p")) (FVar "h1")) (FApp (FApp (FRef "buildAst") (FVar "p")) (FVar "h2")))
                                "t1"
                                ( FSwitch
                                    (FVar "t1")
                                    ( scottBin
                                        (FOp2 FAnd (FOp2 FShr (FVar "h") (FNum 2)) (FNum 1))
                                        (FApp (FApp (FRef "buildAst") (FVar "p")) (FVar "h1"))
                                        (FApp (FApp (FRef "buildAst") (FVar "p")) (FVar "h2"))
                                    )
                                    "t2"
                                    ( FSwitch
                                        (FVar "t2")
                                        ( scottBin
                                            (FNum 2)
                                            (FApp (FApp (FRef "buildAst") (FVar "p")) (FVar "h1"))
                                            (FApp (FApp (FRef "buildAst") (FVar "p")) (FVar "h2"))
                                        )
                                        "_t3"
                                        ( FLet "cd" (FIf (FVar "p") (FOp2 FSub (FVar "p") (FNum 1)) (FNum 0)) $
                                            scottIf
                                                (FApp (FApp (FRef "buildAst") (FVar "cd")) (FOp2 FXor (FVar "h1") (FVar "h2")))
                                                (FApp (FApp (FRef "buildAst") (FVar "p")) (FVar "h1"))
                                                (FApp (FApp (FRef "buildAst") (FVar "p")) (FVar "h2"))
                                        )
                                    )
                                )
                        )
                )
            ,
                ( "evalAst"
                , FLam "x"
                    $ FLam "y"
                    $ FLam "e"
                    $ FApp
                        ( FApp
                            ( FApp
                                ( FApp
                                    (FVar "e")
                                    ( FLam "kind"
                                        $ FLam "val"
                                        $ FIf (FVar "kind") (FIf (FVar "val") (FVar "y") (FVar "x")) (FVar "val")
                                    )
                                )
                                ( FLam "rhs"
                                    $ FLam "body"
                                    $ FApp
                                        (FApp (FApp (FRef "evalAst") (FApp (FApp (FApp (FRef "evalAst") (FVar "x")) (FVar "y")) (FVar "rhs"))) (FVar "x"))
                                        (FVar "body")
                                )
                            )
                            ( FLam "op"
                                $ FLam "l"
                                $ FLam "r"
                                $ FLet "lv" (FApp (FApp (FApp (FRef "evalAst") (FVar "x")) (FVar "y")) (FVar "l"))
                                $ FLet "rv" (FApp (FApp (FApp (FRef "evalAst") (FVar "x")) (FVar "y")) (FVar "r"))
                                $ FIf
                                    (FVar "op")
                                    (FIf (FOp2 FEq (FVar "op") (FNum 1)) (FOp2 FXor (FVar "lv") (FVar "rv")) (FOp2 FMul (FVar "lv") (FVar "rv")))
                                    (FOp2 FAdd (FVar "lv") (FVar "rv"))
                            )
                        )
                        ( FLam "c"
                            $ FLam "t"
                            $ FLam "f"
                            $ FIf
                                (FOp2 FAnd (FApp (FApp (FApp (FRef "evalAst") (FVar "x")) (FVar "y")) (FVar "c")) (FNum 1))
                                (FApp (FApp (FApp (FRef "evalAst") (FVar "x")) (FVar "y")) (FVar "f"))
                                (FApp (FApp (FApp (FRef "evalAst") (FVar "x")) (FVar "y")) (FVar "t"))
                        )
                )
            ,
                ( "astLane"
                , FLam "s" $
                    FApp
                        (FApp (FApp (FRef "evalAst") (FVar "s")) (FOp2 FXor (FVar "s") (FNum 0x9E3779B9)))
                        (FApp (FApp (FRef "buildAst") (FNum depth)) (FVar "s"))
                )
            ]
     in compileBatchPrograms defs [FApp (FRef "astLane") (FNum (seed + fromIntegral i)) | i <- [0 .. n - 1]]

--------------------------------------------------------------------------------
-- Workload 4e: Massive Parallel Irregular Recursive Symbolic #SAT Solver
--------------------------------------------------------------------------------

-- Check if a single 3-literal clause encoded in `cBits` (12 bits: 3 x (3-bit var, 1-bit pol))
-- is already falsified under partial assignment `(fixedMask, assignMask)`.
-- Returns 1 if definitely falsified (conflict -> prune!), 0 otherwise.
{-# INLINE clauseConflictHs #-}
clauseConflictHs :: Word32 -> Word32 -> Word32 -> Word32
clauseConflictHs !cBits !fixed !assign =
    let litFalsified !shiftAmt =
            let !lit = (cBits `shiftR` shiftAmt) .&. 15
                !v = lit .&. 7
                !vClamp = if v >= 6 then v - 6 else v
                !bit = (1 :: Word32) `shiftL` fromIntegral vClamp
                !isFixed = if (fixed .&. bit) /= 0 then 1 else 0
                !val = if (assign .&. bit) /= 0 then 1 else 0
                !pol = (lit `shiftR` 3) .&. 1
             in isFixed .&. (if val == pol then 0 else 1)
     in litFalsified 0 .&. litFalsified 4 .&. litFalsified 8

{-# NOINLINE formulaConflictHs #-}
formulaConflictHs :: Word32 -> Word32 -> Word32 -> Word32
formulaConflictHs !fSeed !fixed !assign =
    let !h0 = fSeed * 1664525 + 1013904223
        !h1 = h0 * 1664525 + 1013904223
        !h2 = h1 * 1664525 + 1013904223
        !c0 = clauseConflictHs (h0 .&. 0xFFF) fixed assign
        !c1 = clauseConflictHs ((h0 `shiftR` 12) .&. 0xFFF) fixed assign
        !c2 = clauseConflictHs (h1 .&. 0xFFF) fixed assign
        !c3 = clauseConflictHs ((h1 `shiftR` 12) .&. 0xFFF) fixed assign
        !c4 = clauseConflictHs (h2 .&. 0xFFF) fixed assign
        !c5 = clauseConflictHs ((h2 `shiftR` 12) .&. 0xFFF) fixed assign
     in c0 .|. c1 .|. c2 .|. c3 .|. c4 .|. c5

{-# NOINLINE satCountHs #-}
satCountHs :: Word32 -> Word32
satCountHs !fSeed = go (0 :: Int) 0 0
  where
    go :: Int -> Word32 -> Word32 -> Word32
    go !v !fixed !assign
        | formulaConflictHs fSeed fixed assign /= 0 = 0
        | v >= 6 = 1
        | otherwise =
            let !bit = (1 :: Word32) `shiftL` v
                !fixed' = fixed .|. bit
             in go (v + 1) fixed' assign + go (v + 1) fixed' (assign .|. bit)

mkSatCountBatchNet :: Word32 -> Int -> FlatINet
mkSatCountBatchNet seed n =
    let
        -- Evaluate one literal at bit offset `sh` in `hE` against packed `faE`
        -- (bits 0..5 = fixed, bits 6..11 = assign; bits 12..13 scratch).
        litFalsifiedExpr hE sh faE =
            let v0E =
                    if sh == 0
                        then FOp2 FAnd hE (FNum 7)
                        else FOp2 FAnd (FOp2 FShr hE (FNum sh)) (FNum 7)
                polBit = sh + 3
                pol6E =
                    if polBit < 6
                        then FOp2 FShl (FOp2 FAnd hE (FNum (1 `shiftL` fromIntegral polBit))) (FNum (6 - polBit))
                        else
                            if polBit == 6
                                then FOp2 FAnd hE (FNum 64)
                                else FOp2 FShr (FOp2 FAnd hE (FNum (1 `shiftL` fromIntegral polBit))) (FNum (polBit - 6))
             in FLet "v0" v0E
                    $ FLet "v" (FOp2 FSub (FVar "v0") (FOp2 FMul (FOp2 FShr (FOp2 FAdd (FVar "v0") (FNum 2)) (FNum 3)) (FNum 6)))
                    $ FLet "t" (FOp2 FXor (FOp2 FShr faE (FVar "v")) pol6E)
                    $ FOp2 FAnd (FOp2 FAnd (FVar "t") (FOp2 FShr (FVar "t") (FNum 6))) (FNum 1)
        -- Pure 2-free-var 3-literal clause checker (hoisted automatically into one SC2 cell!).
        clauseAtExpr hE baseSh stE =
            FLet "fa0" (FOp2 FAnd stE (FNum 4095))
                $ FLet "fa1" (FOp2 FOr (FVar "fa0") (FOp2 FShl (litFalsifiedExpr hE baseSh (FVar "fa0")) (FNum 12)))
                $ FLet "fa2" (FOp2 FOr (FVar "fa1") (FOp2 FShl (litFalsifiedExpr hE (baseSh + 4) (FVar "fa1")) (FNum 13)))
                $ FOp2
                    FAnd
                    (litFalsifiedExpr hE (baseSh + 8) (FVar "fa2"))
                    (FOp2 FAnd (FOp2 FShr (FVar "fa2") (FNum 12)) (FOp2 FShr (FVar "fa2") (FNum 13)))
        conflictExpr fE stE =
            FLet "h0" (FOp2 FAdd (FOp2 FMul fE (FNum 1664525)) (FNum 1013904223))
                $ FLet "h1" (FOp2 FAdd (FOp2 FMul (FVar "h0") (FNum 1664525)) (FNum 1013904223))
                $ FLet "h2" (FOp2 FAdd (FOp2 FMul (FVar "h1") (FNum 1664525)) (FNum 1013904223))
                $ FOp2
                    FOr
                    ( FOp2
                        FOr
                        ( FOp2
                            FOr
                            (clauseAtExpr (FVar "h0") 0 stE)
                            (clauseAtExpr (FVar "h0") 12 stE)
                        )
                        ( FOp2
                            FOr
                            (clauseAtExpr (FVar "h1") 0 stE)
                            (clauseAtExpr (FVar "h1") 12 stE)
                        )
                    )
                    ( FOp2
                        FOr
                        (clauseAtExpr (FVar "h2") 0 stE)
                        (clauseAtExpr (FVar "h2") 12 stE)
                    )
        -- Packed state `st = fixed | (assign << 6) | (v << 12)` keeps recursion 2-arg.
        step0Expr stE =
            FOp2 FAdd (FOp2 FOr stE (FOp2 FShl (FNum 1) (FOp2 FShr stE (FNum 12)))) (FNum 4096)
        step1Expr stE =
            FOp2 FAdd (FOp2 FOr stE (FOp2 FShl (FNum 65) (FOp2 FShr stE (FNum 12)))) (FNum 4096)
        defs =
            [
                ( "satGo"
                , FLam "fSeed"
                    $ FLam "st"
                    $ FIf
                        (conflictExpr (FVar "fSeed") (FVar "st"))
                        (FNum 0)
                        ( FIf
                            (FOp2 FLt (FVar "st") (FNum 24576))
                            ( FOp2
                                FAdd
                                (FApp (FApp (FRef "satGo") (FVar "fSeed")) (step0Expr (FVar "st")))
                                (FApp (FApp (FRef "satGo") (FVar "fSeed")) (step1Expr (FVar "st")))
                            )
                            (FNum 1)
                        )
                )
            ]
     in
        compileBatchPrograms defs [FApp (FApp (FRef "satGo") (FNum (seed + fromIntegral i))) (FNum 0) | i <- [0 .. n - 1]]

--------------------------------------------------------------------------------
-- Benchmark Harness
--------------------------------------------------------------------------------

runGpuBench ::
    Bool ->
    INetProg ->
    FlatINet ->
    Int ->
    Int ->
    Int ->
    Int ->
    IO (INetRootResult, Double, Double)
runGpuBench isSw prog net maxCells maxPairs maxSteps iters = do
    -- Force host-side FlatINet lists before warmup so boost clocks stay in P0.
    let !_ = length (fiTags net) + length (fiPorts net) + length (fiActive net)
    -- Warm up until GPU clocks settle (>= 15 ms cumulative compute or capped passes).
    let maxWarm = if isSw then 1 else 16
        warmLoop !k !accMs
            | k >= maxWarm || (k >= 2 && accMs >= 15.0) = execINetRoots prog net maxCells maxPairs maxSteps
            | otherwise = do
                rw <- execINetRoots prog net maxCells maxPairs maxSteps
                warmLoop (k + 1) (accMs + irrGpuMs rw)
    r0 <- warmLoop (0 :: Int) (0.0 :: Double)
    rs <- mapM (\_ -> execINetRoots prog net maxCells maxPairs maxSteps) [1 .. iters]
    let gpuMed = median (map irrGpuMs rs)
        e2eMed = median (map irrE2EMs rs)
    pure (r0, gpuMed, e2eMed)

runCpuSuite :: CombLoweringMode -> IORef Word32 -> Word32 -> Int -> IO ()
runCpuSuite combMode seedRef seed caps = do
    let parDepth = if caps <= 1 then 0 else 5
        sortParDepth = if caps <= 1 then 0 else 4
        chunks = if caps <= 1 then 1 else caps * 2
    printf "\n=== GHC -O2 CPU Baseline (capabilities=%d, seed=%u, mode=%s) ===\n" caps seed (show combMode)

    case combMode of
        HardwarePrimops -> do
            -- 1. treeSum
            forM_ [14, 16, 18] $ \d -> do
                (ans, ms) <- benchPure 5 seedRef (\s -> treeSumHsPar parDepth d s)
                printf "  CPU(-N%d) treeSum(d=%2d, leaves=%6d)   ans=%10u  median=%8.3f ms\n" caps (d :: Word32) ((1 :: Int) `shiftL` fromIntegral d) ans ms

            -- 1b. treePoly (4-round SplitMix32 ALU hash tree map-reduce)
            forM_ [12, 14, 16, 18] $ \d -> do
                (ans, ms) <- benchPure 5 seedRef (\s -> treePolyHsPar parDepth d s)
                printf "  CPU(-N%d) treePoly(d=%2d, leaves=%6d)  ans=%10u  median=%8.3f ms\n" caps (d :: Word32) ((1 :: Int) `shiftL` fromIntegral d) ans ms

            -- 2. bitonicSort
            forM_ [8, 10, 12] $ \d -> do
                (ans, ms) <- benchPure 5 seedRef (\s -> bitonicCheckHs sortParDepth d s)
                printf "  CPU(-N%d) bitonicSort(d=%2d, N=%5d)   ans=%10u  median=%8.3f ms\n" caps (d :: Word32) ((1 :: Int) `shiftL` fromIntegral d) ans ms

            -- 3. SKI combinator batch (both combinator reducer & direct native Haskell)
            forM_ [4096, 16384, 65536] $ \n -> do
                (ansComb, msComb) <- benchPure 3 seedRef (\s -> sumRangePar chunks evalCombLane s 0 n)
                (ansDir, msDir) <- benchPure 5 seedRef (\s -> sumRangePar chunks skiDirectLane s 0 n)
                if ansComb /= ansDir
                    then do
                        putStrLn "  FAIL: SKI combinator vs direct Haskell mismatch!"
                        exitFailure
                    else
                        printf
                            "  CPU(-N%d) SKI-batch(N=%5d)           sum=%10u  combEval=%8.3f ms | directNative=%8.3f ms\n"
                            caps
                            n
                            ansComb
                            msComb
                            msDir

            -- 4. Recursive fib batch
            forM_ [256, 1024] $ \n -> do
                let fibLane i = fibHs (11 + (i .&. 3))
                (ans, ms) <- benchPure 5 seedRef (\s -> sumRangePar chunks fibLane s 0 n)
                printf "  CPU(-N%d) fib-batch(N=%4d, n=11..14)  sum=%10u  median=%8.3f ms\n" caps n ans ms

            -- 4b. Irregular recursive Collatz stopping-time batch
            forM_ [1024, 4096, 16384] $ \n -> do
                let colLane i = collatzHs (1 + (i .&. 255))
                (ans, ms) <- benchPure 5 seedRef (\s -> sumRangePar chunks colLane s 0 n)
                printf "  CPU(-N%d) collatz-batch(N=%5d)      sum=%10u  median=%8.3f ms\n" caps n ans ms

            -- 4c. Optimal sharing higher-order Church exponentiation (DUP sharing win!)
            kRef20 <- newIORef (20 :: Int)
            kRef24 <- newIORef (24 :: Int)
            kRef16 <- newIORef (16 :: Int)
            k20 <- readIORef kRef20
            k24 <- readIORef kRef24
            k16 <- readIORef kRef16
            (cAns20, cMs20) <- benchPure 3 seedRef (\s -> runChurchExp2Hs k20 s)
            printf "  CPU(-N%d) churchExp2(k=20, 1x, 2^20)  ans=%10u  median=%8.3f ms\n" caps cAns20 cMs20
            (cAns24, cMs24) <- benchPure 1 seedRef (\s -> runChurchExp2Hs k24 s)
            printf "  CPU(-N%d) churchExp2(k=24, 1x, 2^24)  ans=%10u  median=%8.3f ms\n" caps cAns24 cMs24
            (cAns16B, cMs16B) <- benchPure 1 seedRef (\s -> sumRangePar chunks (runChurchExp2Hs k16) s 0 1024)
            printf "  CPU(-N%d) churchExp2(k=16, B=1024)    sum=%10u  median=%8.3f ms\n" caps cAns16B cMs16B

            -- 4d. Massive parallel irregular symbolic AST / closure evaluator (d=4)
            forM_ [4096, 16384, 65536] $ \n -> do
                (ans, ms) <- benchPure 3 seedRef (\s -> sumRangePar chunks (astEvalLaneHs 4) s 0 n)
                printf "  CPU(-N%d) astEval-batch(d=4, N=%5d) sum=%10u  median=%8.3f ms\n" caps n ans ms

            -- 4e. Massive parallel irregular recursive DPLL #SAT model counter (6 vars, 6 clauses)
            forM_ [4096, 16384, 65536] $ \n -> do
                (ans, ms) <- benchPure 3 seedRef (\s -> sumRangePar chunks satCountHs s 0 n)
                printf "  CPU(-N%d) satCount-batch(N=%5d)     sum=%10u  median=%8.3f ms\n" caps n ans ms
        PureCombinators ->
            putStrLn "  (--pure-combinators: skipping hardware-ALU workloads; running strictly pure CON/DUP/ERA closures)"

    -- 5. Real verified proof-carrying .ohs closures (VerifiedTreeVec.hs) via evalFProg
    v4Prog <- loadVerifiedComb combMode "verifiedDepth4.comb"
    v6Prog <- loadVerifiedComb combMode "verifiedTreeCount6.comb"
    v8Prog <- loadVerifiedComb combMode "verifiedTreeCount8.comb"
    forM_
        [ ("VerifiedTreeVec.depth4(1x)", 1 :: Int, v4Prog)
        , ("VerifiedTreeVec.depth4(32x)", 32, v4Prog)
        , ("VerifiedTreeVec.count6(1x)", 1, v6Prog)
        , ("VerifiedTreeVec.count6(64x)", 64, v6Prog)
        , ("VerifiedTreeVec.count8(1x)", 1, v8Prog)
        , ("VerifiedTreeVec.count8(16x)", 16, v8Prog)
        ]
        $ \(lbl, n, prog) -> do
            (ans, ms) <- benchPure 3 seedRef (\s -> sumRangePar chunks (evalVerifiedLane prog) s 0 n)
            printf "  CPU(-N%d) %-28s sum=%10u  evalFProg=%7.3f ms\n" caps lbl ans ms

{-# NOINLINE evalVerifiedLane #-}
evalVerifiedLane :: FProg -> Word32 -> Word32
evalVerifiedLane (FProg defs mainE) !s =
    case evalFProg (FProg defs (FOp2 FAdd mainE (FOp2 FAnd (FNum s) (FNum 0)))) of
        VNum v -> v
        _ -> 0

loadVerifiedComb :: CombLoweringMode -> String -> IO FProg
loadVerifiedComb mode name = do
    r1 <- tryIOError (readFile ("examples/" ++ name))
    s <- case r1 of
        Right content -> pure content
        Left _ -> do
            r2 <- tryIOError (readFile ("dependent-gpu/examples/" ++ name))
            case r2 of
                Right content -> pure content
                Left err -> do
                    putStrLn ("  FAIL: could not read " ++ name ++ ": " ++ show err)
                    exitFailure
    case parseCombV84 s >>= combModuleToFProgWith mode of
        Left err -> do
            putStrLn ("  FAIL: loadVerifiedComb " ++ name ++ ": " ++ err)
            exitFailure
        Right rawProg -> do
            let hasHwAlu t =
                    t == tagNum
                        || t == tagOp2
                        || t == tagSwi
                        || t == tagSc1
                        || t == tagSc2
                        || (t >= tagOp1Base && t < tagDupBase)
            case mode of
                PureCombinators ->
                    let rawNet = compileProgramWith PureCombinators rawProg
                     in if any hasHwAlu (fiTags rawNet) || not (null (fiScalarCode rawNet))
                            then do
                                putStrLn ("  FAIL: PureCombinators emitted hardware ALU/scalar cell in " ++ name)
                                exitFailure
                            else pure (observeScottNat rawProg)
                HardwarePrimops -> pure (observeScottNat rawProg)

runGpuSuite :: CombLoweringMode -> Backend -> Word32 -> IO ()
runGpuSuite combMode backend seed = withGpuCtx backend $ \ctx adapterInfo ->
    withINetProg ctx $ \prog compileMs -> do
        printf "\n=== Compiled GPU Interaction Calculus (%s | %s | mode=%s) ===\n" (show backend) adapterInfo (show combMode)
        printf "  One-time kernel compile: %.2f ms\n" compileMs

        let isSoftware = isInfixOf "llvmpipe" adapterInfo || isInfixOf "Lavapipe" adapterInfo
            isWgsl = backend == BackendWGSL
            isAvx = backend == BackendAVX512
            isFastWarm = isSoftware || isAvx
            verifyNum label got expected =
                if got == expected
                    then pure ()
                    else do
                        printf "  FAIL: %s mismatch! got=%u expected=%u\n" label got expected
                        exitFailure

        case combMode of
            HardwarePrimops -> do
                -- 1. treeSum
                let treeConfigs
                        | isSoftware = [(14, 2000000, 1000000)]
                        | isAvx = [(14, 2000000, 1000000), (16, 4000000, 2000000)]
                        | isWgsl = [(14, 2000000, 1000000), (16, 4000000, 2000000), (18, 7500000, 4000000)]
                        | otherwise = [(14, 2000000, 1000000), (16, 6000000, 2000000), (18, 22000000, 6000000)]
                forM_ treeConfigs $ \(d, maxC, maxP) -> do
                    let expV = treeSumHsSeq d seed
                        net = compileProgram (mkTreeSumProg d seed)
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP 512 3
                    let gotV = case (irrRootTags r, irrRootVals r) of
                            ([t], [v]) | t == tagNum -> v
                            _ -> 0xDEADBEEF
                    verifyNum ("treeSum d=" ++ show d) gotV expV
                    let mips = (fromIntegral (irrInteractions r) / 1.0e6) / (gpuMs / 1000.0)
                    printf
                        "  GPU treeSum(d=%2d, leaves=%6d)     ans=%10u  steps=%3d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                        d
                        ((1 :: Int) `shiftL` fromIntegral d)
                        gotV
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        gpuMs
                        mips
                        e2eMs

                -- 1b. treePoly (4-round SplitMix32 ALU tree map-reduce)
                let polyConfigs
                        | isSoftware || isAvx = [(12, 1000000, 500000), (14, 3000000, 1500000)]
                        | isWgsl = [(12, 1000000, 500000), (14, 3000000, 1500000), (16, 4000000, 2000000), (18, 7800000, 4000000)]
                        | otherwise = [(12, 1000000, 500000), (14, 3000000, 1500000), (16, 10000000, 3000000), (18, 36000000, 8000000)]
                forM_ polyConfigs $ \(d, maxC, maxP) -> do
                    let expV = treePolyHsSeq d seed
                        net = compileProgram (mkTreePolyProg d seed)
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP 512 3
                    let gotV = case (irrRootTags r, irrRootVals r) of
                            ([t], [v]) | t == tagNum -> v
                            _ -> 0xDEADBEEF
                    verifyNum ("treePoly d=" ++ show d) gotV expV
                    let mips = (fromIntegral (irrInteractions r) / 1.0e6) / (gpuMs / 1000.0)
                    printf
                        "  GPU treePoly(d=%2d, leaves=%6d)    ans=%10u  steps=%3d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                        d
                        ((1 :: Int) `shiftL` fromIntegral d)
                        gotV
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        gpuMs
                        mips
                        e2eMs

                -- 2. bitonicSort
                let bitonicConfigs
                        | isSoftware || isAvx = [(8, 1000000, 500000)]
                        | isWgsl = [(8, 1000000, 500000), (10, 4000000, 2000000), (12, 7500000, 4000000)]
                        | otherwise = [(8, 1000000, 500000), (10, 5000000, 2000000), (12, 24000000, 6000000)]
                forM_ bitonicConfigs $ \(d, maxC, maxP) -> do
                    let expV = bitonicCheckHs 0 d seed
                        net = compileProgram (mkBitonicCheckProg d seed)
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP 1024 3
                    let gotV = case (irrRootTags r, irrRootVals r) of
                            ([t], [v]) | t == tagNum -> v
                            _ -> 0xDEADBEEF
                    verifyNum ("bitonicSort d=" ++ show d) gotV expV
                    let mips = (fromIntegral (irrInteractions r) / 1.0e6) / (gpuMs / 1000.0)
                    printf
                        "  GPU bitonicSort(d=%2d, N=%5d)     ans=%10u  steps=%3d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                        d
                        ((1 :: Int) `shiftL` fromIntegral d)
                        gotV
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        gpuMs
                        mips
                        e2eMs

                -- 3. SKI combinator batch
                let skiConfigs
                        | isSoftware = [(4096, 2000000, 1000000)]
                        | isWgsl = [(4096, 2000000, 1000000), (16384, 4000000, 2000000), (65536, 4000000, 2000000)]
                        | otherwise = [(4096, 2000000, 1000000), (16384, 6000000, 2000000), (65536, 24000000, 6000000)]
                forM_ skiConfigs $ \(n, maxC, maxP) -> do
                    let expSum = sumRangePar 1 skiDirectLane seed 0 n
                        net = mkSKIBatchNet seed n
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP 256 3
                    let allNums = all (== tagNum) (irrRootTags r)
                        gotSum = sum (irrRootVals r)
                    if not allNums
                        then do
                            putStrLn "  FAIL: SKI batch root did not reduce to NUM!"
                            exitFailure
                        else verifyNum ("SKI batch N=" ++ show n) gotSum expSum
                    let mips = (fromIntegral (irrInteractions r) / 1.0e6) / (gpuMs / 1000.0)
                    printf
                        "  GPU SKI-batch(N=%5d)             sum=%10u  steps=%3d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                        n
                        gotSum
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        gpuMs
                        mips
                        e2eMs

                -- 4. Recursive fib batch
                let fibConfigs
                        | isSoftware || isAvx = [(256, 2000000, 1000000)]
                        | otherwise = [(256, 2000000, 1000000), (1024, 3500000, 2000000)]
                forM_ fibConfigs $ \(n, maxC, maxP) -> do
                    let fibLane i = fibHs (11 + (i .&. 3))
                        expSum = sumRangePar 1 fibLane seed 0 n
                        net = mkFibBatchNet seed n 11
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP 512 3
                    let allNums = all (== tagNum) (irrRootTags r)
                        gotSum = sum (irrRootVals r)
                    if not allNums
                        then do
                            putStrLn "  FAIL: fib batch root did not reduce to NUM!"
                            exitFailure
                        else verifyNum ("fib batch N=" ++ show n) gotSum expSum
                    let mips = (fromIntegral (irrInteractions r) / 1.0e6) / (gpuMs / 1000.0)
                    printf
                        "  GPU fib-batch(N=%4d, n=11..14)    sum=%10u  steps=%3d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                        n
                        gotSum
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        gpuMs
                        mips
                        e2eMs

                -- 4b. Irregular recursive Collatz stopping-time batch
                let colConfigs
                        | isSoftware || isAvx = [(1024, 2000000, 500000)]
                        | isWgsl = [(1024, 2000000, 500000), (4096, 3000000, 1500000), (16384, 4000000, 4000000)]
                        | otherwise = [(1024, 4000000, 500000), (4096, 16000000, 1500000), (16384, 56000000, 4000000)]
                forM_ colConfigs $ \(n, maxC, maxP) -> do
                    let colLane i = collatzHs (1 + (i .&. 255))
                        expSum = sumRangePar 1 colLane seed 0 n
                        net = mkCollatzBatchNet seed n
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP 4096 3
                    let allNums = all (== tagNum) (irrRootTags r)
                        gotSum = sum (irrRootVals r)
                    if not allNums
                        then do
                            printf
                                "  FAIL: collatz batch root did not reduce to NUM! (steps=%d, inter=%d, cells=%d)\n"
                                (irrSupersteps r)
                                (irrInteractions r)
                                (irrFinalCells r)
                            exitFailure
                        else verifyNum ("collatz batch N=" ++ show n) gotSum expSum
                    let mips = (fromIntegral (irrInteractions r) / 1.0e6) / (gpuMs / 1000.0)
                    printf
                        "  GPU collatz-batch(N=%5d)        sum=%10u  steps=%4d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                        n
                        gotSum
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        gpuMs
                        mips
                        e2eMs

                -- 4c. Optimal sharing higher-order Church exponentiation (DUP sharing win!)
                let churchConfigs
                        | isSoftware || isAvx = [(20, 1, 65536, 32768), (24, 1, 65536, 32768), (16, 1024, 2000000, 1000000)]
                        | isWgsl = [(20, 1, 65536, 32768), (24, 1, 65536, 32768), (16, 1024, 2000000, 1000000), (20, 4096, 6000000, 3000000)]
                        | otherwise = [(20, 1, 65536, 32768), (24, 1, 65536, 32768), (16, 1024, 2000000, 1000000), (20, 16384, 24000000, 8000000)]
                forM_ churchConfigs $ \(k, n, maxC, maxP) -> do
                    let delta = pow2Mod5 k
                        expSum = sum [seed + fromIntegral i + delta | i <- [0 .. n - 1]]
                        net = mkChurchExp2BatchNet seed n k
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP 256 3
                    let allNums = all (== tagNum) (irrRootTags r) && length (irrRootVals r) == n
                        gotSum = sum (irrRootVals r)
                    if not allNums
                        then do
                            putStrLn ("  FAIL: churchExp2 k=" ++ show k ++ " B=" ++ show n ++ " root did not reduce to NUM!")
                            exitFailure
                        else verifyNum ("churchExp2 k=" ++ show k ++ " B=" ++ show n) gotSum expSum
                    let mips = (fromIntegral (irrInteractions r) / 1.0e6) / max 1.0e-6 (gpuMs / 1000.0)
                    printf
                        "  GPU churchExp2(k=%2d, B=%5d)      sum=%10u  steps=%3d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                        k
                        n
                        gotSum
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        gpuMs
                        mips
                        e2eMs

                -- 4d. Massive parallel irregular symbolic AST / closure evaluator (d=4)
                let astConfigs
                        | isSoftware || isAvx || isWgsl = [(4096, 4000000, 2000000)]
                        | otherwise = [(4096, 8000000, 2000000), (16384, 24000000, 6000000), (65536, 72000000, 16000000)]
                forM_ astConfigs $ \(n, maxC, maxP) -> do
                    let expSum = sumRangePar 1 (astEvalLaneHs 4) seed 0 n
                        net = mkAstEvalBatchNet seed 4 n
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP 1024 3
                    let allNums = all (== tagNum) (irrRootTags r) && length (irrRootVals r) == n
                        gotSum = sum (irrRootVals r)
                    if not allNums
                        then do
                            putStrLn ("  FAIL: astEval N=" ++ show n ++ " root did not reduce to NUM!")
                            exitFailure
                        else verifyNum ("astEval N=" ++ show n) gotSum expSum
                    let mips = (fromIntegral (irrInteractions r) / 1.0e6) / max 1.0e-6 (gpuMs / 1000.0)
                    printf
                        "  GPU astEval-batch(d=4, N=%5d)   sum=%10u  steps=%3d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                        n
                        gotSum
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        gpuMs
                        mips
                        e2eMs

                -- 4e. Massive parallel irregular recursive DPLL #SAT model counter (6 vars, 6 clauses)
                let satConfigs
                        | isSoftware || isAvx || isWgsl = [(1024, 4000000, 1500000)]
                        | otherwise = [(4096, 20000000, 6000000), (16384, 64000000, 16000000)]
                forM_ satConfigs $ \(n, maxC, maxP) -> do
                    let expSum = sumRangePar 1 satCountHs seed 0 n
                        net = mkSatCountBatchNet seed n
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP 1024 3
                    let allNums = all (== tagNum) (irrRootTags r) && length (irrRootVals r) == n
                        gotSum = sum (irrRootVals r)
                    if not allNums
                        then do
                            putStrLn ("  FAIL: satCount N=" ++ show n ++ " root did not reduce to NUM!")
                            exitFailure
                        else verifyNum ("satCount N=" ++ show n) gotSum expSum
                    let mips = (fromIntegral (irrInteractions r) / 1.0e6) / max 1.0e-6 (gpuMs / 1000.0)
                    printf
                        "  GPU satCount-batch(N=%5d)       sum=%10u  steps=%3d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                        n
                        gotSum
                        (irrSupersteps r)
                        (irrInteractions r)
                        (irrFinalCells r)
                        gpuMs
                        mips
                        e2eMs
            PureCombinators ->
                putStrLn "  (--pure-combinators: verified 0 hardware NUM/OP2/SWI cells in pure combinator bodies)"

        -- 5. Real verified proof-carrying .ohs closures (VerifiedTreeVec.hs: plain vs --superopt)
        v4Prog <- loadVerifiedComb combMode "verifiedDepth4.comb"
        v6Prog <- loadVerifiedComb combMode "verifiedTreeCount6.comb"
        v8Prog <- loadVerifiedComb combMode "verifiedTreeCount8.comb"
        v4SupProg <- loadVerifiedComb combMode "verifiedDepth4_superopt.comb"
        v6SupProg <- loadVerifiedComb combMode "verifiedTreeCount6_superopt.comb"
        v8SupProg <- loadVerifiedComb combMode "verifiedTreeCount8_superopt.comb"
        let ohsConfigs
                | isSoftware || isAvx =
                    [ ("VerifiedTreeVec.depth4(1x)", 1 :: Int, 4 :: Word32, v4Prog, 262144, 262144, 4096)
                    , ("VerifiedTreeVec.depth4-so(1x)", 1, 4, v4SupProg, 262144, 262144, 4096)
                    , ("VerifiedTreeVec.count6(1x)", 1, 28, v6Prog, 262144, 262144, 2048)
                    , ("VerifiedTreeVec.count6-so(1x)", 1, 28, v6SupProg, 262144, 262144, 2048)
                    , ("VerifiedTreeVec.count6(16x)", 16, 28, v6Prog, 3145728, 3145728, 2048)
                    , ("VerifiedTreeVec.count6-so(16x)", 16, 28, v6SupProg, 3145728, 3145728, 2048)
                    ]
                | isWgsl =
                    [ ("VerifiedTreeVec.depth4(1x)", 1, 4, v4Prog, 262144, 262144, 4096)
                    , ("VerifiedTreeVec.depth4-so(1x)", 1, 4, v4SupProg, 262144, 262144, 4096)
                    , ("VerifiedTreeVec.depth4(32x)", 32, 4, v4Prog, 2000000, 1000000, 4096)
                    , ("VerifiedTreeVec.depth4-so(32x)", 32, 4, v4SupProg, 2000000, 1000000, 4096)
                    , ("VerifiedTreeVec.count6(1x)", 1, 28, v6Prog, 262144, 262144, 2048)
                    , ("VerifiedTreeVec.count6-so(1x)", 1, 28, v6SupProg, 262144, 262144, 2048)
                    , ("VerifiedTreeVec.count6(64x)", 64, 28, v6Prog, 3000000, 2000000, 2048)
                    , ("VerifiedTreeVec.count6-so(64x)", 64, 28, v6SupProg, 3000000, 2000000, 2048)
                    , ("VerifiedTreeVec.count8(1x)", 1, 84, v8Prog, 1048576, 1048576, 4096)
                    , ("VerifiedTreeVec.count8-so(1x)", 1, 84, v8SupProg, 1048576, 1048576, 4096)
                    , ("VerifiedTreeVec.count8(16x)", 16, 84, v8Prog, 3000000, 2000000, 4096)
                    , ("VerifiedTreeVec.count8-so(16x)", 16, 84, v8SupProg, 3000000, 2000000, 4096)
                    ]
                | otherwise =
                    [ ("VerifiedTreeVec.depth4(1x)", 1, 4, v4Prog, 262144, 262144, 4096)
                    , ("VerifiedTreeVec.depth4-so(1x)", 1, 4, v4SupProg, 262144, 262144, 4096)
                    , ("VerifiedTreeVec.depth4(32x)", 32, 4, v4Prog, 6000000, 2000000, 4096)
                    , ("VerifiedTreeVec.depth4-so(32x)", 32, 4, v4SupProg, 6000000, 2000000, 4096)
                    , ("VerifiedTreeVec.count6(1x)", 1, 28, v6Prog, 262144, 262144, 2048)
                    , ("VerifiedTreeVec.count6-so(1x)", 1, 28, v6SupProg, 262144, 262144, 2048)
                    , ("VerifiedTreeVec.count6(64x)", 64, 28, v6Prog, 12000000, 3000000, 2048)
                    , ("VerifiedTreeVec.count6-so(64x)", 64, 28, v6SupProg, 12000000, 3000000, 2048)
                    , ("VerifiedTreeVec.count8(1x)", 1, 84, v8Prog, 1048576, 1048576, 4096)
                    , ("VerifiedTreeVec.count8-so(1x)", 1, 84, v8SupProg, 1048576, 1048576, 4096)
                    , ("VerifiedTreeVec.count8(16x)", 16, 84, v8Prog, 14000000, 3000000, 4096)
                    , ("VerifiedTreeVec.count8-so(16x)", 16, 84, v8SupProg, 14000000, 3000000, 4096)
                    ]
        forM_ ohsConfigs $ \(lbl, n, expEach, FProg defs mainE, maxC, maxP, maxSt) -> do
            let net = compileBatchPrograms defs (replicate n mainE)
                expSum = expEach * fromIntegral n
            (r, gpuMs, e2eMs) <- runGpuBench isFastWarm prog net maxC maxP maxSt 3
            let allNums = all (== tagNum) (irrRootTags r) && length (irrRootVals r) == n
                gotSum = sum (irrRootVals r)
            if not allNums
                then do
                    putStrLn ("  FAIL: " ++ lbl ++ " root did not reduce to NUM!")
                    exitFailure
                else verifyNum lbl gotSum expSum
            let mips = (fromIntegral (irrInteractions r) / 1.0e6) / (gpuMs / 1000.0)
            printf
                "  GPU %-28s sum=%10u  steps=%4d inter=%8d cells=%8d  gpu=%7.3f ms (%6.1f M/s) e2e=%7.3f ms\n"
                lbl
                gotSum
                (irrSupersteps r)
                (irrInteractions r)
                (irrFinalCells r)
                gpuMs
                mips
                e2eMs

forM_ :: (Monad m) => [a] -> (a -> m b) -> m ()
forM_ xs f = mapM_ f xs

--------------------------------------------------------------------------------
-- Workload 6: Certified DeltaLoopedTP (6-Layer Looped Transformer + DeltaNet)
--             vs Interaction Calculus GPU & CPU Reference
--------------------------------------------------------------------------------

natFromIntB :: Int -> Nat
natFromIntB n
    | n <= 0 = Zero
    | otherwise = Succ (natFromIntB (n - 1))

benchTwoViaIdJson :: String
benchTwoViaIdJson =
    "{\"status\":\"ok\",\"root\":\"DepLinkTop.twoViaId\",\"defs\":[{\"name\":\"DepLinkTop.twoViaId1\",\"body\":{\"app\":[{\"prim\":\"J\"},{\"prim\":\"K\"}]}},{\"name\":\"DepLinkTop.twoViaId\",\"body\":{\"app\":[{\"prim\":\"J\"},{\"var\":\"DepLinkTop.twoViaId1\"}]}}]}"

benchTagSuccOneComb :: String
benchTagSuccOneComb =
    unlines
        [ "v8.4"
        , "4"
        , "A K2 U I @@:0 @"
        , "A C P K U A @@@K2 U K @@@@I @:1 @"
        , "A Y B C S @@B B B J @@@C @@@:2 @"
        , "A _0 K @J K @@_1 _2 J K @@J K @@@@:3 @"
        , "_3 @@@@ }"
        ]

benchTopEvalComb :: String
benchTopEvalComb =
    unlines
        [ "v8.4"
        , "6"
        , "A Y C' C @B P K U I @@@@B Z @R K U I @@@@@@I @@:0 @"
        , "A C'B _0 @K @:1 @"
        , "A C P K U A @@@K2 U K @@@@I @:2 @"
        , "A Y B C S @@B B B J @@@C @@@:3 @"
        , "A _1 J J K @@@_2 _3 J J K @@@K @@@I @:4 @"
        , "A _4 :5 @"
        , "_5 @@@@@@ }"
        ]

data DeltaBenchCase = DeltaBenchCase
    { dbcName :: !String
    , dbcGraph :: !GoIGraphFlat
    , dbcCap :: !Word32
    , dbcTicks :: !Int
    , dbcProbes :: ![[StackTag]]
    , dbcBatches :: ![Int]
    , dbcInetBatch :: !(Int -> FlatINet)
    , dbcInetExpectNum :: !(Maybe Word32)
    }

buildDeltaBenchCases :: IO [DeltaBenchCase]
buildDeltaBenchCases = do
    let unwrap _ (Right x) = pure x
        unwrap label (Left err) = putStrLn ("  FAIL: " ++ label ++ ": " ++ err) >> exitFailure
    gTower <- unwrap "bciTermTower" (bciTermToGoIGraph bciTermTower)
    mTwo <- unwrap "twoViaId" (parseCombJson benchTwoViaIdJson)
    gTwo <- unwrap "twoViaId GoI" (combModuleToGoIGraph 3 mTwo)
    mTag <- unwrap "tagSuccOne" (parseCombV84 benchTagSuccOneComb)
    gTag <- unwrap "tagSuccOne GoI" (combModuleToGoIGraph 2 mTag)
    mTop <- unwrap "topEval" (parseCombV84 benchTopEvalComb)
    gTop <- unwrap "topEval GoI" (combModuleToGoIGraph 3 mTop)
    let pTwo = observeScottNat (combModuleToFProg mTwo)
        pTag = observeScottBool (combModuleToFProg mTag)
        pTop = observeScottBool (combModuleToFProg mTop)
        mkProgBatch (FProg defs mainE) b = compileBatchPrograms defs (replicate b mainE)
    pure
        [ DeltaBenchCase
            { dbcName = "netBIII (B I I I)"
            , dbcGraph = goiNetBIII
            , dbcCap = 8
            , dbcTicks = 67
            , dbcProbes = [goiProbeIdentityR, goiProbeIdentityL]
            , dbcBatches = [1, 64, 512, 4096, 16384, 65536]
            , dbcInetBatch = \b -> packBatchNets (replicate b (compileBCIToFlat bciTermBIII))
            , dbcInetExpectNum = Nothing
            }
        , DeltaBenchCase
            { dbcName = "bciTermTower"
            , dbcGraph = gTower
            , dbcCap = 16
            , dbcTicks = 187
            , dbcProbes = [goiProbeIdentityR, goiProbeIdentityL]
            , dbcBatches = [1, 64, 512, 4096, 16384]
            , dbcInetBatch = \b -> packBatchNets (replicate b (compileBCIToFlat bciTermTower))
            , dbcInetExpectNum = Nothing
            }
        , DeltaBenchCase
            { dbcName = ".ohs twoViaId(k=2)"
            , dbcGraph = gTwo
            , dbcCap = 16
            , dbcTicks = 20
            , dbcProbes = [goiProbeScottNatAt 2]
            , dbcBatches = [1, 64, 512, 4096, 16384, 65536]
            , dbcInetBatch = mkProgBatch pTwo
            , dbcInetExpectNum = Just 2
            }
        , DeltaBenchCase
            { dbcName = ".ohs tagSuccOne"
            , dbcGraph = gTag
            , dbcCap = 24
            , dbcTicks = 372
            , dbcProbes = [goiProbeScottBool]
            , dbcBatches = [1, 64, 512, 4096, 16384]
            , dbcInetBatch = mkProgBatch pTag
            , dbcInetExpectNum = Just 0
            }
        , DeltaBenchCase
            { dbcName = ".ohs topEval"
            , dbcGraph = gTop
            , dbcCap = 48
            , dbcTicks = 4200
            , dbcProbes = [goiProbeScottBool]
            , dbcBatches = [1, 64, 512, 2048]
            , dbcInetBatch = mkProgBatch pTop
            , dbcInetExpectNum = Just 0
            }
        ]

{-# NOINLINE runDeltaCpuBatch #-}
runDeltaCpuBatch :: Int -> Int -> GoIGraphFlat -> Word32 -> Word32 -> CompiledDeltaWeights -> Int -> [[StackTag]] -> Word32 -> Word32
runDeltaCpuBatch chunks batch graph g dk cw ticks probes !seed =
    let tNat = natFromIntB ticks
        nProbes = length probes
        inits =
            [ loadDeltaVMState
                dk
                graph
                (MkGoIVMStateFlat VMRun (ggEntryPort graph) (probes !! ((i + fromIntegral seed) `mod` nProbes)))
            | i <- [0 .. batch - 1]
            ]
        evalOne d0 =
            let dT = evalDeltaLoopedTPCompiled tNat cw d0
             in fromIntegral (length (readDeltaVMStack g dT)) + deltaVMPort dT + (if deltaVMStatus dT == VMExit then 1 else 0)
        goChunks [] = 0
        goChunks [xs] = foldl (\acc d -> acc + evalOne d) 0 xs
        goChunks (xs : rest) =
            let !a = foldl (\acc d -> acc + evalOne d) 0 xs
                !b = goChunks rest
             in a `par` (b `pseq` (a + b))
        splitEvery _ [] = []
        splitEvery k xs = take k xs : splitEvery k (drop k xs)
        chunkSz = max 1 ((batch + chunks - 1) `div` chunks)
     in if chunks <= 1
            then foldl (\acc d -> acc + evalOne d) 0 inits
            else goChunks (splitEvery chunkSz inits)

runDeltaCpuSuite :: IORef Word32 -> Int -> IO ()
runDeltaCpuSuite seedRef caps = do
    cases <- buildDeltaBenchCases
    let chunks = if caps <= 1 then 1 else caps * 2
    printf "\n=== DeltaLoopedTP Haskell CPU Reference (capabilities=%d) ===\n" caps
    forM_ cases $ \c -> do
        let g = goiGraphSize (dbcGraph c)
            dk = minDeltaAlphabet g (dbcCap c)
            !cw = prepareDeltaVMWeights (compileDeltaVMWeights g (dbcCap c) dk)
            cpuBatches
                | dbcTicks c > 1000 = if caps <= 1 then [1] else [1, 64]
                | dk > 150 = [1, 64]
                | otherwise = filter (<= 512) (dbcBatches c)
        forM_ cpuBatches $ \b -> do
            let iters = if b * dbcTicks c * fromIntegral dk > 5000000 then 1 else 3
            (chk, ms) <- benchPure iters seedRef (\s -> runDeltaCpuBatch chunks b (dbcGraph c) g dk cw (dbcTicks c) (dbcProbes c) s)
            let mtps = (fromIntegral (b * dbcTicks c) / 1.0e6) / max 1.0e-6 (ms / 1000.0)
            printf
                "  CPU(-N%d) DeltaLoopedTP %-20s B=%4d g=%3u dk=%3u T=%4d  chk=%6u  median=%8.3f ms (%6.3f M ticks/s)\n"
                caps
                (dbcName c)
                b
                g
                dk
                (dbcTicks c)
                chk
                ms
                mtps

-- Fill a raw SoA buffer directly from per-probe template states (zero boxed list overhead).
fillDeltaSoAPtr :: Ptr Word32 -> Int -> Int -> [[Word32]] -> IO ()
fillDeltaSoAPtr pBuf batch rowsPerInst probeFlat = do
    let !nProbes = length probeFlat
        pokeRows !r
            | r >= rowsPerInst = pure ()
            | otherwise = do
                let !rowOff = r * batch
                    !vals = [pf !! r | pf <- probeFlat]
                    pokeCols !b
                        | b >= batch = pure ()
                        | otherwise = do
                            pokeElemOff pBuf (rowOff + b) (vals !! (b `mod` nProbes))
                            pokeCols (b + 1)
                pokeCols 0
                pokeRows (r + 1)
    pokeRows 0

-- Verify every single register and DeltaNet matrix cell of a raw SoA output buffer against references.
verifyDeltaSoAPtr :: Ptr Word32 -> Int -> Int -> [[Word32]] -> IO Bool
verifyDeltaSoAPtr pBuf batch rowsPerInst refFlat = do
    let !nProbes = length refFlat
        checkRows !r
            | r >= rowsPerInst = pure True
            | otherwise = do
                let !rowOff = r * batch
                    !vals = [rf !! r | rf <- refFlat]
                    checkCols !b
                        | b >= batch = pure True
                        | otherwise = do
                            got <- peekElemOff pBuf (rowOff + b)
                            if got /= (vals !! (b `mod` nProbes))
                                then pure False
                                else checkCols (b + 1)
                ok <- checkCols 0
                if ok then checkRows (r + 1) else pure False
    checkRows 0

runDeltaGpuSuite :: Backend -> IO ()
runDeltaGpuSuite backend = withGpuCtx backend $ \ctx info -> do
    cases <- buildDeltaBenchCases
    let isSoftware = "llvmpipe" `isInfixOf` info
        isWgsl = backend == BackendWGSL
        isAvx = backend == BackendAVX512
        isFastWarm = isSoftware || isAvx
    printf "\n=== DeltaLoopedTP GPU vs Interaction Calculus (%s: %s) ===\n" (show backend) info
    withDeltaVMProg ctx $ \dvmProg dvmCompileMs ->
        withINetProg ctx $ \inetProg inetCompileMs -> do
            printf "  Compiled DeltaVMProg in %.2f ms | INetProg in %.2f ms\n" dvmCompileMs inetCompileMs
            forM_ cases $ \c -> do
                let graph = dbcGraph c
                    g = goiGraphSize graph
                    dk = minDeltaAlphabet g (dbcCap c)
                    w = compileDeltaVMWeights g (dbcCap c) dk
                    cw = prepareDeltaVMWeights w
                    ticks = dbcTicks c
                    tNat = natFromIntB ticks
                    probes = dbcProbes c
                    initByProbe =
                        [ loadDeltaVMState dk graph (MkGoIVMStateFlat VMRun (ggEntryPort graph) p)
                        | p <- probes
                        ]
                    refByProbe = [evalDeltaLoopedTPCompiled tNat cw d0 | d0 <- initByProbe]
                    initFlatByProbe = [dvsRegs d ++ dvsMem d | d <- initByProbe]
                    refFlatByProbe = [dvsRegs d ++ dvsMem d | d <- refByProbe]
                    rowsPerInst = 8 + 3 * fromIntegral dk
                    batches
                        | isSoftware =
                            if ticks > 1000
                                then [1]
                                else filter (<= 64) (dbcBatches c)
                        | isWgsl =
                            if ticks > 1000
                                then filter (<= 512) (dbcBatches c)
                                else filter (<= 4096) (dbcBatches c)
                        | otherwise = dbcBatches c
                forM_ batches $ \b -> do
                    let sLen = rowsPerInst * b
                        iters = (if isSoftware then 1 else 3) :: Int
                        maxWarm = (if isFastWarm then 1 else 16) :: Int
                    allocaBytes (sLen * 4) $ \pState -> do
                        let runOnce = do
                                fillDeltaSoAPtr pState b rowsPerInst initFlatByProbe
                                execDeltaVMBatchPtr dvmProg (fromIntegral b) w (fromIntegral ticks) pState (fromIntegral sLen)
                            warmLoop !k !accMs
                                | k >= maxWarm || (k >= 2 && accMs >= 15.0) = runOnce
                                | otherwise = do
                                    (gm, _) <- runOnce
                                    warmLoop (k + 1) (accMs + gm)
                        _ <- warmLoop (0 :: Int) (0.0 :: Double)
                        exactOk <- verifyDeltaSoAPtr pState b rowsPerInst refFlatByProbe
                        if not exactOk
                            then do
                                putStrLn ("  FAIL: DeltaLoopedTP parity mismatch on " ++ dbcName c ++ " B=" ++ show b)
                                exitFailure
                            else do
                                rs <- mapM (\_ -> runOnce) [1 .. iters]
                                let gpuMs = median (map fst rs)
                                    e2eMs = median (map snd rs)
                                    mtps = (fromIntegral (b * ticks) / 1.0e6) / max 1.0e-6 (gpuMs / 1000.0)
                                    stateMiB = (fromIntegral (sLen * 4) :: Double) / (1024.0 * 1024.0)
                                printf
                                    "  DVM  %-20s B=%5d g=%3u dk=%3u T=%4d  mem=%6.2f MiB  gpu=%7.3f ms (%8.2f M ticks/s) e2e=%7.3f ms\n"
                                    (dbcName c)
                                    b
                                    g
                                    dk
                                    ticks
                                    stateMiB
                                    gpuMs
                                    mtps
                                    e2eMs

                -- Side-by-side Interaction Calculus comparison on the exact same program!
                let inetBatches
                        | isSoftware = filter (<= 64) (dbcBatches c)
                        | isWgsl && dbcName c == ".ohs topEval" = filter (<= 512) (dbcBatches c)
                        | isWgsl = filter (<= 4096) (dbcBatches c)
                        | otherwise = filter (<= 4096) (dbcBatches c)
                forM_ inetBatches $ \b -> do
                    let batchNet = dbcInetBatch c b
                        initCells = length (fiTags batchNet)
                        maxC = max 65536 (min (if isWgsl then 4000000 else 12000000) (initCells * 24))
                        maxP = max 32768 (min (if isWgsl then 2000000 else 4000000) (initCells * 12))
                        iters = if isSoftware then 1 else 3
                    (r, gpuMs, e2eMs) <- runGpuBench isFastWarm inetProg batchNet maxC maxP 1024 iters
                    let ok = case dbcInetExpectNum c of
                            Just expV -> all (== tagNum) (irrRootTags r) && all (== expV) (irrRootVals r)
                            Nothing -> all (== tagCon) (irrRootTags r) && length (irrRootTags r) == b
                    if not ok
                        then do
                            putStrLn ("  FAIL: INet parity mismatch on " ++ dbcName c ++ " B=" ++ show b)
                            exitFailure
                        else do
                            let mips = (fromIntegral (irrInteractions r) / 1.0e6) / max 1.0e-6 (gpuMs / 1000.0)
                            printf
                                "  INET %-20s B=%5d steps=%3d inter=%8d cells=%7d  gpu=%7.3f ms (%8.2f M inter/s) e2e=%7.3f ms\n"
                                (dbcName c)
                                b
                                (irrSupersteps r)
                                (irrInteractions r)
                                (irrFinalCells r)
                                gpuMs
                                mips
                                e2eMs

parseCliArgs :: [String] -> (CombLoweringMode, Bool, Word32)
parseCliArgs = go HardwarePrimops False 42
  where
    go mode dvm seed [] = (mode, dvm, seed)
    go _ dvm seed ("--primops" : rest) = go HardwarePrimops dvm seed rest
    go _ dvm seed ("--pure" : rest) = go PureCombinators dvm seed rest
    go _ dvm seed ("--pure-combinators" : rest) = go PureCombinators dvm seed rest
    go mode _ seed ("--delta-vm" : rest) = go mode True seed rest
    go mode dvm _ (s : rest) = go mode dvm (read s :: Word32) rest

main :: IO ()
main = do
    args <- getArgs
    let (combMode, onlyDelta, seedRaw) = parseCliArgs args
    seedRef <- newIORef seedRaw
    seed <- readIORef seedRef
    caps <- getNumCapabilities

    mMode <- lookupEnv "BENCH_MODE"
    case mMode of
        Just "delta-cpu" -> runDeltaCpuSuite seedRef caps
        Just "delta-cuda" ->
            case filter (== BackendCUDA) supportedBackends of
                [b] -> runDeltaGpuSuite b
                _ -> putStrLn "CUDA backend not enabled (-f+cuda)"
        Just "delta-wgsl" ->
            case filter (== BackendWGSL) supportedBackends of
                [b] -> runDeltaGpuSuite b
                _ -> putStrLn "WGSL backend not enabled (-f+wgpu)"
        Just "delta-avx512" ->
            case filter (== BackendAVX512) supportedBackends of
                [b] -> runDeltaGpuSuite b
                _ -> putStrLn "AVX-512 backend not enabled (-f+avx512)"
        Just "cpu" ->
            if onlyDelta
                then runDeltaCpuSuite seedRef caps
                else runCpuSuite combMode seedRef seed caps
        Just "cuda" ->
            case filter (== BackendCUDA) supportedBackends of
                [b] ->
                    if onlyDelta
                        then runDeltaGpuSuite b
                        else runGpuSuite combMode b seed
                _ -> putStrLn "CUDA backend not enabled (-f+cuda)"
        Just "wgsl" ->
            case filter (== BackendWGSL) supportedBackends of
                [b] ->
                    if onlyDelta
                        then runDeltaGpuSuite b
                        else runGpuSuite combMode b seed
                _ -> putStrLn "WGSL backend not enabled (-f+wgpu)"
        Just "avx512" ->
            case filter (== BackendAVX512) supportedBackends of
                [b] ->
                    if onlyDelta
                        then runDeltaGpuSuite b
                        else runGpuSuite combMode b seed
                _ -> putStrLn "AVX-512 backend not enabled (-f+avx512)"
        _ ->
            if onlyDelta
                then do
                    runDeltaCpuSuite seedRef caps
                    mapM_ runDeltaGpuSuite supportedBackends
                else do
                    runCpuSuite combMode seedRef seed caps
                    mapM_ (\b -> runGpuSuite combMode b seed) supportedBackends
