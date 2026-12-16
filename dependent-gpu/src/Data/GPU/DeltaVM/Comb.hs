{-# LANGUAGE BangPatterns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Bridge lowering pure combinators, 'FProg' terms, and verified MicroHs
@.comb@ / Combinate JSON closures ("Data.GPU.INet.CombLoader") into static
'GoIGraphFlat' tables executable on both the certified 'DeltaLoopedTP' Looped
Transformer backend ("Data.GPU.DeltaVM") and the Interaction Calculus GPU
reducer ("Data.GPU.INet.Bridge").

Depends only on @base@ and @dependent-base@.
-}
module Data.GPU.DeltaVM.Comb (
    -- * Pure unreduced net lowering and GoI graph bridges
    bciTermToGoIGraph,
    fexprToUnreducedFlatINet,
    fprogToUnreducedFlatINet,
    fprogToGoIGraph,
    combModuleToUnreducedFlatINet,
    combModuleToGoIGraph,

    -- * GoI token probes and Scott-encoded normal-form observers
    goiProbeIdentityR,
    goiProbeIdentityL,
    goiProbeScottBool,
    goiProbeScottNatAt,
    decodeGoIScottBool,
    decodeGoIScottNatAt,

    -- * Deep linear BCI benchmark terms
    bciTermBIII,
    bciTermTower,
) where

import Control.Applicative ((<|>))
import Data.GPU.DeltaVM (
    GoIGraphFlat (..),
    StackTag (..),
    VMStatus (..),
    flatINetToGoIGraph,
 )
import Data.GPU.INet.Bridge (
    BCITerm (..),
    FlatINet (..),
    compileBCIToFlat,
    epNone,
    packEp,
    tagCon,
    tagDup,
    tagEra,
    tagRoot,
 )
import Data.GPU.INet.CombLoader (LoadedCombModule, combModuleToFProgWith)
import Data.GPU.INet.Compile (
    CombLoweringMode (..),
    FExpr (..),
    FProg (..),
    countVarUses,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)

{- Note [Unreduced Affine/Linear Lowering for Static GoI Execution]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Stage-4 `DeltaLoopedTP` executes Mackie's single-token Geometry of Interaction
machine on a static `CON`/`DUP`/`ERA` wiring graph with a single LIFO tag
stack (no dynamic `REF` unfolding and no `CON-DUP` commutation).

To bridge real verified `.ohs` / `.comb` closures into `GoIGraphFlat` without
pre-evaluating linear/affine computation on the CPU:

  1. Unroll each closed `FRef` at most `maxUnroll` times along an expansion
     path. A reference-free expression requires zero unrolling. Check for
     unbound variables and unknown definitions before alpha-renaming. Keep
     exhausted references as opaque, closed terms during elimination.
  2. Substitute applied non-linear binders (`countVarUses x body >= 2`).
     Alpha-renaming keeps the substitutions capture-free. Keep the linear
     and affine redexes in the net. See Note [Checking Dead GoI Cutoffs] for
     the check that permits filling a cutoff in the original term.
  3. `fexprToUnreducedFlatINet` emits the exact unreduced `FlatINet` directly
     without compile-time beta-contraction, so the exact same unreduced graph
     can be executed on BOTH `DeltaLoopedTP` (via `flatINetToGoIGraph`) and
     the parallel GPU Interaction Calculus reducer.
-}

--------------------------------------------------------------------------------
-- Alpha-Renaming, Bounded FRef Unrolling, and DUP-Only Binder Elimination
--------------------------------------------------------------------------------

data Fresh = Fresh !Int

freshName :: String -> Fresh -> (String, Fresh)
freshName pfx (Fresh n) = (pfx ++ show n, Fresh (n + 1))

alphaExpr :: [(String, String)] -> FExpr -> Fresh -> (FExpr, Fresh)
alphaExpr env (FVar v) st =
    case lookup v env of
        Just v' -> (FVar v', st)
        Nothing -> (FVar v, st)
alphaExpr env (FLam x b) st0 =
    let (x', st1) = freshName "g" st0
        (b', st2) = alphaExpr ((x, x') : env) b st1
     in (FLam x' b', st2)
alphaExpr env (FApp f a) st0 =
    let (f', st1) = alphaExpr env f st0
        (a', st2) = alphaExpr env a st1
     in (FApp f' a', st2)
alphaExpr env (FLet x r b) st0 =
    let (r', st1) = alphaExpr env r st0
        (x', st2) = freshName "g" st1
        (b', st3) = alphaExpr ((x, x') : env) b st2
     in (FLet x' r' b', st3)
alphaExpr env (FPair a b) st0 =
    let (a', st1) = alphaExpr env a st0
        (b', st2) = alphaExpr env b st1
     in (FPair a' b', st2)
alphaExpr env (FLetPair x y r b) st0 =
    let (r', st1) = alphaExpr env r st0
        (x', st2) = freshName "g" st1
        (y', st3) = freshName "g" st2
        (b', st4) = alphaExpr ((x, x') : (y, y') : env) b st3
     in (FLetPair x' y' r' b', st4)
alphaExpr _ (FNum n) st = (FNum n, st)
alphaExpr env (FOp2 op a b) st0 =
    let (a', st1) = alphaExpr env a st0
        (b', st2) = alphaExpr env b st1
     in (FOp2 op a' b', st2)
alphaExpr env (FSwitch s z p nz) st0 =
    let (s', st1) = alphaExpr env s st0
        (z', st2) = alphaExpr env z st1
        (p', st3) = freshName "g" st2
        (nz', st4) = alphaExpr ((p, p') : env) nz st3
     in (FSwitch s' z' p' nz', st4)
alphaExpr env (FIf c t f) st0 =
    let (c', st1) = alphaExpr env c st0
        (t', st2) = alphaExpr env t st1
        (f', st3) = alphaExpr env f st2
     in (FIf c' t' f', st3)
alphaExpr _ (FRef r) st = (FRef r, st)

substFresh :: String -> FExpr -> FExpr -> Fresh -> (FExpr, Fresh)
substFresh target repl = go
  where
    go (FVar v) st
        | v == target = alphaExpr [] repl st
        | otherwise = (FVar v, st)
    go (FLam x b) st
        | x == target = (FLam x b, st)
        | otherwise =
            let (b', st') = go b st
             in (FLam x b', st')
    go (FApp f a) st0 =
        let (f', st1) = go f st0
            (a', st2) = go a st1
         in (FApp f' a', st2)
    go (FLet x r b) st0 =
        let (r', st1) = go r st0
         in if x == target
                then (FLet x r' b, st1)
                else
                    let (b', st2) = go b st1
                     in (FLet x r' b', st2)
    go (FPair a b) st0 =
        let (a', st1) = go a st0
            (b', st2) = go b st1
         in (FPair a' b', st2)
    go (FLetPair x y r b) st0 =
        let (r', st1) = go r st0
         in if x == target || y == target
                then (FLetPair x y r' b, st1)
                else
                    let (b', st2) = go b st1
                     in (FLetPair x y r' b', st2)
    go (FNum n) st = (FNum n, st)
    go (FOp2 op a b) st0 =
        let (a', st1) = go a st0
            (b', st2) = go b st1
         in (FOp2 op a' b', st2)
    go (FSwitch s z p nz) st0 =
        let (s', st1) = go s st0
            (z', st2) = go z st1
         in if p == target
                then (FSwitch s' z' p nz, st2)
                else
                    let (nz', st3) = go nz st2
                     in (FSwitch s' z' p nz', st3)
    go (FIf c t f) st0 =
        let (c', st1) = go c st0
            (t', st2) = go t st1
            (f', st3) = go f st2
         in (FIf c' t' f', st3)
    go (FRef r) st = (FRef r, st)

-- | Bounded unrolling of closed 'FRef' definitions into one static pure expression.
unrollRefs :: Int -> [(String, FExpr)] -> FExpr -> Fresh -> (FExpr, Fresh)
unrollRefs maxUnroll defs = go [(k, maxUnroll) | (k, _) <- defs]
  where
    decDepth _ [] = []
    decDepth name ((k, d) : rest)
        | k == name = (k, d - 1) : rest
        | otherwise = (k, d) : decDepth name rest

    go remMap (FRef name) st0 =
        case (lookup name defs, lookup name remMap) of
            (Just body, Just d)
                | d > 0 ->
                    let (bodyA, st1) = alphaExpr [] body st0
                     in go (decDepth name remMap) bodyA st1
            _ -> (FRef name, st0)
    go remMap (FLam x b) st0 =
        let (b', st1) = go remMap b st0
         in (FLam x b', st1)
    go remMap (FApp f a) st0 =
        let (f', st1) = go remMap f st0
            (a', st2) = go remMap a st1
         in (FApp f' a', st2)
    go remMap (FLet x r b) st0 =
        let (r', st1) = go remMap r st0
            (b', st2) = go remMap b st1
         in (FLet x r' b', st2)
    go remMap (FPair a b) st0 =
        let (a', st1) = go remMap a st0
            (b', st2) = go remMap b st1
         in (FPair a' b', st2)
    go remMap (FLetPair x y r b) st0 =
        let (r', st1) = go remMap r st0
            (b', st2) = go remMap b st1
         in (FLetPair x y r' b', st2)
    go _ (FNum n) st = (FNum n, st)
    go remMap (FOp2 op a b) st0 =
        let (a', st1) = go remMap a st0
            (b', st2) = go remMap b st1
         in (FOp2 op a' b', st2)
    go remMap (FSwitch s z p nz) st0 =
        let (s', st1) = go remMap s st0
            (z', st2) = go remMap z st1
            (nz', st3) = go remMap nz st2
         in (FSwitch s' z' p nz', st3)
    go remMap (FIf c t f) st0 =
        let (c', st1) = go remMap c st0
            (t', st2) = go remMap t st1
            (f', st3) = go remMap f st2
         in (FIf c' t' f', st3)
    go _ (FVar v) st = (FVar v, st)

peelLams :: FExpr -> ([String], FExpr)
peelLams (FLam x b) =
    let (xs, body) = peelLams b
     in (x : xs, body)
peelLams e = ([], e)

peelApps :: FExpr -> (FExpr, [FExpr])
peelApps = go []
  where
    go acc (FApp f a) = go (a : acc) f
    go acc e = (e, acc)

-- | Find the first name reported by either the free variable or reference check.
findName :: (String -> Maybe a) -> (String -> Maybe a) -> FExpr -> Maybe a
findName onFreeVar onRef = go []
  where
    go bound (FVar v)
        | v `elem` bound = Nothing
        | otherwise = onFreeVar v
    go bound (FLam v b) = go (v : bound) b
    go bound (FApp f a) = go bound f <|> go bound a
    go bound (FLet v r b) = go bound r <|> go (v : bound) b
    go bound (FPair a b) = go bound a <|> go bound b
    go bound (FLetPair v w r b) = go bound r <|> go (v : w : bound) b
    go _ (FNum _) = Nothing
    go bound (FOp2 _ a b) = go bound a <|> go bound b
    go bound (FSwitch s z p nz) = go bound s <|> go bound z <|> go (p : bound) nz
    go bound (FIf c t f) = go bound c <|> go bound t <|> go bound f
    go _ (FRef name) = onRef name

-- | Find an unresolved reference after unrolling.
firstRef :: FExpr -> Maybe String
firstRef = findName (const Nothing) Just

{- | Eliminate ONLY non-linear binders (@usage >= 2@) in applied lambda spines
and @let@ bindings by duplicating their argument, leaving every linear or
affine beta redex (@usage <= 1@) unreduced.
-}
elimDupStep :: FExpr -> Fresh -> (FExpr, Bool, Fresh)
elimDupStep (FLam x b) st0 =
    let (b', ch, st1) = elimDupStep b st0
     in (FLam x b', ch, st1)
elimDupStep (FLet x r b) st0 =
    let (r', c1, st1) = elimDupStep r st0
        (b', c2, st2) = elimDupStep b st1
     in if countVarUses x b' >= 2
            then
                let (bSub, st3) = substFresh x r' b' st2
                 in (bSub, True, st3)
            else (FApp (FLam x b') r', c1 || c2 || True, st2)
elimDupStep e@(FApp _ _) st0 =
    let (fn0, args0) = peelApps e
        (fn1, chFn, st1) = elimDupStep fn0 st0
        (args1, chArgs, st2) = mapStep args0 st1
        (lams, body0) = peelLams fn1
     in if null lams
            then (foldl FApp fn1 args1, chFn || chArgs, st2)
            else
                let (keptLams, keptArgs, body1, chSub, st3) =
                        matchPairs lams args1 body0 st2
                    rebuilt = foldl FApp (foldr FLam body1 keptLams) keptArgs
                 in (rebuilt, chFn || chArgs || chSub, st3)
  where
    mapStep [] st = ([], False, st)
    mapStep (a : as) st =
        let (a', c1, st1) = elimDupStep a st
            (as', c2, st2) = mapStep as st1
         in (a' : as', c1 || c2, st2)

    matchPairs [] as body st = ([], as, body, False, st)
    matchPairs xs [] body st = (xs, [], body, False, st)
    matchPairs (x : xs) (a : as) body st =
        if countVarUses x body >= 2
            then
                let (body', st1) = substFresh x a body st
                    (xs', as', body'', _, st2) = matchPairs xs as body' st1
                 in (xs', as', body'', True, st2)
            else
                let (xs', as', body', ch, st1) = matchPairs xs as body st
                 in (x : xs', a : as', body', ch, st1)
elimDupStep other st = (other, False, st)

elimDupFix :: Int -> FExpr -> Fresh -> (FExpr, Fresh)
elimDupFix 0 e st = (e, st)
elimDupFix !fuel e st0 =
    let (e', changed, st1) = elimDupStep e st0
     in if changed then elimDupFix (fuel - 1) e' st1 else (e', st1)

{- Note [Checking Dead GoI Cutoffs]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Treat every surviving reference as an opaque closed leaf. On a separate copy,
apply capture-free beta steps until all those leaves disappear. A step does
not inspect a reference, so substitution of any closed pure term for the
leaves preserves the same beta sequence. The residual expression contains
no reference to the substituted terms.

Use only affine steps, with zero or one occurrence of the argument. Each
step reduces the expression size. The fixed fuel bounds the number of steps.
Reject the graph if the check cannot remove every leaf. This checks the
pure source expression. GoI and interaction-net execution still rely on
the translation and the specified observation.
-}

-- | Check that affine beta steps can remove every opaque unrolling cutoff.
deadCutoffs :: Int -> FExpr -> Fresh -> Bool
deadCutoffs fuel e st =
    case firstRef e of
        Nothing -> True
        Just _
            | fuel > 0
            , Just (e', st') <- affineStep e st ->
                deadCutoffs (fuel - 1) e' st'
        Just _ -> False

-- | Take the leftmost outermost available affine beta step.
affineStep :: FExpr -> Fresh -> Maybe (FExpr, Fresh)
affineStep (FApp (FLam x b) a) st
    | countVarUses x b <= 1 = Just (substFresh x a b st)
affineStep (FLet x a b) st
    | countVarUses x b <= 1 = Just (substFresh x a b st)
affineStep (FApp f a) st = stepChildren FApp f a st
affineStep (FPair a b) st = stepChildren FPair a b st
affineStep (FLet x a b) st = stepChildren (FLet x) a b st
affineStep (FLam x b) st = do
    (b', st') <- affineStep b st
    pure (FLam x b', st')
affineStep _ _ = Nothing

-- | Search the left child before the right child.
stepChildren :: (FExpr -> FExpr -> FExpr) -> FExpr -> FExpr -> Fresh -> Maybe (FExpr, Fresh)
stepChildren con a b st =
    case affineStep a st of
        Just (a', st') -> Just (con a' b, st')
        Nothing -> do
            (b', st') <- affineStep b st
            pure (con a b', st')

--------------------------------------------------------------------------------
-- Direct Unreduced Pure FExpr -> FlatINet Emitter (Zero Beta-Contraction)
--------------------------------------------------------------------------------

data PureBuild = PureBuild
    { pbNextCell :: !Word32
    , pbNextDupLvl :: !Word32
    , pbTagsRev :: ![Word32]
    , pbWires :: ![(Word32, Word32)]
    , pbVarUses :: ![(String, [Word32])]
    }

emptyPureBuild :: PureBuild
emptyPureBuild = PureBuild 0 0 [] [] []

pbAlloc :: Word32 -> PureBuild -> (Word32, PureBuild)
pbAlloc tag pb =
    let cid = pbNextCell pb
     in (cid, pb{pbNextCell = cid + 1, pbTagsRev = tag : pbTagsRev pb})

pbConnect :: Word32 -> Word32 -> PureBuild -> PureBuild
pbConnect a b pb = pb{pbWires = (a, b) : (b, a) : pbWires pb}

pbAddUse :: String -> Word32 -> PureBuild -> PureBuild
pbAddUse v ep pb = pb{pbVarUses = go (pbVarUses pb)}
  where
    go [] = [(v, [ep])]
    go ((k, eps) : rest)
        | k == v = (k, ep : eps) : rest
        | otherwise = (k, eps) : go rest

pbTakeUses :: String -> PureBuild -> ([Word32], PureBuild)
pbTakeUses v pb =
    let (found, rest) = go (pbVarUses pb)
     in (found, pb{pbVarUses = rest})
  where
    go [] = ([], [])
    go ((k, eps) : xs)
        | k == v = (reverse eps, xs)
        | otherwise =
            let (f, r) = go xs
             in (f, (k, eps) : r)

pbBuildDup :: [Word32] -> PureBuild -> (Word32, PureBuild)
pbBuildDup [] pb0 =
    let (e, pb1) = pbAlloc tagEra pb0
     in (packEp e 0, pb1)
pbBuildDup [u] pb = (u, pb)
pbBuildDup [u1, u2] pb0 =
    let lvl = pbNextDupLvl pb0
        (d, pb1) = pbAlloc (tagDup lvl) pb0{pbNextDupLvl = lvl + 1}
     in (packEp d 0, pbConnect (packEp d 1) u1 (pbConnect (packEp d 2) u2 pb1))
pbBuildDup (u : us) pb0 =
    let (restEp, pb1) = pbBuildDup us pb0
        lvl = pbNextDupLvl pb1
        (d, pb2) = pbAlloc (tagDup lvl) pb1{pbNextDupLvl = lvl + 1}
     in (packEp d 0, pbConnect (packEp d 1) u (pbConnect (packEp d 2) restEp pb2))

pbEmit :: Word32 -> FExpr -> PureBuild -> Either String PureBuild
pbEmit outEp (FVar v) pb = Right (pbAddUse v outEp pb)
pbEmit outEp (FLam x b) pb0 = do
    let (lam, pb1) = pbAlloc tagCon pb0
        pb2 = pbConnect outEp (packEp lam 0) pb1
    pb3 <- pbEmit (packEp lam 2) b pb2
    let (uses, pb4) = pbTakeUses x pb3
    case uses of
        [] ->
            let (e, pb5) = pbAlloc tagEra pb4
             in Right (pbConnect (packEp lam 1) (packEp e 0) pb5)
        [u] -> Right (pbConnect (packEp lam 1) u pb4)
        _ ->
            let (dupEp, pb5) = pbBuildDup uses pb4
             in Right (pbConnect (packEp lam 1) dupEp pb5)
pbEmit outEp (FApp f a) pb0 = do
    let (app, pb1) = pbAlloc tagCon pb0
        pb2 = pbConnect outEp (packEp app 2) pb1
    pb3 <- pbEmit (packEp app 0) f pb2
    pbEmit (packEp app 1) a pb3
pbEmit outEp (FLet x r b) pb0 = pbEmit outEp (FApp (FLam x b) r) pb0
pbEmit outEp (FPair a b) pb0 = do
    let (p, pb1) = pbAlloc tagCon pb0
        pb2 = pbConnect outEp (packEp p 0) pb1
    pb3 <- pbEmit (packEp p 1) a pb2
    pbEmit (packEp p 2) b pb3
pbEmit _ other _ =
    Left ("Data.GPU.DeltaVM.Comb: unsupported non-pure expression in GoI lowering: " ++ show other)

intToNatC :: Int -> Nat
intToNatC n
    | n <= 0 = Zero
    | otherwise = Succ (intToNatC (n - 1))

-- | Emit an unreduced pure Lafont 'FlatINet' directly from a closed pure 'FExpr' (zero beta-contraction).
fexprToUnreducedFlatINet :: FExpr -> Either String FlatINet
fexprToUnreducedFlatINet expr = do
    let (r0, pb1) = pbAlloc tagRoot emptyPureBuild
    pbEnd <- pbEmit (packEp r0 0) expr pb1
    let nCells = fromIntegral (pbNextCell pbEnd) :: Int
        tags = reverse (pbTagsRev pbEnd)
        wireMap = pbWires pbEnd
        lookupPort ep = case lookup ep wireMap of
            Just partner -> partner
            Nothing -> epNone
        buildPorts c
            | c >= nCells = []
            | otherwise =
                let cw = fromIntegral c :: Word32
                 in lookupPort (packEp cw 0)
                        : lookupPort (packEp cw 1)
                        : lookupPort (packEp cw 2)
                        : 0
                        : buildPorts (c + 1)
        ports = buildPorts 0
        tagAt c = tags !! c
        discoverActive c acc
            | c >= nCells = reverse acc
            | otherwise =
                let cw = fromIntegral c :: Word32
                    t = tagAt c
                 in if t >= tagEra
                        then
                            let p0 = lookupPort (packEp cw 0)
                             in if p0 /= epNone && (p0 `mod` 4) == 0
                                    then
                                        let partner = p0 `div` 4
                                            pt = tagAt (fromIntegral partner)
                                         in if cw < partner && pt >= tagEra
                                                then discoverActive (c + 1) (partner : cw : acc)
                                                else discoverActive (c + 1) acc
                                    else discoverActive (c + 1) acc
                        else discoverActive (c + 1) acc
        active = discoverActive 0 []
    Right
        FlatINet
            { fiNumRoots = Succ Zero
            , fiRootCells = [r0]
            , fiBookEnd = Zero
            , fiMaxTmpl = intToNatC 4
            , fiNumCells = intToNatC nCells
            , fiTags = tags
            , fiPorts = ports
            , fiActive = active
            , fiScalarCode = []
            }

-- | Lower a linear 'BCITerm' losslessly to a 'GoIGraphFlat'.
bciTermToGoIGraph :: BCITerm -> Either String GoIGraphFlat
bciTermToGoIGraph term = flatINetToGoIGraph (compileBCIToFlat term)

{- | Unroll closed 'FRef's up to @maxUnroll@ and emit an unreduced pure 'FlatINet'.
Return an error if the bounded check cannot remove every unrolling cutoff.
-}
fprogToUnreducedFlatINet :: Int -> FProg -> Either String FlatINet
fprogToUnreducedFlatINet maxUnroll (FProg defs mainExpr) = do
    checkNames mainExpr
    mapM_ (checkNames . snd) defs
    let (mainA, st1) = alphaExpr [] mainExpr (Fresh 0)
        (unrolled, st2) = unrollRefs maxUnroll defs mainA st1
        (linearized, st3) = elimDupFix 64 unrolled st2
    case firstRef linearized of
        Nothing -> fexprToUnreducedFlatINet linearized
        Just name
            | deadCutoffs 64 linearized st3 ->
                let (filled, _) = unrollRefs 1 replacements linearized st3
                 in fexprToUnreducedFlatINet filled
            | otherwise -> Left (prefix ++ "unroll limit " ++ show maxUnroll ++ " reached for " ++ show name)
  where
    prefix = "Data.GPU.DeltaVM.Comb: "

    -- Use the smallest closed term at each cutoff that passed the check.
    replacements = [(name, FLam "x" (FVar "x")) | (name, _) <- defs]

    checkNames e = case findName freeVar unknownRef e of
        Nothing -> Right ()
        Just err -> Left (prefix ++ err)

    freeVar name = Just ("unbound variable " ++ show name)

    unknownRef name = case lookup name defs of
        Nothing -> Just ("unknown reference " ++ show name)
        Just _ -> Nothing

-- | Lower a pure 'FProg' into a static 'GoIGraphFlat' for 'DeltaLoopedTP'.
fprogToGoIGraph :: Int -> FProg -> Either String GoIGraphFlat
fprogToGoIGraph maxUnroll prog =
    fprogToUnreducedFlatINet maxUnroll prog >>= flatINetToGoIGraph

{- | Lower a loaded MicroHs @.comb@ / Combinate JSON closure in 'PureCombinators'
mode into an unreduced pure 'FlatINet'.
-}
combModuleToUnreducedFlatINet :: Int -> LoadedCombModule -> Either String FlatINet
combModuleToUnreducedFlatINet maxUnroll modComb =
    combModuleToFProgWith PureCombinators modComb >>= fprogToUnreducedFlatINet maxUnroll

{- | Lower a loaded MicroHs @.comb@ / Combinate JSON closure directly into a
static 'GoIGraphFlat' executable on 'DeltaLoopedTP'.
-}
combModuleToGoIGraph :: Int -> LoadedCombModule -> Either String GoIGraphFlat
combModuleToGoIGraph maxUnroll modComb =
    combModuleToUnreducedFlatINet maxUnroll modComb >>= flatINetToGoIGraph

--------------------------------------------------------------------------------
-- GoI Token Probes & Scott-Encoded Normal-Form Observers
--------------------------------------------------------------------------------

-- | Standard right-branch GoI probe @[TagConR]@ for identity-like combinators (expects @[TagConL]@).
goiProbeIdentityR :: [StackTag]
goiProbeIdentityR = [TagConR]

-- | Standard left-branch GoI probe @[TagConL]@ for identity-like combinators (expects @[TagConR]@).
goiProbeIdentityL :: [StackTag]
goiProbeIdentityL = [TagConL]

-- | GoI probe @[TagConR, TagConR]@ observing a Scott-encoded 'Bool' (@False = \\f t -> f@, @True = \\f t -> t@).
goiProbeScottBool :: [StackTag]
goiProbeScottBool = [TagConR, TagConR]

-- | Decode the halted GoI VM exit configuration for 'goiProbeScottBool'.
decodeGoIScottBool :: VMStatus -> Word32 -> [StackTag] -> Maybe Bool
decodeGoIScottBool VMExit 0 [TagConL] = Just False
decodeGoIScottBool VMExit 0 [TagConR, TagConL] = Just True
decodeGoIScottBool _ _ _ = Nothing

-- | GoI probe testing whether a Scott-encoded @Nat@ has value @k@ (@Z@ at depth @k@) or @> k@ (@S@).
goiProbeScottNatAt :: Int -> [StackTag]
goiProbeScottNatAt k = concat (replicate k [TagConR, TagConL, TagConL]) ++ [TagConR, TagConR]

{- | Decode the halted GoI VM exit configuration for 'goiProbeScottNatAt' @k@:
@Just True@ means the Scott @Nat@ equals @k@ (@Z@ at depth @k@); @Just False@
means @> k@ (@S@ at depth @k@); @Nothing@ means non-halted or malformed.
-}
decodeGoIScottNatAt :: Int -> VMStatus -> Word32 -> [StackTag] -> Maybe Bool
decodeGoIScottNatAt k VMExit 0 stk
    | stk == pfx ++ [TagConL] = Just True
    | stk == pfx ++ [TagConR, TagConL, TagConR] = Just False
    | otherwise = Nothing
  where
    pfx = concat (replicate k [TagConR, TagConL, TagConL])
decodeGoIScottNatAt _ _ _ _ = Nothing

--------------------------------------------------------------------------------
-- Deep Linear BCI Benchmark Terms
--------------------------------------------------------------------------------

-- | Pure linear combinator term @((B I) I) I@ (reduces to @I@; 34 ports, 67 GoI ticks).
bciTermBIII :: BCITerm
bciTermBIII = TApp (TApp (TApp TB TI) TI) TI

{- | Deeper pure linear combinator tower @((B ((C B) I)) ((B I) I)) I@
(reduces to @I@; 64 ports, ~180+ GoI ticks across nested @B@ and @C@ gadgets).
-}
bciTermTower :: BCITerm
bciTermTower =
    TApp
        ( TApp
            (TApp TB (TApp (TApp TC TB) TI))
            (TApp (TApp TB TI) TI)
        )
        TI
