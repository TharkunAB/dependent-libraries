{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure functional-to-Interaction-Calculus compiler targeting flat 32-bit SoA
GPU buffers ("Data.GPU.INet.Bridge" and "Data.GPU.Kernel.Dependent").

Compiles a first-class functional language with lambda abstractions,
applications, non-allocating @let@ bindings, pairs and pair destructuring,
32-bit unsigned integer arithmetic/bitwise/comparison operators, zero/nonzero
conditionals, closed recursive top-level definitions (@REF@), and MicroHs/SKI
combinator terms into flat SoA Interaction Nets.

Depends only on @base@ and @dependent-base@ so it compiles identically on
native GHC and WebAssembly GHC.
-}
module Data.GPU.INet.Compile (
    -- * Source functional language
    FOp (..),
    FExpr (..),
    FProg (..),

    -- * MicroHs / SKI combinator front-end
    CombOp (..),
    CombExpr (..),
    lowerComb,

    -- * Compilation to flat 32-bit SoA Interaction Nets
    compileProgram,
    compileBatchPrograms,

    -- * Standard Haskell reference evaluator
    FVal (..),
    evalFProg,
    evalFOp,
) where

import Data.Bits (shiftL, shiftR, xor, (.&.), (.|.))
import Data.GPU.INet.Bridge (
    FlatINet (..),
    epCell,
    epExt,
    epNone,
    epSlot,
    opAdd,
    opAnd,
    opEq,
    opLt,
    opMax,
    opMin,
    opMul,
    opOr,
    opShl,
    opShr,
    opSub,
    opXor,
    packEp,
    packRefPayload,
    tagClo,
    tagCon,
    tagDup,
    tagEra,
    tagFree,
    tagFwd,
    tagNum,
    tagOp2,
    tagRef,
    tagRoot,
    tagSwi,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)

{- Note [Automatic Switch Branch Lifting for Termination Safety]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Interaction Nets reduce every active pair eagerly in parallel. If a recursive
`FRef` appeared inside an unchosen branch of `FSwitch` with its principal port
wired to an `FApp`, that `FRef` would unfold speculatively before the scrutinee
is tested and diverge.

`liftSwitches` prevents speculative unfolding automatically for every
`FSwitch scrut zeroExpr p succExpr` with free variables `fvs`:
  * When `fvs` is non-empty, both branches are lifted into closed top-level
    templates `zRef = \fv1 .. \fvk -> zeroExpr` and
    `nzRef = \p -> \fv1 .. \fvk -> succExpr`. The `SWI` cell holds
    `CON(REF zRef, REF nzRef)` on auxiliary slots 1 and 2 (passive until
    selected) and its result is applied to `fv1 .. fvk`.
  * When `fvs` is empty and `zeroExpr` contains no `FRef`, `zeroExpr` is
    emitted inline on slot 1 and `nzRef = \p -> succExpr` is lifted to slot 2.
  * When `fvs` is empty and `zeroExpr` contains an `FRef`, both branches are
    lifted behind a dummy `0` argument so the chosen branch always meets an
    application `CON` and unfolds even when wired directly to a `ROOT`.

Because `ERA-REF` cancels a closed `REF` in one interaction without unfolding,
the unchosen branch is garbage-collected in O(1).
-}

--------------------------------------------------------------------------------
-- Functional Source Language & SKI Combinator Front-End
--------------------------------------------------------------------------------

-- | Unboxed 32-bit unsigned integer binary operators.
data FOp
    = FAdd
    | FSub
    | FMul
    | FXor
    | FAnd
    | FOr
    | FLt
    | FEq
    | FShr
    | FShl
    | FMin
    | FMax
    deriving (Eq, Show)

-- | First-class functional source expressions compiled to Interaction Nets.
data FExpr
    = FVar String
    | FLam String FExpr
    | FApp FExpr FExpr
    | FLet String FExpr FExpr
    | FPair FExpr FExpr
    | FLetPair String String FExpr FExpr
    | FNum Word32
    | FOp2 FOp FExpr FExpr
    | -- | @FSwitch scrut zeroExpr predVar succExpr@: branches on @0@ vs @k + 1@.
      FSwitch FExpr FExpr String FExpr
    | -- | @FIf cond thenExpr elseExpr@: takes @thenExpr@ when @cond /= 0@, else @elseExpr@.
      FIf FExpr FExpr FExpr
    | -- | Closed top-level recursive or helper definition reference.
      FRef String
    deriving (Eq, Show)

-- | Complete functional program with closed top-level definitions and entry expression.
data FProg = FProg
    { fpDefs :: [(String, FExpr)]
    , fpMain :: FExpr
    }
    deriving (Eq, Show)

-- | Standard MicroHs / Turner combinator basis.
data CombOp
    = CS
    | CK
    | CI
    | CB
    | CC
    | CS'
    | CB'
    | CC'
    | CU
    | CP
    | CA
    | CZ
    deriving (Eq, Show)

-- | Combinator expression with 32-bit unsigned literals and binary operators.
data CombExpr
    = CComb CombOp
    | CApp CombExpr CombExpr
    | CNum Word32
    | COp2 FOp
    deriving (Eq, Show)

-- | Lower a MicroHs / SKI combinator expression directly into 'FExpr'.
lowerComb :: CombExpr -> FExpr
lowerComb (CNum n) = FNum n
lowerComb (COp2 op) = FLam "$x" (FLam "$y" (FOp2 op (FVar "$x") (FVar "$y")))
lowerComb (CApp (CApp (COp2 op) a) b) = FOp2 op (lowerComb a) (lowerComb b)
lowerComb (CApp f a) = FApp (lowerComb f) (lowerComb a)
lowerComb (CComb op) = case op of
    CI -> FLam "x" (FVar "x")
    CK -> FLam "x" (FLam "y" (FVar "x"))
    CS -> FLam "f" (FLam "g" (FLam "x" (FApp (FApp (FVar "f") (FVar "x")) (FApp (FVar "g") (FVar "x")))))
    CB -> FLam "f" (FLam "g" (FLam "x" (FApp (FVar "f") (FApp (FVar "g") (FVar "x")))))
    CC -> FLam "f" (FLam "g" (FLam "x" (FApp (FApp (FVar "f") (FVar "x")) (FVar "g"))))
    CS' -> FLam "c" (FLam "f" (FLam "g" (FLam "x" (FApp (FApp (FVar "c") (FApp (FVar "f") (FVar "x"))) (FApp (FVar "g") (FVar "x"))))))
    CB' -> FLam "c" (FLam "f" (FLam "g" (FLam "x" (FApp (FApp (FVar "c") (FVar "f")) (FApp (FVar "g") (FVar "x"))))))
    CC' -> FLam "c" (FLam "f" (FLam "g" (FLam "x" (FApp (FApp (FVar "c") (FApp (FVar "f") (FVar "x"))) (FVar "g")))))
    CU -> FLam "x" (FLam "y" (FApp (FVar "y") (FVar "x")))
    CP -> FLam "x" (FLam "y" (FLam "f" (FApp (FApp (FVar "f") (FVar "x")) (FVar "y"))))
    CA -> FLam "x" (FLam "y" (FVar "y"))
    CZ -> FLam "f" (FLam "x" (FLam "y" (FApp (FVar "f") (FVar "x"))))

opCode :: FOp -> Word32
opCode FAdd = opAdd
opCode FSub = opSub
opCode FMul = opMul
opCode FXor = opXor
opCode FAnd = opAnd
opCode FOr = opOr
opCode FLt = opLt
opCode FEq = opEq
opCode FShr = opShr
opCode FShl = opShl
opCode FMin = opMin
opCode FMax = opMax

-- | Evaluate a 32-bit unsigned operator with wrap-around semantics matching GPU ALU rules.
evalFOp :: FOp -> Word32 -> Word32 -> Word32
evalFOp FAdd a b = a + b
evalFOp FSub a b = a - b
evalFOp FMul a b = a * b
evalFOp FXor a b = a `xor` b
evalFOp FAnd a b = a .&. b
evalFOp FOr a b = a .|. b
evalFOp FLt a b = if a < b then 1 else 0
evalFOp FEq a b = if a == b then 1 else 0
evalFOp FShr a b = a `shiftR` fromIntegral (b .&. 31)
evalFOp FShl a b = a `shiftL` fromIntegral (b .&. 31)
evalFOp FMin a b = if a < b then a else b
evalFOp FMax a b = if a < b then b else a

--------------------------------------------------------------------------------
-- Internal Core IR (After Desugaring & Switch Branch Lifting)
--------------------------------------------------------------------------------

data CExpr
    = CVar Int
    | CLam Int CExpr
    | CApp' CExpr CExpr
    | CLet Int CExpr CExpr
    | CPair CExpr CExpr
    | CLetPair Int Int CExpr CExpr
    | CNum' Word32
    | COp2' FOp CExpr CExpr
    | CSwiRaw CExpr CExpr CExpr
    | CRef' String
    | CClo String CExpr

--------------------------------------------------------------------------------
-- Pass 1: Switch Branch Lifting & Alpha-Renaming
--------------------------------------------------------------------------------

freeVarsOf :: FExpr -> [String]
freeVarsOf = dedup . go []
  where
    dedup [] = []
    dedup (x : xs) = x : dedup (filter (/= x) xs)

    go bound (FVar v) = if v `elem` bound then [] else [v]
    go bound (FLam x b) = go (x : bound) b
    go bound (FApp f a) = go bound f ++ go bound a
    go bound (FLet x e1 e2) = go bound e1 ++ go (x : bound) e2
    go bound (FPair a b) = go bound a ++ go bound b
    go bound (FLetPair x y e1 e2) = go bound e1 ++ go (x : y : bound) e2
    go _ (FNum _) = []
    go bound (FOp2 _ a b) = go bound a ++ go bound b
    go bound (FSwitch s z p nz) = go bound s ++ go bound z ++ go (p : bound) nz
    go bound (FIf c t f) = go bound c ++ go bound t ++ go bound f
    go _ (FRef _) = []

hasRef :: FExpr -> Bool
hasRef (FVar _) = False
hasRef (FLam _ b) = hasRef b
hasRef (FApp f a) = hasRef f || hasRef a
hasRef (FLet _ e1 e2) = hasRef e1 || hasRef e2
hasRef (FPair a b) = hasRef a || hasRef b
hasRef (FLetPair _ _ e1 e2) = hasRef e1 || hasRef e2
hasRef (FNum _) = False
hasRef (FOp2 _ a b) = hasRef a || hasRef b
hasRef (FSwitch s z _ nz) = hasRef s || hasRef z || hasRef nz
hasRef (FIf c t f) = hasRef c || hasRef t || hasRef f
hasRef (FRef _) = True

data LiftState = LiftState
    { lsNextId :: !Int
    , lsNextVar :: !Int
    , lsLifted :: ![(String, CExpr)]
    }

freshVarId :: LiftState -> (Int, LiftState)
freshVarId st = (lsNextVar st, st{lsNextVar = lsNextVar st + 1})

freshSwiId :: LiftState -> (Int, LiftState)
freshSwiId st = (lsNextId st, st{lsNextId = lsNextId st + 1})

-- | Unpack a right-nested pair environment into @fvs@ around @body@.
unpackEnv :: [String] -> String -> FExpr -> FExpr
unpackEnv [] _ body = body
unpackEnv [v] envVar body = FLet v (FVar envVar) body
unpackEnv (v : vs) envVar body =
    let restVar = envVar ++ "_r"
     in FLetPair v restVar (FVar envVar) (unpackEnv vs restVar body)

-- | Pack free variables into a right-nested pair expression.
packEnvC :: [CExpr] -> CExpr
packEnvC [] = CNum' 0
packEnvC [e] = e
packEnvC (e : es) = CPair e (packEnvC es)

-- | Desugar, lift switch branches and recursive inner lambdas into closed templates, and alpha-rename.
liftExpr :: Bool -> [(String, Int)] -> FExpr -> LiftState -> (CExpr, LiftState)
liftExpr _ env (FVar x) st =
    case lookup x env of
        Just vid -> (CVar vid, st)
        Nothing -> error ("Data.GPU.INet.Compile: unbound variable " ++ x)
liftExpr isTopLam env lam@(FLam x b) st0
    | not isTopLam && hasRef b =
        let fvs = freeVarsOf lam
            (cid, st1) = freshSwiId st0
            cloName = "__clo_" ++ show cid
         in case fvs of
                [] ->
                    let (vid, st2) = freshVarId st1
                        (b', st3) = liftExpr False [(x, vid)] b st2
                        st4 = st3{lsLifted = (cloName, CLam vid b') : lsLifted st3}
                     in (CRef' cloName, st4)
                _ ->
                    let envName = "$env_" ++ show cid
                        (vidEnv, st2) = freshVarId st1
                        (bodyC, st3) = liftUnpackBody [(envName, vidEnv)] (unpackEnv fvs envName (FLam x b)) st2
                        st4 = st3{lsLifted = (cloName, CLam vidEnv bodyC) : lsLifted st3}
                        fvExprs = map (lookupFv env) fvs
                     in (CClo cloName (packEnvC fvExprs), st4)
    | otherwise =
        let (vid, st1) = freshVarId st0
            (b', st2) = liftExpr isTopLam ((x, vid) : env) b st1
         in (CLam vid b', st2)
  where
    -- Keep the unpacker `FLet`/`FLetPair` and the single lifted `FLam x` unwrapped,
    -- then switch to `isTopLam = False` inside `b` so nested recursive lambdas also lift lazily.
    liftUnpackBody e (FLet v rhs body) s0 =
        let (rhs', s1) = liftExpr False e rhs s0
            (vid, s2) = freshVarId s1
            (body', s3) = liftUnpackBody ((v, vid) : e) body s2
         in (CLet vid rhs' body', s3)
    liftUnpackBody e (FLetPair v1 v2 rhs body) s0 =
        let (rhs', s1) = liftExpr False e rhs s0
            (vid1, s2) = freshVarId s1
            (vid2, s3) = freshVarId s2
            (body', s4) = liftUnpackBody ((v1, vid1) : (v2, vid2) : e) body s3
         in (CLetPair vid1 vid2 rhs' body', s4)
    liftUnpackBody e (FLam v body) s0 =
        let (vid, s1) = freshVarId s0
            (body', s2) = liftExpr False ((v, vid) : e) body s1
         in (CLam vid body', s2)
    liftUnpackBody e other s0 = liftExpr False e other s0

    lookupFv e name =
        case lookup name e of
            Just vid -> CVar vid
            Nothing -> error ("Data.GPU.INet.Compile: unbound free variable in closure: " ++ name)
liftExpr _ env (FApp f a) st0 =
    let (f', st1) = liftExpr False env f st0
        (a', st2) = liftExpr False env a st1
     in (CApp' f' a', st2)
liftExpr _ env (FLet x e1 e2) st0 =
    let (e1', st1) = liftExpr False env e1 st0
        (vid, st2) = freshVarId st1
        (e2', st3) = liftExpr False ((x, vid) : env) e2 st2
     in (CLet vid e1' e2', st3)
liftExpr _ env (FPair a b) st0 =
    let (a', st1) = liftExpr False env a st0
        (b', st2) = liftExpr False env b st1
     in (CPair a' b', st2)
liftExpr _ env (FLetPair x y e1 e2) st0 =
    let (e1', st1) = liftExpr False env e1 st0
        (vx, st2) = freshVarId st1
        (vy, st3) = freshVarId st2
        (e2', st4) = liftExpr False ((x, vx) : (y, vy) : env) e2 st3
     in (CLetPair vx vy e1' e2', st4)
liftExpr _ _ (FNum n) st = (CNum' n, st)
liftExpr _ env (FOp2 op a b) st0 =
    let (a', st1) = liftExpr False env a st0
        (b', st2) = liftExpr False env b st1
     in (COp2' op a' b', st2)
liftExpr _ env (FIf c t f) st0 =
    liftExpr False env (FSwitch c f "$_" t) st0
liftExpr _ _ (FRef name) st = (CRef' name, st)
liftExpr _ env (FSwitch scrut z p nz) st0 =
    let (scrut', st1) = liftExpr False env scrut st0
        fvs = dedup (freeVarsOf z ++ filter (/= p) (freeVarsOf nz))
        (sid, st2) = freshSwiId st1
     in case fvs of
            [] ->
                if not (hasRef z)
                    then
                        let (z', st3) = liftExpr False env z st2
                            nzName = "__swn_" ++ show sid
                            (nzClosed, st4) = liftExpr True [] (FLam p nz) st3
                            st5 = st4{lsLifted = (nzName, nzClosed) : lsLifted st4}
                         in (CSwiRaw scrut' z' (CRef' nzName), st5)
                    else
                        let zName = "__swz_" ++ show sid
                            nzName = "__swn_" ++ show sid
                            (zClosed, st3) = liftExpr True [] (FLam "$dummy" z) st2
                            (nzClosed, st4) = liftExpr True [] (FLam p (FLam "$dummy" nz)) st3
                            st5 = st4{lsLifted = (zName, zClosed) : (nzName, nzClosed) : lsLifted st4}
                         in (CApp' (CSwiRaw scrut' (CRef' zName) (CRef' nzName)) (CNum' 0), st5)
            _ ->
                let zName = "__swz_" ++ show sid
                    nzName = "__swn_" ++ show sid
                    (zClosed, st3) = liftExpr True [] (foldr FLam z fvs) st2
                    (nzClosed, st4) = liftExpr True [] (FLam p (foldr FLam nz fvs)) st3
                    st5 = st4{lsLifted = (zName, zClosed) : (nzName, nzClosed) : lsLifted st4}
                    fvArgs = map (lookupFv env) fvs
                 in (foldl CApp' (CSwiRaw scrut' (CRef' zName) (CRef' nzName)) fvArgs, st5)
  where
    dedup [] = []
    dedup (x : xs) = x : dedup (filter (/= x) xs)

    lookupFv e name =
        case lookup name e of
            Just vid -> CVar vid
            Nothing -> error ("Data.GPU.INet.Compile: unbound free variable in switch: " ++ name)

--------------------------------------------------------------------------------
-- Strict Int-Keyed Binary Trie (Pure, base-only, O(log n) Arena Builder)
--------------------------------------------------------------------------------

data ITrie a
    = ITEmpty
    | ITLeaf !a
    | ITNode !(ITrie a) !(ITrie a)

iTrieDepth :: Int
iTrieDepth = 24

itInsert :: Int -> Int -> a -> ITrie a -> ITrie a
itInsert 0 _ !v _ = ITLeaf v
itInsert d k !v ITEmpty
    | (k .&. 1) == 0 = ITNode (itInsert (d - 1) (k `shiftR` 1) v ITEmpty) ITEmpty
    | otherwise = ITNode ITEmpty (itInsert (d - 1) (k `shiftR` 1) v ITEmpty)
itInsert d k !v (ITLeaf _)
    | (k .&. 1) == 0 = ITNode (itInsert (d - 1) (k `shiftR` 1) v ITEmpty) ITEmpty
    | otherwise = ITNode ITEmpty (itInsert (d - 1) (k `shiftR` 1) v ITEmpty)
itInsert d k !v (ITNode l r)
    | (k .&. 1) == 0 = ITNode (itInsert (d - 1) (k `shiftR` 1) v l) r
    | otherwise = ITNode l (itInsert (d - 1) (k `shiftR` 1) v r)

itLookup :: Int -> Int -> a -> ITrie a -> a
itLookup _ _ def ITEmpty = def
itLookup _ _ _ (ITLeaf v) = v
itLookup 0 _ def (ITNode _ _) = def
itLookup d k def (ITNode l r)
    | (k .&. 1) == 0 = itLookup (d - 1) (k `shiftR` 1) def l
    | otherwise = itLookup (d - 1) (k `shiftR` 1) def r

itToList :: Int -> a -> ITrie a -> [a]
itToList n def tr = go 0
  where
    go !i
        | i >= n = []
        | otherwise = itLookup iTrieDepth i def tr : go (i + 1)

--------------------------------------------------------------------------------
-- Pass 2: Flat SoA Net Builder with Automatic Linearization (ERA / DUP Trees)
--------------------------------------------------------------------------------

data NetBuild = NetBuild
    { nbNextCell :: !Int
    , nbNextDupLvl :: !Word32
    , nbTags :: !(ITrie Word32)
    , nbPorts :: !(ITrie Word32)
    , nbRefFixups :: ![(Int, String)]
    , nbUses :: !(ITrie [Word32])
    }

emptyNetBuild :: Word32 -> NetBuild
emptyNetBuild dupLvl =
    NetBuild
        { nbNextCell = 0
        , nbNextDupLvl = dupLvl
        , nbTags = ITEmpty
        , nbPorts = ITEmpty
        , nbRefFixups = []
        , nbUses = ITEmpty
        }

allocCell :: Word32 -> Word32 -> NetBuild -> (Word32, NetBuild)
allocCell tag pay nb =
    let cid = nbNextCell nb
        cidW = fromIntegral cid :: Word32
        pBase = cid * 4
        p1 = itInsert iTrieDepth pBase epNone (nbPorts nb)
        p2 = itInsert iTrieDepth (pBase + 1) epNone p1
        p3 = itInsert iTrieDepth (pBase + 2) epNone p2
        p4 = itInsert iTrieDepth (pBase + 3) pay p3
     in ( cidW
        , nb
            { nbNextCell = cid + 1
            , nbTags = itInsert iTrieDepth cid tag (nbTags nb)
            , nbPorts = p4
            }
        )

connectEp :: Word32 -> Word32 -> NetBuild -> NetBuild
connectEp a b nb =
    let p1 = if a == epExt || a == epNone then nbPorts nb else itInsert iTrieDepth (fromIntegral a) b (nbPorts nb)
        p2 = if b == epExt || b == epNone then p1 else itInsert iTrieDepth (fromIntegral b) a p1
     in nb{nbPorts = p2}

addVarUse :: Int -> Word32 -> NetBuild -> NetBuild
addVarUse vid ep nb =
    let cur = itLookup iTrieDepth vid [] (nbUses nb)
     in nb{nbUses = itInsert iTrieDepth vid (ep : cur) (nbUses nb)}

takeVarUses :: Int -> NetBuild -> ([Word32], NetBuild)
takeVarUses vid nb =
    let cur = itLookup iTrieDepth vid [] (nbUses nb)
     in (cur, nb{nbUses = itInsert iTrieDepth vid [] (nbUses nb)})

-- | Build a balanced binary tree of uniquely leveled @DUP@ cells over @uses@ (non-empty).
buildDupTree :: [Word32] -> NetBuild -> (Word32, NetBuild)
buildDupTree [] nb =
    let (e, nb1) = allocCell tagEra 0 nb
     in (packEp e 0, nb1)
buildDupTree [u] nb = (u, nb)
buildDupTree us nb0 =
    let half = length us `div` 2
        (ls, rs) = splitAt half us
        (epL, nb1) = buildDupTree ls nb0
        (epR, nb2) = buildDupTree rs nb1
        lvl = nbNextDupLvl nb2
        (d, nb3) = allocCell (tagDup lvl) 0 (nb2{nbNextDupLvl = lvl + 1})
        nb4 = connectEp (packEp d 1) epL (connectEp (packEp d 2) epR nb3)
     in (packEp d 0, nb4)

-- | Wire binder port @bindEp@ to all collected consumer endpoints of @vid@.
bindVarPort :: Int -> Word32 -> NetBuild -> NetBuild
bindVarPort vid bindEp nb0 =
    let (uses, nb1) = takeVarUses vid nb0
     in case uses of
            [] ->
                let (e, nb2) = allocCell tagEra 0 nb1
                 in connectEp bindEp (packEp e 0) nb2
            [u] -> connectEp bindEp u nb1
            _ ->
                let (dupRoot, nb2) = buildDupTree uses nb1
                 in connectEp bindEp dupRoot nb2

emitCExpr :: Word32 -> CExpr -> NetBuild -> NetBuild
emitCExpr outEp (CVar vid) nb = addVarUse vid outEp nb
emitCExpr outEp (CNum' n) nb0 =
    let (c, nb1) = allocCell tagNum n nb0
     in connectEp outEp (packEp c 0) nb1
emitCExpr outEp (CRef' name) nb0 =
    let (c, nb1) = allocCell tagRef 0 nb0
        nb2 = nb1{nbRefFixups = (fromIntegral c, name) : nbRefFixups nb1}
     in connectEp outEp (packEp c 0) nb2
emitCExpr outEp (CClo name envExpr) nb0 =
    let (c, nb1) = allocCell tagClo 0 nb0
        nb2 = nb1{nbRefFixups = (fromIntegral c, name) : nbRefFixups nb1}
        nb3 = connectEp outEp (packEp c 0) nb2
     in emitCExpr (packEp c 1) envExpr nb3
emitCExpr outEp (CLam vid body) nb0 =
    let (lam, nb1) = allocCell tagCon 0 nb0
        nb2 = connectEp outEp (packEp lam 0) nb1
        nb3 = emitCExpr (packEp lam 2) body nb2
     in bindVarPort vid (packEp lam 1) nb3
emitCExpr outEp (CApp' f a) nb0 =
    let (app, nb1) = allocCell tagCon 0 nb0
        nb2 = connectEp outEp (packEp app 2) nb1
        nb3 = emitCExpr (packEp app 0) f nb2
     in emitCExpr (packEp app 1) a nb3
emitCExpr outEp (CLet vid rhs body) nb0 =
    let nb1 = emitCExpr outEp body nb0
        (uses, nb2) = takeVarUses vid nb1
     in case uses of
            [] ->
                let (e, nb3) = allocCell tagEra 0 nb2
                 in emitCExpr (packEp e 0) rhs nb3
            [u] -> emitCExpr u rhs nb2
            _ ->
                let (dupRoot, nb3) = buildDupTree uses nb2
                 in emitCExpr dupRoot rhs nb3
emitCExpr outEp (CPair a b) nb0 =
    let (p, nb1) = allocCell tagCon 0 nb0
        nb2 = connectEp outEp (packEp p 0) nb1
        nb3 = emitCExpr (packEp p 1) a nb2
     in emitCExpr (packEp p 2) b nb3
emitCExpr outEp (CLetPair vx vy rhs body) nb0 =
    let (d, nb1) = allocCell tagCon 0 nb0
        nb2 = emitCExpr (packEp d 0) rhs nb1
        nb3 = emitCExpr outEp body nb2
        nb4 = bindVarPort vx (packEp d 1) nb3
     in bindVarPort vy (packEp d 2) nb4
emitCExpr outEp (COp2' op a b) nb0 =
    let (o, nb1) = allocCell tagOp2 (opCode op) nb0
        nb2 = connectEp outEp (packEp o 2) nb1
        nb3 = emitCExpr (packEp o 0) a nb2
     in emitCExpr (packEp o 1) b nb3
emitCExpr outEp (CSwiRaw scrut z nz) nb0 =
    let (sw, nb1) = allocCell tagSwi 0 nb0
        (br, nb2) = allocCell tagCon 0 nb1
        nb3 = connectEp outEp (packEp sw 2) (connectEp (packEp sw 1) (packEp br 0) nb2)
        nb4 = emitCExpr (packEp sw 0) scrut nb3
        nb5 = emitCExpr (packEp br 1) z nb4
     in emitCExpr (packEp br 2) nz nb5

--------------------------------------------------------------------------------
-- Pass 3: Template Book Layout, Patching, and Active Pair Discovery
--------------------------------------------------------------------------------

intToNat :: Int -> Nat
intToNat n = go n Zero
  where
    go !k acc
        | k <= 0 = acc
        | otherwise = go (k - 1) (Succ acc)

data BuiltTmpl = BuiltTmpl
    { btName :: String
    , btBase :: !Int
    , btLen :: !Int
    , btTags :: [Word32]
    , btPorts :: [Word32]
    , btFixups :: [(Int, String)]
    }

compileTemplateBook :: Word32 -> [(String, CExpr)] -> ([BuiltTmpl], Int, Int, Word32)
compileTemplateBook startDup defs = go 0 startDup 4 defs []
  where
    go !off !dupLvl !maxLen [] acc = (reverse acc, off, maxLen, dupLvl)
    go !off !dupLvl !maxLen ((name, expr) : rest) acc =
        let nb = emitCExpr epExt expr (emptyNetBuild dupLvl)
            tLen = nbNextCell nb
            tTags = itToList tLen tagFree (nbTags nb)
            tPorts = itToList (tLen * 4) epNone (nbPorts nb)
            tmpl =
                BuiltTmpl
                    { btName = name
                    , btBase = off
                    , btLen = tLen
                    , btTags = tTags
                    , btPorts = tPorts
                    , btFixups = [(off + c, target) | (c, target) <- nbRefFixups nb]
                    }
         in go (off + tLen) (nbNextDupLvl nb) (max maxLen (tLen + 1)) rest (tmpl : acc)

patchPortTrie :: [(String, (Int, Int))] -> [(Int, String)] -> ITrie Word32 -> ITrie Word32
patchPortTrie table fixups tr0 = foldl applyOne tr0 fixups
  where
    applyOne tr (cellIdx, target) =
        case lookup target table of
            Just (base, len) ->
                itInsert iTrieDepth (cellIdx * 4 + 3) (packRefPayload (fromIntegral base) (fromIntegral len)) tr
            Nothing ->
                error ("Data.GPU.INet.Compile: undefined FRef target " ++ target)

discoverLiveActive :: Int -> Int -> ITrie Word32 -> ITrie Word32 -> [Word32]
discoverLiveActive bookEnd totalCells tagTr portTr = go bookEnd []
  where
    go !c acc
        | c >= totalCells = reverse acc
        | otherwise =
            let t = itLookup iTrieDepth c tagFree tagTr
             in if t >= tagEra && t /= tagFwd
                    then
                        let p = itLookup iTrieDepth (c * 4) epNone portTr
                         in if p /= epNone && epSlot p == 0
                                then
                                    let partner = fromIntegral (epCell p) :: Int
                                        pt = itLookup iTrieDepth partner tagFree tagTr
                                     in if c < partner && pt >= tagEra && pt /= tagFwd
                                            then go (c + 1) (fromIntegral partner : fromIntegral c : acc)
                                            else go (c + 1) acc
                                else go (c + 1) acc
                    else go (c + 1) acc

assembleArena ::
    [(String, CExpr)] ->
    [CExpr] ->
    FlatINet
assembleArena allDefs mainExprs =
    let (tmpls, bookEnd, maxTmpl, dupAfterBook) = compileTemplateBook 0 allDefs
        bookTable = [(btName t, (btBase t, btLen t)) | t <- tmpls]
        -- Populate template book into arena [0 .. bookEnd)
        loadBook trTags trPorts [] = (trTags, trPorts)
        loadBook trTags trPorts (t : ts) =
            let trT' = foldl (\tr (i, v) -> itInsert iTrieDepth (btBase t + i) v tr) trTags (zip [0 ..] (btTags t))
                trP' = foldl (\tr (i, v) -> itInsert iTrieDepth (btBase t * 4 + i) v tr) trPorts (zip [0 ..] (btPorts t))
             in loadBook trT' trP' ts
        (bookTagTr, bookPortTr0) = loadBook ITEmpty ITEmpty tmpls
        bookFixups = concatMap btFixups tmpls
        bookPortTr = patchPortTrie bookTable bookFixups bookPortTr0

        -- Compile all root entry expressions into live region [bookEnd .. totalCells)
        initLive =
            NetBuild
                { nbNextCell = bookEnd
                , nbNextDupLvl = dupAfterBook
                , nbTags = bookTagTr
                , nbPorts = bookPortTr
                , nbRefFixups = []
                , nbUses = ITEmpty
                }
        emitRoots [] nb accRoots = (reverse accRoots, nb)
        emitRoots (e : es) nb0 accRoots =
            let (r, nb1) = allocCell tagRoot 0 nb0
                nb2 = emitCExpr (packEp r 0) e nb1
             in emitRoots es nb2 (r : accRoots)
        (rootCells, liveNb) = emitRoots mainExprs initLive []
        finalPortTr = patchPortTrie bookTable (nbRefFixups liveNb) (nbPorts liveNb)
        totalCells = nbNextCell liveNb
        tagsList = itToList totalCells tagFree (nbTags liveNb)
        portsList = itToList (totalCells * 4) epNone finalPortTr
        activeList = discoverLiveActive bookEnd totalCells (nbTags liveNb) finalPortTr
     in FlatINet
            { fiNumRoots = intToNat (length rootCells)
            , fiRootCells = rootCells
            , fiBookEnd = intToNat bookEnd
            , fiMaxTmpl = intToNat maxTmpl
            , fiNumCells = intToNat totalCells
            , fiTags = tagsList
            , fiPorts = portsList
            , fiActive = activeList
            }

liftAllDefs :: [(String, FExpr)] -> LiftState -> ([(String, CExpr)], LiftState)
liftAllDefs [] st = ([], st)
liftAllDefs ((name, expr) : rest) st0 =
    let (cExpr, st1) = liftExpr True [] expr st0
        (rest', st2) = liftAllDefs rest st1
     in ((name, cExpr) : rest', st2)

-- | Compile a single functional program into a flat 32-bit SoA Interaction Net.
compileProgram :: FProg -> FlatINet
compileProgram (FProg defs mainExpr) =
    let st0 = LiftState 0 0 []
        (defsC, st1) = liftAllDefs defs st0
        (mainC, st2) = liftExpr False [] mainExpr st1
        allDefs = defsC ++ reverse (lsLifted st2)
     in assembleArena allDefs [mainC]

{- | Compile a batch of independent entry expressions sharing one read-only
top-level definition book into one contiguous flat SoA GPU arena.
-}
compileBatchPrograms :: [(String, FExpr)] -> [FExpr] -> FlatINet
compileBatchPrograms defs exprs =
    let st0 = LiftState 0 0 []
        (defsC, st1) = liftAllDefs defs st0
        liftMany [] st = ([], st)
        liftMany (e : es) stA =
            let (eC, stB) = liftExpr False [] e stA
                (esC, stC) = liftMany es stB
             in (eC : esC, stC)
        (mainsC, st2) = liftMany exprs st1
        allDefs = defsC ++ reverse (lsLifted st2)
     in assembleArena allDefs mainsC

--------------------------------------------------------------------------------
-- Standard Haskell Reference Evaluator (Big-Step Verification Oracle)
--------------------------------------------------------------------------------

-- | Semantic values produced by 'evalFProg'.
data FVal
    = VNum !Word32
    | VPair !FVal !FVal
    | VClosure (FVal -> FVal)

-- | Evaluate a functional program in standard Haskell for semantic parity testing.
evalFProg :: FProg -> FVal
evalFProg (FProg defs mainExpr) = eval [] mainExpr
  where
    defMap = [(k, eval [] e) | (k, e) <- defs]

    eval env (FVar x) =
        case lookup x env of
            Just v -> v
            Nothing -> error ("evalFProg: unbound variable " ++ x)
    eval env (FLam x b) = VClosure (\arg -> eval ((x, arg) : env) b)
    eval env (FApp f a) =
        case eval env f of
            VClosure g -> g (eval env a)
            _ -> error "evalFProg: applied non-function"
    eval env (FLet x e1 e2) =
        let !v1 = eval env e1
         in eval ((x, v1) : env) e2
    eval env (FPair a b) =
        let !va = eval env a
            !vb = eval env b
         in VPair va vb
    eval env (FLetPair x y e1 e2) =
        case eval env e1 of
            VPair va vb -> eval ((x, va) : (y, vb) : env) e2
            _ -> error "evalFProg: destructured non-pair"
    eval _ (FNum n) = VNum n
    eval env (FOp2 op a b) =
        case (eval env a, eval env b) of
            (VNum x, VNum y) -> VNum (evalFOp op x y)
            _ -> error "evalFProg: non-numeric operand to FOp2"
    eval env (FSwitch s z p nz) =
        case eval env s of
            VNum 0 -> eval env z
            VNum k -> eval ((p, VNum (k - 1)) : env) nz
            _ -> error "evalFProg: non-numeric scrutinee to FSwitch"
    eval env (FIf c t f) =
        case eval env c of
            VNum 0 -> eval env f
            VNum _ -> eval env t
            _ -> error "evalFProg: non-numeric condition to FIf"
    eval _ (FRef name) =
        case lookup name defMap of
            Just v -> v
            Nothing -> error ("evalFProg: undefined FRef " ++ name)
