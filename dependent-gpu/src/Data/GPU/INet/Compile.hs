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

    -- * Substructural linear-tier classification
    CombTier (..),
    countVarUses,
    classifyExprTier,
    classifyProgTier,

    -- * MicroHs / SKI combinator front-end
    CombOp (..),
    CombExpr (..),
    lowerComb,

    -- * Compilation to flat 32-bit SoA Interaction Nets
    CombLoweringMode (..),
    compileProgram,
    compileProgramWith,
    compileBatchPrograms,
    compileBatchProgramsWith,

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
    opLtR,
    opMax,
    opMin,
    opMul,
    opOr,
    opShl,
    opShlR,
    opShr,
    opShrR,
    opSub,
    opXor,
    packEp,
    packRefPayload,
    packScInst,
    scLoadImm,
    scMov,
    scSelect,
    tagClo,
    tagCon,
    tagDup,
    tagEra,
    tagFree,
    tagFwd,
    tagNum,
    tagOp1Base,
    tagOp2,
    tagRef,
    tagRoot,
    tagSc1,
    tagSc2,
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

-- | Lowering mode selecting pure Interaction Combinators vs hardware GPU ALU cells.
data CombLoweringMode
    = {- | Lower strictly pure combinators (@CON@/@DUP@/@ERA@/@REF@/@CLO@) with zero
      @NUM@/@OP2@/@SWI@/@SC1@/@SC2@ hardware cells and zero scalar bytecode, suitable
      for graph rendering and pure GoI pipelines.
      -}
      PureCombinators
    | {- | Lower integer/character literals, arithmetic/comparison primitives, and
      hoisted straight-line scalar supercombinators to unboxed 32-bit GPU cells.
      -}
      HardwarePrimops
    deriving (Eq, Show)

{- | Substructural combinator tier mirroring linear usage classification:

  * 'TierBCI': linear (every binder used exactly once -> zero @DUP@, zero @ERA@).
  * 'TierBCK': affine (every binder used at most once -> zero @DUP@).
  * 'TierBCIW': relevant (every binder used at least once -> zero @ERA@).
  * 'TierSKI': unrestricted (both discarding and duplicating binders present).
-}
data CombTier
    = TierBCI
    | TierBCK
    | TierBCIW
    | TierSKI
    deriving (Eq, Ord, Show)

-- | Count exact lexical free occurrences of @name@ inside @expr@.
countVarUses :: String -> FExpr -> Int
countVarUses x (FVar y) = if x == y then 1 else 0
countVarUses x (FLam y b) = if x == y then 0 else countVarUses x b
countVarUses x (FApp f a) = countVarUses x f + countVarUses x a
countVarUses x (FLet y r b) = countVarUses x r + if x == y then 0 else countVarUses x b
countVarUses x (FPair a b) = countVarUses x a + countVarUses x b
countVarUses x (FLetPair y z r b) = countVarUses x r + if x == y || x == z then 0 else countVarUses x b
countVarUses _ (FNum _) = 0
countVarUses x (FOp2 _ a b) = countVarUses x a + countVarUses x b
countVarUses x (FSwitch s z p nz) =
    countVarUses x s + countVarUses x z + if x == p then 0 else countVarUses x nz
countVarUses x (FIf c t f) = countVarUses x c + countVarUses x t + countVarUses x f
countVarUses _ (FRef _) = 0

binderUsageFlags :: FExpr -> (Bool, Bool)
binderUsageFlags = go
  where
    comb (d1, u1) (d2, u2) = (d1 || d2, u1 || u2)
    flagFor n = (n == 0, n >= 2)

    go (FVar _) = (False, False)
    go (FLam x b) = comb (flagFor (countVarUses x b)) (go b)
    go (FApp f a) = comb (go f) (go a)
    go (FLet x r b) = comb (flagFor (countVarUses x b)) (comb (go r) (go b))
    go (FPair a b) = comb (go a) (go b)
    go (FLetPair x y r b) =
        comb (flagFor (countVarUses x b))
            $ comb (flagFor (countVarUses y b))
            $ comb (go r) (go b)
    go (FNum _) = (False, False)
    go (FOp2 _ a b) = comb (go a) (go b)
    go (FSwitch s z p nz) =
        comb (flagFor (countVarUses p nz)) $
            comb (go s) (comb (go z) (go nz))
    go (FIf c t f) = comb (True, False) (comb (go c) (comb (go t) (go f)))
    go (FRef _) = (False, False)

flagsToTier :: (Bool, Bool) -> CombTier
flagsToTier (False, False) = TierBCI
flagsToTier (True, False) = TierBCK
flagsToTier (False, True) = TierBCIW
flagsToTier (True, True) = TierSKI

-- | Classify an 'FExpr' into its exact substructural tier ('TierBCI', 'TierBCK', 'TierBCIW', or 'TierSKI').
classifyExprTier :: FExpr -> CombTier
classifyExprTier = flagsToTier . binderUsageFlags

-- | Classify an entire 'FProg' (all top-level definitions plus entry expression) into its 'CombTier'.
classifyProgTier :: FProg -> CombTier
classifyProgTier (FProg defs mainExpr) =
    let comb (d1, u1) (d2, u2) = (d1 || d2, u1 || u2)
        allFlags = foldl (\acc (_, e) -> comb acc (binderUsageFlags e)) (binderUsageFlags mainExpr) defs
     in flagsToTier allFlags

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
    | COp1' !Word32 !Word32 CExpr
    | COp2' FOp CExpr CExpr
    | CSelect' CExpr CExpr CExpr
    | CSc1' ![Word32] CExpr
    | CSc2' !Int ![Word32] CExpr CExpr
    | CSwiRaw CExpr CExpr CExpr
    | CRef' String
    | CClo String CExpr

{- Note [Compile-Time OP1 Fusion and Linear Redex Contraction]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
`optCExpr` runs after switch lifting and before net emission to eliminate
redundant allocations and interactions without duplicating work:
  * Immediate-operand fusion lowers `FOp2 op (FNum k) e` and `FOp2 op e (FNum k)`
    into a single curried `OP1` cell (using commutative swaps, two's-complement
    addition for right-immediate subtraction, and right-immediate opcodes
    `opShrR`, `opShlR`, `opLtR`). This saves one `NUM` cell and one interaction
    per constant-operand ALU operation.
  * Constant folding evaluates `OP2` and `OP1` on literal `CNum'` operands and
    removes zero-discard algebraic identities (`+ 0`, `- 0`, `* 1`, `^ 0`, `| 0`,
    `>> 0`, `<< 0`).
  * Static redex contraction lowers `(CLam v body) arg` to `CLet v arg body`
    and `CLetPair x y (CPair a b) body` to nested `CLet`, avoiding immediate
    `CON-CON` collisions while preserving call-by-need sharing via `DUP` trees.
  * Trivial `CLet` propagation substitutes atomic `CVar` / `CNum'` bindings and
    drops dead pure values (`CVar`, `CNum'`, `CRef'`, `CLam`).
-}

evalOp1Code :: Word32 -> Word32 -> Word32 -> Word32
evalOp1Code op x y
    | op == opAdd = evalFOp FAdd x y
    | op == opSub = evalFOp FSub x y
    | op == opMul = evalFOp FMul x y
    | op == opXor = evalFOp FXor x y
    | op == opAnd = evalFOp FAnd x y
    | op == opOr = evalFOp FOr x y
    | op == opLt = evalFOp FLt x y
    | op == opEq = evalFOp FEq x y
    | op == opShr = evalFOp FShr x y
    | op == opShl = evalFOp FShl x y
    | op == opMin = evalFOp FMin x y
    | op == opMax = evalFOp FMax x y
    | op == opShrR = evalFOp FShr y x
    | op == opShlR = evalFOp FShl y x
    | otherwise = evalFOp FLt y x

isPureValC :: CExpr -> Bool
isPureValC (CVar _) = True
isPureValC (CNum' _) = True
isPureValC (CRef' _) = True
isPureValC (CLam _ _) = True
isPureValC (CClo _ e) = isPureValC e
isPureValC (CPair a b) = isPureValC a && isPureValC b
isPureValC _ = False

varCountC :: Int -> CExpr -> Int
varCountC v (CVar u) = if u == v then 1 else 0
varCountC v (CLam u b) = if u == v then 0 else varCountC v b
varCountC v (CApp' f a) = varCountC v f + varCountC v a
varCountC v (CLet u r b) = varCountC v r + if u == v then 0 else varCountC v b
varCountC v (CPair a b) = varCountC v a + varCountC v b
varCountC v (CLetPair x y r b) = varCountC v r + if x == v || y == v then 0 else varCountC v b
varCountC _ (CNum' _) = 0
varCountC v (COp1' _ _ a) = varCountC v a
varCountC v (COp2' _ a b) = varCountC v a + varCountC v b
varCountC v (CSelect' c t f) = varCountC v c + varCountC v t + varCountC v f
varCountC v (CSc1' _ a) = varCountC v a
varCountC v (CSc2' _ _ a b) = varCountC v a + varCountC v b
varCountC v (CSwiRaw s z nz) = varCountC v s + varCountC v z + varCountC v nz
varCountC _ (CRef' _) = 0
varCountC v (CClo _ e) = varCountC v e

mkOptOp1 :: Word32 -> Word32 -> CExpr -> CExpr
mkOptOp1 op k (CNum' y) = CNum' (evalOp1Code op k y)
mkOptOp1 op k e = COp1' op k e

mkOptOp2 :: FOp -> CExpr -> CExpr -> CExpr
mkOptOp2 op (CNum' x) (CNum' y) = CNum' (evalFOp op x y)
mkOptOp2 FAdd (CNum' 0) b = b
mkOptOp2 FAdd a (CNum' 0) = a
mkOptOp2 FSub a (CNum' 0) = a
mkOptOp2 FMul (CNum' 1) b = b
mkOptOp2 FMul a (CNum' 1) = a
mkOptOp2 FXor (CNum' 0) b = b
mkOptOp2 FXor a (CNum' 0) = a
mkOptOp2 FOr (CNum' 0) b = b
mkOptOp2 FOr a (CNum' 0) = a
mkOptOp2 FShr a (CNum' y) | (y .&. 31) == 0 = a
mkOptOp2 FShl a (CNum' y) | (y .&. 31) == 0 = a
mkOptOp2 op (CNum' x) b = COp1' (opCode op) x b
mkOptOp2 op a (CNum' y) = case op of
    FAdd -> COp1' opAdd y a
    FSub -> COp1' opAdd (0 - y) a
    FMul -> COp1' opMul y a
    FXor -> COp1' opXor y a
    FAnd -> COp1' opAnd y a
    FOr -> COp1' opOr y a
    FEq -> COp1' opEq y a
    FMin -> COp1' opMin y a
    FMax -> COp1' opMax y a
    FShr -> COp1' opShrR y a
    FShl -> COp1' opShlR y a
    FLt -> COp1' opLtR y a
mkOptOp2 op a b = COp2' op a b

optCExpr :: CExpr -> CExpr
optCExpr = go []
  where
    go env (CVar v) =
        case lookup v env of
            Just e -> e
            Nothing -> CVar v
    go env (CLam v b) = CLam v (go (filter ((/= v) . fst) env) b)
    go env (CApp' f a) =
        let a' = go env a
         in appOpt (go env f) a'
      where
        appOpt (CLam v b) arg = bindLet [] v arg b
        appOpt (CLet v r b) arg = CLet v r (appOpt b arg)
        appOpt f' arg = CApp' f' arg
    go env (CLet v r b) =
        let r' = go env r
         in bindLet env v r' b
    go env (CPair a b) = CPair (go env a) (go env b)
    go env (CLetPair x y r b) =
        case go env r of
            CPair a b0 -> bindLet env x a (CLet y b0 b)
            r' -> CLetPair x y r' (go (filter (\(k, _) -> k /= x && k /= y) env) b)
    go _ (CNum' n) = CNum' n
    go env (COp1' op k a) = mkOptOp1 op k (go env a)
    go env (COp2' op a b) = mkOptOp2 op (go env a) (go env b)
    go env (CSelect' c t f) =
        let c' = go env c
            t' = go env t
            f' = go env f
         in case c' of
                CNum' 0 -> f'
                CNum' _ -> t'
                _ -> CSelect' c' t' f'
    go env (CSc1' code a) = CSc1' code (go env a)
    go env (CSc2' fnId code a b) = CSc2' fnId code (go env a) (go env b)
    go env (CSwiRaw s z nz) =
        let s' = go env s
            z' = go env z
            nz' = go env nz
         in case s' of
                CNum' 0 | isPureValC nz' -> z'
                CNum' k | k > 0 && isPureValC z' -> go [] (CApp' nz' (CNum' (k - 1)))
                _ -> CSwiRaw s' z' nz'
    go _ (CRef' name) = CRef' name
    go env (CClo name e) = CClo name (go env e)

    -- Bind an already-optimized `rhs` to `v` in an unoptimized `body` under `env`.
    -- Linear `CLam` bindings (`usage == 1`) inline directly without duplicating work
    -- or breaking alpha-uniqueness, contracting composed combinator pipelines (`B`/`C`/`S'`).
    bindLet env v rhs body =
        case rhs of
            CVar _ -> go ((v, rhs) : filter ((/= v) . fst) env) body
            CNum' _ -> go ((v, rhs) : filter ((/= v) . fst) env) body
            CLam _ _
                | varCountC v body <= 1 ->
                    go ((v, rhs) : filter ((/= v) . fst) env) body
            _ ->
                let body' = go (filter ((/= v) . fst) env) body
                 in if varCountC v body' == 0 && isPureValC rhs
                        then body'
                        else CLet v rhs body'

{- Note [Scalar Supercombinator Hoisting and 4-Register Bytecode]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In `HardwarePrimops` mode, straight-line closed-body 1-arg and 2-arg `Word32`
subexpressions with at least two scalar operations (`COp1'`, `COp2'`,
`CSelect'`, `CLet`, `CNum'`, `CVar`) are automatically hoisted into fused
register-only scalar supercombinators (`CSc1'` / `CSc2'`).

Each hoisted expression compiles into a compact 4-register (`r0..r3`) bytecode
sequence stored in `FlatINet.fiScalarCode` and executed in a single GPU
interaction with zero heap allocations and zero intermediate DRAM cells.
Liveness tracking reuses dead registers (for example across sequential `CLet`
rounds in a hash mixer) and falls back cleanly to ordinary `OP1`/`OP2`/`SWI`
cells whenever an expression exceeds 4 live registers, 128 bytecode words, or
16 distinct 2-arg scalar functions. Under `PureCombinators` mode, this pass is
skipped completely so `fiScalarCode` stays empty.
-}

isPureScalarC :: CExpr -> Bool
isPureScalarC (CVar _) = True
isPureScalarC (CNum' _) = True
isPureScalarC (COp1' _ _ a) = isPureScalarC a
isPureScalarC (COp2' _ a b) = isPureScalarC a && isPureScalarC b
isPureScalarC (CSelect' c t f) = isPureScalarC c && isPureScalarC t && isPureScalarC f
isPureScalarC (CLet _ r b) = isPureScalarC r && isPureScalarC b
isPureScalarC _ = False

scalarOpCountC :: CExpr -> Int
scalarOpCountC (CVar _) = 0
scalarOpCountC (CNum' _) = 0
scalarOpCountC (COp1' _ _ a) = 1 + scalarOpCountC a
scalarOpCountC (COp2' _ a b) = 1 + scalarOpCountC a + scalarOpCountC b
scalarOpCountC (CSelect' c t f) = 1 + scalarOpCountC c + scalarOpCountC t + scalarOpCountC f
scalarOpCountC (CLet _ r b) = scalarOpCountC r + scalarOpCountC b
scalarOpCountC _ = 0

freeVarsC :: CExpr -> [Int]
freeVarsC = dedupI . go []
  where
    dedupI [] = []
    dedupI (x : xs) = x : dedupI (filter (/= x) xs)

    go bound (CVar v) = if v `elem` bound then [] else [v]
    go _ (CNum' _) = []
    go bound (COp1' _ _ a) = go bound a
    go bound (COp2' _ a b) = go bound a ++ go bound b
    go bound (CSelect' c t f) = go bound c ++ go bound t ++ go bound f
    go bound (CLet v r b) = go bound r ++ go (v : bound) b
    go _ _ = []

unionW32 :: [Word32] -> [Word32] -> [Word32]
unionW32 xs ys = xs ++ filter (`notElem` xs) ys

liveRegsOf :: [(Int, Word32)] -> CExpr -> [Word32]
liveRegsOf env expr =
    let fvs = freeVarsC expr
        lookupRegs [] = []
        lookupRegs (v : vs) = case lookup v env of
            Just r -> r : lookupRegs vs
            Nothing -> lookupRegs vs
     in unionW32 [] (lookupRegs fvs)

pickFreeReg :: [Word32] -> [Word32] -> Maybe Word32
pickFreeReg [] _ = Nothing
pickFreeReg (r : rs) busy
    | r `elem` busy = pickFreeReg rs busy
    | otherwise = Just r

isCommOpW32 :: Word32 -> Bool
isCommOpW32 op =
    op == opAdd
        || op == opMul
        || op == opXor
        || op == opAnd
        || op == opOr
        || op == opEq
        || op == opMin
        || op == opMax

compileScalarInto :: Word32 -> [Word32] -> [(Int, Word32)] -> CExpr -> Maybe [Word32]
compileScalarInto dst pinned env expr = case expr of
    CVar v -> do
        r <- lookup v env
        pure (if r == dst then [] else [packScInst scMov 0 dst r 0 0])
    CNum' k ->
        pure [packScInst scLoadImm 0 dst 0 0 0, k]
    COp1' op1 k arg ->
        let emitImm opUse = case arg of
                CVar v -> do
                    r <- lookup v env
                    pure [packScInst opUse 1 dst r 0 0, k]
                _ -> do
                    cArg <- compileScalarInto dst pinned env arg
                    pure (cArg ++ [packScInst opUse 1 dst dst 0 0, k])
         in if op1 == opShrR
                then emitImm opShr
                else
                    if op1 == opShlR
                        then emitImm opShl
                        else
                            if op1 == opLtR
                                then emitImm opLt
                                else
                                    if isCommOpW32 op1
                                        then emitImm op1
                                        else case arg of
                                            CVar v -> do
                                                r <- lookup v env
                                                if r /= dst
                                                    then pure [packScInst scLoadImm 0 dst 0 0 0, k, packScInst op1 0 dst dst r 0]
                                                    else do
                                                        tmp <- pickFreeReg [0, 1, 2, 3] (dst : pinned)
                                                        pure [packScInst scLoadImm 0 tmp 0 0 0, k, packScInst op1 0 dst tmp r 0]
                                            _ -> do
                                                tmp <- pickFreeReg [0, 1, 2, 3] (dst : pinned)
                                                cArg <- compileScalarInto tmp (dst : pinned) env arg
                                                pure (cArg ++ [packScInst scLoadImm 0 dst 0 0 0, k, packScInst op1 0 dst dst tmp 0])
    COp2' op a (CNum' k) ->
        case a of
            CVar v -> do
                r <- lookup v env
                pure [packScInst (opCode op) 1 dst r 0 0, k]
            _ -> do
                cA <- compileScalarInto dst pinned env a
                pure (cA ++ [packScInst (opCode op) 1 dst dst 0 0, k])
    COp2' op a b ->
        let opW = opCode op
            liveB = liveRegsOf env b
            liveA = liveRegsOf env a
         in case b of
                CVar vb -> do
                    rb <- lookup vb env
                    if dst /= rb
                        then do
                            cA <- compileScalarInto dst (unionW32 [rb] pinned) env a
                            pure (cA ++ [packScInst opW 0 dst dst rb 0])
                        else case a of
                            CVar va -> do
                                ra <- lookup va env
                                pure [packScInst opW 0 dst ra rb 0]
                            _ -> do
                                tmp <- pickFreeReg [0, 1, 2, 3] (dst : unionW32 [rb] pinned)
                                cA <- compileScalarInto tmp (unionW32 [dst, rb] pinned) env a
                                pure (cA ++ [packScInst opW 0 dst tmp rb 0])
                _ -> case a of
                    CVar va -> do
                        ra <- lookup va env
                        if dst /= ra
                            then do
                                cB <- compileScalarInto dst (unionW32 [ra] pinned) env b
                                pure (cB ++ [packScInst opW 0 dst ra dst 0])
                            else do
                                tmp <- pickFreeReg [0, 1, 2, 3] (dst : unionW32 [ra] pinned)
                                cB <- compileScalarInto tmp (unionW32 [dst, ra] pinned) env b
                                pure (cB ++ [packScInst opW 0 dst ra tmp 0])
                    _ ->
                        if dst `notElem` liveB
                            then do
                                cA <- compileScalarInto dst (unionW32 pinned liveB) env a
                                tmp <- pickFreeReg [0, 1, 2, 3] (dst : pinned)
                                cB <- compileScalarInto tmp (dst : pinned) env b
                                pure (cA ++ cB ++ [packScInst opW 0 dst dst tmp 0])
                            else
                                if dst `notElem` liveA
                                    then do
                                        cB <- compileScalarInto dst (unionW32 pinned liveA) env b
                                        tmp <- pickFreeReg [0, 1, 2, 3] (dst : pinned)
                                        cA <- compileScalarInto tmp (dst : pinned) env a
                                        pure (cB ++ cA ++ [packScInst opW 0 dst tmp dst 0])
                                    else do
                                        tmp <- pickFreeReg [0, 1, 2, 3] (dst : unionW32 pinned liveB)
                                        cA <- compileScalarInto tmp (unionW32 pinned liveB) env a
                                        cB <- compileScalarInto dst (tmp : pinned) env b
                                        pure (cA ++ cB ++ [packScInst opW 0 dst tmp dst 0])
    CLet v rhs body -> do
        let envRest = filter ((/= v) . fst) env
            liveBody = liveRegsOf envRest body
        rV <- pickFreeReg (dst : filter (/= dst) [0, 1, 2, 3]) (unionW32 pinned liveBody)
        cRhs <- compileScalarInto rV (unionW32 pinned liveBody) env rhs
        cBody <- compileScalarInto dst pinned ((v, rV) : envRest) body
        pure (cRhs ++ cBody)
    CSelect' c t f -> do
        let liveTF = unionW32 (liveRegsOf env t) (liveRegsOf env f)
            liveF = liveRegsOf env f
        (rc, cC) <- case c of
            CVar vc -> do
                r <- lookup vc env
                pure (r, [])
            _ -> do
                r <- pickFreeReg [0, 1, 2, 3] (unionW32 pinned liveTF)
                code <- compileScalarInto r (unionW32 pinned liveTF) env c
                pure (r, code)
        (rt, cT) <- case t of
            CVar vt -> do
                r <- lookup vt env
                pure (r, [])
            _ -> do
                r <- pickFreeReg [0, 1, 2, 3] (unionW32 (rc : pinned) liveF)
                code <- compileScalarInto r (unionW32 (rc : pinned) liveF) env t
                pure (r, code)
        (rf, cF) <- case f of
            CVar vf -> do
                r <- lookup vf env
                pure (r, [])
            _ -> do
                let busyF = rc : rt : pinned
                r <- pickFreeReg (dst : filter (/= dst) [0, 1, 2, 3]) busyF
                code <- compileScalarInto r busyF env f
                pure (r, code)
        pure (cC ++ cT ++ cF ++ [packScInst scSelect 0 dst rt rf rc])
    _ -> Nothing

compileScalarBody :: [Int] -> CExpr -> Maybe [Word32]
compileScalarBody params expr =
    let initEnv = zip params [0 ..]
     in case compileScalarInto 0 [] initEnv expr of
            Just code | not (null code) && length code <= 128 -> Just code
            _ -> Nothing

-- | Hoist closed 1-arg and 2-arg pure scalar subexpressions into fused register bytecode.
hoistScalarCExpr :: CExpr -> [[Word32]] -> (CExpr, [[Word32]])
hoistScalarCExpr expr sc2Tab0
    | isPureScalarC expr && scalarOpCountC expr >= 2 =
        case freeVarsC expr of
            [v0] -> case compileScalarBody [v0] expr of
                Just code -> (CSc1' code (CVar v0), sc2Tab0)
                Nothing -> descend expr sc2Tab0
            [v0, v1] -> case compileScalarBody [v0, v1] expr of
                Just code -> case findIdx 0 code sc2Tab0 of
                    Just idx -> (CSc2' idx code (CVar v0) (CVar v1), sc2Tab0)
                    Nothing
                        | length sc2Tab0 < 16 ->
                            let idx = length sc2Tab0
                             in (CSc2' idx code (CVar v0) (CVar v1), sc2Tab0 ++ [code])
                        | otherwise -> descend expr sc2Tab0
                Nothing -> descend expr sc2Tab0
            _ -> descend expr sc2Tab0
    | otherwise = descend expr sc2Tab0
  where
    findIdx _ _ [] = Nothing
    findIdx !i x (y : ys)
        | x == y = Just i
        | otherwise = findIdx (i + 1) x ys

    descend (CLam v b) tab =
        let (b', tab1) = hoistScalarCExpr b tab
         in (CLam v b', tab1)
    descend (CApp' f a) tab =
        let (f', tab1) = hoistScalarCExpr f tab
            (a', tab2) = hoistScalarCExpr a tab1
         in (CApp' f' a', tab2)
    descend (CLet v r b) tab =
        let (r', tab1) = hoistScalarCExpr r tab
            (b', tab2) = hoistScalarCExpr b tab1
         in (CLet v r' b', tab2)
    descend (CPair a b) tab =
        let (a', tab1) = hoistScalarCExpr a tab
            (b', tab2) = hoistScalarCExpr b tab1
         in (CPair a' b', tab2)
    descend (CLetPair x y r b) tab =
        let (r', tab1) = hoistScalarCExpr r tab
            (b', tab2) = hoistScalarCExpr b tab1
         in (CLetPair x y r' b', tab2)
    descend (COp1' op k a) tab =
        let (a', tab1) = hoistScalarCExpr a tab
         in (COp1' op k a', tab1)
    descend (COp2' op a b) tab =
        let (a', tab1) = hoistScalarCExpr a tab
            (b', tab2) = hoistScalarCExpr b tab1
         in (COp2' op a' b', tab2)
    descend (CSelect' c t f) tab =
        let (c', tab1) = hoistScalarCExpr c tab
            (t', tab2) = hoistScalarCExpr t tab1
            (f', tab3) = hoistScalarCExpr f tab2
         in (CSelect' c' t' f', tab3)
    descend (CSwiRaw s z nz) tab =
        let (s', tab1) = hoistScalarCExpr s tab
            (z', tab2) = hoistScalarCExpr z tab1
            (nz', tab3) = hoistScalarCExpr nz tab2
         in (CSwiRaw s' z' nz', tab3)
    descend (CClo name e) tab =
        let (e', tab1) = hoistScalarCExpr e tab
         in (CClo name e', tab1)
    descend other tab = (other, tab)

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

isPureScalarF :: FExpr -> Bool
isPureScalarF (FVar _) = True
isPureScalarF (FNum _) = True
isPureScalarF (FOp2 _ a b) = isPureScalarF a && isPureScalarF b
isPureScalarF (FLet _ r b) = isPureScalarF r && isPureScalarF b
isPureScalarF (FIf c t f) = isPureScalarF c && isPureScalarF t && isPureScalarF f
isPureScalarF _ = False

isPureHeadF :: FExpr -> Bool
isPureHeadF (FRef _) = True
isPureHeadF (FApp h a) = isPureHeadF h && isPureScalarF a
isPureHeadF _ = False

-- Sound factoring of `FIf` around shared pure heads/tails with total scalar args.
factorIfF :: FExpr -> FExpr -> FExpr -> Maybe FExpr
factorIfF c (FApp f1 a1) (FApp f2 a2)
    | a1 == a2 && isPureScalarF a1 = Just (FApp (FIf c f1 f2) a1)
    | f1 == f2 && isPureHeadF f1 && isPureScalarF a1 && isPureScalarF a2 =
        Just (FApp f1 (FIf c a1 a2))
factorIfF _ _ _ = Nothing

-- | Desugar, lift switch branches and recursive inner lambdas into closed templates, and alpha-rename.
liftExpr :: CombLoweringMode -> Bool -> [(String, Int)] -> FExpr -> LiftState -> (CExpr, LiftState)
liftExpr _ _ env (FVar x) st =
    case lookup x env of
        Just vid -> (CVar vid, st)
        Nothing -> error ("Data.GPU.INet.Compile: unbound variable " ++ x)
liftExpr mode isTopLam env lam@(FLam x b) st0
    | not isTopLam && hasRef b =
        let fvs = freeVarsOf lam
            (cid, st1) = freshSwiId st0
            cloName = "__clo_" ++ show cid
         in case fvs of
                [] ->
                    let (vid, st2) = freshVarId st1
                        (b', st3) = liftExpr mode False [(x, vid)] b st2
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
            (b', st2) = liftExpr mode isTopLam ((x, vid) : env) b st1
         in (CLam vid b', st2)
  where
    -- Keep the unpacker `FLet`/`FLetPair` and the single lifted `FLam x` unwrapped,
    -- then switch to `isTopLam = False` inside `b` so nested recursive lambdas also lift lazily.
    liftUnpackBody e (FLet v rhs body) s0 =
        let (rhs', s1) = liftExpr mode False e rhs s0
            (vid, s2) = freshVarId s1
            (body', s3) = liftUnpackBody ((v, vid) : e) body s2
         in (CLet vid rhs' body', s3)
    liftUnpackBody e (FLetPair v1 v2 rhs body) s0 =
        let (rhs', s1) = liftExpr mode False e rhs s0
            (vid1, s2) = freshVarId s1
            (vid2, s3) = freshVarId s2
            (body', s4) = liftUnpackBody ((v1, vid1) : (v2, vid2) : e) body s3
         in (CLetPair vid1 vid2 rhs' body', s4)
    liftUnpackBody e (FLam v body) s0 =
        let (vid, s1) = freshVarId s0
            (body', s2) = liftExpr mode False ((v, vid) : e) body s1
         in (CLam vid body', s2)
    liftUnpackBody e other s0 = liftExpr mode False e other s0

    lookupFv e name =
        case lookup name e of
            Just vid -> CVar vid
            Nothing -> error ("Data.GPU.INet.Compile: unbound free variable in closure: " ++ name)
liftExpr mode _ env (FApp f a) st0 =
    let (f', st1) = liftExpr mode False env f st0
        (a', st2) = liftExpr mode False env a st1
     in (CApp' f' a', st2)
liftExpr mode _ env (FLet x e1 e2) st0 =
    let (e1', st1) = liftExpr mode False env e1 st0
        (vid, st2) = freshVarId st1
        (e2', st3) = liftExpr mode False ((x, vid) : env) e2 st2
     in (CLet vid e1' e2', st3)
liftExpr mode _ env (FPair a b) st0 =
    let (a', st1) = liftExpr mode False env a st0
        (b', st2) = liftExpr mode False env b st1
     in (CPair a' b', st2)
liftExpr mode _ env (FLetPair x y e1 e2) st0 =
    let (e1', st1) = liftExpr mode False env e1 st0
        (vx, st2) = freshVarId st1
        (vy, st3) = freshVarId st2
        (e2', st4) = liftExpr mode False ((x, vx) : (y, vy) : env) e2 st3
     in (CLetPair vx vy e1' e2', st4)
liftExpr _ _ _ (FNum n) st = (CNum' n, st)
liftExpr mode _ env (FOp2 op a b) st0 =
    let (a', st1) = liftExpr mode False env a st0
        (b', st2) = liftExpr mode False env b st1
     in (COp2' op a' b', st2)
liftExpr mode _ env (FIf c t f) st0 = case mode of
    HardwarePrimops
        | Just factored <- factorIfF c t f -> liftExpr mode False env factored st0
        | isPureScalarF c && isPureScalarF t && isPureScalarF f ->
            let (c', st1) = liftExpr mode False env c st0
                (t', st2) = liftExpr mode False env t st1
                (f', st3) = liftExpr mode False env f st2
             in (CSelect' c' t' f', st3)
    _ -> liftExpr mode False env (FSwitch c f "$_" t) st0
liftExpr _ _ _ (FRef name) st = (CRef' name, st)
liftExpr mode _ env (FSwitch scrut z p nz) st0 =
    let (scrut', st1) = liftExpr mode False env scrut st0
        fvs = dedup (freeVarsOf z ++ filter (/= p) (freeVarsOf nz))
        (sid, st2) = freshSwiId st1
     in case fvs of
            [] ->
                if not (hasRef z)
                    then
                        let (z', st3) = liftExpr mode False env z st2
                            nzName = "__swn_" ++ show sid
                            (nzClosed, st4) = liftExpr mode True [] (FLam p nz) st3
                            st5 = st4{lsLifted = (nzName, nzClosed) : lsLifted st4}
                         in (CSwiRaw scrut' z' (CRef' nzName), st5)
                    else
                        let zName = "__swz_" ++ show sid
                            nzName = "__swn_" ++ show sid
                            (zClosed, st3) = liftExpr mode True [] (FLam "$dummy" z) st2
                            (nzClosed, st4) = liftExpr mode True [] (FLam p (FLam "$dummy" nz)) st3
                            st5 = st4{lsLifted = (zName, zClosed) : (nzName, nzClosed) : lsLifted st4}
                         in (CApp' (CSwiRaw scrut' (CRef' zName) (CRef' nzName)) (CNum' 0), st5)
            _ ->
                let zName = "__swz_" ++ show sid
                    nzName = "__swn_" ++ show sid
                    (zClosed, st3) = liftExpr mode True [] (foldr FLam z fvs) st2
                    (nzClosed, st4) = liftExpr mode True [] (FLam p (foldr FLam nz fvs)) st3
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
    , nbSc1Fixups :: ![(Int, [Word32])]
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
        , nbSc1Fixups = []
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
emitCExpr outEp (COp1' op1 k arg) nb0 =
    let (o, nb1) = allocCell (tagOp1Base + op1) k nb0
        nb2 = connectEp outEp (packEp o 1) nb1
     in emitCExpr (packEp o 0) arg nb2
emitCExpr outEp (COp2' op a b) nb0 =
    let (o, nb1) = allocCell tagOp2 (opCode op) nb0
        nb2 = connectEp outEp (packEp o 2) nb1
        nb3 = emitCExpr (packEp o 0) a nb2
     in emitCExpr (packEp o 1) b nb3
emitCExpr outEp (CSc1' code arg) nb0 =
    let (o, nb1) = allocCell tagSc1 0 nb0
        nb2 = nb1{nbSc1Fixups = (fromIntegral o, code) : nbSc1Fixups nb1}
        nb3 = connectEp outEp (packEp o 1) nb2
     in emitCExpr (packEp o 0) arg nb3
emitCExpr outEp (CSc2' fnId _ a b) nb0 =
    let (o, nb1) = allocCell tagSc2 (fromIntegral fnId) nb0
        nb2 = connectEp outEp (packEp o 2) nb1
        nb3 = emitCExpr (packEp o 0) a nb2
     in emitCExpr (packEp o 1) b nb3
emitCExpr outEp (CSelect' c t f) nb0 =
    -- Fallback for unhoisted pure-scalar select (e.g. >= 3 free vars):
    -- since `t` is pure scalar with zero `FRef`, an inline unused-pred lambda is termination-safe.
    emitCExpr outEp (CSwiRaw c f (CLam (-1) t)) nb0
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
    , btSc1Fixups :: [(Int, [Word32])]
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
                    , btSc1Fixups = [(off + c, code) | (c, code) <- nbSc1Fixups nb]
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

buildScalarPool :: [[Word32]] -> [(Int, [Word32])] -> ([Word32], [(Int, Word32)])
buildScalarPool sc2Codes sc1Fixups =
    let dirLen = length sc2Codes
        -- O(1) hash-bucketed interning in an ITrie (avoids O(N^2) linear scan and list snoc on 65K+ distinct programs).
        hashCode :: [Word32] -> Int
        hashCode = go 2166136261
          where
            go !h [] = fromIntegral (h .&. 0xFFFFF)
            go !h (w : ws) = go ((h `xor` w) * 16777619) ws
        intern (!pc, revSlices, bucketTrie) code =
            let hk = hashCode code
                bucket = itLookup iTrieDepth hk [] bucketTrie
             in case lookup code bucket of
                    Just desc -> (desc, (pc, revSlices, bucketTrie))
                    Nothing ->
                        let !len = length code
                            !desc = packRefPayload (fromIntegral pc) (fromIntegral len)
                            bucket' = (code, desc) : bucket
                         in (desc, (pc + len, code : revSlices, itInsert iTrieDepth hk bucket' bucketTrie))
        internAll [] st = ([], st)
        internAll (c : cs) st0 =
            let (d, st1) = intern st0 c
                (ds, st2) = internAll cs st1
             in (d : ds, st2)
        (sc2Descs, stAfter2) = internAll sc2Codes (dirLen, [], ITEmpty)
        internFixups [] st = ([], st)
        internFixups ((cid, code) : rest) st0 =
            let (d, st1) = intern st0 code
                (ds, st2) = internFixups rest st1
             in ((cid, d) : ds, st2)
        (sc1Patched, (_, revFinalSlices, _)) = internFixups sc1Fixups stAfter2
     in (sc2Descs ++ concat (reverse revFinalSlices), sc1Patched)

patchSc1Trie :: [(Int, Word32)] -> ITrie Word32 -> ITrie Word32
patchSc1Trie fixups tr0 =
    foldl (\tr (cellIdx, desc) -> itInsert iTrieDepth (cellIdx * 4 + 3) desc tr) tr0 fixups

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
    CombLoweringMode ->
    [(String, CExpr)] ->
    [CExpr] ->
    FlatINet
assembleArena mode allDefs0 mainExprs0 =
    let optDefs = [(n, optCExpr e) | (n, e) <- allDefs0]
        optMains = map optCExpr mainExprs0
        (allDefs, mainExprs, sc2Table) = case mode of
            PureCombinators -> (optDefs, optMains, [])
            HardwarePrimops ->
                let hoistDefs [] tab = ([], tab)
                    hoistDefs ((n, e) : rest) tab0 =
                        let (e', tabA) = hoistScalarCExpr e tab0
                            (rs, tabB) = hoistDefs rest tabA
                         in ((n, e') : rs, tabB)
                    hoistMains [] tab = ([], tab)
                    hoistMains (e : es) tab0 =
                        let (e', tabA) = hoistScalarCExpr e tab0
                            (es', tabB) = hoistMains es tabA
                         in (e' : es', tabB)
                    (defsH, tab1) = hoistDefs optDefs []
                    (mainsH, tab2) = hoistMains optMains tab1
                 in (defsH, mainsH, tab2)
        (tmpls, bookEnd, maxTmpl, dupAfterBook) = compileTemplateBook 0 allDefs
        bookTable = [(btName t, (btBase t, btLen t)) | t <- tmpls]
        -- Populate template book into arena [0 .. bookEnd)
        loadBook trTags trPorts [] = (trTags, trPorts)
        loadBook trTags trPorts (t : ts) =
            let trT' = foldl (\tr (i, v) -> itInsert iTrieDepth (btBase t + i) v tr) trTags (zip [0 ..] (btTags t))
                trP' = foldl (\tr (i, v) -> itInsert iTrieDepth (btBase t * 4 + i) v tr) trPorts (zip [0 ..] (btPorts t))
             in loadBook trT' trP' ts
        (bookTagTr, bookPortTr0) = loadBook ITEmpty ITEmpty tmpls
        bookFixups = concatMap btFixups tmpls
        bookSc1Fixups = concatMap btSc1Fixups tmpls
        bookPortTr = patchPortTrie bookTable bookFixups bookPortTr0

        -- Compile all root entry expressions into live region [bookEnd .. totalCells)
        initLive =
            NetBuild
                { nbNextCell = bookEnd
                , nbNextDupLvl = dupAfterBook
                , nbTags = bookTagTr
                , nbPorts = bookPortTr
                , nbRefFixups = []
                , nbSc1Fixups = []
                , nbUses = ITEmpty
                }
        emitRoots [] nb accRoots = (reverse accRoots, nb)
        emitRoots (e : es) nb0 accRoots =
            let (r, nb1) = allocCell tagRoot 0 nb0
                nb2 = emitCExpr (packEp r 0) e nb1
             in emitRoots es nb2 (r : accRoots)
        (rootCells, liveNb) = emitRoots mainExprs initLive []
        (scalarPool, sc1Patched) = buildScalarPool sc2Table (bookSc1Fixups ++ nbSc1Fixups liveNb)
        portTrWithRefs = patchPortTrie bookTable (nbRefFixups liveNb) (nbPorts liveNb)
        finalPortTr = patchSc1Trie sc1Patched portTrWithRefs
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
            , fiScalarCode = scalarPool
            }

liftAllDefs :: CombLoweringMode -> [(String, FExpr)] -> LiftState -> ([(String, CExpr)], LiftState)
liftAllDefs _ [] st = ([], st)
liftAllDefs mode ((name, expr) : rest) st0 =
    let (cExpr, st1) = liftExpr mode True [] expr st0
        (rest', st2) = liftAllDefs mode rest st1
     in ((name, cExpr) : rest', st2)

-- | Compile a single functional program under the chosen 'CombLoweringMode'.
compileProgramWith :: CombLoweringMode -> FProg -> FlatINet
compileProgramWith mode (FProg defs mainExpr) =
    let st0 = LiftState 0 0 []
        (defsC, st1) = liftAllDefs mode defs st0
        (mainC, st2) = liftExpr mode False [] mainExpr st1
        allDefs = defsC ++ reverse (lsLifted st2)
     in assembleArena mode allDefs [mainC]

-- | Compile a single functional program into a flat 32-bit SoA Interaction Net ('HardwarePrimops').
compileProgram :: FProg -> FlatINet
compileProgram = compileProgramWith HardwarePrimops

{- | Compile a batch of independent entry expressions under the chosen
'CombLoweringMode', sharing one read-only top-level definition book.
-}
compileBatchProgramsWith :: CombLoweringMode -> [(String, FExpr)] -> [FExpr] -> FlatINet
compileBatchProgramsWith mode defs exprs =
    let st0 = LiftState 0 0 []
        (defsC, st1) = liftAllDefs mode defs st0
        liftMany [] st = ([], st)
        liftMany (e : es) stA =
            let (eC, stB) = liftExpr mode False [] e stA
                (esC, stC) = liftMany es stB
             in (eC : esC, stC)
        (mainsC, st2) = liftMany exprs st1
        allDefs = defsC ++ reverse (lsLifted st2)
     in assembleArena mode allDefs mainsC

{- | Compile a batch of independent entry expressions sharing one read-only
top-level definition book into one contiguous flat SoA GPU arena ('HardwarePrimops').
-}
compileBatchPrograms :: [(String, FExpr)] -> [FExpr] -> FlatINet
compileBatchPrograms = compileBatchProgramsWith HardwarePrimops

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
