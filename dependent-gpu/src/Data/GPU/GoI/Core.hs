{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure, total typed higher-order abstract syntax (HOAS) and configuration core
for Geometry of Interaction and Lafont Interaction Net execution ("Data.GPU.GoI").

All AST constructors, HOAS reification functions, Scott/Church algebraic data
encodings, and bounded superoptimization passes in this module are strictly
total (@Totality: total@) and depend only on @base@ and @dependent-base@.
-}
module Data.GPU.GoI.Core (
    -- * Execution configuration
    GoIBackend (..),
    GoIEngine (..),
    GoIMode (..),
    GoIConfig (..),
    defaultGoIConfig,

    -- * Algebraic data types
    GoITree (..),

    -- * Typed HOAS EDSL and reification
    GoIReify (..),
    GoIExpr (..),
    GoIFun,
    reifyGoIExpr,
    reifyGoIFun,

    -- * Lambda abstraction, optimal sharing, and recursion
    gLam,
    gApp,
    letShare,
    gRec,
    gRec2,
    gRec3,
    gIterExp2,
    gChurch,

    -- * Unboxed 32-bit integer and word primitives (Primops mode)
    gWord32,
    gInt,
    gAdd,
    gSub,
    gMul,
    gXor,
    gAnd,
    gOr,
    gShr,
    gShl,
    gLt,
    gEq,
    gMin,
    gMax,
    gAddI,
    gSubI,
    gMulI,
    gLtI,
    gEqI,
    gIf0,
    gSwitch,

    -- * Pure Scott-encoded algebraic data (Primops and Pure modes)
    gBool,
    gTrue,
    gFalse,
    gNot,
    gAndB,
    gOrB,
    gIfBool,
    gNat,
    gZero,
    gSucc,
    gCaseNat,
    gAddNat,
    gMulNat,
    gPair,
    gLetPair,
    gFst,
    gSnd,
    gNil,
    gCons,
    gList,
    gCaseList,
    gListFold,
    gLeaf,
    gNode,
    gTree,
    gCaseTree,
    gTreeFold,

    -- * Pure total superoptimization pass
    superoptFProg,
    superoptFExpr,
) where

import Data.GPU.INet.Compile (FExpr (..), FOp (..), FProg (..))
import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))
import GHC.Exts (Int (..), int2Word#, wordToWord32#)
import GHC.List (List)
import GHC.Word (Word32 (..))

{- Note [Strictly Positive Reader HOAS for Total Reification]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A naive GADT HOAS with a constructor `GLam :: (GoIExpr a -> GoIExpr b) -> GoIExpr (a -> b)`
contains a negative recursive occurrence of `GoIExpr` and is rejected by strict
positivity / totality checkers.

Representing `GoIExpr a` as a strictly positive reader over a fresh `Nat`
variable supply (`Nat -> GoIReify`) preserves full Haskell HOAS ergonomics
(`gLam`, `letShare`, `gRec`, `gIterExp2`) while remaining 100% strictly total.
Every recursive definition introduced by `gRec` or `gRec2` emits a closed
top-level `FDef` name in `GoIReify` and returns `FRef name`, so reification
always terminates in one step without unfolding the recursive body.
-}

--------------------------------------------------------------------------------
-- Configuration and Algebraic Types
--------------------------------------------------------------------------------

-- | Target hardware or CPU execution backend for 'Data.GPU.GoI.runViaGoI'.
data GoIBackend
    = -- | Automatically select the fastest available backend (@CUDA@ -> @AVX512@ -> @WebGPU@ -> @CPU@).
      Auto
    | -- | NVIDIA CUDA PTX driver backend (requires @-f+cuda@ and @libcuda.so.1@).
      CUDA
    | -- | Host x86-64 AVX-512 + OpenMP CPU backend (requires @-f+avx512@).
      AVX512
    | -- | Portable WebGPU 1.0 WGSL backend via @wgpu-native@ (requires @-f+wgpu@).
      WebGPU
    | -- | Pure Haskell CPU reference evaluator (always available with zero C dependencies).
      CPU
    deriving (Eq, Show)

-- | Reduction engine used to execute the compiled Geometry of Interaction graph.
data GoIEngine
    = -- | Parallel Lafont Interaction Calculus reducer (supports @Primops@ and @Pure@ modes).
      INet
    | -- | Certified 6-layer Looped Transformer with DeltaNet fast-weight RAM (@Pure@ static GoI graphs).
      DeltaVM
    deriving (Eq, Show)

-- | Lowering mode controlling hardware primitive cells vs pure combinators.
data GoIMode
    = -- | Lower @Word32@/@Int@ arithmetic and conditionals to hardware @NUM@/@OP2@/@SWI@/@SC1@/@SC2@ cells.
      Primops
    | -- | Lower strictly to pure @CON@/@DUP@/@ERA@ combinators with zero hardware ALU cells.
      Pure
    deriving (Eq, Show)

-- | Execution configuration for 'Data.GPU.GoI.runViaGoIWith' and 'Data.GPU.GoI.runViaGoIBatchWith'.
data GoIConfig = GoIConfig
    { goiBackend :: GoIBackend
    -- ^ Selected execution backend.
    , goiEngine :: GoIEngine
    -- ^ Selected reduction engine ('INet' or 'DeltaVM').
    , goiMode :: GoIMode
    -- ^ Hardware primop or pure combinator lowering mode.
    , goiSuperopt :: Bool
    -- ^ Enable compile-time linear beta/let contraction and dead-definition pruning.
    , goiMaxSupersteps :: Int
    -- ^ Maximum parallel Interaction Calculus supersteps.
    , goiDeltaCap :: Int
    -- ^ Stack slot capacity for the certified 'DeltaVM' engine.
    , goiDeltaTicks :: Int
    -- ^ Maximum token-machine ticks for the certified 'DeltaVM' engine.
    }
    deriving (Eq, Show)

-- | Default configuration: 'Auto' backend, 'INet' engine, 'Primops' mode, @superopt = False@.
defaultGoIConfig :: GoIConfig
defaultGoIConfig =
    GoIConfig
        { goiBackend = Auto
        , goiEngine = INet
        , goiMode = Primops
        , goiSuperopt = False
        , goiMaxSupersteps = 4096
        , goiDeltaCap = 16
        , goiDeltaTicks = 1024
        }

-- | Binary leaf-labeled tree supporting Scott-encoded HOAS construction and marshaling.
data GoITree a
    = GLeaf a
    | GNode (GoITree a) (GoITree a)
    deriving (Eq, Show)

--------------------------------------------------------------------------------
-- Total String and Nat Helpers
--------------------------------------------------------------------------------

appendList :: forall a. List a -> List a -> List a
appendList [] ys = ys
appendList (x : xs) ys = x : appendList xs ys

strEq :: List Char -> List Char -> Bool
strEq [] [] = True
strEq (x : xs) (y : ys) = case x == y of
    True -> strEq xs ys
    False -> False
strEq _ _ = False

-- | Format a 'Nat' as a base-10 ASCII string using structural recursion on 'Nat'.
natToDec :: Nat -> List Char
natToDec Zero = '0' : []
natToDec n = revChars (digitsOf n n [])
  where
    revChars [] = []
    revChars (c : cs) = appendList (revChars cs) (c : [])

    digitsOf :: Nat -> Nat -> List Char -> List Char
    digitsOf Zero _ acc = acc
    digitsOf (Succ _) Zero acc = acc
    digitsOf (Succ fuel) m acc =
        let (q, r) = divMod10 m
         in digitsOf fuel q (digitChar r : acc)

    divMod10 :: Nat -> (Nat, Nat)
    divMod10 Zero = (Zero, Zero)
    divMod10 (Succ k) =
        let (q, r) = divMod10 k
         in case r of
                Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) -> (Succ q, Zero)
                _ -> (q, Succ r)

    digitChar Zero = '0'
    digitChar (Succ Zero) = '1'
    digitChar (Succ (Succ Zero)) = '2'
    digitChar (Succ (Succ (Succ Zero))) = '3'
    digitChar (Succ (Succ (Succ (Succ Zero)))) = '4'
    digitChar (Succ (Succ (Succ (Succ (Succ Zero))))) = '5'
    digitChar (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))) = '6'
    digitChar (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero))))))) = '7'
    digitChar (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ Zero)))))))) = '8'
    digitChar _ = '9'

mkFreshVar :: List Char -> Nat -> List Char
mkFreshVar pfx n = appendList pfx (natToDec n)

intToW32 :: Int -> Word32
intToW32 (I# i) = W32# (wordToWord32# (int2Word# i))

--------------------------------------------------------------------------------
-- Strictly Positive HOAS Representation
--------------------------------------------------------------------------------

-- | Reified functional AST together with emitted top-level recursive definitions and next fresh id.
data GoIReify = MkGoIReify
    { grExpr :: FExpr
    -- ^ Reified expression AST.
    , grDefs :: List (List Char, FExpr)
    -- ^ Emitted top-level closed definitions (from 'gRec' and 'gRec2').
    , grNext :: Nat
    -- ^ Next unused fresh identifier counter.
    }

-- | Typed HOAS expression targeting Geometry of Interaction and Lafont Interaction Nets.
newtype GoIExpr (a :: Type) = GoIExpr
    { unGoIExpr :: Nat -> GoIReify
    -- ^ Reify the typed HOAS term given the next fresh identifier.
    }

-- | Convenience synonym for a typed unary HOAS function.
type GoIFun a b = GoIExpr a -> GoIExpr b

-- | Reify a closed 'GoIExpr' into an 'FProg'.
reifyGoIExpr :: forall a. GoIExpr a -> FProg
reifyGoIExpr e =
    let MkGoIReify expr defs _ = unGoIExpr e Zero
     in FProg defs expr

-- | Reify a typed unary HOAS function into a top-level lambda 'FProg'.
reifyGoIFun :: forall a b. (GoIExpr a -> GoIExpr b) -> FProg
reifyGoIFun f = reifyGoIExpr (gLam f)

gVar :: forall a. List Char -> GoIExpr a
gVar name = GoIExpr (\n -> MkGoIReify (FVar name) [] n)

gRef :: forall a. List Char -> GoIExpr a
gRef name = GoIExpr (\n -> MkGoIReify (FRef name) [] n)

--------------------------------------------------------------------------------
-- Core Lambda, Optimal DUP Sharing, and Recursion
--------------------------------------------------------------------------------

-- | Introduce a typed lambda abstraction.
gLam :: forall a b. (GoIExpr a -> GoIExpr b) -> GoIExpr (a -> b)
gLam f = GoIExpr $ \n0 ->
    let v = mkFreshVar "v" n0
        MkGoIReify body defs n1 = unGoIExpr (f (gVar v)) (Succ n0)
     in MkGoIReify (FLam v body) defs n1

-- | Apply a HOAS function expression to an argument expression.
gApp :: forall a b. GoIExpr (a -> b) -> GoIExpr a -> GoIExpr b
gApp f a = GoIExpr $ \n0 ->
    let MkGoIReify fe fd n1 = unGoIExpr f n0
        MkGoIReify ae ad n2 = unGoIExpr a n1
     in MkGoIReify (FApp fe ae) (appendList fd ad) n2

{- | Share a value across multiple occurrences using an explicit Interaction Net
@DUP@ fan-out (@FLet@), preserving optimal sharing across higher-order terms.
-}
letShare :: forall a b. GoIExpr a -> (GoIExpr a -> GoIExpr b) -> GoIExpr b
letShare rhs body = GoIExpr $ \n0 ->
    let MkGoIReify re rd n1 = unGoIExpr rhs n0
        v = mkFreshVar "s" n1
        MkGoIReify be bd n2 = unGoIExpr (body (gVar v)) (Succ n1)
     in MkGoIReify (FLet v re be) (appendList rd bd) n2

-- | Define a closed unary recursive function lowered to a lazy Interaction Net @REF@ template.
gRec :: forall a b. (GoIExpr (a -> b) -> GoIExpr a -> GoIExpr b) -> GoIExpr (a -> b)
gRec mk = GoIExpr $ \n0 ->
    let refName = mkFreshVar "rec" n0
        argName = mkFreshVar "a" (Succ n0)
        MkGoIReify body defs n1 = unGoIExpr (mk (gRef refName) (gVar argName)) (Succ (Succ n0))
        defEntry = (refName, FLam argName body)
     in MkGoIReify (FRef refName) (appendList defs (defEntry : [])) n1

-- | Define a closed binary recursive function lowered to a lazy Interaction Net @REF@ template.
gRec2 :: forall a b c. (GoIExpr (a -> b -> c) -> GoIExpr a -> GoIExpr b -> GoIExpr c) -> GoIExpr (a -> b -> c)
gRec2 mk = GoIExpr $ \n0 ->
    let refName = mkFreshVar "rec" n0
        arg1 = mkFreshVar "a" (Succ n0)
        arg2 = mkFreshVar "b" (Succ (Succ n0))
        MkGoIReify body defs n1 = unGoIExpr (mk (gRef refName) (gVar arg1) (gVar arg2)) (Succ (Succ (Succ n0)))
        defEntry = (refName, FLam arg1 (FLam arg2 body))
     in MkGoIReify (FRef refName) (appendList defs (defEntry : [])) n1

-- | Define a closed ternary recursive function lowered to a lazy Interaction Net @REF@ template.
gRec3 ::
    forall a b c d.
    (GoIExpr (a -> b -> c -> d) -> GoIExpr a -> GoIExpr b -> GoIExpr c -> GoIExpr d) ->
    GoIExpr (a -> b -> c -> d)
gRec3 mk = GoIExpr $ \n0 ->
    let refName = mkFreshVar "rec" n0
        arg1 = mkFreshVar "a" (Succ n0)
        arg2 = mkFreshVar "b" (Succ (Succ n0))
        arg3 = mkFreshVar "c" (Succ (Succ (Succ n0)))
        MkGoIReify body defs n1 =
            unGoIExpr (mk (gRef refName) (gVar arg1) (gVar arg2) (gVar arg3)) (Succ (Succ (Succ (Succ n0))))
        defEntry = (refName, FLam arg1 (FLam arg2 (FLam arg3 body)))
     in MkGoIReify (FRef refName) (appendList defs (defEntry : [])) n1

{- | Compose a function @2^k@ times via @k@ nested 'letShare' squaring binders.

In Lafont Interaction Nets, each doubling shares @f@ through a @DUP@ node so
@gIterExp2 k f@ reduces in @O(k)@ interactions instead of @O(2^k)@ calls.
-}
gIterExp2 :: forall a. Nat -> GoIExpr (a -> a) -> GoIExpr (a -> a)
gIterExp2 Zero f = f
gIterExp2 (Succ k) f =
    letShare f (\fShared -> gIterExp2 k (gLam (\x -> gApp fShared (gApp fShared x))))

-- | Construct the Church numeral @\f x -> f^n x@ in HOAS.
gChurch :: forall a. Nat -> GoIExpr ((a -> a) -> a -> a)
gChurch n = gLam (\f -> gLam (\x -> applyN n f x))
  where
    applyN Zero _ acc = acc
    applyN (Succ k) f acc = gApp f (applyN k f acc)

--------------------------------------------------------------------------------
-- Hardware 32-Bit Primops (Primops Mode)
--------------------------------------------------------------------------------

-- | Unboxed 32-bit unsigned word literal.
gWord32 :: Word32 -> GoIExpr Word32
gWord32 w = GoIExpr (\n -> MkGoIReify (FNum w) [] n)

-- | 32-bit signed integer literal represented as a two's-complement 32-bit word.
gInt :: Int -> GoIExpr Int
gInt i = GoIExpr (\n -> MkGoIReify (FNum (intToW32 i)) [] n)

gBinOp :: forall a b c. FOp -> GoIExpr a -> GoIExpr b -> GoIExpr c
gBinOp op a b = GoIExpr $ \n0 ->
    let MkGoIReify ae ad n1 = unGoIExpr a n0
        MkGoIReify be bd n2 = unGoIExpr b n1
     in MkGoIReify (FOp2 op ae be) (appendList ad bd) n2

-- | 32-bit unsigned wrapping addition.
gAdd :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gAdd = gBinOp FAdd

-- | 32-bit unsigned wrapping subtraction.
gSub :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gSub = gBinOp FSub

-- | 32-bit unsigned wrapping multiplication.
gMul :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gMul = gBinOp FMul

-- | 32-bit bitwise exclusive-or.
gXor :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gXor = gBinOp FXor

-- | 32-bit bitwise AND.
gAnd :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gAnd = gBinOp FAnd

-- | 32-bit bitwise OR.
gOr :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gOr = gBinOp FOr

-- | 32-bit logical right shift.
gShr :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gShr = gBinOp FShr

-- | 32-bit logical left shift.
gShl :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gShl = gBinOp FShl

-- | 32-bit unsigned less-than comparison (@1@ if true, @0@ if false).
gLt :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gLt = gBinOp FLt

-- | 32-bit equality comparison (@1@ if equal, @0@ otherwise).
gEq :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gEq = gBinOp FEq

-- | 32-bit unsigned minimum.
gMin :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gMin = gBinOp FMin

-- | 32-bit unsigned maximum.
gMax :: GoIExpr Word32 -> GoIExpr Word32 -> GoIExpr Word32
gMax = gBinOp FMax

-- | 32-bit integer wrapping addition.
gAddI :: GoIExpr Int -> GoIExpr Int -> GoIExpr Int
gAddI = gBinOp FAdd

-- | 32-bit integer wrapping subtraction.
gSubI :: GoIExpr Int -> GoIExpr Int -> GoIExpr Int
gSubI = gBinOp FSub

-- | 32-bit integer wrapping multiplication.
gMulI :: GoIExpr Int -> GoIExpr Int -> GoIExpr Int
gMulI = gBinOp FMul

-- | 32-bit integer less-than comparison (@1@ if true, @0@ if false).
gLtI :: GoIExpr Int -> GoIExpr Int -> GoIExpr Int
gLtI = gBinOp FLt

-- | 32-bit integer equality comparison (@1@ if equal, @0@ otherwise).
gEqI :: GoIExpr Int -> GoIExpr Int -> GoIExpr Int
gEqI = gBinOp FEq

-- | Conditional on a 32-bit word: selects the first branch if nonzero, else the second branch.
gIf0 :: forall a. GoIExpr Word32 -> GoIExpr a -> GoIExpr a -> GoIExpr a
gIf0 c t f = GoIExpr $ \n0 ->
    let MkGoIReify ce cd n1 = unGoIExpr c n0
        MkGoIReify te td n2 = unGoIExpr t n1
        MkGoIReify fe fd n3 = unGoIExpr f n2
     in MkGoIReify (FIf ce te fe) (appendList cd (appendList td fd)) n3

-- | Pattern match a 32-bit word on @0@ versus @k + 1@ (passing @k@ to the nonzero branch).
gSwitch :: forall a. GoIExpr Word32 -> GoIExpr a -> (GoIExpr Word32 -> GoIExpr a) -> GoIExpr a
gSwitch scrut z nz = GoIExpr $ \n0 ->
    let MkGoIReify se sd n1 = unGoIExpr scrut n0
        MkGoIReify ze zd n2 = unGoIExpr z n1
        p = mkFreshVar "p" n2
        MkGoIReify nze nzd n3 = unGoIExpr (nz (gVar p)) (Succ n2)
     in MkGoIReify (FSwitch se ze p nze) (appendList sd (appendList zd nzd)) n3

--------------------------------------------------------------------------------
-- Pure Scott/Church Algebraic Data (Primops, Pure, and DeltaVM Modes)
--------------------------------------------------------------------------------

-- | Scott-encoded Boolean @False = \f t -> f@ (constructor 0, matching GHC and MicroHs).
gFalse :: GoIExpr Bool
gFalse = GoIExpr $ \n0 ->
    let f = mkFreshVar "f" n0
        t = mkFreshVar "t" (Succ n0)
     in MkGoIReify (FLam f (FLam t (FVar f))) [] (Succ (Succ n0))

-- | Scott-encoded Boolean @True = \f t -> t@ (constructor 1, matching GHC and MicroHs).
gTrue :: GoIExpr Bool
gTrue = GoIExpr $ \n0 ->
    let f = mkFreshVar "f" n0
        t = mkFreshVar "t" (Succ n0)
     in MkGoIReify (FLam f (FLam t (FVar t))) [] (Succ (Succ n0))

-- | Embed a host 'Bool' as a pure Scott-encoded 'GoIExpr'.
gBool :: Bool -> GoIExpr Bool
gBool True = gTrue
gBool False = gFalse

-- | Branch on a pure Scott-encoded Boolean (@gIfBool b onTrue onFalse@).
gIfBool :: forall a. GoIExpr Bool -> GoIExpr a -> GoIExpr a -> GoIExpr a
gIfBool b t f = GoIExpr $ \n0 ->
    let MkGoIReify be bd n1 = unGoIExpr b n0
        MkGoIReify fe fd n2 = unGoIExpr f n1
        MkGoIReify te td n3 = unGoIExpr t n2
     in MkGoIReify (FApp (FApp be fe) te) (appendList bd (appendList fd td)) n3

-- | Pure Scott Boolean negation.
gNot :: GoIExpr Bool -> GoIExpr Bool
gNot b = gIfBool b gFalse gTrue

-- | Pure Scott Boolean conjunction.
gAndB :: GoIExpr Bool -> GoIExpr Bool -> GoIExpr Bool
gAndB a b = gIfBool a b gFalse

-- | Pure Scott Boolean disjunction.
gOrB :: GoIExpr Bool -> GoIExpr Bool -> GoIExpr Bool
gOrB a b = gIfBool a gTrue b

-- | Pure Scott-encoded Peano 'Zero' (@\z s -> z@).
gZero :: GoIExpr Nat
gZero = GoIExpr $ \n0 ->
    let z = mkFreshVar "z" n0
        s = mkFreshVar "s" (Succ n0)
     in MkGoIReify (FLam z (FLam s (FVar z))) [] (Succ (Succ n0))

-- | Pure Scott-encoded Peano 'Succ' (@\n z s -> s n@).
gSucc :: GoIExpr Nat -> GoIExpr Nat
gSucc m = GoIExpr $ \n0 ->
    let MkGoIReify me md n1 = unGoIExpr m n0
        z = mkFreshVar "z" n1
        s = mkFreshVar "s" (Succ n1)
     in MkGoIReify (FLam z (FLam s (FApp (FVar s) me))) md (Succ (Succ n1))

-- | Embed a host 'Nat' as a pure Scott-encoded 'GoIExpr'.
gNat :: Nat -> GoIExpr Nat
gNat Zero = gZero
gNat (Succ k) = gSucc (gNat k)

-- | Pattern match a pure Scott-encoded 'Nat' on 'Zero' and 'Succ'.
gCaseNat :: forall a. GoIExpr Nat -> GoIExpr a -> (GoIExpr Nat -> GoIExpr a) -> GoIExpr a
gCaseNat n z s = GoIExpr $ \n0 ->
    let MkGoIReify ne nd n1 = unGoIExpr n n0
        MkGoIReify ze zd n2 = unGoIExpr z n1
        p = mkFreshVar "k" n2
        MkGoIReify se sd n3 = unGoIExpr (s (gVar p)) (Succ n2)
     in MkGoIReify (FApp (FApp ne ze) (FLam p se)) (appendList nd (appendList zd sd)) n3

-- | Pure Scott-encoded Peano addition defined via 'gRec2'.
gAddNat :: GoIExpr Nat -> GoIExpr Nat -> GoIExpr Nat
gAddNat x y =
    gApp
        (gApp (gRec2 (\rec a b -> gCaseNat a b (\p -> gSucc (gApp (gApp rec p) b)))) x)
        y

-- | Pure Scott-encoded Peano multiplication defined via 'gRec2'.
gMulNat :: GoIExpr Nat -> GoIExpr Nat -> GoIExpr Nat
gMulNat x y =
    gApp
        (gApp (gRec2 (\rec a b -> gCaseNat a gZero (\p -> gAddNat b (gApp (gApp rec p) b)))) x)
        y

-- | Native Lafont @CON@ pair constructor.
gPair :: forall a b. GoIExpr a -> GoIExpr b -> GoIExpr (a, b)
gPair a b = GoIExpr $ \n0 ->
    let MkGoIReify ae ad n1 = unGoIExpr a n0
        MkGoIReify be bd n2 = unGoIExpr b n1
     in MkGoIReify (FPair ae be) (appendList ad bd) n2

-- | Native Lafont @CON@ pair eliminator.
gLetPair :: forall a b c. GoIExpr (a, b) -> (GoIExpr a -> GoIExpr b -> GoIExpr c) -> GoIExpr c
gLetPair p body = GoIExpr $ \n0 ->
    let MkGoIReify pe pd n1 = unGoIExpr p n0
        x = mkFreshVar "x" n1
        y = mkFreshVar "y" (Succ n1)
        MkGoIReify be bd n2 = unGoIExpr (body (gVar x) (gVar y)) (Succ (Succ n1))
     in MkGoIReify (FLetPair x y pe be) (appendList pd bd) n2

-- | Project the first element of a pair.
gFst :: forall a b. GoIExpr (a, b) -> GoIExpr a
gFst p = gLetPair p (\x _ -> x)

-- | Project the second element of a pair.
gSnd :: forall a b. GoIExpr (a, b) -> GoIExpr b
gSnd p = gLetPair p (\_ y -> y)

-- | Pure Scott-encoded empty list (@\n c -> n@).
gNil :: forall a. GoIExpr (List a)
gNil = GoIExpr $ \n0 ->
    let nilV = mkFreshVar "n" n0
        consV = mkFreshVar "c" (Succ n0)
     in MkGoIReify (FLam nilV (FLam consV (FVar nilV))) [] (Succ (Succ n0))

-- | Pure Scott-encoded list cons (@\x xs n c -> c x xs@).
gCons :: forall a. GoIExpr a -> GoIExpr (List a) -> GoIExpr (List a)
gCons x xs = GoIExpr $ \n0 ->
    let MkGoIReify xe xd n1 = unGoIExpr x n0
        MkGoIReify xse xsd n2 = unGoIExpr xs n1
        nilV = mkFreshVar "n" n2
        consV = mkFreshVar "c" (Succ n2)
     in MkGoIReify (FLam nilV (FLam consV (FApp (FApp (FVar consV) xe) xse))) (appendList xd xsd) (Succ (Succ n2))

-- | Embed a host list into a Scott-encoded 'GoIExpr' using an element encoder.
gList :: forall a. (a -> GoIExpr a) -> List a -> GoIExpr (List a)
gList _ [] = gNil
gList enc (x : xs) = gCons (enc x) (gList enc xs)

-- | Pattern match a pure Scott-encoded list.
gCaseList :: forall a b. GoIExpr (List a) -> GoIExpr b -> (GoIExpr a -> GoIExpr (List a) -> GoIExpr b) -> GoIExpr b
gCaseList xs onNil onCons = GoIExpr $ \n0 ->
    let MkGoIReify xse xsd n1 = unGoIExpr xs n0
        MkGoIReify ne nd n2 = unGoIExpr onNil n1
        h = mkFreshVar "h" n2
        t = mkFreshVar "t" (Succ n2)
        MkGoIReify ce cd n3 = unGoIExpr (onCons (gVar h) (gVar t)) (Succ (Succ n2))
     in MkGoIReify (FApp (FApp xse ne) (FLam h (FLam t ce))) (appendList xsd (appendList nd cd)) n3

-- | Right fold over a pure Scott-encoded list via a closed 'gRec3' template.
gListFold :: forall a b. GoIExpr (a -> b -> b) -> GoIExpr b -> GoIExpr (List a) -> GoIExpr b
gListFold f z xs =
    gApp
        ( gApp
            ( gApp
                (gRec3 (\rec fn acc ys -> gCaseList ys acc (\h t -> gApp (gApp fn h) (gApp (gApp (gApp rec fn) acc) t))))
                f
            )
            z
        )
        xs

-- | Pure Scott-encoded binary tree leaf (@\x fL fN -> fL x@).
gLeaf :: forall a. GoIExpr a -> GoIExpr (GoITree a)
gLeaf x = GoIExpr $ \n0 ->
    let MkGoIReify xe xd n1 = unGoIExpr x n0
        fl = mkFreshVar "l" n1
        fn = mkFreshVar "n" (Succ n1)
     in MkGoIReify (FLam fl (FLam fn (FApp (FVar fl) xe))) xd (Succ (Succ n1))

-- | Pure Scott-encoded binary tree internal node (@\l r fL fN -> fN l r@).
gNode :: forall a. GoIExpr (GoITree a) -> GoIExpr (GoITree a) -> GoIExpr (GoITree a)
gNode l r = GoIExpr $ \n0 ->
    let MkGoIReify le ld n1 = unGoIExpr l n0
        MkGoIReify re rd n2 = unGoIExpr r n1
        fl = mkFreshVar "l" n2
        fn = mkFreshVar "n" (Succ n2)
     in MkGoIReify (FLam fl (FLam fn (FApp (FApp (FVar fn) le) re))) (appendList ld rd) (Succ (Succ n2))

-- | Embed a host 'GoITree' into a Scott-encoded 'GoIExpr' using a leaf encoder.
gTree :: forall a. (a -> GoIExpr a) -> GoITree a -> GoIExpr (GoITree a)
gTree enc (GLeaf x) = gLeaf (enc x)
gTree enc (GNode l r) = gNode (gTree enc l) (gTree enc r)

-- | Pattern match a pure Scott-encoded binary tree.
gCaseTree ::
    forall a b.
    GoIExpr (GoITree a) ->
    (GoIExpr a -> GoIExpr b) ->
    (GoIExpr (GoITree a) -> GoIExpr (GoITree a) -> GoIExpr b) ->
    GoIExpr b
gCaseTree tr onLeaf onNode = GoIExpr $ \n0 ->
    let MkGoIReify tre trd n1 = unGoIExpr tr n0
        x = mkFreshVar "x" n1
        MkGoIReify le ld n2 = unGoIExpr (onLeaf (gVar x)) (Succ n1)
        l = mkFreshVar "l" n2
        r = mkFreshVar "r" (Succ n2)
        MkGoIReify ne nd n3 = unGoIExpr (onNode (gVar l) (gVar r)) (Succ (Succ n2))
     in MkGoIReify (FApp (FApp tre (FLam x le)) (FLam l (FLam r ne))) (appendList trd (appendList ld nd)) n3

-- | Structural fold over a pure Scott-encoded binary tree via a closed 'gRec3' template.
gTreeFold :: forall a b. GoIExpr (a -> b) -> GoIExpr (b -> b -> b) -> GoIExpr (GoITree a) -> GoIExpr b
gTreeFold fLeaf fNode tr =
    gApp
        ( gApp
            ( gApp
                ( gRec3
                    ( \rec fl fn t ->
                        gCaseTree
                            t
                            (\x -> gApp fl x)
                            (\l r -> gApp (gApp fn (gApp (gApp (gApp rec fl) fn) l)) (gApp (gApp (gApp rec fl) fn) r))
                    )
                )
                fLeaf
            )
            fNode
        )
        tr

--------------------------------------------------------------------------------
-- Pure Total Superoptimization Pass (Linear Beta/Let Contraction + Dead-Def Pruning)
--------------------------------------------------------------------------------

countUsesTotal :: List Char -> FExpr -> Nat
countUsesTotal x (FVar y) = case strEq x y of
    True -> Succ Zero
    False -> Zero
countUsesTotal x (FLam y b) = case strEq x y of
    True -> Zero
    False -> countUsesTotal x b
countUsesTotal x (FApp f a) = addNat (countUsesTotal x f) (countUsesTotal x a)
countUsesTotal x (FLet y r b) =
    addNat (countUsesTotal x r) (case strEq x y of True -> Zero; False -> countUsesTotal x b)
countUsesTotal x (FPair a b) = addNat (countUsesTotal x a) (countUsesTotal x b)
countUsesTotal x (FLetPair y z r b) =
    addNat
        (countUsesTotal x r)
        ( case strEq x y of
            True -> Zero
            False -> case strEq x z of
                True -> Zero
                False -> countUsesTotal x b
        )
countUsesTotal _ (FNum _) = Zero
countUsesTotal x (FOp2 _ a b) = addNat (countUsesTotal x a) (countUsesTotal x b)
countUsesTotal x (FSwitch s z p nz) =
    addNat
        (countUsesTotal x s)
        (addNat (countUsesTotal x z) (case strEq x p of True -> Zero; False -> countUsesTotal x nz))
countUsesTotal x (FIf c t f) =
    addNat (countUsesTotal x c) (addNat (countUsesTotal x t) (countUsesTotal x f))
countUsesTotal _ (FRef _) = Zero

addNat :: Nat -> Nat -> Nat
addNat Zero b = b
addNat (Succ a) b = Succ (addNat a b)

isAtMostOne :: Nat -> Bool
isAtMostOne Zero = True
isAtMostOne (Succ Zero) = True
isAtMostOne _ = False

hasFreeVar :: List Char -> FExpr -> Bool
hasFreeVar x e = case countUsesTotal x e of
    Zero -> False
    Succ _ -> True

substTotal :: List Char -> FExpr -> FExpr -> FExpr
substTotal x arg expr = case expr of
    FVar y -> case strEq x y of
        True -> arg
        False -> expr
    FLam y b -> case strEq x y of
        True -> expr
        False -> case hasFreeVar y arg of
            True -> expr
            False -> FLam y (substTotal x arg b)
    FApp f a -> FApp (substTotal x arg f) (substTotal x arg a)
    FLet y r b ->
        let r' = substTotal x arg r
         in case strEq x y of
                True -> FLet y r' b
                False -> case hasFreeVar y arg of
                    True -> FLet y r' b
                    False -> FLet y r' (substTotal x arg b)
    FPair a b -> FPair (substTotal x arg a) (substTotal x arg b)
    FLetPair y z r b ->
        let r' = substTotal x arg r
         in case strEq x y of
                True -> FLetPair y z r' b
                False -> case strEq x z of
                    True -> FLetPair y z r' b
                    False -> case hasFreeVar y arg of
                        True -> FLetPair y z r' b
                        False -> case hasFreeVar z arg of
                            True -> FLetPair y z r' b
                            False -> FLetPair y z r' (substTotal x arg b)
    FNum _ -> expr
    FOp2 op a b -> FOp2 op (substTotal x arg a) (substTotal x arg b)
    FSwitch s z p nz ->
        let s' = substTotal x arg s
            z' = substTotal x arg z
         in case strEq x p of
                True -> FSwitch s' z' p nz
                False -> case hasFreeVar p arg of
                    True -> FSwitch s' z' p nz
                    False -> FSwitch s' z' p (substTotal x arg nz)
    FIf c t f -> FIf (substTotal x arg c) (substTotal x arg t) (substTotal x arg f)
    FRef _ -> expr

canSafeSubst :: List Char -> FExpr -> FExpr -> Bool
canSafeSubst x arg body = case isAtomic arg of
    True -> noCapture x arg body
    False -> case isAtMostOne (countUsesTotal x body) of
        True -> noCapture x arg body
        False -> False
  where
    isAtomic (FVar _) = True
    isAtomic (FNum _) = True
    isAtomic (FRef _) = True
    isAtomic _ = False

    noCapture _ _ (FVar _) = True
    noCapture v a (FLam y b) = case strEq v y of
        True -> True
        False -> case hasFreeVar y a of
            True -> False
            False -> noCapture v a b
    noCapture v a (FApp f e) = case noCapture v a f of
        True -> noCapture v a e
        False -> False
    noCapture v a (FLet y r b) = case noCapture v a r of
        False -> False
        True -> case strEq v y of
            True -> True
            False -> case hasFreeVar y a of
                True -> False
                False -> noCapture v a b
    noCapture v a (FPair e1 e2) = case noCapture v a e1 of
        True -> noCapture v a e2
        False -> False
    noCapture v a (FLetPair y z r b) = case noCapture v a r of
        False -> False
        True -> case strEq v y of
            True -> True
            False -> case strEq v z of
                True -> True
                False -> case hasFreeVar y a of
                    True -> False
                    False -> case hasFreeVar z a of
                        True -> False
                        False -> noCapture v a b
    noCapture _ _ (FNum _) = True
    noCapture v a (FOp2 _ e1 e2) = case noCapture v a e1 of
        True -> noCapture v a e2
        False -> False
    noCapture v a (FSwitch s z p nz) = case noCapture v a s of
        False -> False
        True -> case noCapture v a z of
            False -> False
            True -> case strEq v p of
                True -> True
                False -> case hasFreeVar p a of
                    True -> False
                    False -> noCapture v a nz
    noCapture v a (FIf c t f) = case noCapture v a c of
        False -> False
        True -> case noCapture v a t of
            True -> noCapture v a f
            False -> False
    noCapture _ _ (FRef _) = True

superoptStep :: FExpr -> FExpr
superoptStep (FLam x b) =
    let b' = superoptStep b
     in case b' of
            FApp f (FVar y) -> case strEq x y of
                True -> case hasFreeVar x f of
                    False -> f
                    True -> FLam x b'
                False -> FLam x b'
            _ -> FLam x b'
superoptStep (FApp f a) =
    let f' = superoptStep f
        a' = superoptStep a
     in case f' of
            FLam x b -> case canSafeSubst x a' b of
                True -> substTotal x a' b
                False -> FApp f' a'
            _ -> FApp f' a'
superoptStep (FLet x r b) =
    let r' = superoptStep r
        b' = superoptStep b
     in case canSafeSubst x r' b' of
            True -> substTotal x r' b'
            False -> FLet x r' b'
superoptStep (FPair a b) = FPair (superoptStep a) (superoptStep b)
superoptStep (FLetPair x y r b) =
    let r' = superoptStep r
        b' = superoptStep b
     in case r' of
            FPair a c ->
                case canSafeSubst x a b' of
                    True ->
                        let b1 = substTotal x a b'
                         in case canSafeSubst y c b1 of
                                True -> substTotal y c b1
                                False -> FLet y c b1
                    False -> FLetPair x y r' b'
            _ -> FLetPair x y r' b'
superoptStep (FOp2 op a b) = FOp2 op (superoptStep a) (superoptStep b)
superoptStep (FSwitch s z p nz) = FSwitch (superoptStep s) (superoptStep z) p (superoptStep nz)
superoptStep (FIf c t f) = FIf (superoptStep c) (superoptStep t) (superoptStep f)
superoptStep e = e

iterateStep :: Nat -> FExpr -> FExpr
iterateStep Zero e = e
iterateStep (Succ k) e = iterateStep k (superoptStep e)

-- | Run bounded capture-avoiding linear beta/eta/pair contraction on an 'FExpr'.
superoptFExpr :: FExpr -> FExpr
superoptFExpr = iterateStep (Succ (Succ (Succ (Succ Zero))))

collectRefs :: FExpr -> List (List Char)
collectRefs (FVar _) = []
collectRefs (FLam _ b) = collectRefs b
collectRefs (FApp f a) = appendList (collectRefs f) (collectRefs a)
collectRefs (FLet _ r b) = appendList (collectRefs r) (collectRefs b)
collectRefs (FPair a b) = appendList (collectRefs a) (collectRefs b)
collectRefs (FLetPair _ _ r b) = appendList (collectRefs r) (collectRefs b)
collectRefs (FNum _) = []
collectRefs (FOp2 _ a b) = appendList (collectRefs a) (collectRefs b)
collectRefs (FSwitch s z _ nz) = appendList (collectRefs s) (appendList (collectRefs z) (collectRefs nz))
collectRefs (FIf c t f) = appendList (collectRefs c) (appendList (collectRefs t) (collectRefs f))
collectRefs (FRef nm) = nm : []

elemStr :: List Char -> List (List Char) -> Bool
elemStr _ [] = False
elemStr x (y : ys) = case strEq x y of
    True -> True
    False -> elemStr x ys

unionStr :: List (List Char) -> List (List Char) -> List (List Char)
unionStr [] acc = acc
unionStr (x : xs) acc = case elemStr x acc of
    True -> unionStr xs acc
    False -> unionStr xs (x : acc)

expandRefs :: List (List Char, FExpr) -> List (List Char) -> List (List Char)
expandRefs [] reach = reach
expandRefs ((nm, rhs) : rest) reach = case elemStr nm reach of
    True -> expandRefs rest (unionStr (collectRefs rhs) reach)
    False -> expandRefs rest reach

closeReach :: Nat -> List (List Char, FExpr) -> List (List Char) -> List (List Char)
closeReach Zero _ reach = reach
closeReach (Succ k) defs reach = closeReach k defs (expandRefs defs reach)

lenList :: forall a. List a -> Nat
lenList [] = Zero
lenList (_ : xs) = Succ (lenList xs)

filterDefs :: List (List Char) -> List (List Char, FExpr) -> List (List Char, FExpr)
filterDefs _ [] = []
filterDefs reach ((nm, rhs) : rest) = case elemStr nm reach of
    True -> (nm, rhs) : filterDefs reach rest
    False -> filterDefs reach rest

mapDefs :: List (List Char, FExpr) -> List (List Char, FExpr)
mapDefs [] = []
mapDefs ((nm, rhs) : rest) = (nm, superoptFExpr rhs) : mapDefs rest

-- | Superoptimize an 'FProg' via bounded linear contraction and dead-definition elimination.
superoptFProg :: FProg -> FProg
superoptFProg (FProg defs mainE) =
    let mainOpt = superoptFExpr mainE
        defsOpt = mapDefs defs
        reach0 = collectRefs mainOpt
        reach = closeReach (lenList defsOpt) defsOpt reach0
     in FProg (filterDefs reach defsOpt) mainOpt
