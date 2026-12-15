{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure, total dependent typechecking and conversion-checking kernel lowered to
Geometry of Interaction and Lafont Interaction Nets ("Data.GPU.GoI").

This module implements a small indexed-vector dependent type theory (@DTy@,
@TExpr@, @DExpr@) together with:

1. A strictly total reference bidirectional Haskell typechecker
   ('convCheckHs', 'inferTermHs', 'checkTermHs', 'checkObligationHs').
2. An optimal-sharing conversion checker ('convQueryToGoI') that lowers
   @2^k@-iterated type-level shape permutations via 'gIterExp2' so Lafont
   @DUP@ sharing checks exponential DAG types in @O(k)@ interactions.
3. A shared-template GPU bidirectional derivation checker ('tcKernelDefs',
   'obligationToGoI', 'encodeObligationCheckFExpr') that executes environment
   lookup, type synthesis, index arithmetic, and conversion checking directly
   inside the Lafont Interaction Net across thousands of heterogeneous
   obligations in one batch.
4. A pure zero-ALU Scott-@Nat@ conversion check ('pureVecConvToGoI') suitable
   for the certified 6-layer looped transformer VM ('Data.GPU.GoI.Core.DeltaVM').

All definitions in this module are strictly total (@Totality: total@).
-}
module Data.GPU.GoI.Typecheck (
    -- * Dependent type, index, and expression AST
    Shape5 (..),
    TShape (..),
    TExpr (..),
    DTy (..),
    DExpr (..),
    ConvQuery (..),
    Obligation (..),

    -- * Strict total reference Haskell typechecker
    rot5ShapeHs,
    compose2ShapeHs,
    iterExp2ShapeHs,
    evalTShapeHs,
    evalTExprHs,
    convCheckHs,
    lookupEnvHs,
    inferTermHs,
    checkTermHs,
    checkObligationHs,

    -- * Optimal-sharing conversion checking via Data.GPU.GoI
    lowerTShapeGoI,
    lowerTExprGoI,
    convQueryToGoI,

    -- * Batched GPU bidirectional derivation checker
    tcKernelDefs,
    encodeTExprFExpr,
    encodeTyFExpr,
    encodeEnvFExpr,
    encodeExprFExpr,
    encodeObligationCheckFExpr,
    obligationToGoI,

    -- * Pure zero-ALU conversion check for DeltaVM
    pureVecConvToGoI,

    -- * Deterministic workload generators
    mkExpConvQuery,
    mkTamperedExpConvQuery,
    generateObligations,
) where

import Data.GPU.GoI.Core (
    GoIExpr (..),
    GoIReify (..),
    gAdd,
    gAddNat,
    gAndB,
    gApp,
    gCaseNat,
    gEq,
    gFalse,
    gFst,
    gIf0,
    gIterExp2,
    gLam,
    gLetPair,
    gNat,
    gPair,
    gTrue,
    gWord32,
 )
import Data.GPU.INet.Compile (FExpr (..), FOp (..))
import Data.Nat.Dependent (Nat (..))
import GHC.Exts (Word#, eqWord#, geWord#, plusWord#, word32ToWord#, wordToWord32#)
import GHC.List (List)
import GHC.Word (Word32 (..))

wLit :: Word# -> Word32
wLit x = W32# (wordToWord32# x)

w0, w1, w2, w3, w4, w5, w6, w7, w8, w10 :: Word32
w0 = wLit 0##
w1 = wLit 1##
w2 = wLit 2##
w3 = wLit 3##
w4 = wLit 4##
w5 = wLit 5##
w6 = wLit 6##
w7 = wLit 7##
w8 = wLit 8##
w10 = wLit 10##

addW32 :: Word32 -> Word32 -> Word32
addW32 (W32# a) (W32# b) = W32# (wordToWord32# (plusWord# (word32ToWord# a) (word32ToWord# b)))

eqW32 :: Word32 -> Word32 -> Bool
eqW32 (W32# a) (W32# b) =
    case eqWord# (word32ToWord# a) (word32ToWord# b) of
        0# -> False
        _ -> True

geW32 :: Word32 -> Word32 -> Bool
geW32 (W32# a) (W32# b) =
    case geWord# (word32ToWord# a) (word32ToWord# b) of
        0# -> False
        _ -> True

{- Note [Bidirectional GPU Typechecker Encoding]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To offload genuine bidirectional typechecking onto the GPU without running any
checking logic on the host, the host encodes only raw syntax trees (`DEnv`,
`DExpr`, `DTy`) as tagged Lafont `CON` pairs and dispatches four shared
recursive templates (`$tc_lookup`, `$tc_conv`, `$tc_infer`, `$tc_check`):

  Maybe a:
    Nothing        ~> (0, 0)
    Just x         ~> (1, x)

  Env (List DTy):
    []             ~> (0, 0)
    (t : ts)       ~> (1, (t, ts))

  DTy:
    DTNat          ~> (0, 0)
    DTBool         ~> (1, 0)
    DTFun dom cod  ~> (2, (dom, cod))
    DTVec len el   ~> (3, (lenExpr, el))

  DExpr:
    EVar idx       ~> (0, idx)
    ENat n         ~> (1, n)
    EBool b        ~> (2, b)
    ELam dom body  ~> (3, (dom, body))
    EApp f a       ~> (4, (f, a))
    EVecNil el     ~> (5, el)
    EVecCons h t   ~> (6, (h, t))
    EVecAppend x y ~> (7, (x, y))
    EConv e ty     ~> (8, (e, ty))

Every `FSwitch` and `FIf` branch in `Data.GPU.INet.Compile` is branch-lifted,
so untaken branches never unpack a `NUM 0` payload as a pair and recursive
templates expand only along the actual derivation structure. Because the four
template names start with `$`, `Data.GPU.GoI.runGoISessionPrograms` shares one
copy across all obligations in a heterogeneous batch.
-}

--------------------------------------------------------------------------------
-- Dependent Type, Index, and Expression AST
--------------------------------------------------------------------------------

-- | Five-axis dimension tuple used for higher-order type-level axis permutations.
data Shape5 = MkShape5 !Word32 !Word32 !Word32 !Word32 !Word32
    deriving (Eq, Show)

-- | Type-level 5-axis shape expressions supporting shared @2^k@-fold permutations.
data TShape
    = -- | Concrete 5-axis shape tuple @(d0, d1, d2, d3, d4)@.
      TShapeLit !Word32 !Word32 !Word32 !Word32 !Word32
    | -- | Shared @2^k@-fold cyclic axis permutation (@let f0 = perm; f1 = f0 . f0; ...@).
      TLetIter !Nat !TShape
    deriving (Eq, Show)

-- | Type-level vector length expression evaluated during conversion checking.
data TExpr
    = -- | Concrete 32-bit dimension literal.
      TDim !Word32
    | -- | Type-level dimension sum @m + n@.
      TAdd !TExpr !TExpr
    | -- | Leading axis projection from a 5-axis shape expression.
      TProj0 !TShape
    deriving (Eq, Show)

-- | Types of the mini indexed-vector dependent type theory.
data DTy
    = -- | 32-bit natural number scalar type.
      DTNat
    | -- | Boolean scalar type.
      DTBool
    | -- | Non-dependent function type @A -> B@.
      DTFun !DTy !DTy
    | -- | Length-indexed vector type @Vec len elemTy@.
      DTVec !TExpr !DTy
    deriving (Eq, Show)

-- | De Bruijn indexed terms with indexed vector operations and explicit conversion.
data DExpr
    = -- | De Bruijn variable reference.
      EVar !Nat
    | -- | Natural number literal.
      ENat !Word32
    | -- | Boolean literal.
      EBool !Bool
    | -- | Domain-annotated lambda abstraction.
      ELam !DTy !DExpr
    | -- | Function application.
      EApp !DExpr !DExpr
    | -- | Empty vector @Nil \@A : Vec 0 A@.
      EVecNil !DTy
    | -- | Vector cons @h :: t : Vec (1 + n) A@.
      EVecCons !DExpr !DExpr
    | -- | Vector append @xs ++ ys : Vec (m + n) A@.
      EVecAppend !DExpr !DExpr
    | -- | Explicit conversion cast @e |> T@ checking @infer(e) ~= T@.
      EConv !DExpr !DTy
    deriving (Eq, Show)

-- | A dependent conversion-checking query @lhs ~=? rhs@.
data ConvQuery = MkConvQuery
    { cqLhs :: !DTy
    -- ^ Left-hand dependent type.
    , cqRhs :: !DTy
    -- ^ Right-hand dependent type.
    }
    deriving (Eq, Show)

-- | A complete bidirectional typechecking obligation @env |- expr : expected@.
data Obligation = MkObligation
    { obEnv :: !(List DTy)
    -- ^ De Bruijn typing context (head is index @0@).
    , obExpr :: !DExpr
    -- ^ Term whose derivation is checked.
    , obExpected :: !DTy
    -- ^ Expected dependent type.
    }
    deriving (Eq, Show)

--------------------------------------------------------------------------------
-- Strictly Total Reference Haskell Typechecker
--------------------------------------------------------------------------------

-- | Cyclic axis permutation @(a, b, c, d, e) -> (b, c, d, e, a)@.
{-# NOINLINE rot5ShapeHs #-}
rot5ShapeHs :: Shape5 -> Shape5
rot5ShapeHs (MkShape5 a b c d e) = MkShape5 b c d e a

-- | Strict self-composition @compose2ShapeHs f = \x -> let !y = f x in f y@ (O(1) heap on GHC).
{-# NOINLINE compose2ShapeHs #-}
compose2ShapeHs :: (Shape5 -> Shape5) -> (Shape5 -> Shape5)
compose2ShapeHs f = \ !x -> let !y = f x in f y

-- | Structural @2^k@-fold higher-order self-composition.
{-# NOINLINE iterExp2ShapeHs #-}
iterExp2ShapeHs :: Nat -> (Shape5 -> Shape5) -> (Shape5 -> Shape5)
iterExp2ShapeHs Zero f = f
iterExp2ShapeHs (Succ k) f = iterExp2ShapeHs k (compose2ShapeHs f)

-- | Evaluate a type-level 5-axis shape expression on the host CPU.
{-# NOINLINE evalTShapeHs #-}
evalTShapeHs :: TShape -> Shape5
evalTShapeHs (TShapeLit a b c d e) = MkShape5 a b c d e
evalTShapeHs (TLetIter k sh) = iterExp2ShapeHs k rot5ShapeHs (evalTShapeHs sh)

-- | Evaluate a type-level length expression to its normal-form 32-bit dimension.
{-# NOINLINE evalTExprHs #-}
evalTExprHs :: TExpr -> Word32
evalTExprHs (TDim n) = n
evalTExprHs (TAdd a b) = addW32 (evalTExprHs a) (evalTExprHs b)
evalTExprHs (TProj0 sh) =
    case evalTShapeHs sh of
        MkShape5 a _ _ _ _ -> a

-- | Structural dependent type conversion checker (@lhs ~= rhs@) on the host CPU.
{-# NOINLINE convCheckHs #-}
convCheckHs :: DTy -> DTy -> Bool
convCheckHs DTNat DTNat = True
convCheckHs DTBool DTBool = True
convCheckHs (DTFun d1 c1) (DTFun d2 c2) = convCheckHs d1 d2 && convCheckHs c1 c2
convCheckHs (DTVec n1 e1) (DTVec n2 e2) = eqW32 (evalTExprHs n1) (evalTExprHs n2) && convCheckHs e1 e2
convCheckHs _ _ = False

-- | Look up a De Bruijn variable index in a typing context.
lookupEnvHs :: List DTy -> Nat -> Maybe DTy
lookupEnvHs [] _ = Nothing
lookupEnvHs (t : _) Zero = Just t
lookupEnvHs (_ : ts) (Succ k) = lookupEnvHs ts k

-- | Synthesize the dependent type of a term in a typing context.
{-# NOINLINE inferTermHs #-}
inferTermHs :: List DTy -> DExpr -> Maybe DTy
inferTermHs env (EVar idx) = lookupEnvHs env idx
inferTermHs _ (ENat _) = Just DTNat
inferTermHs _ (EBool _) = Just DTBool
inferTermHs env (ELam dom body) =
    case inferTermHs (dom : env) body of
        Just cod -> Just (DTFun dom cod)
        Nothing -> Nothing
inferTermHs env (EApp f a) =
    case inferTermHs env f of
        Just (DTFun dom cod) ->
            if checkTermHs env a dom
                then Just cod
                else Nothing
        _ -> Nothing
inferTermHs _ (EVecNil elTy) = Just (DTVec (TDim w0) elTy)
inferTermHs env (EVecCons hd tl) =
    case inferTermHs env hd of
        Just th ->
            case inferTermHs env tl of
                Just (DTVec n elTy) ->
                    if convCheckHs th elTy
                        then Just (DTVec (TAdd (TDim w1) n) elTy)
                        else Nothing
                _ -> Nothing
        Nothing -> Nothing
inferTermHs env (EVecAppend xs ys) =
    case inferTermHs env xs of
        Just (DTVec m elA) ->
            case inferTermHs env ys of
                Just (DTVec n elB) ->
                    if convCheckHs elA elB
                        then Just (DTVec (TAdd m n) elA)
                        else Nothing
                _ -> Nothing
        _ -> Nothing
inferTermHs env (EConv e tgtTy) =
    if checkTermHs env e tgtTy
        then Just tgtTy
        else Nothing

-- | Check a term against an expected dependent type using 'inferTermHs' and 'convCheckHs'.
{-# NOINLINE checkTermHs #-}
checkTermHs :: List DTy -> DExpr -> DTy -> Bool
checkTermHs env expr expected =
    case inferTermHs env expr of
        Just inferred -> convCheckHs inferred expected
        Nothing -> False

-- | Check a complete 'Obligation' on the host CPU.
{-# NOINLINE checkObligationHs #-}
checkObligationHs :: Obligation -> Bool
checkObligationHs (MkObligation env expr expected) = checkTermHs env expr expected

--------------------------------------------------------------------------------
-- Optimal-Sharing Conversion Checking via Data.GPU.GoI
--------------------------------------------------------------------------------

type GoIShape5 = (Word32, (Word32, (Word32, (Word32, Word32))))

rot5GoI :: GoIExpr (GoIShape5 -> GoIShape5)
rot5GoI =
    gLam $ \t ->
        gLetPair t $ \a r1 ->
            gLetPair r1 $ \b r2 ->
                gLetPair r2 $ \c r3 ->
                    gLetPair r3 $ \d e ->
                        gPair b (gPair c (gPair d (gPair e a)))

-- | Lower a type-level 5-axis shape expression to a 'GoIExpr' using optimal @DUP@ sharing.
lowerTShapeGoI :: TShape -> GoIExpr GoIShape5
lowerTShapeGoI (TShapeLit a b c d e) =
    gPair (gWord32 a) (gPair (gWord32 b) (gPair (gWord32 c) (gPair (gWord32 d) (gWord32 e))))
lowerTShapeGoI (TLetIter k sh) = gApp (gIterExp2 k rot5GoI) (lowerTShapeGoI sh)

-- | Lower a type-level length expression to a GPU 'GoIExpr' @Word32@.
lowerTExprGoI :: TExpr -> GoIExpr Word32
lowerTExprGoI (TDim n) = gWord32 n
lowerTExprGoI (TAdd a b) = gAdd (lowerTExprGoI a) (lowerTExprGoI b)
lowerTExprGoI (TProj0 sh) = gFst (lowerTShapeGoI sh)

convTyGoI :: DTy -> DTy -> GoIExpr Bool
convTyGoI DTNat DTNat = gTrue
convTyGoI DTBool DTBool = gTrue
convTyGoI (DTFun d1 c1) (DTFun d2 c2) = gAndB (convTyGoI d1 d2) (convTyGoI c1 c2)
convTyGoI (DTVec n1 e1) (DTVec n2 e2) =
    gAndB
        (gIf0 (gEq (lowerTExprGoI n1) (lowerTExprGoI n2)) gTrue gFalse)
        (convTyGoI e1 e2)
convTyGoI _ _ = gFalse

{- | Lower a dependent conversion query @lhs ~=? rhs@ to a 'GoIExpr' @Bool@
with zero host pre-evaluation of @TLetIter@ or @TAdd@ index terms.
-}
convQueryToGoI :: ConvQuery -> GoIExpr Bool
convQueryToGoI (MkConvQuery lhs rhs) = convTyGoI lhs rhs

--------------------------------------------------------------------------------
-- Shared-Template GPU Bidirectional Derivation Checker
--------------------------------------------------------------------------------

natToW32 :: Nat -> Word32
natToW32 Zero = w0
natToW32 (Succ k) = addW32 w1 (natToW32 k)

mNothingF :: FExpr
mNothingF = FPair (FNum w0) (FNum w0)

mJustF :: FExpr -> FExpr
mJustF x = FPair (FNum w1) x

matchMaybeF :: List Char -> List Char -> List Char -> FExpr -> FExpr -> (FExpr -> FExpr) -> FExpr
matchMaybeF tv vv pv scrut onNothing onJust =
    FLetPair tv vv scrut (FSwitch (FVar tv) onNothing pv (onJust (FVar vv)))

{- | Four shared recursive Lafont Interaction Net templates (@$tc_lookup@,
@$tc_conv@, @$tc_infer@, @$tc_check@) executing the full bidirectional
dependent typechecker on the GPU.
-}
tcKernelDefs :: List (List Char, FExpr)
tcKernelDefs =
    [ ("$tc_lookup", tcLookupDef)
    , ("$tc_conv", tcConvDef)
    , ("$tc_infer", tcInferDef)
    , ("$tc_check", tcCheckDef)
    ]
  where
    tcLookupDef :: FExpr
    tcLookupDef =
        FLam "env"
            $ FLam "idx"
            $ FLetPair "et" "ep" (FVar "env")
            $ FSwitch
                (FVar "et")
                mNothingF
                "e1"
                ( FLetPair "hd" "tl" (FVar "ep") $
                    FSwitch
                        (FVar "idx")
                        (mJustF (FVar "hd"))
                        "pidx"
                        (FApp (FApp (FRef "$tc_lookup") (FVar "tl")) (FVar "pidx"))
                )

    tcConvDef :: FExpr
    tcConvDef =
        FLam "t1"
            $ FLam "t2"
            $ FLetPair "k1" "p1" (FVar "t1")
            $ FLetPair "k2" "p2" (FVar "t2")
            $ FIf
                (FOp2 FEq (FVar "k1") (FVar "k2"))
                ( FIf
                    (FOp2 FLt (FVar "k1") (FNum w2))
                    (FNum w1)
                    ( FIf
                        (FOp2 FEq (FVar "k1") (FNum w2))
                        ( FLetPair "d1" "c1" (FVar "p1")
                            $ FLetPair "d2" "c2" (FVar "p2")
                            $ FOp2
                                FAnd
                                (FApp (FApp (FRef "$tc_conv") (FVar "d1")) (FVar "d2"))
                                (FApp (FApp (FRef "$tc_conv") (FVar "c1")) (FVar "c2"))
                        )
                        ( FLetPair "n1" "e1" (FVar "p1")
                            $ FLetPair "n2" "e2" (FVar "p2")
                            $ FOp2
                                FAnd
                                (FOp2 FEq (FVar "n1") (FVar "n2"))
                                (FApp (FApp (FRef "$tc_conv") (FVar "e1")) (FVar "e2"))
                        )
                    )
                )
                (FNum w0)

    tcInferDef :: FExpr
    tcInferDef =
        FLam "env"
            $ FLam "ex"
            $ FLetPair "tag" "pay" (FVar "ex")
            $ FIf
                (FOp2 FLt (FVar "tag") (FNum w4))
                ( FIf
                    (FOp2 FLt (FVar "tag") (FNum w2))
                    ( FIf
                        (FOp2 FEq (FVar "tag") (FNum w0))
                        -- 0: EVar idx
                        (FApp (FApp (FRef "$tc_lookup") (FVar "env")) (FVar "pay"))
                        -- 1: ENat _
                        (mJustF (FPair (FNum w0) (FNum w0)))
                    )
                    ( FIf
                        (FOp2 FEq (FVar "tag") (FNum w2))
                        -- 2: EBool _
                        (mJustF (FPair (FNum w1) (FNum w0)))
                        -- 3: ELam dom body
                        ( FLetPair "ldom" "lbody" (FVar "pay") $
                            matchMaybeF
                                "mlt"
                                "mlv"
                                "mlp"
                                ( FApp
                                    (FApp (FRef "$tc_infer") (FPair (FNum w1) (FPair (FVar "ldom") (FVar "env"))))
                                    (FVar "lbody")
                                )
                                mNothingF
                                (\cod -> mJustF (FPair (FNum w2) (FPair (FVar "ldom") cod)))
                        )
                    )
                )
                ( FIf
                    (FOp2 FLt (FVar "tag") (FNum w6))
                    ( FIf
                        (FOp2 FEq (FVar "tag") (FNum w4))
                        -- 4: EApp f a
                        ( FLetPair "af" "aa" (FVar "pay") $
                            matchMaybeF
                                "mat"
                                "mav"
                                "map"
                                (FApp (FApp (FRef "$tc_infer") (FVar "env")) (FVar "af"))
                                mNothingF
                                ( \tf ->
                                    FLetPair "fk" "fp" tf $
                                        FIf
                                            (FOp2 FEq (FVar "fk") (FNum w2))
                                            ( FLetPair "fdom" "fcod" (FVar "fp") $
                                                FIf
                                                    (FApp (FApp (FApp (FRef "$tc_check") (FVar "env")) (FVar "aa")) (FVar "fdom"))
                                                    (mJustF (FVar "fcod"))
                                                    mNothingF
                                            )
                                            mNothingF
                                )
                        )
                        -- 5: EVecNil elTy
                        (mJustF (FPair (FNum w3) (FPair (FNum w0) (FVar "pay"))))
                    )
                    ( FIf
                        (FOp2 FEq (FVar "tag") (FNum w6))
                        -- 6: EVecCons hd tl
                        ( FLetPair "chd" "ctl" (FVar "pay") $
                            matchMaybeF
                                "mct1"
                                "mcv1"
                                "mcp1"
                                (FApp (FApp (FRef "$tc_infer") (FVar "env")) (FVar "chd"))
                                mNothingF
                                ( \th ->
                                    matchMaybeF
                                        "mct2"
                                        "mcv2"
                                        "mcp2"
                                        (FApp (FApp (FRef "$tc_infer") (FVar "env")) (FVar "ctl"))
                                        mNothingF
                                        ( \tt ->
                                            FLetPair "ck" "cp" tt $
                                                FIf
                                                    (FOp2 FEq (FVar "ck") (FNum w3))
                                                    ( FLetPair "clen" "cel" (FVar "cp") $
                                                        FIf
                                                            (FApp (FApp (FRef "$tc_conv") th) (FVar "cel"))
                                                            (mJustF (FPair (FNum w3) (FPair (FOp2 FAdd (FNum w1) (FVar "clen")) (FVar "cel"))))
                                                            mNothingF
                                                    )
                                                    mNothingF
                                        )
                                )
                        )
                        ( FIf
                            (FOp2 FEq (FVar "tag") (FNum w7))
                            -- 7: EVecAppend xs ys
                            ( FLetPair "axs" "ays" (FVar "pay") $
                                matchMaybeF
                                    "mxt1"
                                    "mxv1"
                                    "mxp1"
                                    (FApp (FApp (FRef "$tc_infer") (FVar "env")) (FVar "axs"))
                                    mNothingF
                                    ( \tx ->
                                        matchMaybeF
                                            "mxt2"
                                            "mxv2"
                                            "mxp2"
                                            (FApp (FApp (FRef "$tc_infer") (FVar "env")) (FVar "ays"))
                                            mNothingF
                                            ( \ty ->
                                                FLetPair "xk" "xp" tx
                                                    $ FLetPair "yk" "yp" ty
                                                    $ FIf
                                                        (FOp2 FAnd (FOp2 FEq (FVar "xk") (FNum w3)) (FOp2 FEq (FVar "yk") (FNum w3)))
                                                        ( FLetPair "xm" "xea" (FVar "xp")
                                                            $ FLetPair "yn" "yeb" (FVar "yp")
                                                            $ FIf
                                                                (FApp (FApp (FRef "$tc_conv") (FVar "xea")) (FVar "yeb"))
                                                                (mJustF (FPair (FNum w3) (FPair (FOp2 FAdd (FVar "xm") (FVar "yn")) (FVar "xea"))))
                                                                mNothingF
                                                        )
                                                        mNothingF
                                            )
                                    )
                            )
                            -- 8: EConv e tgtTy
                            ( FLetPair "ce" "ctgt" (FVar "pay") $
                                FIf
                                    (FApp (FApp (FApp (FRef "$tc_check") (FVar "env")) (FVar "ce")) (FVar "ctgt"))
                                    (mJustF (FVar "ctgt"))
                                    mNothingF
                            )
                        )
                    )
                )

    tcCheckDef :: FExpr
    tcCheckDef =
        FLam "env"
            $ FLam "ex"
            $ FLam "expTy"
            $ matchMaybeF
                "mht"
                "mhv"
                "mhp"
                (FApp (FApp (FRef "$tc_infer") (FVar "env")) (FVar "ex"))
                (FNum w0)
                (\gotTy -> FApp (FApp (FRef "$tc_conv") gotTy) (FVar "expTy"))

-- | Encode a type-level length expression as an unevaluated 'FExpr' for GPU conversion checking.
encodeTExprFExpr :: TExpr -> FExpr
encodeTExprFExpr te =
    case unGoIExpr (lowerTExprGoI te) Zero of
        MkGoIReify e _ _ -> e

-- | Encode a dependent type 'DTy' as a tagged Lafont pair AST (zero host checking).
encodeTyFExpr :: DTy -> FExpr
encodeTyFExpr DTNat = FPair (FNum w0) (FNum w0)
encodeTyFExpr DTBool = FPair (FNum w1) (FNum w0)
encodeTyFExpr (DTFun dom cod) = FPair (FNum w2) (FPair (encodeTyFExpr dom) (encodeTyFExpr cod))
encodeTyFExpr (DTVec len el) = FPair (FNum w3) (FPair (encodeTExprFExpr len) (encodeTyFExpr el))

-- | Encode a De Bruijn typing context as a tagged Lafont pair list.
encodeEnvFExpr :: List DTy -> FExpr
encodeEnvFExpr [] = FPair (FNum w0) (FNum w0)
encodeEnvFExpr (t : ts) = FPair (FNum w1) (FPair (encodeTyFExpr t) (encodeEnvFExpr ts))

-- | Encode a term 'DExpr' as a tagged Lafont pair AST (zero host checking).
encodeExprFExpr :: DExpr -> FExpr
encodeExprFExpr (EVar idx) = FPair (FNum w0) (FNum (natToW32 idx))
encodeExprFExpr (ENat n) = FPair (FNum w1) (FNum n)
encodeExprFExpr (EBool b) = FPair (FNum w2) (FNum (if b then w1 else w0))
encodeExprFExpr (ELam dom body) = FPair (FNum w3) (FPair (encodeTyFExpr dom) (encodeExprFExpr body))
encodeExprFExpr (EApp f a) = FPair (FNum w4) (FPair (encodeExprFExpr f) (encodeExprFExpr a))
encodeExprFExpr (EVecNil el) = FPair (FNum w5) (encodeTyFExpr el)
encodeExprFExpr (EVecCons hd tl) = FPair (FNum w6) (FPair (encodeExprFExpr hd) (encodeExprFExpr tl))
encodeExprFExpr (EVecAppend xs ys) = FPair (FNum w7) (FPair (encodeExprFExpr xs) (encodeExprFExpr ys))
encodeExprFExpr (EConv e tgt) = FPair (FNum w8) (FPair (encodeExprFExpr e) (encodeTyFExpr tgt))

{- | Encode a complete 'Obligation' as a direct call to @$tc_check@ returning
@FNum 1@ (well-typed) or @FNum 0@ (rejected).
-}
encodeObligationCheckFExpr :: Obligation -> FExpr
encodeObligationCheckFExpr (MkObligation env expr expected) =
    FApp
        (FApp (FApp (FRef "$tc_check") (encodeEnvFExpr env)) (encodeExprFExpr expr))
        (encodeTyFExpr expected)

{- | Lift an 'Obligation' into a typed 'GoIExpr' @Bool@ backed by the shared
GPU bidirectional typechecker templates ('tcKernelDefs'), ready for batched
execution with 'Data.GPU.GoI.runViaGoIProgramsWith'.
-}
obligationToGoI :: Obligation -> GoIExpr Bool
obligationToGoI ob = GoIExpr $ \n0 ->
    let chk = encodeObligationCheckFExpr ob
        pTrue = FLam "$bf" (FLam "$bt" (FVar "$bt"))
        pFalse = FLam "$bf" (FLam "$bt" (FVar "$bf"))
     in MkGoIReify (FIf chk pTrue pFalse) tcKernelDefs n0

--------------------------------------------------------------------------------
-- Pure Zero-ALU Conversion Check for Certified DeltaVM
--------------------------------------------------------------------------------

checkEqNatPure :: GoIExpr Nat -> Nat -> GoIExpr Bool
checkEqNatPure n Zero = gCaseNat n gTrue (\_ -> gFalse)
checkEqNatPure n (Succ k) = gCaseNat n gFalse (\p -> checkEqNatPure p k)

{- | Pure zero-ALU conversion check for @Vec (a + b) Nat ~= Vec c Nat@ using
Scott-encoded Peano 'Nat' addition and structural peeling. Emits zero hardware
arithmetic cells so it executes directly on the certified 6-layer looped
transformer VM ('Data.GPU.GoI.Core.DeltaVM').
-}
pureVecConvToGoI :: Nat -> Nat -> Nat -> GoIExpr Bool
pureVecConvToGoI a b expected = checkEqNatPure (gAddNat (gNat a) (gNat b)) expected

--------------------------------------------------------------------------------
-- Deterministic Workload Generators (Positive + Tampered Obligations)
--------------------------------------------------------------------------------

pow2Mod5Nat :: Nat -> Word32
pow2Mod5Nat Zero = w1
pow2Mod5Nat (Succ k) =
    let p = pow2Mod5Nat k
     in if eqW32 p w1
            then w2
            else
                if eqW32 p w2
                    then w4
                    else
                        if eqW32 p w4
                            then w3
                            else w1

-- | Build a valid (@Refl@) exponential-sharing dependent conversion query of depth @k@.
mkExpConvQuery :: Nat -> Word32 -> ConvQuery
mkExpConvQuery k seed =
    let s1 = addW32 seed w1
        s2 = addW32 seed w2
        s3 = addW32 seed w3
        s4 = addW32 seed w4
        lhs = DTVec (TProj0 (TLetIter k (TShapeLit seed s1 s2 s3 s4))) DTNat
        rhs = DTVec (TDim (addW32 seed (pow2Mod5Nat k))) DTNat
     in MkConvQuery lhs rhs

-- | Build a tampered (non-convertible) exponential-sharing conversion query of depth @k@.
mkTamperedExpConvQuery :: Nat -> Word32 -> Bool -> ConvQuery
mkTamperedExpConvQuery k seed wrongElemTy =
    let s1 = addW32 seed w1
        s2 = addW32 seed w2
        s3 = addW32 seed w3
        s4 = addW32 seed w4
        lhs = DTVec (TProj0 (TLetIter k (TShapeLit seed s1 s2 s3 s4))) DTNat
        rhs =
            if wrongElemTy
                then DTVec (TDim (addW32 seed (pow2Mod5Nat k))) DTBool
                else DTVec (TDim (addW32 (addW32 seed (pow2Mod5Nat k)) w1)) DTNat
     in MkConvQuery lhs rhs

mkObligationAt :: Word32 -> Word32 -> Word32 -> Word32 -> Obligation
mkObligationAt i k aOff bOff =
    let a = addW32 w1 aOff
        b = addW32 w1 bOff
        vecA = DTVec (TDim a) DTNat
        vecB = DTVec (TDim b) DTNat
        vecTwo = EVecCons (ENat i) (EVecCons (ENat (addW32 i w1)) (EVecNil DTNat))
        vecThree = EVecCons (ENat (addW32 i w2)) vecTwo
        one = Succ Zero
        two = Succ one
     in if eqW32 k w0
            then
                -- 0: Valid lambda + VecCons + VecAppend with TAdd expected length
                MkObligation
                    []
                    (ELam vecA (EVecAppend (EVecCons (ENat i) (EVar Zero)) vecTwo))
                    (DTFun vecA (DTVec (TAdd (TDim a) (TDim w3)) DTNat))
            else
                if eqW32 k w1
                    then
                        -- 1: Valid higher-order EApp applying Vec-extending function to concrete Vec
                        MkObligation
                            [vecA]
                            ( EApp
                                (ELam vecA (EVecAppend (EVar Zero) vecThree))
                                (EVar Zero)
                            )
                            (DTVec (TAdd (TDim a) (TDim w3)) DTNat)
                    else
                        if eqW32 k w2
                            then
                                -- 2: Valid EConv casting VecAppend via explicit index sum
                                MkObligation
                                    [vecA, vecB]
                                    (EConv (EVecAppend (EVar Zero) (EVar one)) (DTVec (TDim (addW32 a b)) DTNat))
                                    (DTVec (TAdd (TDim b) (TDim a)) DTNat)
                            else
                                if eqW32 k w3
                                    then
                                        -- 3: Valid nested Vec (Vec) cons + append
                                        MkObligation
                                            [vecA]
                                            (EVecCons (EVar Zero) (EVecCons (EVar Zero) (EVecNil vecA)))
                                            (DTVec (TDim w2) vecA)
                                    else
                                        if eqW32 k w4
                                            then
                                                -- 4: Valid EConv with shared 2^6 type-level axis permutation inside obligation!
                                                let six = Succ (Succ (Succ (Succ (Succ (Succ Zero)))))
                                                    permLen = TProj0 (TLetIter six (TShapeLit a (addW32 a w1) (addW32 a w2) (addW32 a w3) (addW32 a w4)))
                                                    -- 2^6 mod 5 == 4, so permLen normalizes to a + 4
                                                    body = EVecAppend (EVecCons (ENat i) (EVar Zero)) vecThree
                                                 in MkObligation
                                                        [vecA]
                                                        (EConv body (DTVec permLen DTNat))
                                                        (DTVec (TDim (addW32 a w4)) DTNat)
                                            else
                                                if eqW32 k w5
                                                    then
                                                        -- 5: Valid 2-arg function returning Bool-vector append
                                                        let vBool = DTVec (TDim a) DTBool
                                                         in MkObligation
                                                                []
                                                                (ELam vBool (ELam DTBool (EVecCons (EVar Zero) (EVecCons (EBool True) (EVar one)))))
                                                                (DTFun vBool (DTFun DTBool (DTVec (TDim (addW32 a w2)) DTBool)))
                                                    else
                                                        if eqW32 k w6
                                                            then
                                                                -- 6: TAMPERED — wrong vector length index (off by 1: a+4 instead of a+3)
                                                                MkObligation
                                                                    []
                                                                    (ELam vecA (EVecAppend (EVecCons (ENat i) (EVar Zero)) vecTwo))
                                                                    (DTFun vecA (DTVec (TAdd (TDim a) (TDim w4)) DTNat))
                                                            else
                                                                if eqW32 k w7
                                                                    then
                                                                        -- 7: TAMPERED — wrong element type in EVecCons (Bool pushed onto Vec Nat)
                                                                        MkObligation
                                                                            [vecA]
                                                                            (EVecCons (EBool True) (EVar Zero))
                                                                            (DTVec (TDim (addW32 a w1)) DTNat)
                                                                    else
                                                                        if eqW32 k w8
                                                                            then
                                                                                -- 8: TAMPERED — wrong argument domain in EApp + bad EConv
                                                                                MkObligation
                                                                                    [vecA]
                                                                                    (EApp (ELam DTBool (EVar Zero)) (ENat i))
                                                                                    DTBool
                                                                            else
                                                                                -- 9: TAMPERED — out-of-bounds De Bruijn variable / bad conversion
                                                                                MkObligation
                                                                                    [vecA]
                                                                                    (EConv (EVecAppend (EVar Zero) (EVar two)) (DTVec (TDim (addW32 a w1)) DTNat))
                                                                                    (DTVec (TDim (addW32 a w1)) DTNat)

nextMod :: Word32 -> Word32 -> Word32
nextMod lim x =
    let x1 = addW32 x w1
     in if geW32 x1 lim then w0 else x1

{- | Generate @n@ deterministic heterogeneous dependent typechecking obligations
(60% valid across 6 derivation families including @EConv@ with @TLetIter@,
40% tampered across 4 distinct ill-typed error modes).
-}
generateObligations :: Nat -> List Obligation
generateObligations count = go count w0 w0 w0 w0
  where
    go :: Nat -> Word32 -> Word32 -> Word32 -> Word32 -> List Obligation
    go Zero _ _ _ _ = []
    go (Succ remN) !idx !k !aOff !bOff =
        mkObligationAt idx k aOff bOff
            : go remN (addW32 idx w1) (nextMod w10 k) (nextMod w7 aOff) (nextMod w5 bOff)
