{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Pure, total x86-64 AVX-512 + OpenMP C emitter from backend-neutral
"Data.GPU.Kernel.Dependent".

Depends only on @base@ and @dependent-base@ (zero FFI or system header
dependencies), so it compiles identically on native GHC and WebAssembly GHC.
-}
module Data.GPU.Emit.AVX512 (
    emitAVX512,
    emitDeltaVMAVX512,
) where

import Data.GPU.Kernel.Dependent
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)
import Prelude (Bool (..), Char)

emitTy :: GPUTy -> List Char
emitTy TyF32 = "float"
emitTy TyU32 = "uint32_t"
emitTy TyBool = "bool"

emitParamDecl :: Nat -> BindingSpec -> List Char
emitParamDecl idx (MkBinding ReadOnly ty) =
    concatStr
        [ "const "
        , emitTy ty
        , " * restrict buf_"
        , natToString idx
        , ", uint32_t len_"
        , natToString idx
        ]
emitParamDecl idx (MkBinding ReadWrite ty) =
    concatStr
        [ emitTy ty
        , " * restrict buf_"
        , natToString idx
        , ", uint32_t len_"
        , natToString idx
        ]
emitParamDecl idx (MkBinding ReadWriteAtomic ty) =
    concatStr
        [ "_Atomic "
        , emitTy ty
        , " * buf_"
        , natToString idx
        , ", uint32_t len_"
        , natToString idx
        ]

emitParams :: forall {k :: Nat}. Nat -> Vec BindingSpec k -> List Char
emitParams _ VNil = []
emitParams idx (VCons spec VNil) = emitParamDecl idx spec
emitParams idx (VCons spec rest) =
    concatStr [emitParamDecl idx spec, ", ", emitParams (Succ idx) rest]

emitShared :: SharedMemSpec -> List Char
emitShared NoShared = []
emitShared (UseShared ty sn _) =
    concatStr
        [ "    "
        , emitTy ty
        , " shared_mem["
        , natToString (snatToNat sn)
        , "];\n"
        ]

emitBufName :: Nat -> List Char
emitBufName n = appendStr "buf_" (natToString n)

emitLenName :: Nat -> List Char
emitLenName n = appendStr "len_" (natToString n)

emitExpr :: forall {k :: Nat} {ctx :: BufferCtx k} {ty :: GPUTy}. Nat -> GPUExpr ctx ty -> List Char
emitExpr _ EGidX = "gid_x"
emitExpr _ ELidX = "lid_x"
emitExpr _ EWidX = "wid_x"
emitExpr _ EGridStrideX = "total_threads"
emitExpr _ (EVar v) = v
emitExpr _ (ELitU32 n) = appendStr (natToString n) "u"
emitExpr _ (ELitU32Hex h) = appendStr h "u"
emitExpr _ (ELitF32Frac num sden _) =
    concatStr ["((float)", natToString num, "u / (float)", natToString (snatToNat sden), "u)"]
emitExpr _ (ELitBool True) = "true"
emitExpr _ (ELitBool False) = "false"
emitExpr wg (EAdd a b) = concatStr ["(", emitExpr wg a, " + ", emitExpr wg b, ")"]
emitExpr wg (ESub a b) = concatStr ["(", emitExpr wg a, " - ", emitExpr wg b, ")"]
emitExpr wg (EMul a b) = concatStr ["(", emitExpr wg a, " * ", emitExpr wg b, ")"]
emitExpr wg (EBitAnd a b) = concatStr ["(", emitExpr wg a, " & ", emitExpr wg b, ")"]
emitExpr wg (EBitOr a b) = concatStr ["(", emitExpr wg a, " | ", emitExpr wg b, ")"]
emitExpr wg (EBitXor a b) = concatStr ["(", emitExpr wg a, " ^ ", emitExpr wg b, ")"]
emitExpr wg (EShl a s) = concatStr ["(", emitExpr wg a, " << ", natToString s, "u)"]
emitExpr wg (EShr a s) = concatStr ["(", emitExpr wg a, " >> ", natToString s, "u)"]
emitExpr wg (EShlVar a b) = concatStr ["(", emitExpr wg a, " << (", emitExpr wg b, " & 31u))"]
emitExpr wg (EShrVar a b) = concatStr ["(", emitExpr wg a, " >> (", emitExpr wg b, " & 31u))"]
emitExpr wg (ESelectU32 c t f) = concatStr ["((", emitExpr wg c, ") ? (", emitExpr wg t, ") : (", emitExpr wg f, "))"]
emitExpr wg (ELt a b) = concatStr ["(", emitExpr wg a, " < ", emitExpr wg b, ")"]
emitExpr wg (EGe a b) = concatStr ["(", emitExpr wg a, " >= ", emitExpr wg b, ")"]
emitExpr wg (EEq a b) = concatStr ["(", emitExpr wg a, " == ", emitExpr wg b, ")"]
emitExpr wg (ENe a b) = concatStr ["(", emitExpr wg a, " != ", emitExpr wg b, ")"]
emitExpr wg (EAnd a b) = concatStr ["(", emitExpr wg a, " && ", emitExpr wg b, ")"]
emitExpr wg (EOr a b) = concatStr ["(", emitExpr wg a, " || ", emitExpr wg b, ")"]
emitExpr _ (EArrayLen h) = emitLenName (bindingIndex h)
emitExpr wg (EReadBuf _ h idx) = concatStr [emitBufName (bindingIndex h), "[", emitExpr wg idx, "]"]
emitExpr wg (EAtomicLoadU32 _ h idx) =
    concatStr ["atomic_load_explicit(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "], memory_order_relaxed)"]
emitExpr wg (EReadShared idx) = concatStr ["shared_mem[", emitExpr wg idx, "]"]

emitAssocSymbol :: forall {ty :: GPUTy}. AssocOp ty -> List Char
emitAssocSymbol (AssocAddF32 _) = "+"
emitAssocSymbol (AssocAddU32 _) = "+"

emitStmt :: forall {k :: Nat} {ctx :: BufferCtx k}. Nat -> List Char -> GPUStmt ctx -> List Char
emitStmt _ _ SNop = []
emitStmt wg ind (SSeq a b) = appendStr (emitStmt wg ind a) (emitStmt wg ind b)
emitStmt wg ind (SLetU32 name e) =
    concatStr [ind, "const uint32_t ", name, " = ", emitExpr wg e, ";\n"]
emitStmt wg ind (SVarU32 name e) =
    concatStr [ind, "uint32_t ", name, " = ", emitExpr wg e, ";\n"]
emitStmt wg ind (SAssignU32 name e) =
    concatStr [ind, name, " = ", emitExpr wg e, ";\n"]
emitStmt wg ind (SWriteBuf _ h idx val) =
    concatStr [ind, emitBufName (bindingIndex h), "[", emitExpr wg idx, "] = ", emitExpr wg val, ";\n"]
emitStmt wg ind (SAtomicAddU32 _ h idx val) =
    concatStr [ind, "atomic_fetch_add_explicit(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "], ", emitExpr wg val, ", memory_order_relaxed);\n"]
emitStmt wg ind (SAtomicAddLetU32 name _ h idx val) =
    concatStr [ind, "const uint32_t ", name, " = atomic_fetch_add_explicit(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "], ", emitExpr wg val, ", memory_order_relaxed);\n"]
emitStmt wg ind (SAtomicStoreU32 _ h idx val) =
    concatStr [ind, "atomic_store_explicit(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "], ", emitExpr wg val, ", memory_order_relaxed);\n"]
emitStmt wg ind (SAtomicExchLetU32 name _ h idx val) =
    concatStr [ind, "const uint32_t ", name, " = atomic_exchange_explicit(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "], ", emitExpr wg val, ", memory_order_relaxed);\n"]
emitStmt wg ind (SWriteShared idx val) =
    concatStr [ind, "shared_mem[", emitExpr wg idx, "] = ", emitExpr wg val, ";\n"]
emitStmt _ _ SBarrier = []
emitStmt _ _ SGridBarrier = []
emitStmt wg ind (SIf cond body) =
    concatStr
        [ ind
        , "if ("
        , emitExpr wg cond
        , ") {\n"
        , emitStmt wg (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt wg ind (SIfElse cond tBody fBody) =
    concatStr
        [ ind
        , "if ("
        , emitExpr wg cond
        , ") {\n"
        , emitStmt wg (appendStr ind "  ") tBody
        , ind
        , "} else {\n"
        , emitStmt wg (appendStr ind "  ") fBody
        , ind
        , "}\n"
        ]
emitStmt wg ind (SWhile cond body) =
    concatStr
        [ ind
        , "while ("
        , emitExpr wg cond
        , ") {\n"
        , emitStmt wg (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt wg ind (SGuardLen h body) =
    concatStr
        [ ind
        , "if (gid_x < "
        , emitLenName (bindingIndex h)
        , ") {\n"
        , emitStmt wg (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt _ ind (STreeReduce swg _ op) =
    concatStr
        [ ind
        , "for (uint32_t stride = "
        , natToString (snatToNat swg)
        , "u >> 1u; stride > 0u; stride >>= 1u) {\n"
        , ind
        , "  for (uint32_t lid_x = 0u; lid_x < stride; ++lid_x) {\n"
        , ind
        , "    shared_mem[lid_x] = shared_mem[lid_x] "
        , emitAssocSymbol op
        , " shared_mem[lid_x + stride];\n"
        , ind
        , "  }\n"
        , ind
        , "}\n"
        ]

stmtUsesSync :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUStmt ctx -> Bool
stmtUsesSync SBarrier = True
stmtUsesSync SGridBarrier = True
stmtUsesSync (STreeReduce _ _ _) = True
stmtUsesSync (SSeq a b) = case stmtUsesSync a of
    True -> True
    False -> stmtUsesSync b
stmtUsesSync (SIf _ b) = stmtUsesSync b
stmtUsesSync (SIfElse _ t f) = case stmtUsesSync t of
    True -> True
    False -> stmtUsesSync f
stmtUsesSync (SWhile _ b) = stmtUsesSync b
stmtUsesSync (SGuardLen _ b) = stmtUsesSync b
stmtUsesSync _ = False

exprUsesGridStride :: forall {k :: Nat} {ctx :: BufferCtx k} {ty :: GPUTy}. GPUExpr ctx ty -> Bool
exprUsesGridStride EGridStrideX = True
exprUsesGridStride (EAdd a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (ESub a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EMul a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EBitAnd a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EBitOr a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EBitXor a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EShl a _) = exprUsesGridStride a
exprUsesGridStride (EShr a _) = exprUsesGridStride a
exprUsesGridStride (EShlVar a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EShrVar a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (ESelectU32 c t f) = case exprUsesGridStride c of
    True -> True
    False -> case exprUsesGridStride t of
        True -> True
        False -> exprUsesGridStride f
exprUsesGridStride (ELt a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EGe a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EEq a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (ENe a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EAnd a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EOr a b) = case exprUsesGridStride a of
    True -> True
    False -> exprUsesGridStride b
exprUsesGridStride (EReadBuf _ _ idx) = exprUsesGridStride idx
exprUsesGridStride (EAtomicLoadU32 _ _ idx) = exprUsesGridStride idx
exprUsesGridStride (EReadShared idx) = exprUsesGridStride idx
exprUsesGridStride _ = False

stmtUsesGridStride :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUStmt ctx -> Bool
stmtUsesGridStride (SLetU32 _ e) = exprUsesGridStride e
stmtUsesGridStride (SVarU32 _ e) = exprUsesGridStride e
stmtUsesGridStride (SAssignU32 _ e) = exprUsesGridStride e
stmtUsesGridStride (SWriteBuf _ _ i v) = case exprUsesGridStride i of
    True -> True
    False -> exprUsesGridStride v
stmtUsesGridStride (SAtomicAddU32 _ _ i v) = case exprUsesGridStride i of
    True -> True
    False -> exprUsesGridStride v
stmtUsesGridStride (SAtomicAddLetU32 _ _ _ i v) = case exprUsesGridStride i of
    True -> True
    False -> exprUsesGridStride v
stmtUsesGridStride (SAtomicStoreU32 _ _ i v) = case exprUsesGridStride i of
    True -> True
    False -> exprUsesGridStride v
stmtUsesGridStride (SAtomicExchLetU32 _ _ _ i v) = case exprUsesGridStride i of
    True -> True
    False -> exprUsesGridStride v
stmtUsesGridStride (SWriteShared i v) = case exprUsesGridStride i of
    True -> True
    False -> exprUsesGridStride v
stmtUsesGridStride (SSeq a b) = case stmtUsesGridStride a of
    True -> True
    False -> stmtUsesGridStride b
stmtUsesGridStride (SIf c b) = case exprUsesGridStride c of
    True -> True
    False -> stmtUsesGridStride b
stmtUsesGridStride (SIfElse c t f) = case exprUsesGridStride c of
    True -> True
    False -> case stmtUsesGridStride t of
        True -> True
        False -> stmtUsesGridStride f
stmtUsesGridStride (SWhile c b) = case exprUsesGridStride c of
    True -> True
    False -> stmtUsesGridStride b
stmtUsesGridStride (SGuardLen _ b) = stmtUsesGridStride b
stmtUsesGridStride _ = False

stmtHasAtomicsOrLoops :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUStmt ctx -> Bool
stmtHasAtomicsOrLoops (SAtomicAddU32 _ _ _ _) = True
stmtHasAtomicsOrLoops (SAtomicAddLetU32 _ _ _ _ _) = True
stmtHasAtomicsOrLoops (SAtomicStoreU32 _ _ _ _) = True
stmtHasAtomicsOrLoops (SAtomicExchLetU32 _ _ _ _ _) = True
stmtHasAtomicsOrLoops (SWhile _ _) = True
stmtHasAtomicsOrLoops (SSeq a b) = case stmtHasAtomicsOrLoops a of
    True -> True
    False -> stmtHasAtomicsOrLoops b
stmtHasAtomicsOrLoops (SIf _ b) = stmtHasAtomicsOrLoops b
stmtHasAtomicsOrLoops (SIfElse _ t f) = case stmtHasAtomicsOrLoops t of
    True -> True
    False -> stmtHasAtomicsOrLoops f
stmtHasAtomicsOrLoops (SGuardLen _ b) = stmtHasAtomicsOrLoops b
stmtHasAtomicsOrLoops _ = False

appendList :: forall a. List a -> List a -> List a
appendList [] ys = ys
appendList (x : xs) ys = x : appendList xs ys

flattenSeq :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUStmt ctx -> List (GPUStmt ctx)
flattenSeq SNop = []
flattenSeq (SSeq a b) = appendList (flattenSeq a) (flattenSeq b)
flattenSeq s = s : []

data SyncPhase (ctx :: BufferCtx k)
    = PhaseThreads (List (GPUStmt ctx))
    | PhaseReduce (GPUStmt ctx)

collectPhases :: forall {k :: Nat} {ctx :: BufferCtx k}. List (GPUStmt ctx) -> List (GPUStmt ctx) -> List (SyncPhase ctx)
collectPhases [] [] = []
collectPhases [] acc = PhaseThreads acc : []
collectPhases (SBarrier : rest) [] = collectPhases rest []
collectPhases (SBarrier : rest) acc = PhaseThreads acc : collectPhases rest []
collectPhases (SGridBarrier : rest) [] = collectPhases rest []
collectPhases (SGridBarrier : rest) acc = PhaseThreads acc : collectPhases rest []
collectPhases (r@(STreeReduce _ _ _) : rest) [] = PhaseReduce r : collectPhases rest []
collectPhases (r@(STreeReduce _ _ _) : rest) acc = PhaseThreads acc : PhaseReduce r : collectPhases rest []
collectPhases (s : rest) acc = collectPhases rest (appendList acc (s : []))

emitStmtList :: forall {k :: Nat} {ctx :: BufferCtx k}. Nat -> List Char -> List (GPUStmt ctx) -> List Char
emitStmtList _ _ [] = []
emitStmtList wg ind (s : ss) = appendStr (emitStmt wg ind s) (emitStmtList wg ind ss)

emitSyncPhases :: forall {k :: Nat} {ctx :: BufferCtx k}. Nat -> List (SyncPhase ctx) -> List Char
emitSyncPhases _ [] = []
emitSyncPhases wg (PhaseReduce r : rest) =
    appendStr (emitStmt wg "    " r) (emitSyncPhases wg rest)
emitSyncPhases wg (PhaseThreads ss : rest) =
    concatStr
        [ "    for (uint32_t lid_x = 0u; lid_x < "
        , natToString wg
        , "u; ++lid_x) {\n"
        , "      const uint32_t gid_x = wid_x * "
        , natToString wg
        , "u + lid_x;\n"
        , emitStmtList wg "      " ss
        , "    }\n"
        , emitSyncPhases wg rest
        ]

avxCommonHeaders :: List Char
avxCommonHeaders =
    concatStr
        [ "#if !defined(DGPU_AVX512_HEADERS)\n"
        , "#define DGPU_AVX512_HEADERS\n"
        , "#include <stdint.h>\n"
        , "#include <stdbool.h>\n"
        , "#include <stdatomic.h>\n"
        , "#include <stdlib.h>\n"
        , "#include <omp.h>\n"
        , "#if defined(__AVX512F__)\n"
        , "#include <immintrin.h>\n"
        , "#endif\n"
        , "#endif\n"
        ]

{- | Emit x86-64 AVX-512 + OpenMP C99 from a backend-neutral @KernelSpec@.

Vectorizable flat kernels use OpenMP workgroup parallelism with inner
@#pragma omp simd@ loops (16-wide @zmm@ registers on AVX-512 CPUs); kernels with
atomics or loops use lock-free C11 @_Atomic@ operations across OpenMP threads;
kernels with shared-memory barriers split cleanly into sequential per-workgroup
phases.
-}
emitAVX512 :: forall {wg :: Nat} {k :: Nat} {ctx :: BufferCtx k}. KernelSpec wg k ctx -> List Char
emitAVX512 (MkKernel entry swg _ binds shared body) =
    let wgNat = snatToNat swg
        wgStr = natToString wgNat
        sig =
            concatStr
                [ "void "
                , entry
                , "(uint32_t grid_x, "
                , emitParams Zero binds
                , ") {\n"
                ]
        bodyCode = case stmtUsesSync body of
            True ->
                concatStr
                    [ "  const uint32_t total_threads = grid_x * "
                    , wgStr
                    , "u;\n"
                    , "  (void)total_threads;\n"
                    , "  #pragma omp parallel for schedule(static) if (grid_x >= 2048u)\n"
                    , "  for (uint32_t wid_x = 0u; wid_x < grid_x; ++wid_x) {\n"
                    , emitShared shared
                    , emitSyncPhases wgNat (collectPhases (flattenSeq body) [])
                    , "  }\n"
                    ]
            False -> case stmtHasAtomicsOrLoops body of
                True ->
                    let totExpr = case stmtUsesGridStride body of
                            True -> concatStr ["(grid_x == 1u ? 1u : (grid_x * ", wgStr, "u))"]
                            False -> concatStr ["(grid_x * ", wgStr, "u)"]
                     in concatStr
                            [ "  const uint32_t total_threads = "
                            , totExpr
                            , ";\n"
                            , "  #pragma omp parallel for schedule(static) if (grid_x >= 4096u)\n"
                            , "  for (uint32_t gid_x = 0u; gid_x < total_threads; ++gid_x) {\n"
                            , "    const uint32_t wid_x = gid_x / "
                            , wgStr
                            , "u;\n"
                            , "    const uint32_t lid_x = gid_x % "
                            , wgStr
                            , "u;\n"
                            , "    (void)wid_x; (void)lid_x;\n"
                            , emitStmt wgNat "    " body
                            , "  }\n"
                            ]
                False ->
                    concatStr
                        [ "  const uint32_t total_threads = grid_x * "
                        , wgStr
                        , "u;\n"
                        , "  (void)total_threads;\n"
                        , "  #pragma omp parallel for schedule(static) if (grid_x >= 2048u)\n"
                        , "  for (uint32_t wid_x = 0u; wid_x < grid_x; ++wid_x) {\n"
                        , "    #pragma omp simd\n"
                        , "    for (uint32_t lid_x = 0u; lid_x < "
                        , wgStr
                        , "u; ++lid_x) {\n"
                        , "      const uint32_t gid_x = wid_x * "
                        , wgStr
                        , "u + lid_x;\n"
                        , emitStmt wgNat "      " body
                        , "    }\n"
                        , "  }\n"
                        ]
     in concatStr
            [ "// Generated by Data.GPU.Emit.AVX512 (pure total emitter)\n"
            , avxCommonHeaders
            , sig
            , bodyCode
            , "}\n"
            ]

{- | Emit explicit 16-wide AVX-512 + OpenMP @DeltaLoopedTP@ C kernel.

Processes 16 batch instances in lock-step inside 512-bit @__m512i@ registers
across OpenMP CPU threads, staging each 16-instance @3 x dk@ DeltaNet matrix
into a contiguous 64-byte-aligned L1/L2-resident tile to eliminate power-of-two
cache-set conflicts while executing the exact literal @O(dk)@ dot-product reads,
3-matrix @TCatMLP2@ gather lookups, and gated rank-1 outer-product update
@S' = (1 - beta) * S + beta * (S + (v - S k) k^T)@.
-}
emitDeltaVMAVX512 :: List Char
emitDeltaVMAVX512 =
    concatStr
        [ "// Generated by Data.GPU.Emit.AVX512.emitDeltaVMAVX512 (pure total emitter)\n"
        , avxCommonHeaders
        , "static inline void dgpu_dvm_scalar_one(\n"
        , "  uint32_t b, uint32_t batch, uint32_t dk, uint32_t ticks, uint32_t wStride,\n"
        , "  const uint32_t * restrict weights, uint32_t * restrict state\n"
        , ") {\n"
        , "  const uint32_t w2Off = wStride + wStride;\n"
        , "  const uint32_t bosTok = dk - 1u;\n"
        , "  const uint32_t dkBatch = dk * batch;\n"
        , "  const uint32_t r0Base = 8u * batch + b;\n"
        , "  const uint32_t r1Base = r0Base + dkBatch;\n"
        , "  const uint32_t r2Base = r1Base + dkBatch;\n"
        , "  uint32_t curPort = state[batch + b];\n"
        , "  uint32_t status = state[4u * batch + b];\n"
        , "  uint32_t sp = state[5u * batch + b];\n"
        , "  uint32_t stackBuf[3072];\n"
        , "  uint32_t *loc = (dk <= 1024u) ? stackBuf : (uint32_t *)malloc((size_t)3u * dk * 4u);\n"
        , "  uint32_t *s0 = loc;\n"
        , "  uint32_t *s1 = loc + dk;\n"
        , "  uint32_t *s2 = loc + 2u * dk;\n"
        , "  for (uint32_t c = 0u; c < dk; ++c) {\n"
        , "    s0[c] = state[r0Base + c * batch];\n"
        , "    s1[c] = state[r1Base + c * batch];\n"
        , "    s2[c] = state[r2Base + c * batch];\n"
        , "  }\n"
        , "  for (uint32_t tick = 0u; tick < ticks; ++tick) {\n"
        , "    const uint32_t spPrev = (sp > 0u) ? (sp - 1u) : 0u;\n"
        , "    uint32_t cell0 = 0u, cell1 = 0u, cell2 = 0u;\n"
        , "    uint32_t stk0 = 0u, old0 = 0u, old1 = 0u, old2 = 0u;\n"
        , "    for (uint32_t c = 0u; c < dk; ++c) {\n"
        , "      const uint32_t v0 = s0[c], v1 = s1[c], v2 = s2[c];\n"
        , "      const uint32_t kc = (c == curPort) ? 1u : 0u;\n"
        , "      const uint32_t ks = (c == spPrev) ? 1u : 0u;\n"
        , "      const uint32_t kw = (c == sp) ? 1u : 0u;\n"
        , "      cell0 += v0 * kc; cell1 += v1 * kc; cell2 += v2 * kc;\n"
        , "      stk0 += v0 * ks;\n"
        , "      old0 += v0 * kw; old1 += v1 * kw; old2 += v2 * kw;\n"
        , "    }\n"
        , "    const uint32_t w1 = (cell1 >= 0x80000000u) ? 0u : ((cell1 >= dk) ? bosTok : cell1);\n"
        , "    const uint32_t w2 = (cell2 >= 0x80000000u) ? 0u : ((cell2 >= dk) ? bosTok : cell2);\n"
        , "    const uint32_t pRole = (cell0 >= 0x80000000u) ? 0u : ((cell0 >= dk) ? bosTok : cell0);\n"
        , "    const uint32_t topTag = (stk0 >= 0x80000000u) ? 0u : ((stk0 >= 4u) ? 4u : stk0);\n"
        , "    const uint32_t km = weights[pRole * dk + topTag];\n"
        , "    const uint32_t rawAct = weights[wStride + km * dk + sp];\n"
        , "    const uint32_t act = weights[w2Off + status * dk + rawAct];\n"
        , "    const uint32_t nextPort = ((act == 3u) || (act == 4u)) ? w1 : ((act == 5u) ? w2 : curPort);\n"
        , "    const uint32_t nextStatus = (act == 1u) ? 1u : ((act == 2u) ? 2u : (((act >= 3u) && (act < 6u)) ? 0u : status));\n"
        , "    const uint32_t spSucc = ((sp + 1u) < dk) ? (sp + 1u) : bosTok;\n"
        , "    const uint32_t nextSp = (act == 3u) ? spSucc : (((act == 4u) || (act == 5u)) ? spPrev : sp);\n"
        , "    const uint32_t beta = (act == 3u) ? 1u : 0u;\n"
        , "    const uint32_t oneMinusBeta = 1u - beta;\n"
        , "    const uint32_t wTag = (pRole == 3u) ? 1u : ((pRole == 4u) ? 2u : ((pRole == 6u) ? 3u : ((pRole == 7u) ? 4u : 0u)));\n"
        , "    const uint32_t d0 = wTag - old0, d1 = 0u - old1, d2 = 0u - old2;\n"
        , "    for (uint32_t c = 0u; c < dk; ++c) {\n"
        , "      const uint32_t kw = (c == sp) ? 1u : 0u;\n"
        , "      const uint32_t m0 = s0[c], m1 = s1[c], m2 = s2[c];\n"
        , "      s0[c] = oneMinusBeta * m0 + beta * (m0 + d0 * kw);\n"
        , "      s1[c] = oneMinusBeta * m1 + beta * (m1 + d1 * kw);\n"
        , "      s2[c] = oneMinusBeta * m2 + beta * (m2 + d2 * kw);\n"
        , "    }\n"
        , "    curPort = nextPort; status = nextStatus; sp = nextSp;\n"
        , "  }\n"
        , "  for (uint32_t c = 0u; c < dk; ++c) {\n"
        , "    state[r0Base + c * batch] = s0[c];\n"
        , "    state[r1Base + c * batch] = s1[c];\n"
        , "    state[r2Base + c * batch] = s2[c];\n"
        , "  }\n"
        , "  if (dk > 1024u) { free(loc); }\n"
        , "  state[b] = bosTok;\n"
        , "  state[batch + b] = curPort;\n"
        , "  state[2u * batch + b] = 0u;\n"
        , "  state[3u * batch + b] = 0u;\n"
        , "  state[4u * batch + b] = status;\n"
        , "  state[5u * batch + b] = sp;\n"
        , "  state[6u * batch + b] = 0u;\n"
        , "  state[7u * batch + b] = 0u;\n"
        , "}\n"
        , "void delta_looped_vm_avx512(\n"
        , "  uint32_t grid_x,\n"
        , "  const uint32_t * restrict buf_0, uint32_t len_0,\n"
        , "  const uint32_t * restrict buf_1, uint32_t len_1,\n"
        , "  uint32_t * restrict buf_2, uint32_t len_2\n"
        , ") {\n"
        , "  (void)grid_x; (void)len_0; (void)len_1; (void)len_2;\n"
        , "  const uint32_t batch = buf_0[0u];\n"
        , "  const uint32_t dk = buf_0[1u];\n"
        , "  const uint32_t ticks = buf_0[2u];\n"
        , "  const uint32_t wStride = buf_0[3u];\n"
        , "#if defined(__AVX512F__)\n"
        , "  const uint32_t w2Off = wStride + wStride;\n"
        , "  const uint32_t bosTok = dk - 1u;\n"
        , "  const uint32_t vecTiles = batch >> 4u;\n"
        , "  const uint32_t vecEnd = vecTiles << 4u;\n"
        , "  const uint64_t workEst = (uint64_t)vecTiles * (uint64_t)ticks * (uint64_t)dk;\n"
        , "  #pragma omp parallel for schedule(static) if (vecTiles >= 4u && workEst >= 131072ULL)\n"
        , "  for (uint32_t t = 0u; t < vecTiles; ++t) {\n"
        , "    const uint32_t b0 = t << 4u;\n"
        , "    const size_t dkBatch = (size_t)dk * (size_t)batch;\n"
        , "    const size_t r0Base = (size_t)8u * (size_t)batch + (size_t)b0;\n"
        , "    const size_t r1Base = r0Base + dkBatch;\n"
        , "    const size_t r2Base = r1Base + dkBatch;\n"
        , "    __m512i stackTile[1536];\n"
        , "    __m512i *tile = (dk <= 512u) ? stackTile : (__m512i *)aligned_alloc(64u, (size_t)3u * (size_t)dk * 64u);\n"
        , "    __m512i *s0 = tile;\n"
        , "    __m512i *s1 = tile + dk;\n"
        , "    __m512i *s2 = tile + 2u * dk;\n"
        , "    for (uint32_t c = 0u; c < dk; ++c) {\n"
        , "      s0[c] = _mm512_loadu_si512((const void *)(buf_2 + r0Base + (size_t)c * (size_t)batch));\n"
        , "      s1[c] = _mm512_loadu_si512((const void *)(buf_2 + r1Base + (size_t)c * (size_t)batch));\n"
        , "      s2[c] = _mm512_loadu_si512((const void *)(buf_2 + r2Base + (size_t)c * (size_t)batch));\n"
        , "    }\n"
        , "    __m512i vCur = _mm512_loadu_si512((const void *)(buf_2 + (size_t)batch + (size_t)b0));\n"
        , "    __m512i vSt = _mm512_loadu_si512((const void *)(buf_2 + (size_t)4u * (size_t)batch + (size_t)b0));\n"
        , "    __m512i vSp = _mm512_loadu_si512((const void *)(buf_2 + (size_t)5u * (size_t)batch + (size_t)b0));\n"
        , "    const __m512i vZero = _mm512_setzero_si512();\n"
        , "    const __m512i vOne = _mm512_set1_epi32(1);\n"
        , "    const __m512i vTwo = _mm512_set1_epi32(2);\n"
        , "    const __m512i vThree = _mm512_set1_epi32(3);\n"
        , "    const __m512i vFour = _mm512_set1_epi32(4);\n"
        , "    const __m512i vFive = _mm512_set1_epi32(5);\n"
        , "    const __m512i vSix = _mm512_set1_epi32(6);\n"
        , "    const __m512i vSeven = _mm512_set1_epi32(7);\n"
        , "    const __m512i vDk = _mm512_set1_epi32((int)dk);\n"
        , "    const __m512i vBos = _mm512_set1_epi32((int)bosTok);\n"
        , "    const __m512i vSign = _mm512_set1_epi32((int)0x80000000u);\n"
        , "    const __m512i vWStride = _mm512_set1_epi32((int)wStride);\n"
        , "    const __m512i vW2Off = _mm512_set1_epi32((int)w2Off);\n"
        , "    for (uint32_t tick = 0u; tick < ticks; ++tick) {\n"
        , "      const __mmask16 mSpGt0 = _mm512_cmplt_epu32_mask(vZero, vSp);\n"
        , "      const __m512i vSpPrev = _mm512_mask_sub_epi32(vZero, mSpGt0, vSp, vOne);\n"
        , "      __m512i cell0 = vZero, cell1 = vZero, cell2 = vZero;\n"
        , "      __m512i stk0 = vZero, old0 = vZero, old1 = vZero, old2 = vZero;\n"
        , "      for (uint32_t c = 0u; c < dk; ++c) {\n"
        , "        const __m512i vCol = _mm512_set1_epi32((int)c);\n"
        , "        const __m512i v0 = s0[c];\n"
        , "        const __m512i v1 = s1[c];\n"
        , "        const __m512i v2 = s2[c];\n"
        , "        const __mmask16 mc = _mm512_cmpeq_epi32_mask(vCol, vCur);\n"
        , "        const __mmask16 ms = _mm512_cmpeq_epi32_mask(vCol, vSpPrev);\n"
        , "        const __mmask16 mw = _mm512_cmpeq_epi32_mask(vCol, vSp);\n"
        , "        cell0 = _mm512_mask_add_epi32(cell0, mc, cell0, v0);\n"
        , "        cell1 = _mm512_mask_add_epi32(cell1, mc, cell1, v1);\n"
        , "        cell2 = _mm512_mask_add_epi32(cell2, mc, cell2, v2);\n"
        , "        stk0 = _mm512_mask_add_epi32(stk0, ms, stk0, v0);\n"
        , "        old0 = _mm512_mask_add_epi32(old0, mw, old0, v0);\n"
        , "        old1 = _mm512_mask_add_epi32(old1, mw, old1, v1);\n"
        , "        old2 = _mm512_mask_add_epi32(old2, mw, old2, v2);\n"
        , "      }\n"
        , "      __m512i vW1 = _mm512_mask_mov_epi32(cell1, _mm512_cmpge_epu32_mask(cell1, vDk), vBos);\n"
        , "      vW1 = _mm512_mask_mov_epi32(vW1, _mm512_cmpge_epu32_mask(cell1, vSign), vZero);\n"
        , "      __m512i vW2 = _mm512_mask_mov_epi32(cell2, _mm512_cmpge_epu32_mask(cell2, vDk), vBos);\n"
        , "      vW2 = _mm512_mask_mov_epi32(vW2, _mm512_cmpge_epu32_mask(cell2, vSign), vZero);\n"
        , "      __m512i vPRole = _mm512_mask_mov_epi32(cell0, _mm512_cmpge_epu32_mask(cell0, vDk), vBos);\n"
        , "      vPRole = _mm512_mask_mov_epi32(vPRole, _mm512_cmpge_epu32_mask(cell0, vSign), vZero);\n"
        , "      __m512i vTopTag = _mm512_mask_mov_epi32(stk0, _mm512_cmpge_epu32_mask(stk0, vFour), vFour);\n"
        , "      vTopTag = _mm512_mask_mov_epi32(vTopTag, _mm512_cmpge_epu32_mask(stk0, vSign), vZero);\n"
        , "      const __m512i idx1 = _mm512_add_epi32(_mm512_mullo_epi32(vPRole, vDk), vTopTag);\n"
        , "      const __m512i vKm = _mm512_i32gather_epi32(idx1, (const void *)buf_1, 4);\n"
        , "      const __m512i idx2 = _mm512_add_epi32(vWStride, _mm512_add_epi32(_mm512_mullo_epi32(vKm, vDk), vSp));\n"
        , "      const __m512i vRawAct = _mm512_i32gather_epi32(idx2, (const void *)buf_1, 4);\n"
        , "      const __m512i idx3 = _mm512_add_epi32(vW2Off, _mm512_add_epi32(_mm512_mullo_epi32(vSt, vDk), vRawAct));\n"
        , "      const __m512i vAct = _mm512_i32gather_epi32(idx3, (const void *)buf_1, 4);\n"
        , "      const __mmask16 mAct1 = _mm512_cmpeq_epi32_mask(vAct, vOne);\n"
        , "      const __mmask16 mAct2 = _mm512_cmpeq_epi32_mask(vAct, vTwo);\n"
        , "      const __mmask16 mAct3 = _mm512_cmpeq_epi32_mask(vAct, vThree);\n"
        , "      const __mmask16 mAct4 = _mm512_cmpeq_epi32_mask(vAct, vFour);\n"
        , "      const __mmask16 mAct5 = _mm512_cmpeq_epi32_mask(vAct, vFive);\n"
        , "      const __mmask16 mAct34 = mAct3 | mAct4;\n"
        , "      const __mmask16 mAct45 = mAct4 | mAct5;\n"
        , "      const __mmask16 mAct345 = mAct34 | mAct5;\n"
        , "      __m512i vNextPort = _mm512_mask_mov_epi32(vCur, mAct5, vW2);\n"
        , "      vNextPort = _mm512_mask_mov_epi32(vNextPort, mAct34, vW1);\n"
        , "      __m512i vNextSt = _mm512_mask_mov_epi32(vSt, mAct345, vZero);\n"
        , "      vNextSt = _mm512_mask_mov_epi32(vNextSt, mAct2, vTwo);\n"
        , "      vNextSt = _mm512_mask_mov_epi32(vNextSt, mAct1, vOne);\n"
        , "      const __m512i vSpPlus1 = _mm512_add_epi32(vSp, vOne);\n"
        , "      const __m512i vSpSucc = _mm512_mask_mov_epi32(vBos, _mm512_cmplt_epu32_mask(vSpPlus1, vDk), vSpPlus1);\n"
        , "      __m512i vNextSp = _mm512_mask_mov_epi32(vSp, mAct45, vSpPrev);\n"
        , "      vNextSp = _mm512_mask_mov_epi32(vNextSp, mAct3, vSpSucc);\n"
        , "      const __m512i vBeta = _mm512_mask_mov_epi32(vZero, mAct3, vOne);\n"
        , "      const __m512i vOneMinusBeta = _mm512_sub_epi32(vOne, vBeta);\n"
        , "      __m512i vWTag = vZero;\n"
        , "      vWTag = _mm512_mask_mov_epi32(vWTag, _mm512_cmpeq_epi32_mask(vPRole, vThree), vOne);\n"
        , "      vWTag = _mm512_mask_mov_epi32(vWTag, _mm512_cmpeq_epi32_mask(vPRole, vFour), vTwo);\n"
        , "      vWTag = _mm512_mask_mov_epi32(vWTag, _mm512_cmpeq_epi32_mask(vPRole, vSix), vThree);\n"
        , "      vWTag = _mm512_mask_mov_epi32(vWTag, _mm512_cmpeq_epi32_mask(vPRole, vSeven), vFour);\n"
        , "      const __m512i vD0 = _mm512_sub_epi32(vWTag, old0);\n"
        , "      const __m512i vD1 = _mm512_sub_epi32(vZero, old1);\n"
        , "      const __m512i vD2 = _mm512_sub_epi32(vZero, old2);\n"
        , "      for (uint32_t c = 0u; c < dk; ++c) {\n"
        , "        const __m512i vCol = _mm512_set1_epi32((int)c);\n"
        , "        const __m512i vKw = _mm512_mask_mov_epi32(vZero, _mm512_cmpeq_epi32_mask(vCol, vSp), vOne);\n"
        , "        const __m512i m0 = s0[c], m1 = s1[c], m2 = s2[c];\n"
        , "        s0[c] = _mm512_add_epi32(_mm512_mullo_epi32(vOneMinusBeta, m0), _mm512_mullo_epi32(vBeta, _mm512_add_epi32(m0, _mm512_mullo_epi32(vD0, vKw))));\n"
        , "        s1[c] = _mm512_add_epi32(_mm512_mullo_epi32(vOneMinusBeta, m1), _mm512_mullo_epi32(vBeta, _mm512_add_epi32(m1, _mm512_mullo_epi32(vD1, vKw))));\n"
        , "        s2[c] = _mm512_add_epi32(_mm512_mullo_epi32(vOneMinusBeta, m2), _mm512_mullo_epi32(vBeta, _mm512_add_epi32(m2, _mm512_mullo_epi32(vD2, vKw))));\n"
        , "      }\n"
        , "      vCur = vNextPort;\n"
        , "      vSt = vNextSt;\n"
        , "      vSp = vNextSp;\n"
        , "    }\n"
        , "    for (uint32_t c = 0u; c < dk; ++c) {\n"
        , "      _mm512_storeu_si512((void *)(buf_2 + r0Base + (size_t)c * (size_t)batch), s0[c]);\n"
        , "      _mm512_storeu_si512((void *)(buf_2 + r1Base + (size_t)c * (size_t)batch), s1[c]);\n"
        , "      _mm512_storeu_si512((void *)(buf_2 + r2Base + (size_t)c * (size_t)batch), s2[c]);\n"
        , "    }\n"
        , "    if (dk > 512u) { free(tile); }\n"
        , "    _mm512_storeu_si512((void *)(buf_2 + (size_t)b0), vBos);\n"
        , "    _mm512_storeu_si512((void *)(buf_2 + (size_t)batch + (size_t)b0), vCur);\n"
        , "    _mm512_storeu_si512((void *)(buf_2 + (size_t)2u * (size_t)batch + (size_t)b0), vZero);\n"
        , "    _mm512_storeu_si512((void *)(buf_2 + (size_t)3u * (size_t)batch + (size_t)b0), vZero);\n"
        , "    _mm512_storeu_si512((void *)(buf_2 + (size_t)4u * (size_t)batch + (size_t)b0), vSt);\n"
        , "    _mm512_storeu_si512((void *)(buf_2 + (size_t)5u * (size_t)batch + (size_t)b0), vSp);\n"
        , "    _mm512_storeu_si512((void *)(buf_2 + (size_t)6u * (size_t)batch + (size_t)b0), vZero);\n"
        , "    _mm512_storeu_si512((void *)(buf_2 + (size_t)7u * (size_t)batch + (size_t)b0), vZero);\n"
        , "  }\n"
        , "  for (uint32_t b = vecEnd; b < batch; ++b) {\n"
        , "    dgpu_dvm_scalar_one(b, batch, dk, ticks, wStride, buf_1, buf_2);\n"
        , "  }\n"
        , "#else\n"
        , "  #pragma omp parallel for schedule(static) if (batch >= 16u)\n"
        , "  for (uint32_t b = 0u; b < batch; ++b) {\n"
        , "    dgpu_dvm_scalar_one(b, batch, dk, ticks, wStride, buf_1, buf_2);\n"
        , "  }\n"
        , "#endif\n"
        , "}\n"
        ]
