{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Pure, total CUDA C emitter from backend-neutral "Data.GPU.Kernel.Dependent".
module Data.GPU.Emit.CUDA (
    emitCUDA,
    emitDeltaVMWarpCUDA,
) where

import Data.GPU.Kernel.Dependent
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)
import Prelude (Bool (..), Char)

emitTy :: GPUTy -> List Char
emitTy TyF32 = "float"
emitTy TyU32 = "unsigned int"
emitTy TyBool = "bool"

emitParamDecl :: Nat -> BindingSpec -> List Char
emitParamDecl idx (MkBinding ReadOnly ty) =
    concatStr
        [ "const "
        , emitTy ty
        , "* __restrict__ buf_"
        , natToString idx
        , ", unsigned int len_"
        , natToString idx
        ]
emitParamDecl idx (MkBinding ReadWrite ty) =
    concatStr
        [ emitTy ty
        , "* __restrict__ buf_"
        , natToString idx
        , ", unsigned int len_"
        , natToString idx
        ]
emitParamDecl idx (MkBinding ReadWriteAtomic ty) =
    concatStr
        [ emitTy ty
        , "* buf_"
        , natToString idx
        , ", unsigned int len_"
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
        [ "  __shared__ "
        , emitTy ty
        , " shared_mem["
        , natToString (snatToNat sn)
        , "];\n"
        ]

emitBufName :: Nat -> List Char
emitBufName n = appendStr "buf_" (natToString n)

emitLenName :: Nat -> List Char
emitLenName n = appendStr "len_" (natToString n)

emitExpr :: forall {k :: Nat} {ctx :: BufferCtx k} {ty :: GPUTy}. GPUExpr ctx ty -> List Char
emitExpr EGidX = "(blockIdx.x * blockDim.x + threadIdx.x)"
emitExpr ELidX = "threadIdx.x"
emitExpr EWidX = "blockIdx.x"
emitExpr EGridStrideX = "(gridDim.x * blockDim.x)"
emitExpr (EVar v) = v
emitExpr (ELitU32 n) = appendStr (natToString n) "u"
emitExpr (ELitU32Hex h) = appendStr h "u"
emitExpr (ELitF32Frac num sden _) =
    concatStr ["((float)", natToString num, "u / (float)", natToString (snatToNat sden), "u)"]
emitExpr (ELitBool True) = "true"
emitExpr (ELitBool False) = "false"
emitExpr (EAdd a b) = concatStr ["(", emitExpr a, " + ", emitExpr b, ")"]
emitExpr (ESub a b) = concatStr ["(", emitExpr a, " - ", emitExpr b, ")"]
emitExpr (EMul a b) = concatStr ["(", emitExpr a, " * ", emitExpr b, ")"]
emitExpr (EBitAnd a b) = concatStr ["(", emitExpr a, " & ", emitExpr b, ")"]
emitExpr (EBitOr a b) = concatStr ["(", emitExpr a, " | ", emitExpr b, ")"]
emitExpr (EBitXor a b) = concatStr ["(", emitExpr a, " ^ ", emitExpr b, ")"]
emitExpr (EShl a s) = concatStr ["(", emitExpr a, " << ", natToString s, "u)"]
emitExpr (EShr a s) = concatStr ["(", emitExpr a, " >> ", natToString s, "u)"]
emitExpr (EShlVar a b) = concatStr ["(", emitExpr a, " << (", emitExpr b, " & 31u))"]
emitExpr (EShrVar a b) = concatStr ["(", emitExpr a, " >> (", emitExpr b, " & 31u))"]
emitExpr (ESelectU32 c t f) = concatStr ["((", emitExpr c, ") ? (", emitExpr t, ") : (", emitExpr f, "))"]
emitExpr (ELt a b) = concatStr ["(", emitExpr a, " < ", emitExpr b, ")"]
emitExpr (EGe a b) = concatStr ["(", emitExpr a, " >= ", emitExpr b, ")"]
emitExpr (EEq a b) = concatStr ["(", emitExpr a, " == ", emitExpr b, ")"]
emitExpr (ENe a b) = concatStr ["(", emitExpr a, " != ", emitExpr b, ")"]
emitExpr (EAnd a b) = concatStr ["(", emitExpr a, " && ", emitExpr b, ")"]
emitExpr (EOr a b) = concatStr ["(", emitExpr a, " || ", emitExpr b, ")"]
emitExpr (EArrayLen h) = emitLenName (bindingIndex h)
emitExpr (EReadBuf _ h idx) = concatStr [emitBufName (bindingIndex h), "[", emitExpr idx, "]"]
emitExpr (EAtomicLoadU32 _ h idx) = concatStr ["__ldcg(&", emitBufName (bindingIndex h), "[", emitExpr idx, "])"]
emitExpr (EReadShared idx) = concatStr ["shared_mem[", emitExpr idx, "]"]

emitAssocSymbol :: forall {ty :: GPUTy}. AssocOp ty -> List Char
emitAssocSymbol (AssocAddF32 _) = "+"
emitAssocSymbol (AssocAddU32 _) = "+"

isUniformIdx :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32 -> Bool
isUniformIdx (ELitU32 _) = True
isUniformIdx (ELitU32Hex _) = True
isUniformIdx _ = False

isUniformVal :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32 -> Bool
isUniformVal (ELitU32 _) = True
isUniformVal (ELitU32Hex _) = True
isUniformVal _ = False

emitAtomicCall :: forall {k :: Nat} {ctx :: BufferCtx k}. Nat -> GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> List Char
emitAtomicCall bIdx idx val =
    let addrStr = concatStr ["&", emitBufName bIdx, "[", emitExpr idx, "]"]
     in case isUniformIdx idx of
            True -> case val of
                ELitU32 (Succ Zero) -> concatStr ["dgpu_warp_atomic_add_u1(", addrStr, ")"]
                _ -> case isUniformVal val of
                    True -> concatStr ["dgpu_warp_atomic_add_uc(", addrStr, ", ", emitExpr val, ")"]
                    False -> concatStr ["dgpu_warp_atomic_add_uv(", addrStr, ", ", emitExpr val, ")"]
            False -> case val of
                ELitU32 (Succ Zero) -> concatStr ["dgpu_warp_atomic_add_d1(", addrStr, ")"]
                _ -> concatStr ["dgpu_warp_atomic_add_dv(", addrStr, ", ", emitExpr val, ")"]

emitStmt :: forall {k :: Nat} {ctx :: BufferCtx k}. List Char -> GPUStmt ctx -> List Char
emitStmt _ SNop = []
emitStmt ind (SSeq a b) = appendStr (emitStmt ind a) (emitStmt ind b)
emitStmt ind (SLetU32 name e) =
    concatStr [ind, "const unsigned int ", name, " = ", emitExpr e, ";\n"]
emitStmt ind (SVarU32 name e) =
    concatStr [ind, "unsigned int ", name, " = ", emitExpr e, ";\n"]
emitStmt ind (SAssignU32 name e) =
    concatStr [ind, name, " = ", emitExpr e, ";\n"]
emitStmt ind (SWriteBuf _ h idx val) =
    concatStr [ind, emitBufName (bindingIndex h), "[", emitExpr idx, "] = ", emitExpr val, ";\n"]
emitStmt ind (SAtomicAddU32 _ h idx val) =
    concatStr [ind, emitAtomicCall (bindingIndex h) idx val, ";\n"]
emitStmt ind (SAtomicAddLetU32 name _ h idx val) =
    concatStr [ind, "const unsigned int ", name, " = ", emitAtomicCall (bindingIndex h) idx val, ";\n"]
emitStmt ind (SAtomicStoreU32 _ h idx val) =
    concatStr [ind, "__stcg(&", emitBufName (bindingIndex h), "[", emitExpr idx, "], ", emitExpr val, ");\n"]
emitStmt ind (SAtomicExchLetU32 name _ h idx val) =
    concatStr [ind, "const unsigned int ", name, " = atomicExch(&", emitBufName (bindingIndex h), "[", emitExpr idx, "], ", emitExpr val, ");\n"]
emitStmt ind (SWriteShared idx val) =
    concatStr [ind, "shared_mem[", emitExpr idx, "] = ", emitExpr val, ";\n"]
emitStmt ind SBarrier =
    appendStr ind "__syncthreads();\n"
emitStmt ind SGridBarrier =
    appendStr ind "cooperative_groups::this_grid().sync();\n"
emitStmt ind (SIf cond body) =
    concatStr
        [ ind
        , "if ("
        , emitExpr cond
        , ") {\n"
        , emitStmt (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt ind (SIfElse cond tBody fBody) =
    concatStr
        [ ind
        , "if ("
        , emitExpr cond
        , ") {\n"
        , emitStmt (appendStr ind "  ") tBody
        , ind
        , "} else {\n"
        , emitStmt (appendStr ind "  ") fBody
        , ind
        , "}\n"
        ]
emitStmt ind (SWhile cond body) =
    concatStr
        [ ind
        , "while ("
        , emitExpr cond
        , ") {\n"
        , emitStmt (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt ind (SGuardLen h body) =
    concatStr
        [ ind
        , "if ((blockIdx.x * blockDim.x + threadIdx.x) < "
        , emitLenName (bindingIndex h)
        , ") {\n"
        , emitStmt (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt ind (STreeReduce swg _ op) =
    concatStr
        [ ind
        , "for (unsigned int stride = "
        , natToString (snatToNat swg)
        , "u >> 1u; stride > 0u; stride >>= 1u) {\n"
        , ind
        , "  __syncthreads();\n"
        , ind
        , "  if (threadIdx.x < stride) {\n"
        , ind
        , "    shared_mem[threadIdx.x] = shared_mem[threadIdx.x] "
        , emitAssocSymbol op
        , " shared_mem[threadIdx.x + stride];\n"
        , ind
        , "  }\n"
        , ind
        , "}\n"
        , ind
        , "__syncthreads();\n"
        ]

stmtUsesGridBarrier :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUStmt ctx -> Bool
stmtUsesGridBarrier SGridBarrier = True
stmtUsesGridBarrier (SSeq a b) = case stmtUsesGridBarrier a of
    True -> True
    False -> stmtUsesGridBarrier b
stmtUsesGridBarrier (SIf _ b) = stmtUsesGridBarrier b
stmtUsesGridBarrier (SIfElse _ t f) = case stmtUsesGridBarrier t of
    True -> True
    False -> stmtUsesGridBarrier f
stmtUsesGridBarrier (SWhile _ b) = stmtUsesGridBarrier b
stmtUsesGridBarrier (SGuardLen _ b) = stmtUsesGridBarrier b
stmtUsesGridBarrier _ = False

stmtUsesAtomicAdd :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUStmt ctx -> Bool
stmtUsesAtomicAdd (SAtomicAddU32 _ _ _ _) = True
stmtUsesAtomicAdd (SAtomicAddLetU32 _ _ _ _ _) = True
stmtUsesAtomicAdd (SSeq a b) = case stmtUsesAtomicAdd a of
    True -> True
    False -> stmtUsesAtomicAdd b
stmtUsesAtomicAdd (SIf _ b) = stmtUsesAtomicAdd b
stmtUsesAtomicAdd (SIfElse _ t f) = case stmtUsesAtomicAdd t of
    True -> True
    False -> stmtUsesAtomicAdd f
stmtUsesAtomicAdd (SWhile _ b) = stmtUsesAtomicAdd b
stmtUsesAtomicAdd (SGuardLen _ b) = stmtUsesAtomicAdd b
stmtUsesAtomicAdd _ = False

warpAtomicHelpers :: List Char
warpAtomicHelpers =
    concatStr
        [ "#if !defined(DGPU_WARP_ATOMIC_HELPERS)\n"
        , "#define DGPU_WARP_ATOMIC_HELPERS\n"
        , "static __device__ __forceinline__ __attribute__((unused)) unsigned int dgpu_warp_atomic_add_u1(unsigned int *addr) {\n"
        , "#if __CUDA_ARCH__ >= 700\n"
        , "  const unsigned int mask = __activemask();\n"
        , "  const int lane = threadIdx.x & 31;\n"
        , "  const int leader = __ffs(mask) - 1;\n"
        , "  unsigned int base = 0u;\n"
        , "  if (lane == leader) {\n"
        , "    base = atomicAdd(addr, (unsigned int)__popc(mask));\n"
        , "  }\n"
        , "  base = __shfl_sync(mask, base, leader);\n"
        , "  return base + (unsigned int)__popc(mask & ((1u << lane) - 1u));\n"
        , "#else\n"
        , "  return atomicAdd(addr, 1u);\n"
        , "#endif\n"
        , "}\n"
        , "static __device__ __forceinline__ __attribute__((unused)) unsigned int dgpu_warp_atomic_add_uc(unsigned int *addr, unsigned int val) {\n"
        , "#if __CUDA_ARCH__ >= 700\n"
        , "  const unsigned int mask = __activemask();\n"
        , "  const int lane = threadIdx.x & 31;\n"
        , "  const int leader = __ffs(mask) - 1;\n"
        , "  unsigned int base = 0u;\n"
        , "  if (lane == leader) {\n"
        , "    base = atomicAdd(addr, (unsigned int)__popc(mask) * val);\n"
        , "  }\n"
        , "  base = __shfl_sync(mask, base, leader);\n"
        , "  return base + (unsigned int)__popc(mask & ((1u << lane) - 1u)) * val;\n"
        , "#else\n"
        , "  return atomicAdd(addr, val);\n"
        , "#endif\n"
        , "}\n"
        , "static __device__ __forceinline__ __attribute__((unused)) unsigned int dgpu_warp_atomic_add_uv(unsigned int *addr, unsigned int val) {\n"
        , "#if __CUDA_ARCH__ >= 700\n"
        , "  const unsigned int mask = __activemask();\n"
        , "  const unsigned int peer = __match_any_sync(mask, val);\n"
        , "  const int lane = threadIdx.x & 31;\n"
        , "  const int leader = __ffs(peer) - 1;\n"
        , "  unsigned int base = 0u;\n"
        , "  if (lane == leader) {\n"
        , "    base = atomicAdd(addr, (unsigned int)__popc(peer) * val);\n"
        , "  }\n"
        , "  base = __shfl_sync(peer, base, leader);\n"
        , "  return base + (unsigned int)__popc(peer & ((1u << lane) - 1u)) * val;\n"
        , "#else\n"
        , "  return atomicAdd(addr, val);\n"
        , "#endif\n"
        , "}\n"
        , "static __device__ __forceinline__ __attribute__((unused)) unsigned int dgpu_warp_atomic_add_d1(unsigned int *addr) {\n"
        , "#if __CUDA_ARCH__ >= 700\n"
        , "  const unsigned int mask = __activemask();\n"
        , "  const unsigned int peer = __match_any_sync(mask, (unsigned long long)addr);\n"
        , "  const int lane = threadIdx.x & 31;\n"
        , "  const int leader = __ffs(peer) - 1;\n"
        , "  unsigned int base = 0u;\n"
        , "  if (lane == leader) {\n"
        , "    base = atomicAdd(addr, (unsigned int)__popc(peer));\n"
        , "  }\n"
        , "  base = __shfl_sync(peer, base, leader);\n"
        , "  return base + (unsigned int)__popc(peer & ((1u << lane) - 1u));\n"
        , "#else\n"
        , "  return atomicAdd(addr, 1u);\n"
        , "#endif\n"
        , "}\n"
        , "static __device__ __forceinline__ __attribute__((unused)) unsigned int dgpu_warp_atomic_add_dv(unsigned int *addr, unsigned int val) {\n"
        , "#if __CUDA_ARCH__ >= 700\n"
        , "  const unsigned int mask = __activemask();\n"
        , "  const unsigned int peer = __match_any_sync(mask, (unsigned long long)addr)\n"
        , "                          & __match_any_sync(mask, val);\n"
        , "  const int lane = threadIdx.x & 31;\n"
        , "  const int leader = __ffs(peer) - 1;\n"
        , "  unsigned int base = 0u;\n"
        , "  if (lane == leader) {\n"
        , "    base = atomicAdd(addr, (unsigned int)__popc(peer) * val);\n"
        , "  }\n"
        , "  base = __shfl_sync(peer, base, leader);\n"
        , "  return base + (unsigned int)__popc(peer & ((1u << lane) - 1u)) * val;\n"
        , "#else\n"
        , "  return atomicAdd(addr, val);\n"
        , "#endif\n"
        , "}\n"
        , "#endif\n"
        ]

-- | Emit CUDA C (@extern "C" __global__@) from a backend-neutral @KernelSpec@.
emitCUDA :: forall {wg :: Nat} {k :: Nat} {ctx :: BufferCtx k}. KernelSpec wg k ctx -> List Char
emitCUDA (MkKernel entry swg _ binds shared body) =
    let coopHdr = case stmtUsesGridBarrier body of
            True -> "#include <cooperative_groups.h>\n"
            False -> []
        warpHdr = case stmtUsesAtomicAdd body of
            True -> warpAtomicHelpers
            False -> []
     in concatStr
            [ "// Generated by Data.GPU.Emit.CUDA (pure total emitter)\n"
            , coopHdr
            , warpHdr
            , "extern \"C\" __global__ void __launch_bounds__("
            , natToString (snatToNat swg)
            , ") "
            , entry
            , "("
            , emitParams Zero binds
            , ") {\n"
            , emitShared shared
            , emitStmt "  " body
            , "}\n"
            ]

{- | Emit the CUDA-native warp-cooperative shared-memory @DeltaLoopedTP@ kernel.

@delta_looped_vm_warp@ assigns one 32-lane warp per instance (4 instances per
128-thread block, up to @dk <= 1000@), keeping the @3 x dk@ DeltaNet matrix
resident in shared memory and executing the exact literal @O(dk)@ dot-product
reads and gated rank-1 outer-product update
@S' = (1 - beta) * S + beta * (S + (v - S k) k^T)@ across 32 lanes with
zero global memory traffic inside the tick loop.
-}
emitDeltaVMWarpCUDA :: List Char
emitDeltaVMWarpCUDA =
    concatStr
        [ "// Generated by Data.GPU.Emit.CUDA.emitDeltaVMWarpCUDA (pure total emitter)\n"
        , "extern \"C\" __global__ void __launch_bounds__(128) delta_looped_vm_warp(\n"
        , "  const unsigned int * __restrict__ buf_0, unsigned int len_0,\n"
        , "  const unsigned int * __restrict__ buf_1, unsigned int len_1,\n"
        , "  unsigned int * __restrict__ buf_2, unsigned int len_2\n"
        , ") {\n"
        , "  extern __shared__ unsigned int smem[];\n"
        , "  const unsigned int batch = buf_0[0u];\n"
        , "  const unsigned int warpInBlock = threadIdx.x >> 5u;\n"
        , "  const unsigned int lane = threadIdx.x & 31u;\n"
        , "  const unsigned int b = blockIdx.x * 4u + warpInBlock;\n"
        , "  if (b >= batch) { return; }\n"
        , "  const unsigned int dk = buf_0[1u];\n"
        , "  const unsigned int ticks = buf_0[2u];\n"
        , "  const unsigned int wStride = buf_0[3u];\n"
        , "  const unsigned int w2Off = wStride + wStride;\n"
        , "  const unsigned int bosTok = dk - 1u;\n"
        , "  const unsigned int dkBatch = dk * batch;\n"
        , "  const unsigned int r0Base = 8u * batch + b;\n"
        , "  const unsigned int r1Base = r0Base + dkBatch;\n"
        , "  const unsigned int r2Base = r1Base + dkBatch;\n"
        , "  unsigned int *s0 = smem + warpInBlock * (3u * dk);\n"
        , "  unsigned int *s1 = s0 + dk;\n"
        , "  unsigned int *s2 = s1 + dk;\n"
        , "  for (unsigned int c = lane; c < dk; c += 32u) {\n"
        , "    s0[c] = buf_2[r0Base + c * batch];\n"
        , "    s1[c] = buf_2[r1Base + c * batch];\n"
        , "    s2[c] = buf_2[r2Base + c * batch];\n"
        , "  }\n"
        , "  unsigned int curPort = 0u, status = 0u, sp = 0u;\n"
        , "  if (lane == 0u) {\n"
        , "    curPort = buf_2[batch + b];\n"
        , "    status = buf_2[4u * batch + b];\n"
        , "    sp = buf_2[5u * batch + b];\n"
        , "  }\n"
        , "  curPort = __shfl_sync(0xFFFFFFFFu, curPort, 0);\n"
        , "  status = __shfl_sync(0xFFFFFFFFu, status, 0);\n"
        , "  sp = __shfl_sync(0xFFFFFFFFu, sp, 0);\n"
        , "  for (unsigned int tick = 0u; tick < ticks; ++tick) {\n"
        , "    const unsigned int spPrev = (sp > 0u) ? (sp - 1u) : 0u;\n"
        , "    unsigned int cell0 = 0u, cell1 = 0u, cell2 = 0u;\n"
        , "    unsigned int stk0 = 0u, old0 = 0u, old1 = 0u, old2 = 0u;\n"
        , "    for (unsigned int c = lane; c < dk; c += 32u) {\n"
        , "      const unsigned int v0 = s0[c];\n"
        , "      const unsigned int v1 = s1[c];\n"
        , "      const unsigned int v2 = s2[c];\n"
        , "      const unsigned int kc = (c == curPort) ? 1u : 0u;\n"
        , "      const unsigned int ks = (c == spPrev) ? 1u : 0u;\n"
        , "      const unsigned int kw = (c == sp) ? 1u : 0u;\n"
        , "      cell0 += v0 * kc;\n"
        , "      cell1 += v1 * kc;\n"
        , "      cell2 += v2 * kc;\n"
        , "      stk0 += v0 * ks;\n"
        , "      old0 += v0 * kw;\n"
        , "      old1 += v1 * kw;\n"
        , "      old2 += v2 * kw;\n"
        , "    }\n"
        , "    for (int off = 16; off > 0; off >>= 1) {\n"
        , "      cell0 += __shfl_xor_sync(0xFFFFFFFFu, cell0, off);\n"
        , "      cell1 += __shfl_xor_sync(0xFFFFFFFFu, cell1, off);\n"
        , "      cell2 += __shfl_xor_sync(0xFFFFFFFFu, cell2, off);\n"
        , "      stk0 += __shfl_xor_sync(0xFFFFFFFFu, stk0, off);\n"
        , "      old0 += __shfl_xor_sync(0xFFFFFFFFu, old0, off);\n"
        , "      old1 += __shfl_xor_sync(0xFFFFFFFFu, old1, off);\n"
        , "      old2 += __shfl_xor_sync(0xFFFFFFFFu, old2, off);\n"
        , "    }\n"
        , "    const unsigned int w1 = (cell1 >= 0x80000000u) ? 0u : ((cell1 >= dk) ? bosTok : cell1);\n"
        , "    const unsigned int w2 = (cell2 >= 0x80000000u) ? 0u : ((cell2 >= dk) ? bosTok : cell2);\n"
        , "    const unsigned int pRole = (cell0 >= 0x80000000u) ? 0u : ((cell0 >= dk) ? bosTok : cell0);\n"
        , "    const unsigned int topTag = (stk0 >= 0x80000000u) ? 0u : ((stk0 >= 4u) ? 4u : stk0);\n"
        , "    const unsigned int km = __ldg(&buf_1[pRole * dk + topTag]);\n"
        , "    const unsigned int rawAct = __ldg(&buf_1[wStride + km * dk + sp]);\n"
        , "    const unsigned int act = __ldg(&buf_1[w2Off + status * dk + rawAct]);\n"
        , "    const unsigned int nextPort = ((act == 3u) || (act == 4u)) ? w1 : ((act == 5u) ? w2 : curPort);\n"
        , "    const unsigned int nextStatus = (act == 1u) ? 1u : ((act == 2u) ? 2u : (((act >= 3u) && (act < 6u)) ? 0u : status));\n"
        , "    const unsigned int spSucc = ((sp + 1u) < dk) ? (sp + 1u) : bosTok;\n"
        , "    const unsigned int nextSp = (act == 3u) ? spSucc : (((act == 4u) || (act == 5u)) ? spPrev : sp);\n"
        , "    const unsigned int beta = (act == 3u) ? 1u : 0u;\n"
        , "    const unsigned int oneMinusBeta = 1u - beta;\n"
        , "    const unsigned int wTag = (pRole == 3u) ? 1u : ((pRole == 4u) ? 2u : ((pRole == 6u) ? 3u : ((pRole == 7u) ? 4u : 0u)));\n"
        , "    const unsigned int d0 = wTag - old0;\n"
        , "    const unsigned int d1 = 0u - old1;\n"
        , "    const unsigned int d2 = 0u - old2;\n"
        , "    for (unsigned int c = lane; c < dk; c += 32u) {\n"
        , "      const unsigned int kw = (c == sp) ? 1u : 0u;\n"
        , "      const unsigned int m0 = s0[c];\n"
        , "      const unsigned int m1 = s1[c];\n"
        , "      const unsigned int m2 = s2[c];\n"
        , "      s0[c] = oneMinusBeta * m0 + beta * (m0 + d0 * kw);\n"
        , "      s1[c] = oneMinusBeta * m1 + beta * (m1 + d1 * kw);\n"
        , "      s2[c] = oneMinusBeta * m2 + beta * (m2 + d2 * kw);\n"
        , "    }\n"
        , "    curPort = nextPort;\n"
        , "    status = nextStatus;\n"
        , "    sp = nextSp;\n"
        , "  }\n"
        , "  for (unsigned int c = lane; c < dk; c += 32u) {\n"
        , "    buf_2[r0Base + c * batch] = s0[c];\n"
        , "    buf_2[r1Base + c * batch] = s1[c];\n"
        , "    buf_2[r2Base + c * batch] = s2[c];\n"
        , "  }\n"
        , "  if (lane == 0u) {\n"
        , "    buf_2[b] = bosTok;\n"
        , "    buf_2[batch + b] = curPort;\n"
        , "    buf_2[2u * batch + b] = 0u;\n"
        , "    buf_2[3u * batch + b] = 0u;\n"
        , "    buf_2[4u * batch + b] = status;\n"
        , "    buf_2[5u * batch + b] = sp;\n"
        , "    buf_2[6u * batch + b] = 0u;\n"
        , "    buf_2[7u * batch + b] = 0u;\n"
        , "  }\n"
        , "}\n"
        ]
