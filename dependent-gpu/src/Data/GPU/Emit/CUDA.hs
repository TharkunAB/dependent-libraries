{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Pure, total CUDA C emitter from backend-neutral "Data.GPU.Kernel.Dependent".
module Data.GPU.Emit.CUDA (
    emitCUDA,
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
    concatStr [ind, "atomicAdd(&", emitBufName (bindingIndex h), "[", emitExpr idx, "], ", emitExpr val, ");\n"]
emitStmt ind (SAtomicAddLetU32 name _ h idx val) =
    concatStr [ind, "const unsigned int ", name, " = atomicAdd(&", emitBufName (bindingIndex h), "[", emitExpr idx, "], ", emitExpr val, ");\n"]
emitStmt ind (SAtomicStoreU32 _ h idx val) =
    concatStr [ind, "atomicExch(&", emitBufName (bindingIndex h), "[", emitExpr idx, "], ", emitExpr val, ");\n"]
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

-- | Emit CUDA C (@extern "C" __global__@) from a backend-neutral @KernelSpec@.
emitCUDA :: forall {wg :: Nat} {k :: Nat} {ctx :: BufferCtx k}. KernelSpec wg k ctx -> List Char
emitCUDA (MkKernel entry swg _ binds shared body) =
    let coopHdr = case stmtUsesGridBarrier body of
            True -> "#include <cooperative_groups.h>\n"
            False -> []
     in concatStr
            [ "// Generated by Data.GPU.Emit.CUDA (pure total emitter)\n"
            , coopHdr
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
