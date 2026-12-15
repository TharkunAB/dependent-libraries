{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

-- | Pure, total WebGPU WGSL emitter from backend-neutral "Data.GPU.Kernel.Dependent".
module Data.GPU.Emit.WGSL (
    emitWGSL,
) where

import Data.GPU.Kernel.Dependent
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)
import Prelude (Bool (..), Char)

emitTy :: GPUTy -> List Char
emitTy TyF32 = "f32"
emitTy TyU32 = "u32"
emitTy TyBool = "bool"

emitBindingDecl :: Nat -> BindingSpec -> List Char
emitBindingDecl idx (MkBinding ReadOnly ty) =
    concatStr
        [ "@group(0) @binding("
        , natToString idx
        , ") var<storage, read> buf_"
        , natToString idx
        , " : array<"
        , emitTy ty
        , ">;\n"
        ]
emitBindingDecl idx (MkBinding ReadWrite ty) =
    concatStr
        [ "@group(0) @binding("
        , natToString idx
        , ") var<storage, read_write> buf_"
        , natToString idx
        , " : array<"
        , emitTy ty
        , ">;\n"
        ]
emitBindingDecl idx (MkBinding ReadWriteAtomic ty) =
    concatStr
        [ "@group(0) @binding("
        , natToString idx
        , ") var<storage, read_write> buf_"
        , natToString idx
        , " : array<atomic<"
        , emitTy ty
        , ">>;\n"
        ]

emitBindings :: forall {k :: Nat}. Nat -> Vec BindingSpec k -> List Char
emitBindings _ VNil = []
emitBindings idx (VCons spec rest) =
    appendStr (emitBindingDecl idx spec) (emitBindings (Succ idx) rest)

emitShared :: SharedMemSpec -> List Char
emitShared NoShared = []
emitShared (UseShared ty sn _) =
    concatStr
        [ "var<workgroup> shared_mem : array<"
        , emitTy ty
        , ", "
        , natToString (snatToNat sn)
        , ">;\n"
        ]

emitBufName :: Nat -> List Char
emitBufName n = appendStr "buf_" (natToString n)

emitExpr :: forall {k :: Nat} {ctx :: BufferCtx k} {ty :: GPUTy}. GPUExpr ctx ty -> List Char
emitExpr EGidX = "gid.x"
emitExpr ELidX = "lid.x"
emitExpr EWidX = "wid.x"
emitExpr (EVar v) = v
emitExpr (ELitU32 n) = appendStr (natToString n) "u"
emitExpr (ELitU32Hex h) = appendStr h "u"
emitExpr (ELitF32Frac num sden _) =
    concatStr ["(f32(", natToString num, "u) / f32(", natToString (snatToNat sden), "u))"]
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
emitExpr (ESelectU32 c t f) = concatStr ["select(", emitExpr f, ", ", emitExpr t, ", ", emitExpr c, ")"]
emitExpr (ELt a b) = concatStr ["(", emitExpr a, " < ", emitExpr b, ")"]
emitExpr (EGe a b) = concatStr ["(", emitExpr a, " >= ", emitExpr b, ")"]
emitExpr (EEq a b) = concatStr ["(", emitExpr a, " == ", emitExpr b, ")"]
emitExpr (ENe a b) = concatStr ["(", emitExpr a, " != ", emitExpr b, ")"]
emitExpr (EAnd a b) = concatStr ["(", emitExpr a, " && ", emitExpr b, ")"]
emitExpr (EOr a b) = concatStr ["(", emitExpr a, " || ", emitExpr b, ")"]
emitExpr (EArrayLen h) = concatStr ["arrayLength(&", emitBufName (bindingIndex h), ")"]
emitExpr (EReadBuf _ h idx) = concatStr [emitBufName (bindingIndex h), "[", emitExpr idx, "]"]
emitExpr (EAtomicLoadU32 _ h idx) = concatStr ["atomicLoad(&", emitBufName (bindingIndex h), "[", emitExpr idx, "])"]
emitExpr (EReadShared idx) = concatStr ["shared_mem[", emitExpr idx, "]"]

emitAssocSymbol :: forall {ty :: GPUTy}. AssocOp ty -> List Char
emitAssocSymbol (AssocAddF32 _) = "+"
emitAssocSymbol (AssocAddU32 _) = "+"

emitStmt :: forall {k :: Nat} {ctx :: BufferCtx k}. List Char -> GPUStmt ctx -> List Char
emitStmt _ SNop = []
emitStmt ind (SSeq a b) = appendStr (emitStmt ind a) (emitStmt ind b)
emitStmt ind (SLetU32 name e) =
    concatStr [ind, "let ", name, " : u32 = ", emitExpr e, ";\n"]
emitStmt ind (SVarU32 name e) =
    concatStr [ind, "var ", name, " : u32 = ", emitExpr e, ";\n"]
emitStmt ind (SAssignU32 name e) =
    concatStr [ind, name, " = ", emitExpr e, ";\n"]
emitStmt ind (SWriteBuf _ h idx val) =
    concatStr [ind, emitBufName (bindingIndex h), "[", emitExpr idx, "] = ", emitExpr val, ";\n"]
emitStmt ind (SAtomicAddU32 _ h idx val) =
    concatStr [ind, "atomicAdd(&", emitBufName (bindingIndex h), "[", emitExpr idx, "], ", emitExpr val, ");\n"]
emitStmt ind (SAtomicAddLetU32 name _ h idx val) =
    concatStr [ind, "let ", name, " : u32 = atomicAdd(&", emitBufName (bindingIndex h), "[", emitExpr idx, "], ", emitExpr val, ");\n"]
emitStmt ind (SWriteShared idx val) =
    concatStr [ind, "shared_mem[", emitExpr idx, "] = ", emitExpr val, ";\n"]
emitStmt ind SBarrier =
    appendStr ind "workgroupBarrier();\n"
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
        , "loop {\n"
        , ind
        , "  if (!("
        , emitExpr cond
        , ")) { break; }\n"
        , emitStmt (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt ind (SGuardLen h body) =
    concatStr
        [ ind
        , "if (gid.x < arrayLength(&"
        , emitBufName (bindingIndex h)
        , ")) {\n"
        , emitStmt (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt ind (STreeReduce swg _ op) =
    concatStr
        [ ind
        , "var stride : u32 = "
        , natToString (snatToNat swg)
        , "u >> 1u;\n"
        , ind
        , "loop {\n"
        , ind
        , "  if (stride == 0u) { break; }\n"
        , ind
        , "  workgroupBarrier();\n"
        , ind
        , "  if (lid.x < stride) {\n"
        , ind
        , "    shared_mem[lid.x] = shared_mem[lid.x] "
        , emitAssocSymbol op
        , " shared_mem[lid.x + stride];\n"
        , ind
        , "  }\n"
        , ind
        , "  stride = stride >> 1u;\n"
        , ind
        , "}\n"
        , ind
        , "workgroupBarrier();\n"
        ]

-- | Emit core WebGPU 1.0 WGSL from a backend-neutral @KernelSpec@.
emitWGSL :: forall {wg :: Nat} {k :: Nat} {ctx :: BufferCtx k}. KernelSpec wg k ctx -> List Char
emitWGSL (MkKernel entry swg _ binds shared body) =
    concatStr
        [ "// Generated by Data.GPU.Emit.WGSL (pure total emitter)\n"
        , emitBindings Zero binds
        , emitShared shared
        , "@compute @workgroup_size("
        , natToString (snatToNat swg)
        , ")\n"
        , "fn "
        , entry
        , "(\n"
        , "  @builtin(global_invocation_id) gid : vec3<u32>,\n"
        , "  @builtin(local_invocation_id) lid : vec3<u32>,\n"
        , "  @builtin(workgroup_id) wid : vec3<u32>\n"
        , ") {\n"
        , emitStmt "  " body
        , "}\n"
        ]
