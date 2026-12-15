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

emitExpr :: forall {k :: Nat} {ctx :: BufferCtx k} {ty :: GPUTy}. Nat -> GPUExpr ctx ty -> List Char
emitExpr _ EGidX = "gid.x"
emitExpr _ ELidX = "lid.x"
emitExpr _ EWidX = "wid.x"
emitExpr wg EGridStrideX = concatStr ["(nwg.x * ", natToString wg, "u)"]
emitExpr _ (EVar v) = v
emitExpr _ (ELitU32 n) = appendStr (natToString n) "u"
emitExpr _ (ELitU32Hex h) = appendStr h "u"
emitExpr _ (ELitF32Frac num sden _) =
    concatStr ["(f32(", natToString num, "u) / f32(", natToString (snatToNat sden), "u))"]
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
emitExpr wg (ESelectU32 c t f) = concatStr ["select(", emitExpr wg f, ", ", emitExpr wg t, ", ", emitExpr wg c, ")"]
emitExpr wg (ELt a b) = concatStr ["(", emitExpr wg a, " < ", emitExpr wg b, ")"]
emitExpr wg (EGe a b) = concatStr ["(", emitExpr wg a, " >= ", emitExpr wg b, ")"]
emitExpr wg (EEq a b) = concatStr ["(", emitExpr wg a, " == ", emitExpr wg b, ")"]
emitExpr wg (ENe a b) = concatStr ["(", emitExpr wg a, " != ", emitExpr wg b, ")"]
emitExpr wg (EAnd a b) = concatStr ["(", emitExpr wg a, " && ", emitExpr wg b, ")"]
emitExpr wg (EOr a b) = concatStr ["(", emitExpr wg a, " || ", emitExpr wg b, ")"]
emitExpr _ (EArrayLen h) = concatStr ["arrayLength(&", emitBufName (bindingIndex h), ")"]
emitExpr wg (EReadBuf _ h idx) = concatStr [emitBufName (bindingIndex h), "[", emitExpr wg idx, "]"]
emitExpr wg (EAtomicLoadU32 _ h idx) = concatStr ["atomicLoad(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "])"]
emitExpr wg (EReadShared idx) = concatStr ["shared_mem[", emitExpr wg idx, "]"]

emitAssocSymbol :: forall {ty :: GPUTy}. AssocOp ty -> List Char
emitAssocSymbol (AssocAddF32 _) = "+"
emitAssocSymbol (AssocAddU32 _) = "+"

emitStmt :: forall {k :: Nat} {ctx :: BufferCtx k}. Nat -> List Char -> GPUStmt ctx -> List Char
emitStmt _ _ SNop = []
emitStmt wg ind (SSeq a b) = appendStr (emitStmt wg ind a) (emitStmt wg ind b)
emitStmt wg ind (SLetU32 name e) =
    concatStr [ind, "let ", name, " : u32 = ", emitExpr wg e, ";\n"]
emitStmt wg ind (SVarU32 name e) =
    concatStr [ind, "var ", name, " : u32 = ", emitExpr wg e, ";\n"]
emitStmt wg ind (SAssignU32 name e) =
    concatStr [ind, name, " = ", emitExpr wg e, ";\n"]
emitStmt wg ind (SWriteBuf _ h idx val) =
    concatStr [ind, emitBufName (bindingIndex h), "[", emitExpr wg idx, "] = ", emitExpr wg val, ";\n"]
emitStmt wg ind (SAtomicAddU32 _ h idx val) =
    concatStr [ind, "atomicAdd(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "], ", emitExpr wg val, ");\n"]
emitStmt wg ind (SAtomicAddLetU32 name _ h idx val) =
    concatStr [ind, "let ", name, " : u32 = atomicAdd(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "], ", emitExpr wg val, ");\n"]
emitStmt wg ind (SAtomicStoreU32 _ h idx val) =
    concatStr [ind, "atomicStore(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "], ", emitExpr wg val, ");\n"]
emitStmt wg ind (SAtomicExchLetU32 name _ h idx val) =
    concatStr [ind, "let ", name, " : u32 = atomicExchange(&", emitBufName (bindingIndex h), "[", emitExpr wg idx, "], ", emitExpr wg val, ");\n"]
emitStmt wg ind (SWriteShared idx val) =
    concatStr [ind, "shared_mem[", emitExpr wg idx, "] = ", emitExpr wg val, ";\n"]
emitStmt _ ind SBarrier =
    appendStr ind "workgroupBarrier();\n"
emitStmt _ ind SGridBarrier =
    appendStr ind "workgroupBarrier();\n"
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
        , "loop {\n"
        , ind
        , "  if (!("
        , emitExpr wg cond
        , ")) { break; }\n"
        , emitStmt wg (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt wg ind (SGuardLen h body) =
    concatStr
        [ ind
        , "if (gid.x < arrayLength(&"
        , emitBufName (bindingIndex h)
        , ")) {\n"
        , emitStmt wg (appendStr ind "  ") body
        , ind
        , "}\n"
        ]
emitStmt _ ind (STreeReduce swg _ op) =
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
    let wgNat = snatToNat swg
     in concatStr
            [ "// Generated by Data.GPU.Emit.WGSL (pure total emitter)\n"
            , emitBindings Zero binds
            , emitShared shared
            , "@compute @workgroup_size("
            , natToString wgNat
            , ")\n"
            , "fn "
            , entry
            , "(\n"
            , "  @builtin(global_invocation_id) gid : vec3<u32>,\n"
            , "  @builtin(local_invocation_id) lid : vec3<u32>,\n"
            , "  @builtin(workgroup_id) wid : vec3<u32>,\n"
            , "  @builtin(num_workgroups) nwg : vec3<u32>\n"
            , ") {\n"
            , emitStmt wgNat "  " body
            , "}\n"
            ]
