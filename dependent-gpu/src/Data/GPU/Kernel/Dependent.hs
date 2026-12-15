{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}

{- | Backend-neutral pure Dependent Haskell GPU compute kernel IR.

Depends only on @base@ and @dependent-base@ (zero FFI, C, or LLVM
dependencies) so it compiles identically on native GHC and WebAssembly GHC.
Separate pure emitters ("Data.GPU.Emit.WGSL" and "Data.GPU.Emit.CUDA")
lower the exact same typed @KernelSpec@ AST to WebGPU WGSL and CUDA C.
-}
module Data.GPU.Kernel.Dependent (
    -- * Scalar types and storage binding permissions
    GPUTy (..),
    AccessMode (..),
    BindingSpec (..),
    BufferCtx,
    HasBinding (..),
    CanRead (..),
    CanWrite (..),
    CanAtomic (..),
    NonZero (..),
    SNat (..),
    snatToNat,
    bindingIndex,

    -- * Proof-checked associative operators
    AssocOp (..),

    -- * Backend-neutral typed GPU AST
    GPUExpr (..),
    GPUStmt (..),
    SharedMemSpec (..),
    KernelSpec (..),

    -- * Total formatting helpers shared by emitters
    natToString,
    appendStr,
    concatStr,

    -- * Concrete Dependent Haskell kernels
    wg64,
    vecAddKernel,
    saxpyKernel,
    reduceSumKernel,
    atomicCountKernel,

    -- * Multi-rule Lafont Interaction Combinator superstep kernels
    inetStepPrepKernel,
    inetRewriteKernel,
    inetLinkDiscoverKernel,
    inetSmallLoopKernel,
    inetCoopLoopKernel,
    inetGatherRootsKernel,

    -- * Certified DeltaNet Looped Transformer VM kernel
    DeltaVMCtx,
    deltaLoopedVMKernel,
) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Nat.Dependent.Properties (plusAssoc)
import Data.Type.Equality.Dependent ((:~:))
import Data.Vec.Dependent (Vec (..))
import GHC.List (List)
import Prelude (Bool (..), Char)

{- Note [Backend-Neutral Functional Core]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This module defines a single typed GPU compute IR shared by both the WGSL
emitter (`Data.GPU.Emit.WGSL`) and the CUDA emitter (`Data.GPU.Emit.CUDA`).

Static guarantees checked by GHC before any shader code is emitted:
  * Every buffer access carries a `HasBinding` proof into the declared
    `BufferCtx k`, preventing out-of-range binding indices and element-type
    mismatches.
  * Buffer writes require `CanWrite` (`ReadWrite`), and 32-bit atomic loads
    and adds require `CanAtomic` (`ReadWriteAtomic` on `TyU32`).
  * Workgroup/block sizes and rational literal denominators require `NonZero`.
  * Parallel tree reductions (`STreeReduce`) require an `AssocOp` proof
    witness (`plusAssoc`), rejecting non-associative operations at compile time.

All helpers use total structural recursion without unchecked `Prelude`
functions, so GHC certifies the IR and both emitters as `Totality: total`.
-}

{- Note [Two-Phase Lock-Free Lafont GPU Superstep]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
`inetStepPrepKernel`, `inetRewriteKernel` (Phase 1), and
`inetLinkDiscoverKernel` (Phase 2) execute full Interaction Calculus rules
with unboxed 32-bit arithmetic, conditionals, lazy closures, and closed
recursive function templates in lock-free parallel supersteps with zero
write-write races across adjacent active pairs, using at most 7 storage
buffers (within the WebGPU core 8-buffer limit):

  * Unified 16-byte aligned cell array (`buf_0` = `cells[cellId * 4 + 0..3]`):
      word 0 = tag:
        0 = FREE, 1 = ROOT, 2 = ERA, 3 = CON, 4 = NUM (u32 val in word 2),
        5 = SWI, 6 = REF ((len << 20) | base in word 2),
        7 = CLO (env ep in word 2, template ref in word 3),
        8 = SC1 (1-ary fused scalar supercombinator; out ep in word 2, (len << 20) | pc in word 3),
        16 + op = OP1(op) (out ep in word 2, curried u32 in word 3; op in 0..14),
        32 + op = OP2(op) (opcode in tag; op in 0..11),
        48 + fn = SC1C(fn) (curried 2-ary fused scalar; out ep in word 2, lhs u32 in word 3; fn in 0..15),
        64 + fn = SC2(fn) (2-ary fused scalar; directory fnId in tag; fn in 0..15),
        128 + level = DUP(level), 0xFFFFFFFE = FWD (in-place forwarding tombstone).
      word 1 = SPrin endpoint (or fwd0 when tag == FWD).
      word 2 = SAux1 endpoint (or fwd1 when FWD, or u32 payload for NUM/REF).
      word 3 = SAux2 endpoint (or fwd2 when FWD, or u32 payload for OP1/CLO/SC1/SC1C).
      Endpoints: 0xFFFFFFFF = NONE, 0xFFFFFFFE = EXT (template placeholder),
      otherwise `(cellId << 2) | slot` with `slot` in `{1 = SPrin, 2 = SAux1,
      3 = SAux2}` so `cells[ep]` addresses the port directly and
      `cells[ep & 0xFFFFFFFC]` addresses the target cell's tag in the same
      16-byte quadword.
  * In-place forwarding and 0-ary reuse:
      Phase 1 reads `(u, v)` into registers before writing forwarding targets
      directly into `cells[4*u + 1..3]` and `cells[4*v + 1..3]`, eliminating
      the separate `fwd[]` array. 0-ary cells (`NUM`, `ERA`, `REF`) have no
      external auxiliary pointers and are reused in-place where sound.
  * Two-generation lock-free cell recycling (`freeRing`):
      During step `t`, Phase 1 pops recycled cell IDs read-only from
      `freeRing[freeHead .. freeHead + popped)` (mod `ringCap`) and pushes dead
      cells from step `t` into the disjoint tail `[freeTail .. freeTail + pushed)`.
      Phase 2 reads `[freeHead .. freeHead + popped)` to resolve freshly
      recycled cells while step `t`'s `FWD` tombstones remain intact. At the
      start of step `t + 1` (after the Phase 2 barrier), `prepStep` advances
      `freeHead` and makes step `t`'s dead cells available for reuse.
  * Counters (`ctrs`, 18 cache-line-aligned atomic u32 entries at stride 32):
      0=freePtr, 32=nextAct, 64=actIn, 96=inters, 128=bookEnd, 160=stepId,
      192=touched, 224=oldFP, 256=loopMax, 288=actThresh, 320=parity,
      352=softLim, 384=freeHead, 416=freeAvail, 448=freePop, 480=freeTail,
      512=freePush, 544=ringCap.
-}

-- | Scalar GPU types supported by both WGSL and CUDA emitters.
data GPUTy = TyF32 | TyU32 | TyBool

-- | Storage buffer access mode.
data AccessMode = ReadOnly | ReadWrite | ReadWriteAtomic

-- | Single storage buffer binding specification.
data BindingSpec = MkBinding AccessMode GPUTy

-- | Static storage buffer context of length @k@.
type BufferCtx (k :: Nat) = Vec BindingSpec k

-- | Proof that a storage buffer exists in @ctx@ with access mode @m@ and type @ty@.
data HasBinding :: forall {k :: Nat}. BufferCtx k -> AccessMode -> GPUTy -> Type where
    BHere ::
        forall {k :: Nat} {m :: AccessMode} {ty :: GPUTy} {rest :: BufferCtx k}.
        HasBinding (VCons (MkBinding m ty) rest) m ty
    BThere ::
        forall {k :: Nat} {hd :: BindingSpec} {m :: AccessMode} {ty :: GPUTy} {rest :: BufferCtx k}.
        HasBinding rest m ty ->
        HasBinding (VCons hd rest) m ty

-- | Proof that an access mode permits scalar reads.
data CanRead (m :: AccessMode) where
    ReadFromRO :: CanRead ReadOnly
    ReadFromRW :: CanRead ReadWrite

-- | Proof that an access mode permits scalar writes.
data CanWrite (m :: AccessMode) where
    WriteToRW :: CanWrite ReadWrite

-- | Proof that a binding permits 32-bit unsigned atomic operations.
data CanAtomic (m :: AccessMode) (ty :: GPUTy) where
    AtomicOnU32 :: CanAtomic ReadWriteAtomic TyU32

-- | Proof that a static workgroup size or denominator is strictly positive.
data NonZero (n :: Nat) where
    IsNonZero :: forall {m :: Nat}. NonZero (Succ m)

-- | Runtime singleton for Peano natural numbers.
data SNat (n :: Nat) where
    SZ :: SNat Zero
    SS :: forall {n :: Nat}. SNat n -> SNat (Succ n)

-- | Erase a singleton to a runtime @Nat@.
snatToNat :: forall {n :: Nat}. SNat n -> Nat
snatToNat SZ = Zero
snatToNat (SS m) = Succ (snatToNat m)

-- | Extract the numeric binding index from a @HasBinding@ proof.
bindingIndex ::
    forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
    HasBinding ctx m ty ->
    Nat
bindingIndex BHere = Zero
bindingIndex (BThere h) = Succ (bindingIndex h)

-- | Proof-checked associative binary operator for parallel tree reductions.
data AssocOp (ty :: GPUTy) where
    AssocAddF32 ::
        ( foreach (x :: Nat) ->
          foreach (y :: Nat) ->
          foreach (z :: Nat) ->
          plus (plus x y) z :~: plus x (plus y z)
        ) ->
        AssocOp TyF32
    AssocAddU32 ::
        ( foreach (x :: Nat) ->
          foreach (y :: Nat) ->
          foreach (z :: Nat) ->
          plus (plus x y) z :~: plus x (plus y z)
        ) ->
        AssocOp TyU32

-- | Backend-neutral typed GPU scalar expression over buffer context @ctx@.
data GPUExpr (ctx :: BufferCtx k) (ty :: GPUTy) where
    EGidX :: GPUExpr ctx TyU32
    ELidX :: GPUExpr ctx TyU32
    EWidX :: GPUExpr ctx TyU32
    -- | Total launched threads along X (@num_workgroups.x * wg@ in WGSL, @gridDim.x * blockDim.x@ in CUDA).
    EGridStrideX :: GPUExpr ctx TyU32
    EVar :: List Char -> GPUExpr ctx ty
    ELitU32 :: Nat -> GPUExpr ctx TyU32
    -- | Exact 32-bit unsigned hex constant (e.g. @"0xFFFFFFFE"@ -> @0xFFFFFFFEu@).
    ELitU32Hex :: List Char -> GPUExpr ctx TyU32
    -- | Exact rational float literal @num / den@ with @NonZero den@.
    ELitF32Frac :: Nat -> forall {d :: Nat}. SNat d -> NonZero d -> GPUExpr ctx TyF32
    ELitBool :: Bool -> GPUExpr ctx TyBool
    EAdd :: GPUExpr ctx ty -> GPUExpr ctx ty -> GPUExpr ctx ty
    ESub :: GPUExpr ctx ty -> GPUExpr ctx ty -> GPUExpr ctx ty
    EMul :: GPUExpr ctx ty -> GPUExpr ctx ty -> GPUExpr ctx ty
    EBitAnd :: GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyU32
    EBitOr :: GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyU32
    EBitXor :: GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyU32
    EShl :: GPUExpr ctx TyU32 -> Nat -> GPUExpr ctx TyU32
    EShr :: GPUExpr ctx TyU32 -> Nat -> GPUExpr ctx TyU32
    EShlVar :: GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyU32
    EShrVar :: GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyU32
    ESelectU32 :: GPUExpr ctx TyBool -> GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyU32
    ELt :: GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyBool
    EGe :: GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyBool
    EEq :: GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyBool
    ENe :: GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUExpr ctx TyBool
    EAnd :: GPUExpr ctx TyBool -> GPUExpr ctx TyBool -> GPUExpr ctx TyBool
    EOr :: GPUExpr ctx TyBool -> GPUExpr ctx TyBool -> GPUExpr ctx TyBool
    EArrayLen ::
        forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
        HasBinding ctx m ty ->
        GPUExpr ctx TyU32
    EReadBuf ::
        forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
        CanRead m ->
        HasBinding ctx m ty ->
        GPUExpr ctx TyU32 ->
        GPUExpr ctx ty
    EAtomicLoadU32 ::
        forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
        CanAtomic m ty ->
        HasBinding ctx m ty ->
        GPUExpr ctx TyU32 ->
        GPUExpr ctx TyU32
    EReadShared ::
        GPUExpr ctx TyU32 ->
        GPUExpr ctx ty

-- | Backend-neutral typed GPU statement over buffer context @ctx@.
data GPUStmt (ctx :: BufferCtx k) where
    SNop :: GPUStmt ctx
    SSeq :: GPUStmt ctx -> GPUStmt ctx -> GPUStmt ctx
    SLetU32 :: List Char -> GPUExpr ctx TyU32 -> GPUStmt ctx
    SVarU32 :: List Char -> GPUExpr ctx TyU32 -> GPUStmt ctx
    SAssignU32 :: List Char -> GPUExpr ctx TyU32 -> GPUStmt ctx
    SWriteBuf ::
        forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
        CanWrite m ->
        HasBinding ctx m ty ->
        GPUExpr ctx TyU32 ->
        GPUExpr ctx ty ->
        GPUStmt ctx
    SAtomicAddU32 ::
        forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
        CanAtomic m ty ->
        HasBinding ctx m ty ->
        GPUExpr ctx TyU32 ->
        GPUExpr ctx TyU32 ->
        GPUStmt ctx
    SAtomicAddLetU32 ::
        forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
        List Char ->
        CanAtomic m ty ->
        HasBinding ctx m ty ->
        GPUExpr ctx TyU32 ->
        GPUExpr ctx TyU32 ->
        GPUStmt ctx
    SAtomicStoreU32 ::
        forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
        CanAtomic m ty ->
        HasBinding ctx m ty ->
        GPUExpr ctx TyU32 ->
        GPUExpr ctx TyU32 ->
        GPUStmt ctx
    SAtomicExchLetU32 ::
        forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
        List Char ->
        CanAtomic m ty ->
        HasBinding ctx m ty ->
        GPUExpr ctx TyU32 ->
        GPUExpr ctx TyU32 ->
        GPUStmt ctx
    SWriteShared ::
        GPUExpr ctx TyU32 ->
        GPUExpr ctx ty ->
        GPUStmt ctx
    SBarrier :: GPUStmt ctx
    {- | Device-wide grid barrier (@cooperative_groups::this_grid().sync()@ in CUDA,
    @workgroupBarrier()@ in single-workgroup WGSL).
    -}
    SGridBarrier :: GPUStmt ctx
    SIf :: GPUExpr ctx TyBool -> GPUStmt ctx -> GPUStmt ctx
    SIfElse :: GPUExpr ctx TyBool -> GPUStmt ctx -> GPUStmt ctx -> GPUStmt ctx
    SWhile :: GPUExpr ctx TyBool -> GPUStmt ctx -> GPUStmt ctx
    -- | Bounds-guarded block: executes body only when @gid.x < len(buf)@.
    SGuardLen ::
        forall {k :: Nat} {ctx :: BufferCtx k} {m :: AccessMode} {ty :: GPUTy}.
        HasBinding ctx m ty ->
        GPUStmt ctx ->
        GPUStmt ctx
    -- | Proof-checked parallel tree reduction in workgroup/block shared memory.
    STreeReduce ::
        forall {k :: Nat} {ctx :: BufferCtx k} {wg :: Nat} {ty :: GPUTy}.
        SNat wg ->
        NonZero wg ->
        AssocOp ty ->
        GPUStmt ctx

-- | Optional workgroup/block shared-memory declaration.
data SharedMemSpec where
    NoShared :: SharedMemSpec
    UseShared :: forall {n :: Nat}. GPUTy -> SNat n -> NonZero n -> SharedMemSpec

-- | Complete backend-neutral typed compute kernel specification.
data KernelSpec (wg :: Nat) (k :: Nat) (ctx :: BufferCtx k) where
    MkKernel ::
        { kernelEntry :: List Char
        , kernelWorkgroup :: SNat wg
        , kernelWorkgroupNZ :: NonZero wg
        , kernelBindings :: Vec BindingSpec k
        , kernelShared :: SharedMemSpec
        , kernelBody :: GPUStmt ctx
        } ->
        KernelSpec wg k ctx

--------------------------------------------------------------------------------
-- Total String & Decimal Helpers
--------------------------------------------------------------------------------

data DecDigit = D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7 | D8 | D9

incDigits :: List DecDigit -> List DecDigit
incDigits [] = D1 : []
incDigits (D0 : ds) = D1 : ds
incDigits (D1 : ds) = D2 : ds
incDigits (D2 : ds) = D3 : ds
incDigits (D3 : ds) = D4 : ds
incDigits (D4 : ds) = D5 : ds
incDigits (D5 : ds) = D6 : ds
incDigits (D6 : ds) = D7 : ds
incDigits (D7 : ds) = D8 : ds
incDigits (D8 : ds) = D9 : ds
incDigits (D9 : ds) = D0 : incDigits ds

natToRevDigits :: Nat -> List DecDigit
natToRevDigits Zero = D0 : []
natToRevDigits (Succ n) = incDigits (natToRevDigits n)

digitChar :: DecDigit -> Char
digitChar D0 = '0'
digitChar D1 = '1'
digitChar D2 = '2'
digitChar D3 = '3'
digitChar D4 = '4'
digitChar D5 = '5'
digitChar D6 = '6'
digitChar D7 = '7'
digitChar D8 = '8'
digitChar D9 = '9'

revDigitsToStr :: List DecDigit -> List Char -> List Char
revDigitsToStr [] acc = acc
revDigitsToStr (d : ds) acc = revDigitsToStr ds (digitChar d : acc)

-- | Total conversion of a Peano @Nat@ to its decimal string.
natToString :: Nat -> List Char
natToString n = revDigitsToStr (natToRevDigits n) []

-- | Total list concatenation for emitted source strings.
appendStr :: List Char -> List Char -> List Char
appendStr [] ys = ys
appendStr (x : xs) ys = x : appendStr xs ys

-- | Total fold of string fragments.
concatStr :: List (List Char) -> List Char
concatStr [] = []
concatStr (s : ss) = appendStr s (concatStr ss)

seqAll :: forall {k :: Nat} {ctx :: BufferCtx k}. List (GPUStmt ctx) -> GPUStmt ctx
seqAll [] = SNop
seqAll (s : []) = s
seqAll (s : ss) = SSeq s (seqAll ss)

--------------------------------------------------------------------------------
-- Concrete Workgroup Sizes & Numeric Constants
--------------------------------------------------------------------------------

type N2 = Succ (Succ Zero)
type N4 = Succ (Succ N2)
type N8 = Succ (Succ (Succ (Succ N4)))
type N16 = plus N8 N8
type N32 = plus N16 N16
type N64 = plus N32 N32

s2 :: SNat N2
s2 = SS (SS SZ)

s4 :: SNat N4
s4 = SS (SS s2)

s8 :: SNat N8
s8 = SS (SS (SS (SS s4)))

s16 :: SNat N16
s16 = SS (SS (SS (SS (SS (SS (SS (SS s8)))))))

s32 :: SNat N32
s32 = SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS (SS s16)))))))))))))))

-- | Singleton for workgroup/block size 64.
wg64 :: SNat N64
wg64 =
    SS
        ( SS
            ( SS
                ( SS
                    ( SS
                        ( SS
                            ( SS
                                ( SS
                                    ( SS
                                        ( SS
                                            ( SS
                                                ( SS
                                                    ( SS
                                                        ( SS
                                                            ( SS
                                                                ( SS
                                                                    ( SS
                                                                        ( SS
                                                                            ( SS
                                                                                ( SS
                                                                                    ( SS
                                                                                        ( SS
                                                                                            ( SS
                                                                                                ( SS
                                                                                                    (SS (SS (SS (SS (SS (SS (SS (SS s32))))))))
                                                                                                )
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

nat0, nat1, nat2, nat3, nat4, nat5, nat6, nat7, nat8, nat9, nat10, nat11, nat12, nat13, nat14, nat15, nat16, nat20, nat32, nat64 :: Nat
nat0 = Zero
nat1 = Succ nat0
nat2 = Succ nat1
nat3 = Succ nat2
nat4 = Succ nat3
nat5 = Succ nat4
nat6 = Succ nat5
nat7 = Succ nat6
nat8 = Succ nat7
nat9 = Succ nat8
nat10 = Succ nat9
nat11 = Succ nat10
nat12 = Succ nat11
nat13 = Succ nat12
nat14 = Succ nat13
nat15 = Succ nat14
nat16 = plus nat8 nat8
nat20 = plus nat16 nat4
nat32 = plus nat16 nat16
nat64 = plus nat32 nat32

--------------------------------------------------------------------------------
-- General Compute Kernels (vecAdd, saxpy, reduceSum, atomicCount)
--------------------------------------------------------------------------------

type VecAddCtx =
    VCons
        (MkBinding ReadOnly TyF32)
        ( VCons
            (MkBinding ReadOnly TyF32)
            (VCons (MkBinding ReadWrite TyF32) VNil)
        )

-- | Bounds-checked 1D vector addition: @out[i] = a[i] + b[i]@.
vecAddKernel :: KernelSpec N64 (Succ (Succ (Succ Zero))) VecAddCtx
vecAddKernel =
    MkKernel
        { kernelEntry = "kernel_main"
        , kernelWorkgroup = wg64
        , kernelWorkgroupNZ = IsNonZero
        , kernelBindings =
            VCons
                (MkBinding ReadOnly TyF32)
                ( VCons
                    (MkBinding ReadOnly TyF32)
                    (VCons (MkBinding ReadWrite TyF32) VNil)
                )
        , kernelShared = NoShared
        , kernelBody =
            SGuardLen
                (BThere (BThere BHere))
                ( SWriteBuf
                    WriteToRW
                    (BThere (BThere BHere))
                    EGidX
                    ( EAdd
                        (EReadBuf ReadFromRO BHere EGidX)
                        (EReadBuf ReadFromRO (BThere BHere) EGidX)
                    )
                )
        }

-- | Bounds-checked SAXPY kernel: @out[i] = 2.5 * x[i] + y[i]@.
saxpyKernel :: KernelSpec N64 (Succ (Succ (Succ Zero))) VecAddCtx
saxpyKernel =
    MkKernel
        { kernelEntry = "kernel_main"
        , kernelWorkgroup = wg64
        , kernelWorkgroupNZ = IsNonZero
        , kernelBindings =
            VCons
                (MkBinding ReadOnly TyF32)
                ( VCons
                    (MkBinding ReadOnly TyF32)
                    (VCons (MkBinding ReadWrite TyF32) VNil)
                )
        , kernelShared = NoShared
        , kernelBody =
            SGuardLen
                (BThere (BThere BHere))
                ( SWriteBuf
                    WriteToRW
                    (BThere (BThere BHere))
                    EGidX
                    ( EAdd
                        (EMul (ELitF32Frac nat5 s2 IsNonZero) (EReadBuf ReadFromRO BHere EGidX))
                        (EReadBuf ReadFromRO (BThere BHere) EGidX)
                    )
                )
        }

type ReduceCtx =
    VCons
        (MkBinding ReadOnly TyF32)
        (VCons (MkBinding ReadWrite TyF32) VNil)

-- | Proof-checked parallel tree reduction summing blocks of 64 floats.
reduceSumKernel :: KernelSpec N64 (Succ (Succ Zero)) ReduceCtx
reduceSumKernel =
    MkKernel
        { kernelEntry = "kernel_main"
        , kernelWorkgroup = wg64
        , kernelWorkgroupNZ = IsNonZero
        , kernelBindings =
            VCons
                (MkBinding ReadOnly TyF32)
                (VCons (MkBinding ReadWrite TyF32) VNil)
        , kernelShared = UseShared TyF32 wg64 IsNonZero
        , kernelBody =
            seqAll
                [ SIfElse
                    (ELt EGidX (EArrayLen BHere))
                    (SWriteShared ELidX (EReadBuf ReadFromRO BHere EGidX))
                    (SWriteShared ELidX (ELitF32Frac nat0 s2 IsNonZero))
                , STreeReduce wg64 IsNonZero (AssocAddF32 plusAssoc)
                , SIf
                    (EAnd (EEq ELidX (ELitU32 nat0)) (ELt EWidX (EArrayLen (BThere BHere))))
                    (SWriteBuf WriteToRW (BThere BHere) EWidX (EReadShared (ELitU32 nat0)))
                ]
        }

type AtomicCountCtx =
    VCons
        (MkBinding ReadOnly TyU32)
        (VCons (MkBinding ReadWriteAtomic TyU32) VNil)

-- | 32-bit atomic histogram counter: increments @buf_1[buf_0[gid] & 7u]@ across threads.
atomicCountKernel :: KernelSpec N64 (Succ (Succ Zero)) AtomicCountCtx
atomicCountKernel =
    MkKernel
        { kernelEntry = "kernel_main"
        , kernelWorkgroup = wg64
        , kernelWorkgroupNZ = IsNonZero
        , kernelBindings =
            VCons
                (MkBinding ReadOnly TyU32)
                (VCons (MkBinding ReadWriteAtomic TyU32) VNil)
        , kernelShared = NoShared
        , kernelBody =
            SGuardLen
                BHere
                ( seqAll
                    [ SLetU32 "bin" (EBitAnd (EReadBuf ReadFromRO BHere EGidX) (ELitU32 nat7))
                    , SIf
                        (ELt (EVar "bin") (EArrayLen (BThere BHere)))
                        (SAtomicAddU32 AtomicOnU32 (BThere BHere) (EVar "bin") (ELitU32 nat1))
                    ]
                )
        }

--------------------------------------------------------------------------------
-- Full Multi-Rule Lafont Interaction Combinator Superstep Kernels
--------------------------------------------------------------------------------

type N1 = Succ Zero
type N5 = Succ N4
type N6 = Succ N5
type N7 = Succ N6

wg1 :: SNat N1
wg1 = SS SZ

-- Step-prep context:
--   buf_0: counters (ReadWriteAtomic, u32, 576 entries = 18 cache-line-aligned counters)
type INetPrepCtx = VCons (MkBinding ReadWriteAtomic TyU32) VNil

-- Phase 1 context (7 buffers <= 8 WebGPU core limit):
--   buf_0: cells      (ReadWrite, u32, stride 4 per cell: [tag, p0, p1/pay, p2/pay])
--   buf_1: activeIn   (ReadOnly,  u32, pairs [u0, v0, u1, v1, ...])
--   buf_2: counters   (ReadWriteAtomic, u32, 576 entries)
--   buf_3: touched    (ReadWrite, u32, deduplicated neighbor cell IDs)
--   buf_4: seenStep   (ReadWriteAtomic, u32, per-cell monotonic stepId stamp)
--   buf_5: freeRing   (ReadWrite, u32, two-generation lock-free cell recycling ring)
--   buf_6: scalarCode (ReadOnly,  u32, fused 4-register scalar supercombinator bytecode)
type INetRewriteCtx =
    VCons
        (MkBinding ReadWrite TyU32)
        ( VCons
            (MkBinding ReadOnly TyU32)
            ( VCons
                (MkBinding ReadWriteAtomic TyU32)
                ( VCons
                    (MkBinding ReadWrite TyU32)
                    ( VCons
                        (MkBinding ReadWriteAtomic TyU32)
                        ( VCons
                            (MkBinding ReadWrite TyU32)
                            (VCons (MkBinding ReadOnly TyU32) VNil)
                        )
                    )
                )
            )
        )

-- Phase 2 context (5 buffers <= 8 WebGPU core limit):
--   buf_0: cells      (ReadWrite, u32, stride 4 per cell)
--   buf_1: nextActive (ReadWrite, u32, pairs [u0, v0, ...])
--   buf_2: counters   (ReadWriteAtomic, u32, 576 entries)
--   buf_3: touched    (ReadOnly,  u32, deduplicated neighbor cell IDs)
--   buf_4: freeRing   (ReadOnly,  u32, two-generation lock-free cell recycling ring)
type INetLinkCtx =
    VCons
        (MkBinding ReadWrite TyU32)
        ( VCons
            (MkBinding ReadWrite TyU32)
            ( VCons
                (MkBinding ReadWriteAtomic TyU32)
                ( VCons
                    (MkBinding ReadOnly TyU32)
                    (VCons (MkBinding ReadOnly TyU32) VNil)
                )
            )
        )

-- Persistent superstep loop context (8 buffers == WebGPU core minimum):
--   buf_0: cells      (ReadWrite, u32, stride 4 per cell)
--   buf_1: actA       (ReadWrite, u32, ping-pong active pairs buffer A)
--   buf_2: actB       (ReadWrite, u32, ping-pong active pairs buffer B)
--   buf_3: counters   (ReadWriteAtomic, u32, 576 entries)
--   buf_4: touched    (ReadWrite, u32, deduplicated neighbor cell IDs)
--   buf_5: seenStep   (ReadWriteAtomic, u32, per-cell monotonic stepId stamp)
--   buf_6: freeRing   (ReadWrite, u32, two-generation lock-free cell recycling ring)
--   buf_7: scalarCode (ReadOnly,  u32, fused 4-register scalar supercombinator bytecode)
type INetLoopCtx =
    VCons
        (MkBinding ReadWrite TyU32)
        ( VCons
            (MkBinding ReadWrite TyU32)
            ( VCons
                (MkBinding ReadWrite TyU32)
                ( VCons
                    (MkBinding ReadWriteAtomic TyU32)
                    ( VCons
                        (MkBinding ReadWrite TyU32)
                        ( VCons
                            (MkBinding ReadWriteAtomic TyU32)
                            ( VCons
                                (MkBinding ReadWrite TyU32)
                                (VCons (MkBinding ReadOnly TyU32) VNil)
                            )
                        )
                    )
                )
            )
        )

-- 128-byte cache-line-aligned counter indices (stride 32 u32s = 128 bytes)
-- to eliminate L2 false sharing across hot atomic counters.
ctrFreePtr, ctrNextAct, ctrActIn, ctrInters, ctrBookEnd, ctrStepId, ctrTouched, ctrOldFP, ctrLoopMax, ctrActThresh, ctrParity, ctrSoftLim, ctrFreeHead, ctrFreeAvail, ctrFreePop, ctrFreeTail, ctrFreePush, ctrRingCap :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32
ctrFreePtr = ELitU32Hex "0"
ctrNextAct = ELitU32Hex "32"
ctrActIn = ELitU32Hex "64"
ctrInters = ELitU32Hex "96"
ctrBookEnd = ELitU32Hex "128"
ctrStepId = ELitU32Hex "160"
ctrTouched = ELitU32Hex "192"
ctrOldFP = ELitU32Hex "224"
ctrLoopMax = ELitU32Hex "256"
ctrActThresh = ELitU32Hex "288"
ctrParity = ELitU32Hex "320"
ctrSoftLim = ELitU32Hex "352"
ctrFreeHead = ELitU32Hex "384"
ctrFreeAvail = ELitU32Hex "416"
ctrFreePop = ELitU32Hex "448"
ctrFreeTail = ELitU32Hex "480"
ctrFreePush = ELitU32Hex "512"
ctrRingCap = ELitU32Hex "544"

-- Shared idempotent freelist ring commit executed by thread 0 before each step:
-- retires popped slots from the completed step and publishes its dead cells
-- for allocation in the new step.
emitCommitFreeRing ::
    forall {k :: Nat} {ctx :: BufferCtx k}.
    HasBinding ctx ReadWriteAtomic TyU32 ->
    GPUStmt ctx
emitCommitFreeRing hCtrs =
    seqAll
        [ SLetU32 "frAv" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreeAvail)
        , SLetU32 "frPop" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreePop)
        , SLetU32 "frPush" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreePush)
        , SLetU32 "frHd" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreeHead)
        , SLetU32 "frCap" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrRingCap)
        , SLetU32 "frUsed" (ESelectU32 (ELt (EVar "frPop") (EVar "frAv")) (EVar "frPop") (EVar "frAv"))
        , SLetU32 "frRem" (ESub (EVar "frAv") (EVar "frUsed"))
        , SLetU32 "frNewAv0" (EAdd (EVar "frRem") (EVar "frPush"))
        , SLetU32 "frNewAv" (ESelectU32 (ELt (EVar "frNewAv0") (EVar "frCap")) (EVar "frNewAv0") (EVar "frCap"))
        , SLetU32 "frNh0" (EAdd (EVar "frHd") (EVar "frUsed"))
        , SLetU32 "frNewHd" (ESelectU32 (EGe (EVar "frNh0") (EVar "frCap")) (ESub (EVar "frNh0") (EVar "frCap")) (EVar "frNh0"))
        , SLetU32 "frNt0" (EAdd (EVar "frNewHd") (EVar "frNewAv"))
        , SLetU32 "frNewTl" (ESelectU32 (EGe (EVar "frNt0") (EVar "frCap")) (ESub (EVar "frNt0") (EVar "frCap")) (EVar "frNt0"))
        , SAtomicStoreU32 AtomicOnU32 hCtrs ctrFreeHead (EVar "frNewHd")
        , SAtomicStoreU32 AtomicOnU32 hCtrs ctrFreeAvail (EVar "frNewAv")
        , SAtomicStoreU32 AtomicOnU32 hCtrs ctrFreeTail (EVar "frNewTl")
        , SAtomicStoreU32 AtomicOnU32 hCtrs ctrFreePop (ELitU32 nat0)
        , SAtomicStoreU32 AtomicOnU32 hCtrs ctrFreePush (ELitU32 nat0)
        ]

{- | Single-thread device-side superstep counter handoff kernel.

Commits the two-generation cell recycling ring, moves @nextActiveCount@ into
@activeInCount@, resets @nextActiveCount@ and @touchedCount@ to zero, snapshots
@freePtr@ into @oldFreePtr@, adds @nextActiveCount@ into @totalInteractions@
once per superstep, and increments @stepId@ whenever @nextActiveCount > 0@.
-}
inetStepPrepKernel :: KernelSpec N1 N1 INetPrepCtx
inetStepPrepKernel =
    let hCtrs = BHere
     in MkKernel
            { kernelEntry = "inet_step_prep"
            , kernelWorkgroup = wg1
            , kernelWorkgroupNZ = IsNonZero
            , kernelBindings = VCons (MkBinding ReadWriteAtomic TyU32) VNil
            , kernelShared = NoShared
            , kernelBody =
                SIf
                    (EEq EGidX (ELitU32 nat0))
                    ( seqAll
                        [ emitCommitFreeRing hCtrs
                        , SLetU32 "nextA" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrNextAct)
                        , SAtomicStoreU32 AtomicOnU32 hCtrs ctrActIn (EVar "nextA")
                        , SAtomicStoreU32 AtomicOnU32 hCtrs ctrNextAct (ELitU32 nat0)
                        , SAtomicStoreU32 AtomicOnU32 hCtrs ctrTouched (ELitU32 nat0)
                        , SAtomicStoreU32 AtomicOnU32 hCtrs ctrOldFP (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreePtr)
                        , SIf
                            (ENe (EVar "nextA") (ELitU32 nat0))
                            ( seqAll
                                [ SAtomicAddU32 AtomicOnU32 hCtrs ctrStepId (ELitU32 nat1)
                                , SAtomicAddU32 AtomicOnU32 hCtrs ctrInters (EVar "nextA")
                                ]
                            )
                        ]
                    )
            }

epPort :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32 -> Nat -> GPUExpr ctx TyU32
epPort cell Zero = EShl cell nat2
epPort cell slot = EBitOr (EShl cell nat2) (ELitU32 slot)

tagFree, tagRoot, tagEra, tagCon, tagNum, tagSwi, tagRef, tagClo, tagSc1, tagOp1Base, tagOp2Base, tagSc1CBase, tagSc2Base, tagDupBase, tagFwd, epNone, epExt :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32
tagFree = ELitU32 nat0
tagRoot = ELitU32 nat1
tagEra = ELitU32 nat2
tagCon = ELitU32 nat3
tagNum = ELitU32 nat4
tagSwi = ELitU32 nat5
tagRef = ELitU32 nat6
tagClo = ELitU32 nat7
tagSc1 = ELitU32 nat8
tagOp1Base = ELitU32 nat16
tagOp2Base = ELitU32 nat32
tagSc1CBase = ELitU32Hex "48"
tagSc2Base = ELitU32 nat64
tagDupBase = ELitU32Hex "128"
tagFwd = ELitU32Hex "0xFFFFFFFE"
epNone = ELitU32Hex "0xFFFFFFFF"
epExt = ELitU32Hex "0xFFFFFFFE"

-- True when live cell tag `t` stores an auxiliary endpoint in word 2 (`SAux1`).
tagHasAux1 :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32 -> GPUExpr ctx TyBool
tagHasAux1 t =
    EOr
        (EEq t tagCon)
        (EAnd (EGe t tagSwi) (ENe t tagRef))

-- True when live cell tag `t` stores an auxiliary endpoint in word 3 (`SAux2`).
tagHasAux2 :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32 -> GPUExpr ctx TyBool
tagHasAux2 t =
    EOr
        (EOr (EEq t tagCon) (EEq t tagSwi))
        (EOr (EAnd (EGe t tagOp2Base) (ELt t tagSc1CBase)) (EGe t tagSc2Base))

-- Shared Phase 1 rewrite body parameterized over storage buffer handles.
emitINetPhase1Body ::
    forall {k :: Nat} {ctx :: BufferCtx k}.
    HasBinding ctx ReadWrite TyU32 ->
    (GPUExpr ctx TyU32 -> GPUStmt ctx) ->
    HasBinding ctx ReadWriteAtomic TyU32 ->
    HasBinding ctx ReadWrite TyU32 ->
    HasBinding ctx ReadWriteAtomic TyU32 ->
    HasBinding ctx ReadWrite TyU32 ->
    HasBinding ctx ReadOnly TyU32 ->
    GPUStmt ctx
emitINetPhase1Body hCells loadPairUV hCtrs hTouched hSeen hFree hScalar =
    let wrCell p v = SWriteBuf WriteToRW hCells p v
        rdCell p = EReadBuf ReadFromRW hCells p
        rdScalar p = EReadBuf ReadFromRO hScalar p
        wrTag c v = wrCell (epPort c nat0) v
        rdTag c = rdCell (epPort c nat0)

        vU = EVar "u"
        vV = EVar "v"
        vTU = EVar "tU"
        vTV = EVar "tV"
        vU1 = EVar "u1"
        vU2 = EVar "u2"
        vV1 = EVar "v1"
        vV2 = EVar "v2"
        vFHead = EVar "fHead"
        vFAvail = EVar "fAvail"
        vFAvailRaw = EVar "fAvailRaw"
        vFTail = EVar "fTail"
        vRCap = EVar "rCap"

        ringSel vExpr = ESelectU32 (EGe vExpr vRCap) (ESub vExpr vRCap) vExpr

        -- Push 1 dead cell onto the tail of freeRing for reuse in step t + 1.
        emitPushDead1 pfx cExpr =
            let psV = appendStr pfx "_ps"
                piV = appendStr pfx "_pi"
             in SIf
                    (ENe vRCap (ELitU32 nat0))
                    ( seqAll
                        [ SAtomicAddLetU32 psV AtomicOnU32 hCtrs ctrFreePush (ELitU32 nat1)
                        , SIf
                            (ELt (EAdd vFAvailRaw (EVar psV)) vRCap)
                            ( seqAll
                                [ SLetU32 piV (EAdd vFTail (EVar psV))
                                , SWriteBuf WriteToRW hFree (ringSel (EVar piV)) cExpr
                                ]
                            )
                        ]
                    )

        -- Push 2 dead cells onto the tail of freeRing with one atomicAdd.
        emitPushDead2 pfx c1 c2 =
            let psV = appendStr pfx "_ps"
                p0V = appendStr pfx "_p0"
                p1V = appendStr pfx "_p1"
             in SIf
                    (ENe vRCap (ELitU32 nat0))
                    ( seqAll
                        [ SAtomicAddLetU32 psV AtomicOnU32 hCtrs ctrFreePush (ELitU32 nat2)
                        , SIf
                            (ELt (EAdd (EAdd vFAvailRaw (EVar psV)) (ELitU32 nat1)) vRCap)
                            ( seqAll
                                [ SLetU32 p0V (EAdd vFTail (EVar psV))
                                , SLetU32 p1V (EAdd (EVar p0V) (ELitU32 nat1))
                                , SWriteBuf WriteToRW hFree (ringSel (EVar p0V)) c1
                                , SWriteBuf WriteToRW hFree (ringSel (EVar p1V)) c2
                                ]
                            )
                        ]
                    )

        -- Reserve `nExpr` cells from freeRing (falling back to bump freePtr).
        emitAllocN pfx nExpr =
            let popV = appendStr pfx "_pop"
                fstV = appendStr pfx "_fst"
                bmpV = appendStr pfx "_bmp"
                pV = appendStr pfx "_p"
                remV = appendStr pfx "_rem"
                b0V = appendStr pfx "_b0"
                b1V = appendStr pfx "_b1"
                b2V = appendStr pfx "_b2"
             in seqAll
                    [ SVarU32 popV (ELitU32 nat0)
                    , SVarU32 fstV (ELitU32 nat0)
                    , SVarU32 bmpV (ELitU32 nat0)
                    , SIfElse
                        (ENe vFAvail (ELitU32 nat0))
                        ( seqAll
                            [ SAtomicAddLetU32 pV AtomicOnU32 hCtrs ctrFreePop nExpr
                            , SAssignU32 popV (EVar pV)
                            , SIfElse
                                (ELt (EVar pV) vFAvail)
                                ( seqAll
                                    [ SLetU32 remV (ESub vFAvail (EVar pV))
                                    , SIfElse
                                        (EGe (EVar remV) nExpr)
                                        (SAssignU32 fstV nExpr)
                                        ( seqAll
                                            [ SAssignU32 fstV (EVar remV)
                                            , SAtomicAddLetU32 b1V AtomicOnU32 hCtrs ctrFreePtr (ESub nExpr (EVar remV))
                                            , SAssignU32 bmpV (EVar b1V)
                                            ]
                                        )
                                    ]
                                )
                                ( seqAll
                                    [ SAtomicAddLetU32 b2V AtomicOnU32 hCtrs ctrFreePtr nExpr
                                    , SAssignU32 bmpV (EVar b2V)
                                    ]
                                )
                            ]
                        )
                        ( seqAll
                            [ SAtomicAddLetU32 b0V AtomicOnU32 hCtrs ctrFreePtr nExpr
                            , SAssignU32 bmpV (EVar b0V)
                            ]
                        )
                    ]

        -- Materialize the `idxExpr`-th cell ID from reservation `pfx` into `outVar`.
        getAllocCell pfx outVar idxExpr =
            let popV = EVar (appendStr pfx "_pop")
                fstV = EVar (appendStr pfx "_fst")
                bmpV = EVar (appendStr pfx "_bmp")
                riV = appendStr outVar "_ri"
             in SIfElse
                    (ELt idxExpr fstV)
                    ( seqAll
                        [ SLetU32 riV (EAdd vFHead (EAdd popV idxExpr))
                        , SAssignU32 outVar (EReadBuf ReadFromRW hFree (ringSel (EVar riV)))
                        ]
                    )
                    (SAssignU32 outVar (EAdd bmpV (ESub idxExpr fstV)))

        markTouchedCell tag cExpr =
            let prevV = appendStr "prev_" tag
                slotV = appendStr "ts_" tag
             in SIf
                    (EAnd (ENe (EVar "spMode") (ELitU32 nat0)) (EAnd (EGe cExpr (EVar "bookEnd")) (ELt cExpr (EVar "oldFP"))))
                    ( seqAll
                        [ SAtomicExchLetU32 prevV AtomicOnU32 hSeen cExpr (EVar "stepId")
                        , SIf
                            (ENe (EVar prevV) (EVar "stepId"))
                            ( seqAll
                                [ SAtomicAddLetU32 slotV AtomicOnU32 hCtrs ctrTouched (ELitU32 nat1)
                                , SWriteBuf WriteToRW hTouched (EVar slotV) cExpr
                                ]
                            )
                        ]
                    )

        collectTouchedEp tag epExpr =
            let cellV = appendStr "tc_" tag
                prevV = appendStr "pv_" tag
             in SIf
                    (ENe epExpr epNone)
                    ( seqAll
                        [ SLetU32 cellV (EShr epExpr nat2)
                        , SIf
                            ( EAnd
                                (EAnd (EGe (EVar cellV) (EVar "bookEnd")) (ELt (EVar cellV) (EVar "oldFP")))
                                (EAnd (ENe (EVar cellV) vU) (ENe (EVar cellV) vV))
                            )
                            ( seqAll
                                [ SAtomicExchLetU32 prevV AtomicOnU32 hSeen (EVar cellV) (EVar "stepId")
                                , SIf
                                    (ENe (EVar prevV) (EVar "stepId"))
                                    ( seqAll
                                        [ SIfElse
                                            (EEq (EVar "tn") (ELitU32 nat0))
                                            (SAssignU32 "tc0" (EVar cellV))
                                            ( SIfElse
                                                (EEq (EVar "tn") (ELitU32 nat1))
                                                (SAssignU32 "tc1" (EVar cellV))
                                                ( SIfElse
                                                    (EEq (EVar "tn") (ELitU32 nat2))
                                                    (SAssignU32 "tc2" (EVar cellV))
                                                    (SAssignU32 "tc3" (EVar cellV))
                                                )
                                            )
                                        , SAssignU32 "tn" (EAdd (EVar "tn") (ELitU32 nat1))
                                        ]
                                    )
                                ]
                            )
                        ]
                    )

        isOp1Tag t = EAnd (EGe t tagOp1Base) (ELt t tagOp2Base)
        isOp2Tag t = EAnd (EGe t tagOp2Base) (ELt t tagSc1CBase)
        isSc1CTag t = EAnd (EGe t tagSc1CBase) (ELt t tagSc2Base)
        isSc2Tag t = EAnd (EGe t tagSc2Base) (ELt t tagDupBase)
        isUnaryTag t = EOr (EOr (isOp1Tag t) (isSc1CTag t)) (EOr (EEq t tagClo) (EEq t tagSc1))

        -- Helper: ERA cell `eCell` erasing binary cell `bCell` (CON/DUP/OP2/SWI).
        -- Reuses 0-ary `eCell` in-place as `eL`, allocating only 1 cell `eR`.
        emitEraBin eCell bCell =
            seqAll
                [ SLetU32 "eb1" (rdCell (epPort bCell nat2))
                , SLetU32 "eb2" (rdCell (epPort bCell nat3))
                , emitAllocN "eb" (ELitU32 nat1)
                , SVarU32 "eR" (ELitU32 nat0)
                , getAllocCell "eb" "eR" (ELitU32 nat0)
                , wrCell (epPort eCell nat1) (EVar "eb1")
                , wrTag (EVar "eR") tagEra
                , wrCell (epPort (EVar "eR") nat1) (EVar "eb2")
                , wrCell (epPort (EVar "eR") nat2) epNone
                , wrCell (epPort (EVar "eR") nat3) (ELitU32 nat0)
                , wrCell (epPort bCell nat2) (epPort eCell nat1)
                , wrCell (epPort bCell nat3) (epPort (EVar "eR") nat1)
                , wrTag bCell tagFwd
                , markTouchedCell "eb" eCell
                , emitPushDead1 "eb" bCell
                ]

        -- Helper: ERA cell `eCell` erasing any cell `oCell` of tag `oTag`.
        -- Reuses `eCell` in-place on unary targets (0 allocations).
        emitEraAny eCell oCell oTag =
            SIfElse
                (EOr (EEq oTag tagNum) (EEq oTag tagRef))
                (seqAll [wrTag eCell tagFree, wrTag oCell tagFree, emitPushDead2 "e0" eCell oCell])
                ( SIfElse
                    (isUnaryTag oTag)
                    ( seqAll
                        [ SLetU32 "e1p" (rdCell (epPort oCell nat2))
                        , wrCell (epPort eCell nat1) (EVar "e1p")
                        , wrCell (epPort oCell nat2) (epPort eCell nat1)
                        , wrTag oCell tagFwd
                        , markTouchedCell "e1" eCell
                        , emitPushDead1 "e1" oCell
                        ]
                    )
                    (emitEraBin eCell oCell)
                )

        -- Helper: DUP cell `dupC` duplicating 0-ary payload cell `nullC` (NUM or REF).
        -- Reuses `nullC` in-place as `dnL` (tag and payload word 2 are unchanged).
        emitDupNullary dupC nullC =
            seqAll
                [ SLetU32 "dnTag" (rdTag nullC)
                , SLetU32 "dnPay" (rdCell (epPort nullC nat2))
                , SLetU32 "dn1" (rdCell (epPort dupC nat2))
                , SLetU32 "dn2" (rdCell (epPort dupC nat3))
                , emitAllocN "dn" (ELitU32 nat1)
                , SVarU32 "dnR" (ELitU32 nat0)
                , getAllocCell "dn" "dnR" (ELitU32 nat0)
                , wrCell (epPort nullC nat1) (EVar "dn1")
                , wrTag (EVar "dnR") (EVar "dnTag")
                , wrCell (epPort (EVar "dnR") nat1) (EVar "dn2")
                , wrCell (epPort (EVar "dnR") nat2) (EVar "dnPay")
                , wrCell (epPort (EVar "dnR") nat3) (ELitU32 nat0)
                , wrCell (epPort dupC nat2) (epPort nullC nat1)
                , wrCell (epPort dupC nat3) (epPort (EVar "dnR") nat1)
                , wrTag dupC tagFwd
                , markTouchedCell "dn" nullC
                , emitPushDead1 "dn" dupC
                ]

        -- Helper: DUP cell `dupC` duplicating 1-ary OP1 or CLO cell `op1C`.
        emitDupUnary dupC op1C op1Tag =
            let oL = EVar "duL"
                oR = EVar "duR"
                dRes = EVar "duD"
             in seqAll
                    [ SLetU32 "duPay" (rdCell (epPort op1C nat3))
                    , SLetU32 "duDT" (rdTag dupC)
                    , SLetU32 "duD1" (rdCell (epPort dupC nat2))
                    , SLetU32 "duD2" (rdCell (epPort dupC nat3))
                    , SLetU32 "duO1" (rdCell (epPort op1C nat2))
                    , emitAllocN "du" (ELitU32 nat3)
                    , SVarU32 "duL" (ELitU32 nat0)
                    , SVarU32 "duR" (ELitU32 nat0)
                    , SVarU32 "duD" (ELitU32 nat0)
                    , getAllocCell "du" "duL" (ELitU32 nat0)
                    , getAllocCell "du" "duR" (ELitU32 nat1)
                    , getAllocCell "du" "duD" (ELitU32 nat2)
                    , wrTag oL op1Tag
                    , wrTag oR op1Tag
                    , wrTag dRes (EVar "duDT")
                    , wrCell (epPort oL nat1) (EVar "duD1")
                    , wrCell (epPort oL nat2) (epPort dRes nat2)
                    , wrCell (epPort oL nat3) (EVar "duPay")
                    , wrCell (epPort oR nat1) (EVar "duD2")
                    , wrCell (epPort oR nat2) (epPort dRes nat3)
                    , wrCell (epPort oR nat3) (EVar "duPay")
                    , wrCell (epPort dRes nat1) (EVar "duO1")
                    , wrCell (epPort dRes nat2) (epPort oL nat2)
                    , wrCell (epPort dRes nat3) (epPort oR nat2)
                    , wrCell (epPort dupC nat2) (epPort oL nat1)
                    , wrCell (epPort dupC nat3) (epPort oR nat1)
                    , wrCell (epPort op1C nat2) (epPort dRes nat1)
                    , wrTag dupC tagFwd
                    , wrTag op1C tagFwd
                    , emitPushDead2 "du" dupC op1C
                    ]

        -- Helper: Relocate one endpoint word of a template cell during REF unfolding.
        emitRefSlot tpName refC otherC dstVar srcVar slot =
            let tpVar = EVar tpName
                relV = appendStr tpName "_rel"
             in seqAll
                    [ SLetU32 tpName (rdCell (epPort srcVar slot))
                    , SIfElse
                        (EEq tpVar epNone)
                        (wrCell (epPort dstVar slot) epNone)
                        ( SIfElse
                            (EEq tpVar epExt)
                            ( seqAll
                                [ wrCell (epPort dstVar slot) (epPort otherC nat1)
                                , wrCell (epPort refC nat1) (epPort dstVar slot)
                                ]
                            )
                            ( seqAll
                                [ SVarU32 relV (ELitU32 nat0)
                                , getAllocCell "rf" relV (EShr tpVar nat2)
                                , wrCell (epPort dstVar slot) (EBitOr (EShl (EVar relV) nat2) (EBitAnd tpVar (ELitU32 nat3)))
                                ]
                            )
                        )
                    ]

        emitRefUnfold refC otherC =
            let rfBase = EVar "rfBase"
                rfLen = EVar "rfLen"
                rfI = EVar "rfI"
                rfSrc = EVar "rfSrc"
                rfDst = EVar "rfDst"
                rfSt = EVar "rfSt"
             in seqAll
                    [ SLetU32 "rfPl" (rdCell (epPort refC nat2))
                    , SLetU32 "rfBase" (EBitAnd (EVar "rfPl") (ELitU32Hex "0x000FFFFF"))
                    , SLetU32 "rfLen" (EShr (EVar "rfPl") nat20)
                    , emitAllocN "rf" rfLen
                    , SVarU32 "rfI" (ELitU32 nat0)
                    , SWhile
                        (ELt rfI rfLen)
                        ( seqAll
                            [ SLetU32 "rfSrc" (EAdd rfBase rfI)
                            , SVarU32 "rfDst" (ELitU32 nat0)
                            , getAllocCell "rf" "rfDst" rfI
                            , SLetU32 "rfSt" (rdTag rfSrc)
                            , wrTag rfDst rfSt
                            , emitRefSlot "rfTp1" refC otherC rfDst rfSrc nat1
                            , SIfElse
                                (tagHasAux1 rfSt)
                                (emitRefSlot "rfTp2" refC otherC rfDst rfSrc nat2)
                                (wrCell (epPort rfDst nat2) (rdCell (epPort rfSrc nat2)))
                            , SIfElse
                                (tagHasAux2 rfSt)
                                (emitRefSlot "rfTp3" refC otherC rfDst rfSrc nat3)
                                (wrCell (epPort rfDst nat3) (rdCell (epPort rfSrc nat3)))
                            , SAssignU32 "rfI" (EAdd rfI (ELitU32 nat1))
                            ]
                        )
                    , wrTag refC tagFwd
                    , markTouchedCell "rf" otherC
                    , emitPushDead1 "rf" refC
                    ]

        -- Helper: Relocate one endpoint word of a template cell during CLO unfolding.
        emitCloSlot tpName appEnvVar dstVar srcVar slot =
            let tpVar = EVar tpName
                relV = appendStr tpName "_rel"
             in seqAll
                    [ SLetU32 tpName (rdCell (epPort srcVar slot))
                    , SIfElse
                        (EEq tpVar epNone)
                        (wrCell (epPort dstVar slot) epNone)
                        ( SIfElse
                            (EEq tpVar epExt)
                            ( seqAll
                                [ wrCell (epPort dstVar slot) (epPort appEnvVar nat1)
                                , wrCell (epPort appEnvVar nat1) (epPort dstVar slot)
                                ]
                            )
                            ( seqAll
                                [ SVarU32 relV (ELitU32 nat0)
                                , getAllocCell "cl" relV (EShr tpVar nat2)
                                , wrCell (epPort dstVar slot) (EBitOr (EShl (EVar relV) nat2) (EBitAnd tpVar (ELitU32 nat3)))
                                ]
                            )
                        )
                    ]

        emitCloUnfold cloC otherC =
            let clBase = EVar "clBase"
                clLen = EVar "clLen"
                clApp = EVar "clApp"
                clI = EVar "clI"
                clSrc = EVar "clSrc"
                clDst = EVar "clDst"
                clSt = EVar "clSt"
             in seqAll
                    [ SLetU32 "clPl" (rdCell (epPort cloC nat3))
                    , SLetU32 "clEnv" (rdCell (epPort cloC nat2))
                    , SLetU32 "clBase" (EBitAnd (EVar "clPl") (ELitU32Hex "0x000FFFFF"))
                    , SLetU32 "clLen" (EShr (EVar "clPl") nat20)
                    , emitAllocN "cl" (EAdd clLen (ELitU32 nat1))
                    , SVarU32 "clApp" (ELitU32 nat0)
                    , getAllocCell "cl" "clApp" clLen
                    , wrTag clApp tagCon
                    , wrCell (epPort clApp nat1) epNone
                    , wrCell (epPort clApp nat2) (EVar "clEnv")
                    , wrCell (epPort clApp nat3) (epPort otherC nat1)
                    , SVarU32 "clI" (ELitU32 nat0)
                    , SWhile
                        (ELt clI clLen)
                        ( seqAll
                            [ SLetU32 "clSrc" (EAdd clBase clI)
                            , SVarU32 "clDst" (ELitU32 nat0)
                            , getAllocCell "cl" "clDst" clI
                            , SLetU32 "clSt" (rdTag clSrc)
                            , wrTag clDst clSt
                            , emitCloSlot "clTp1" clApp clDst clSrc nat1
                            , SIfElse
                                (tagHasAux1 clSt)
                                (emitCloSlot "clTp2" clApp clDst clSrc nat2)
                                (wrCell (epPort clDst nat2) (rdCell (epPort clSrc nat2)))
                            , SIfElse
                                (tagHasAux2 clSt)
                                (emitCloSlot "clTp3" clApp clDst clSrc nat3)
                                (wrCell (epPort clDst nat3) (rdCell (epPort clSrc nat3)))
                            , SAssignU32 "clI" (EAdd clI (ELitU32 nat1))
                            ]
                        )
                    , wrCell (epPort cloC nat1) (epPort clApp nat3)
                    , wrCell (epPort cloC nat2) (epPort clApp nat2)
                    , wrTag cloC tagFwd
                    , markTouchedCell "cl" otherC
                    , emitPushDead1 "cl" cloC
                    ]

        -- Helper: NUM `numC` currying binary OP2 (32+op -> 16+op) or SC2 (64+fn -> 48+fn)
        -- in-place with zero allocations.
        emitNumOp2 numC op2C op2Tag =
            seqAll
                [ SLetU32 "no2X" (rdCell (epPort numC nat2))
                , SLetU32 "no2Rhs" (rdCell (epPort op2C nat2))
                , SLetU32 "no2Out" (rdCell (epPort op2C nat3))
                , wrTag numC (ESub op2Tag (ELitU32 nat16))
                , wrCell (epPort numC nat1) (EVar "no2Rhs")
                , wrCell (epPort numC nat2) (EVar "no2Out")
                , wrCell (epPort numC nat3) (EVar "no2X")
                , wrCell (epPort op2C nat2) (epPort numC nat1)
                , wrCell (epPort op2C nat3) (epPort numC nat2)
                , wrTag op2C tagFwd
                , markTouchedCell "no2" numC
                , emitPushDead1 "no2" op2C
                ]

        -- Helper: NUM `numC` evaluating a fused register-only scalar supercombinator
        -- (`SC1` or curried `SC1C`) in GPU registers with zero allocations.
        emitNumScalar numC scC descExpr arg0Expr arg1Expr =
            let r0 = EVar "scR0"
                r1 = EVar "scR1"
                r2 = EVar "scR2"
                r3 = EVar "scR3"
                pc = EVar "scPc"
                scEnd = EVar "scEnd"
                ins = EVar "scIns"
                op = EVar "scOp"
                dst = EVar "scDst"
                va = EVar "scVa"
                vb = EVar "scVb"
                vc = EVar "scVc"
                res = EVar "scRes"
                selReg idxE =
                    ESelectU32
                        (EEq idxE (ELitU32 nat0))
                        r0
                        ( ESelectU32
                            (EEq idxE (ELitU32 nat1))
                            r1
                            (ESelectU32 (EEq idxE (ELitU32 nat2)) r2 r3)
                        )
             in seqAll
                    [ SLetU32 "scDesc" descExpr
                    , SVarU32 "scPc" (EBitAnd (EVar "scDesc") (ELitU32Hex "0x000FFFFF"))
                    , SLetU32 "scEnd" (EAdd pc (EShr (EVar "scDesc") nat20))
                    , SLetU32 "scOut" (rdCell (epPort scC nat2))
                    , SVarU32 "scR0" arg0Expr
                    , SVarU32 "scR1" arg1Expr
                    , SVarU32 "scR2" (ELitU32 nat0)
                    , SVarU32 "scR3" (ELitU32 nat0)
                    , SWhile
                        (ELt pc scEnd)
                        ( seqAll
                            [ SLetU32 "scIns" (rdScalar pc)
                            , SAssignU32 "scPc" (EAdd pc (ELitU32 nat1))
                            , SLetU32 "scOp" (EBitAnd ins (ELitU32 nat15))
                            , SLetU32 "scImm" (EBitAnd (EShr ins nat4) (ELitU32 nat1))
                            , SLetU32 "scDst" (EBitAnd (EShr ins nat5) (ELitU32 nat3))
                            , SLetU32 "scA" (EBitAnd (EShr ins nat7) (ELitU32 nat3))
                            , SLetU32 "scB" (EBitAnd (EShr ins nat9) (ELitU32 nat3))
                            , SLetU32 "scVa" (selReg (EVar "scA"))
                            , SVarU32 "scVb" (selReg (EVar "scB"))
                            , SVarU32 "scRes" (ELitU32 nat0)
                            , SIfElse
                                (EEq op (ELitU32 nat12))
                                ( seqAll
                                    [ SAssignU32 "scRes" (rdScalar pc)
                                    , SAssignU32 "scPc" (EAdd pc (ELitU32 nat1))
                                    ]
                                )
                                ( SIfElse
                                    (EEq op (ELitU32 nat13))
                                    ( seqAll
                                        [ SLetU32 "scC" (EBitAnd (EShr ins nat11) (ELitU32 nat3))
                                        , SLetU32 "scVc" (selReg (EVar "scC"))
                                        , SAssignU32 "scRes" (ESelectU32 (ENe vc (ELitU32 nat0)) va vb)
                                        ]
                                    )
                                    ( SIfElse
                                        (EEq op (ELitU32 nat14))
                                        (SAssignU32 "scRes" va)
                                        ( seqAll
                                            [ SIf
                                                (ENe (EVar "scImm") (ELitU32 nat0))
                                                ( seqAll
                                                    [ SAssignU32 "scVb" (rdScalar pc)
                                                    , SAssignU32 "scPc" (EAdd pc (ELitU32 nat1))
                                                    ]
                                                )
                                            , SIfElse
                                                (EEq op (ELitU32 nat0))
                                                (SAssignU32 "scRes" (EAdd va vb))
                                                ( SIfElse
                                                    (EEq op (ELitU32 nat1))
                                                    (SAssignU32 "scRes" (ESub va vb))
                                                    ( SIfElse
                                                        (EEq op (ELitU32 nat2))
                                                        (SAssignU32 "scRes" (EMul va vb))
                                                        ( SIfElse
                                                            (EEq op (ELitU32 nat3))
                                                            (SAssignU32 "scRes" (EBitXor va vb))
                                                            ( SIfElse
                                                                (EEq op (ELitU32 nat4))
                                                                (SAssignU32 "scRes" (EBitAnd va vb))
                                                                ( SIfElse
                                                                    (EEq op (ELitU32 nat5))
                                                                    (SAssignU32 "scRes" (EBitOr va vb))
                                                                    ( SIfElse
                                                                        (EEq op (ELitU32 nat6))
                                                                        (SAssignU32 "scRes" (ESelectU32 (ELt va vb) (ELitU32 nat1) (ELitU32 nat0)))
                                                                        ( SIfElse
                                                                            (EEq op (ELitU32 nat7))
                                                                            (SAssignU32 "scRes" (ESelectU32 (EEq va vb) (ELitU32 nat1) (ELitU32 nat0)))
                                                                            ( SIfElse
                                                                                (EEq op (ELitU32 nat8))
                                                                                (SAssignU32 "scRes" (EShrVar va vb))
                                                                                ( SIfElse
                                                                                    (EEq op (ELitU32 nat9))
                                                                                    (SAssignU32 "scRes" (EShlVar va vb))
                                                                                    ( SIfElse
                                                                                        (EEq op (ELitU32 nat10))
                                                                                        (SAssignU32 "scRes" (ESelectU32 (ELt va vb) va vb))
                                                                                        (SAssignU32 "scRes" (ESelectU32 (ELt va vb) vb va))
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            ]
                                        )
                                    )
                                )
                            , SIfElse
                                (EEq dst (ELitU32 nat0))
                                (SAssignU32 "scR0" res)
                                ( SIfElse
                                    (EEq dst (ELitU32 nat1))
                                    (SAssignU32 "scR1" res)
                                    ( SIfElse
                                        (EEq dst (ELitU32 nat2))
                                        (SAssignU32 "scR2" res)
                                        (SAssignU32 "scR3" res)
                                    )
                                )
                            ]
                        )
                    , wrCell (epPort numC nat1) (EVar "scOut")
                    , wrCell (epPort numC nat2) r0
                    , wrCell (epPort scC nat2) (epPort numC nat1)
                    , wrTag scC tagFwd
                    , markTouchedCell "sc" numC
                    , emitPushDead1 "sc" scC
                    ]

        -- Helper: NUM `numC` evaluating curried OP1 `op1C` into NUM in-place (0 allocations).
        emitNumOp1 numC op1C op1Tag =
            let vx = EVar "opX"
                vy = EVar "opY"
                op = EVar "opCode"
                res = EVar "opRes"
             in seqAll
                    [ SLetU32 "opX" (rdCell (epPort op1C nat3))
                    , SLetU32 "opY" (rdCell (epPort numC nat2))
                    , SLetU32 "opOut" (rdCell (epPort op1C nat2))
                    , SLetU32 "opCode" (ESub op1Tag tagOp1Base)
                    , SVarU32 "opRes" (EAdd vx vy)
                    , SIfElse
                        (EEq op (ELitU32 nat0))
                        SNop
                        ( SIfElse
                            (EEq op (ELitU32 nat1))
                            (SAssignU32 "opRes" (ESub vx vy))
                            ( SIfElse
                                (EEq op (ELitU32 nat2))
                                (SAssignU32 "opRes" (EMul vx vy))
                                ( SIfElse
                                    (EEq op (ELitU32 nat3))
                                    (SAssignU32 "opRes" (EBitXor vx vy))
                                    ( SIfElse
                                        (EEq op (ELitU32 nat4))
                                        (SAssignU32 "opRes" (EBitAnd vx vy))
                                        ( SIfElse
                                            (EEq op (ELitU32 nat5))
                                            (SAssignU32 "opRes" (EBitOr vx vy))
                                            ( SIfElse
                                                (EEq op (ELitU32 nat6))
                                                (SAssignU32 "opRes" (ESelectU32 (ELt vx vy) (ELitU32 nat1) (ELitU32 nat0)))
                                                ( SIfElse
                                                    (EEq op (ELitU32 nat7))
                                                    (SAssignU32 "opRes" (ESelectU32 (EEq vx vy) (ELitU32 nat1) (ELitU32 nat0)))
                                                    ( SIfElse
                                                        (EEq op (ELitU32 nat8))
                                                        (SAssignU32 "opRes" (EShrVar vx vy))
                                                        ( SIfElse
                                                            (EEq op (ELitU32 nat9))
                                                            (SAssignU32 "opRes" (EShlVar vx vy))
                                                            ( SIfElse
                                                                (EEq op (ELitU32 nat10))
                                                                (SAssignU32 "opRes" (ESelectU32 (ELt vx vy) vx vy))
                                                                ( SIfElse
                                                                    (EEq op (ELitU32 nat11))
                                                                    (SAssignU32 "opRes" (ESelectU32 (ELt vx vy) vy vx))
                                                                    ( SIfElse
                                                                        (EEq op (ELitU32 nat12))
                                                                        (SAssignU32 "opRes" (EShrVar vy vx))
                                                                        ( SIfElse
                                                                            (EEq op (ELitU32 nat13))
                                                                            (SAssignU32 "opRes" (EShlVar vy vx))
                                                                            (SAssignU32 "opRes" (ESelectU32 (ELt vy vx) (ELitU32 nat1) (ELitU32 nat0)))
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    , wrCell (epPort numC nat1) (EVar "opOut")
                    , wrCell (epPort numC nat2) res
                    , wrCell (epPort op1C nat2) (epPort numC nat1)
                    , wrTag op1C tagFwd
                    , markTouchedCell "no1" numC
                    , emitPushDead1 "no1" op1C
                    ]

        -- Helper: NUM `numC` driving SWI `swiC` (reuses `numC` in-place to save 1 cell).
        emitNumSwi numC swiC =
            let vk = EVar "swK"
                br = EVar "swBr"
                out = EVar "swOut"
                sel = EVar "swSel"
                er = EVar "swEr"
                app = EVar "swApp"
             in seqAll
                    [ SLetU32 "swK" (rdCell (epPort numC nat2))
                    , SLetU32 "swBr" (rdCell (epPort swiC nat2))
                    , SLetU32 "swOut" (rdCell (epPort swiC nat3))
                    , SIfElse
                        (EEq vk (ELitU32 nat0))
                        ( seqAll
                            [ emitAllocN "sw0" (ELitU32 nat1)
                            , SVarU32 "swEr" (ELitU32 nat0)
                            , getAllocCell "sw0" "swEr" (ELitU32 nat0)
                            , wrTag numC tagCon
                            , wrCell (epPort numC nat1) br
                            , wrCell (epPort numC nat2) out
                            , wrCell (epPort numC nat3) (epPort er nat1)
                            , wrTag er tagEra
                            , wrCell (epPort er nat1) (epPort numC nat3)
                            , wrCell (epPort er nat2) epNone
                            , wrCell (epPort er nat3) (ELitU32 nat0)
                            , wrCell (epPort swiC nat2) (epPort numC nat1)
                            , wrCell (epPort swiC nat3) (epPort numC nat2)
                            , wrTag swiC tagFwd
                            , markTouchedCell "sw0" numC
                            , emitPushDead1 "sw0" swiC
                            ]
                        )
                        ( seqAll
                            [ emitAllocN "sw1" (ELitU32 nat3)
                            , SVarU32 "swSel" (ELitU32 nat0)
                            , SVarU32 "swEr" (ELitU32 nat0)
                            , SVarU32 "swApp" (ELitU32 nat0)
                            , getAllocCell "sw1" "swSel" (ELitU32 nat0)
                            , getAllocCell "sw1" "swEr" (ELitU32 nat1)
                            , getAllocCell "sw1" "swApp" (ELitU32 nat2)
                            , wrTag sel tagCon
                            , wrTag er tagEra
                            , wrTag app tagCon
                            , wrCell (epPort sel nat1) br
                            , wrCell (epPort sel nat2) (epPort er nat1)
                            , wrCell (epPort sel nat3) (epPort app nat1)
                            , wrCell (epPort er nat1) (epPort sel nat2)
                            , wrCell (epPort er nat2) epNone
                            , wrCell (epPort er nat3) (ELitU32 nat0)
                            , wrCell (epPort app nat1) (epPort sel nat3)
                            , wrCell (epPort app nat2) (epPort numC nat1)
                            , wrCell (epPort app nat3) out
                            , wrCell (epPort numC nat1) (epPort app nat2)
                            , wrCell (epPort numC nat2) (ESub vk (ELitU32 nat1))
                            , wrCell (epPort swiC nat2) (epPort sel nat1)
                            , wrCell (epPort swiC nat3) (epPort app nat3)
                            , wrTag swiC tagFwd
                            , markTouchedCell "sw1" numC
                            , emitPushDead1 "sw1" swiC
                            ]
                        )
                    ]

        -- Helper: NUM `numC` interacting with non-ERA, non-REF cell `otherC`
        emitNumInteract numC otherC otherTag =
            SIfElse
                (EGe otherTag tagDupBase)
                (emitDupNullary otherC numC)
                ( SIfElse
                    (EOr (isOp2Tag otherTag) (isSc2Tag otherTag))
                    (emitNumOp2 numC otherC otherTag)
                    ( SIfElse
                        (isOp1Tag otherTag)
                        (emitNumOp1 numC otherC otherTag)
                        ( SIfElse
                            (EOr (EEq otherTag tagSc1) (isSc1CTag otherTag))
                            ( seqAll
                                [ SLetU32 "scNumV" (rdCell (epPort numC nat2))
                                , SLetU32 "scPay" (rdCell (epPort otherC nat3))
                                , SVarU32 "scD" (ELitU32 nat0)
                                , SVarU32 "scA0" (ELitU32 nat0)
                                , SVarU32 "scA1" (ELitU32 nat0)
                                , SIfElse
                                    (EEq otherTag tagSc1)
                                    ( seqAll
                                        [ SAssignU32 "scD" (EVar "scPay")
                                        , SAssignU32 "scA0" (EVar "scNumV")
                                        ]
                                    )
                                    ( seqAll
                                        [ SAssignU32 "scD" (rdScalar (ESub otherTag tagSc1CBase))
                                        , SAssignU32 "scA0" (EVar "scPay")
                                        , SAssignU32 "scA1" (EVar "scNumV")
                                        ]
                                    )
                                , emitNumScalar numC otherC (EVar "scD") (EVar "scA0") (EVar "scA1")
                                ]
                            )
                            ( SIfElse
                                (EEq otherTag tagSwi)
                                (emitNumSwi numC otherC)
                                (seqAll [wrTag numC tagFree, wrTag otherC tagFree, emitPushDead2 "ni" numC otherC])
                            )
                        )
                    )
                )

        -- Helper: Commutation square between binary cells `(u, tU)` and `(v, tV)`
        emitCommute =
            let uL = EVar "uL"
                uR = EVar "uR"
                vL = EVar "vL"
                vR = EVar "vR"
             in seqAll
                    [ emitAllocN "cm" (ELitU32 nat4)
                    , SVarU32 "uL" (ELitU32 nat0)
                    , SVarU32 "uR" (ELitU32 nat0)
                    , SVarU32 "vL" (ELitU32 nat0)
                    , SVarU32 "vR" (ELitU32 nat0)
                    , getAllocCell "cm" "uL" (ELitU32 nat0)
                    , getAllocCell "cm" "uR" (ELitU32 nat1)
                    , getAllocCell "cm" "vL" (ELitU32 nat2)
                    , getAllocCell "cm" "vR" (ELitU32 nat3)
                    , wrTag uL vTV
                    , wrTag uR vTV
                    , wrTag vL vTU
                    , wrTag vR vTU
                    , wrCell (epPort uL nat2) (epPort vL nat2)
                    , wrCell (epPort vL nat2) (epPort uL nat2)
                    , wrCell (epPort uL nat3) (epPort vR nat2)
                    , wrCell (epPort vR nat2) (epPort uL nat3)
                    , wrCell (epPort uR nat2) (epPort vL nat3)
                    , wrCell (epPort vL nat3) (epPort uR nat2)
                    , wrCell (epPort uR nat3) (epPort vR nat3)
                    , wrCell (epPort vR nat3) (epPort uR nat3)
                    , wrCell (epPort uL nat1) vU1
                    , wrCell (epPort uR nat1) vU2
                    , wrCell (epPort vL nat1) vV1
                    , wrCell (epPort vR nat1) vV2
                    , wrCell (epPort vU nat2) (epPort uL nat1)
                    , wrCell (epPort vU nat3) (epPort uR nat1)
                    , wrCell (epPort vV nat2) (epPort vL nat1)
                    , wrCell (epPort vV nat3) (epPort vR nat1)
                    , wrTag vU tagFwd
                    , wrTag vV tagFwd
                    , emitPushDead2 "cm" vU vV
                    ]

        -- Helper: Annihilation (`CON-CON` or same-level `DUP-DUP`)
        emitAnnihilate =
            seqAll
                [ wrCell (epPort vU nat2) vV1
                , wrCell (epPort vV nat2) vU1
                , wrCell (epPort vU nat3) vV2
                , wrCell (epPort vV nat3) vU2
                , wrTag vU tagFwd
                , wrTag vV tagFwd
                , emitPushDead2 "an" vU vV
                ]
     in seqAll
            [ SLetU32 "bookEnd" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrBookEnd)
            , SLetU32 "stepId" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrStepId)
            , SLetU32 "oldFP" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrOldFP)
            , SLetU32 "fHead" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreeHead)
            , SLetU32 "fAvailRaw" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreeAvail)
            , SLetU32 "fTail" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreeTail)
            , SLetU32 "rCap" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrRingCap)
            , SLetU32 "fAvail" (ESelectU32 (EGe (EVar "oldFP") (EShr vRCap nat1)) vFAvailRaw (ELitU32 nat0))
            , SLetU32 "spMode" (ESelectU32 (ELt (EVar "actCnt") (EShr (ESub (EVar "oldFP") (EVar "bookEnd")) nat5)) (ELitU32 nat1) (ELitU32 nat0))
            , SVarU32 "idx1" EGidX
            , SWhile
                (ELt (EVar "idx1") (EVar "actCnt"))
                ( seqAll
                    [ SVarU32 "u" (ELitU32 nat0)
                    , SVarU32 "v" (ELitU32 nat0)
                    , loadPairUV (EVar "idx1")
                    , SLetU32 "tU" (rdTag vU)
                    , SLetU32 "tV" (rdTag vV)
                    , SLetU32 "u1" (rdCell (epPort vU nat2))
                    , SLetU32 "u2" (rdCell (epPort vU nat3))
                    , SLetU32 "v1" (rdCell (epPort vV nat2))
                    , SLetU32 "v2" (rdCell (epPort vV nat3))
                    , SIf
                        (ENe (EVar "spMode") (ELitU32 nat0))
                        ( seqAll
                            [ SVarU32 "tn" (ELitU32 nat0)
                            , SVarU32 "tc0" (ELitU32 nat0)
                            , SVarU32 "tc1" (ELitU32 nat0)
                            , SVarU32 "tc2" (ELitU32 nat0)
                            , SVarU32 "tc3" (ELitU32 nat0)
                            , SIf (tagHasAux1 vTU) (collectTouchedEp "u1" vU1)
                            , SIf (tagHasAux2 vTU) (collectTouchedEp "u2" vU2)
                            , SIf (tagHasAux1 vTV) (collectTouchedEp "v1" vV1)
                            , SIf (tagHasAux2 vTV) (collectTouchedEp "v2" vV2)
                            , SIf
                                (ENe (EVar "tn") (ELitU32 nat0))
                                ( seqAll
                                    [ SAtomicAddLetU32 "tBase" AtomicOnU32 hCtrs ctrTouched (EVar "tn")
                                    , SWriteBuf WriteToRW hTouched (EVar "tBase") (EVar "tc0")
                                    , SIf (EGe (EVar "tn") (ELitU32 nat2)) (SWriteBuf WriteToRW hTouched (EAdd (EVar "tBase") (ELitU32 nat1)) (EVar "tc1"))
                                    , SIf (EGe (EVar "tn") (ELitU32 nat3)) (SWriteBuf WriteToRW hTouched (EAdd (EVar "tBase") (ELitU32 nat2)) (EVar "tc2"))
                                    , SIf (EGe (EVar "tn") (ELitU32 nat4)) (SWriteBuf WriteToRW hTouched (EAdd (EVar "tBase") (ELitU32 nat3)) (EVar "tc3"))
                                    ]
                                )
                            ]
                        )
                    , SIfElse
                        (EEq vTU vTV)
                        ( SIfElse
                            (EOr (EEq vTU tagEra) (EEq vTU tagNum))
                            (seqAll [wrTag vU tagFree, wrTag vV tagFree, emitPushDead2 "en" vU vV])
                            ( SIfElse
                                (EEq vTU tagRef)
                                (emitRefUnfold vU vV)
                                ( SIfElse
                                    (EEq vTU tagClo)
                                    (emitCloUnfold vU vV)
                                    emitAnnihilate
                                )
                            )
                        )
                        ( SIfElse
                            (EEq vTU tagEra)
                            (emitEraAny vU vV vTV)
                            ( SIfElse
                                (EEq vTV tagEra)
                                (emitEraAny vV vU vTU)
                                ( SIfElse
                                    (EEq vTU tagRef)
                                    ( SIfElse
                                        (EGe vTV tagDupBase)
                                        (emitDupNullary vV vU)
                                        (emitRefUnfold vU vV)
                                    )
                                    ( SIfElse
                                        (EEq vTV tagRef)
                                        ( SIfElse
                                            (EGe vTU tagDupBase)
                                            (emitDupNullary vU vV)
                                            (emitRefUnfold vV vU)
                                        )
                                        ( SIfElse
                                            (EEq vTU tagClo)
                                            ( SIfElse
                                                (EGe vTV tagDupBase)
                                                (emitDupUnary vV vU vTU)
                                                (emitCloUnfold vU vV)
                                            )
                                            ( SIfElse
                                                (EEq vTV tagClo)
                                                ( SIfElse
                                                    (EGe vTU tagDupBase)
                                                    (emitDupUnary vU vV vTV)
                                                    (emitCloUnfold vV vU)
                                                )
                                                ( SIfElse
                                                    (EEq vTU tagNum)
                                                    (emitNumInteract vU vV vTV)
                                                    ( SIfElse
                                                        (EEq vTV tagNum)
                                                        (emitNumInteract vV vU vTU)
                                                        ( SIfElse
                                                            (EAnd (isUnaryTag vTU) (EGe vTV tagDupBase))
                                                            (emitDupUnary vV vU vTU)
                                                            ( SIfElse
                                                                (EAnd (isUnaryTag vTV) (EGe vTU tagDupBase))
                                                                (emitDupUnary vU vV vTV)
                                                                emitCommute
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    , SAssignU32 "idx1" (EAdd (EVar "idx1") EGridStrideX)
                    ]
                )
            ]

-- Shared Phase 2 link-discovery body parameterized over storage buffer handles.
emitINetPhase2Body ::
    forall {k :: Nat} {ctx :: BufferCtx k} {mTu :: AccessMode} {mFr :: AccessMode}.
    HasBinding ctx ReadWrite TyU32 ->
    (GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUStmt ctx) ->
    HasBinding ctx ReadWriteAtomic TyU32 ->
    CanRead mTu ->
    HasBinding ctx mTu TyU32 ->
    CanRead mFr ->
    HasBinding ctx mFr TyU32 ->
    GPUStmt ctx
emitINetPhase2Body hCells writeNextAct hCtrs crTu hTouched crFr hFree =
    let rdCell p = EReadBuf ReadFromRW hCells p
        wrCell p v = SWriteBuf WriteToRW hCells p v
        rdTag c = rdCell (epPort c nat0)
        vCid = EVar "cid"
        vRCap2 = EVar "rCap2"

        resolveSlot vName slot =
            let pExpr = epPort vCid slot
                origV = appendStr vName "_0"
             in seqAll
                    [ SLetU32 origV (rdCell pExpr)
                    , SVarU32 vName (EVar origV)
                    , SWhile
                        (EAnd (ENe (EVar vName) epNone) (EEq (rdCell (EBitAnd (EVar vName) (ELitU32Hex "0xFFFFFFFC"))) tagFwd))
                        (SAssignU32 vName (rdCell (EVar vName)))
                    , SIf (ENe (EVar vName) (EVar origV)) (wrCell pExpr (EVar vName))
                    ]
     in seqAll
            [ SLetU32 "curFP2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreePtr)
            , SLetU32 "oldFP2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrOldFP)
            , SLetU32 "bookEnd2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrBookEnd)
            , SLetU32 "fHead2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreeHead)
            , SLetU32 "fAvail2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreeAvail)
            , SLetU32 "fPop2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreePop)
            , SLetU32 "rCap2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrRingCap)
            , SLetU32 "popCnt2" (ESelectU32 (ELt (EVar "fPop2") (EVar "fAvail2")) (EVar "fPop2") (EVar "fAvail2"))
            , SLetU32 "spMode2" (ESelectU32 (ELt (EVar "actCnt") (EShr (ESub (EVar "oldFP2") (EVar "bookEnd2")) nat5)) (ELitU32 nat1) (ELitU32 nat0))
            , SLetU32 "newAlloc" (ESub (EVar "curFP2") (EVar "oldFP2"))
            , SLetU32 "allocTot" (EAdd (EVar "popCnt2") (EVar "newAlloc"))
            , SLetU32 "tCnt" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrTouched)
            , SLetU32
                "totalWork"
                ( ESelectU32
                    (ENe (EVar "spMode2") (ELitU32 nat0))
                    (EAdd (EVar "allocTot") (EVar "tCnt"))
                    (ESub (EVar "curFP2") (EVar "bookEnd2"))
                )
            , SVarU32 "idx2" EGidX
            , SWhile
                (ELt (EVar "idx2") (EVar "totalWork"))
                ( seqAll
                    [ SVarU32 "cid" (ELitU32 nat0)
                    , SIfElse
                        (ENe (EVar "spMode2") (ELitU32 nat0))
                        ( SIfElse
                            (ELt (EVar "idx2") (EVar "popCnt2"))
                            ( seqAll
                                [ SLetU32 "ri2" (EAdd (EVar "fHead2") (EVar "idx2"))
                                , SAssignU32 "cid" (EReadBuf crFr hFree (ESelectU32 (EGe (EVar "ri2") vRCap2) (ESub (EVar "ri2") vRCap2) (EVar "ri2")))
                                ]
                            )
                            ( SIfElse
                                (ELt (EVar "idx2") (EVar "allocTot"))
                                (SAssignU32 "cid" (EAdd (EVar "oldFP2") (ESub (EVar "idx2") (EVar "popCnt2"))))
                                (SAssignU32 "cid" (EReadBuf crTu hTouched (ESub (EVar "idx2") (EVar "allocTot"))))
                            )
                        )
                        (SAssignU32 "cid" (EAdd (EVar "bookEnd2") (EVar "idx2")))
                    , SLetU32 "t" (rdTag vCid)
                    , SIf
                        (EAnd (EGe (EVar "t") tagRoot) (ENe (EVar "t") tagFwd))
                        ( seqAll
                            [ resolveSlot "ep0" nat1
                            , SIf
                                (tagHasAux1 (EVar "t"))
                                ( seqAll
                                    [ resolveSlot "ep1" nat2
                                    , SIf (tagHasAux2 (EVar "t")) (resolveSlot "ep2" nat3)
                                    ]
                                )
                            , SIf
                                (EGe (EVar "t") tagEra)
                                ( SIf
                                    ( EAnd
                                        (ENe (EVar "ep0") epNone)
                                        (EEq (EBitAnd (EVar "ep0") (ELitU32 nat3)) (ELitU32 nat1))
                                    )
                                    ( seqAll
                                        [ SLetU32 "partner" (EShr (EVar "ep0") nat2)
                                        , SLetU32 "pt" (rdTag (EVar "partner"))
                                        , SIf
                                            ( EAnd
                                                (ELt vCid (EVar "partner"))
                                                (EAnd (EGe (EVar "pt") tagEra) (ENe (EVar "pt") tagFwd))
                                            )
                                            ( seqAll
                                                [ SAtomicAddLetU32 "slot" AtomicOnU32 hCtrs ctrNextAct (ELitU32 nat1)
                                                , writeNextAct (EShl (EVar "slot") nat1) vCid
                                                , writeNextAct (EBitOr (EShl (EVar "slot") nat1) (ELitU32 nat1)) (EVar "partner")
                                                ]
                                            )
                                        ]
                                    )
                                )
                            ]
                        )
                    , SAssignU32 "idx2" (EAdd (EVar "idx2") EGridStrideX)
                    ]
                )
            ]

{- | Phase 1 of the lock-free Interaction Calculus superstep: rewrites all active
pairs in parallel via a grid-stride loop over the unified 16-byte cell arena
with in-place forwarding, 0-ary reuse, two-generation freelist recycling, and
fused register-only scalar supercombinator bytecode execution.
-}
inetRewriteKernel :: KernelSpec N64 N7 INetRewriteCtx
inetRewriteKernel =
    let hCells = BHere
        hActIn = BThere BHere
        hCtrs = BThere (BThere BHere)
        hTouched = BThere (BThere (BThere BHere))
        hSeen = BThere (BThere (BThere (BThere BHere)))
        hFree = BThere (BThere (BThere (BThere (BThere BHere))))
        hScalar = BThere (BThere (BThere (BThere (BThere (BThere BHere)))))
        loadUV idxE =
            seqAll
                [ SAssignU32 "u" (EReadBuf ReadFromRO hActIn (EShl idxE nat1))
                , SAssignU32 "v" (EReadBuf ReadFromRO hActIn (EBitOr (EShl idxE nat1) (ELitU32 nat1)))
                ]
     in MkKernel
            { kernelEntry = "inet_rewrite"
            , kernelWorkgroup = wg64
            , kernelWorkgroupNZ = IsNonZero
            , kernelBindings =
                VCons
                    (MkBinding ReadWrite TyU32)
                    ( VCons
                        (MkBinding ReadOnly TyU32)
                        ( VCons
                            (MkBinding ReadWriteAtomic TyU32)
                            ( VCons
                                (MkBinding ReadWrite TyU32)
                                ( VCons
                                    (MkBinding ReadWriteAtomic TyU32)
                                    ( VCons
                                        (MkBinding ReadWrite TyU32)
                                        (VCons (MkBinding ReadOnly TyU32) VNil)
                                    )
                                )
                            )
                        )
                    )
            , kernelShared = NoShared
            , kernelBody =
                seqAll
                    [ SLetU32 "actCnt" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrActIn)
                    , SIf
                        (ENe (EVar "actCnt") (ELitU32 nat0))
                        (emitINetPhase1Body hCells loadUV hCtrs hTouched hSeen hFree hScalar)
                    ]
            }

{- | Phase 2 of the lock-free Interaction Calculus superstep: chases in-place
@FWD@ tombstones using adaptive sparse (recycled U bump-allocated U touched) or
dense traversal and discovers canonical active pairs.
-}
inetLinkDiscoverKernel :: KernelSpec N64 N5 INetLinkCtx
inetLinkDiscoverKernel =
    let hCells = BHere
        hNextAct = BThere BHere
        hCtrs = BThere (BThere BHere)
        hTouched = BThere (BThere (BThere BHere))
        hFree = BThere (BThere (BThere (BThere BHere)))
        wrAct idxE valE = SWriteBuf WriteToRW hNextAct idxE valE
     in MkKernel
            { kernelEntry = "inet_link_discover"
            , kernelWorkgroup = wg64
            , kernelWorkgroupNZ = IsNonZero
            , kernelBindings =
                VCons
                    (MkBinding ReadWrite TyU32)
                    ( VCons
                        (MkBinding ReadWrite TyU32)
                        ( VCons
                            (MkBinding ReadWriteAtomic TyU32)
                            ( VCons
                                (MkBinding ReadOnly TyU32)
                                (VCons (MkBinding ReadOnly TyU32) VNil)
                            )
                        )
                    )
            , kernelShared = NoShared
            , kernelBody =
                seqAll
                    [ SLetU32 "actCnt" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrActIn)
                    , SIf
                        (ENe (EVar "actCnt") (ELitU32 nat0))
                        (emitINetPhase2Body hCells wrAct hCtrs ReadFromRO hTouched ReadFromRO hFree)
                    ]
            }

-- Shared persistent superstep loop generator (8 buffers == WebGPU core minimum):
--   * isCoop = False: 1-workgroup statically uniform 64-step loop using
--     SBarrier (WebGPU WGSL Naga uniformity-safe fast path when actCnt <= thresh).
--   * isCoop = True: full-GPU multi-SM dynamic cooperative loop using
--     SGridBarrier (CUDA cuLaunchCooperativeKernel running to completion in 1 launch).
mkINetLoopKernel :: Bool -> List Char -> KernelSpec N64 N8 INetLoopCtx
mkINetLoopKernel isCoop entryName =
    let hCells = BHere
        hActA = BThere BHere
        hActB = BThere (BThere BHere)
        hCtrs = BThere (BThere (BThere BHere))
        hTouched = BThere (BThere (BThere (BThere BHere)))
        hSeen = BThere (BThere (BThere (BThere (BThere BHere))))
        hFree = BThere (BThere (BThere (BThere (BThere (BThere BHere)))))
        hScalar = BThere (BThere (BThere (BThere (BThere (BThere (BThere BHere))))))
        bar = case isCoop of
            True -> SGridBarrier
            False -> SBarrier
        loadUV idxE =
            SIfElse
                (EEq (EVar "par") (ELitU32 nat0))
                ( seqAll
                    [ SAssignU32 "u" (EReadBuf ReadFromRW hActA (EShl idxE nat1))
                    , SAssignU32 "v" (EReadBuf ReadFromRW hActA (EBitOr (EShl idxE nat1) (ELitU32 nat1)))
                    ]
                )
                ( seqAll
                    [ SAssignU32 "u" (EReadBuf ReadFromRW hActB (EShl idxE nat1))
                    , SAssignU32 "v" (EReadBuf ReadFromRW hActB (EBitOr (EShl idxE nat1) (ELitU32 nat1)))
                    ]
                )
        wrAct idxE valE =
            SIfElse
                (EEq (EVar "par") (ELitU32 nat0))
                (SWriteBuf WriteToRW hActB idxE valE)
                (SWriteBuf WriteToRW hActA idxE valE)
        prepStep =
            SIf
                (EEq EGidX (ELitU32 nat0))
                ( seqAll
                    [ emitCommitFreeRing hCtrs
                    , SLetU32 "remL" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrLoopMax)
                    , SLetU32 "curNext" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrNextAct)
                    , SLetU32 "actTh" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrActThresh)
                    , SLetU32 "curFP0" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreePtr)
                    , SLetU32 "softLim" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrSoftLim)
                    , SIfElse
                        ( EAnd
                            (EAnd (ENe (EVar "remL") (ELitU32 nat0)) (ENe (EVar "curNext") (ELitU32 nat0)))
                            ( EAnd
                                (EOr (ELt (EVar "curNext") (EVar "actTh")) (EEq (EVar "curNext") (EVar "actTh")))
                                (EOr (ELt (EVar "curFP0") (EVar "softLim")) (EEq (EVar "curFP0") (EVar "softLim")))
                            )
                        )
                        ( seqAll
                            [ SAtomicStoreU32 AtomicOnU32 hCtrs ctrLoopMax (ESub (EVar "remL") (ELitU32 nat1))
                            , SAtomicStoreU32 AtomicOnU32 hCtrs ctrActIn (EVar "curNext")
                            , SAtomicStoreU32 AtomicOnU32 hCtrs ctrNextAct (ELitU32 nat0)
                            , SAtomicStoreU32 AtomicOnU32 hCtrs ctrTouched (ELitU32 nat0)
                            , SAtomicStoreU32 AtomicOnU32 hCtrs ctrOldFP (EVar "curFP0")
                            , SAtomicAddU32 AtomicOnU32 hCtrs ctrStepId (ELitU32 nat1)
                            , SAtomicAddU32 AtomicOnU32 hCtrs ctrInters (EVar "curNext")
                            ]
                        )
                        (SAtomicStoreU32 AtomicOnU32 hCtrs ctrActIn (ELitU32 nat0))
                    ]
                )
        phase1 = emitINetPhase1Body hCells loadUV hCtrs hTouched hSeen hFree hScalar
        phase2 = emitINetPhase2Body hCells wrAct hCtrs ReadFromRW hTouched ReadFromRW hFree
        loopBody = case isCoop of
            False ->
                seqAll
                    [ SVarU32 "ls" (ELitU32 nat0)
                    , SWhile
                        (ELt (EVar "ls") (ELitU32Hex "64"))
                        ( seqAll
                            [ prepStep
                            , bar
                            , SLetU32 "actCnt" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrActIn)
                            , SLetU32 "par" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrParity)
                            , SIf (ENe (EVar "actCnt") (ELitU32 nat0)) phase1
                            , bar
                            , SIf (ENe (EVar "actCnt") (ELitU32 nat0)) phase2
                            , bar
                            , SIf
                                (EAnd (EEq EGidX (ELitU32 nat0)) (ENe (EVar "actCnt") (ELitU32 nat0)))
                                (SAtomicStoreU32 AtomicOnU32 hCtrs ctrParity (EBitXor (EVar "par") (ELitU32 nat1)))
                            , SAssignU32 "ls" (EAdd (EVar "ls") (ELitU32 nat1))
                            ]
                        )
                    ]
            True ->
                seqAll
                    [ SVarU32 "keepGoing" (ELitU32 nat1)
                    , SWhile
                        (ENe (EVar "keepGoing") (ELitU32 nat0))
                        ( seqAll
                            [ prepStep
                            , bar
                            , SLetU32 "actCnt" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrActIn)
                            , SIfElse
                                (EEq (EVar "actCnt") (ELitU32 nat0))
                                (SAssignU32 "keepGoing" (ELitU32 nat0))
                                ( seqAll
                                    [ SLetU32 "par" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrParity)
                                    , phase1
                                    , bar
                                    , phase2
                                    , bar
                                    , SIf
                                        (EEq EGidX (ELitU32 nat0))
                                        (SAtomicStoreU32 AtomicOnU32 hCtrs ctrParity (EBitXor (EVar "par") (ELitU32 nat1)))
                                    ]
                                )
                            ]
                        )
                    ]
     in MkKernel
            { kernelEntry = entryName
            , kernelWorkgroup = wg64
            , kernelWorkgroupNZ = IsNonZero
            , kernelBindings =
                VCons
                    (MkBinding ReadWrite TyU32)
                    ( VCons
                        (MkBinding ReadWrite TyU32)
                        ( VCons
                            (MkBinding ReadWrite TyU32)
                            ( VCons
                                (MkBinding ReadWriteAtomic TyU32)
                                ( VCons
                                    (MkBinding ReadWrite TyU32)
                                    ( VCons
                                        (MkBinding ReadWriteAtomic TyU32)
                                        ( VCons
                                            (MkBinding ReadWrite TyU32)
                                            (VCons (MkBinding ReadOnly TyU32) VNil)
                                        )
                                    )
                                )
                            )
                        )
                    )
            , kernelShared = NoShared
            , kernelBody = loopBody
            }

{- | Single-workgroup statically uniform 64-step persistent superstep kernel.

Runs up to 64 supersteps per GPU dispatch using @workgroupBarrier()@ when the
active frontier fits within the configured threshold, eliminating host submit
round-trips on narrow phases in WebGPU WGSL.
-}
inetSmallLoopKernel :: KernelSpec N64 N8 INetLoopCtx
inetSmallLoopKernel = mkINetLoopKernel False "inet_small_loop"

{- | Full-GPU multi-SM cooperative persistent superstep kernel for CUDA.

Executes arbitrary superstep chains to completion inside one
@cuLaunchCooperativeKernel@ dispatch using @cooperative_groups::this_grid().sync()@.
-}
inetCoopLoopKernel :: KernelSpec N64 N8 INetLoopCtx
inetCoopLoopKernel = mkINetLoopKernel True "inet_coop_loop"

-- Gather-roots context (4 buffers):
--   buf_0: cells     (ReadOnly,  u32, stride 4 per cell)
--   buf_1: rootCells (ReadOnly,  u32)
--   buf_2: outTags   (ReadWrite, u32)
--   buf_3: outVals   (ReadWrite, u32)
type INetGatherCtx =
    VCons
        (MkBinding ReadOnly TyU32)
        ( VCons
            (MkBinding ReadOnly TyU32)
            ( VCons
                (MkBinding ReadWrite TyU32)
                (VCons (MkBinding ReadWrite TyU32) VNil)
            )
        )

{- | Compact GPU root-readback kernel: gathers @(tag, payload)@ for each boundary
root cell into dense output arrays so D2H transfer scales with @numRoots@ rather
than total allocated arena cells.
-}
inetGatherRootsKernel :: KernelSpec N64 N4 INetGatherCtx
inetGatherRootsKernel =
    let hCells = BHere
        hRoots = BThere BHere
        hOutTags = BThere (BThere BHere)
        hOutVals = BThere (BThere (BThere BHere))
     in MkKernel
            { kernelEntry = "inet_gather_roots"
            , kernelWorkgroup = wg64
            , kernelWorkgroupNZ = IsNonZero
            , kernelBindings =
                VCons
                    (MkBinding ReadOnly TyU32)
                    ( VCons
                        (MkBinding ReadOnly TyU32)
                        ( VCons
                            (MkBinding ReadWrite TyU32)
                            (VCons (MkBinding ReadWrite TyU32) VNil)
                        )
                    )
            , kernelShared = NoShared
            , kernelBody =
                SGuardLen
                    hRoots
                    ( seqAll
                        [ SLetU32 "rc" (EReadBuf ReadFromRO hRoots EGidX)
                        , SLetU32 "ep0" (EReadBuf ReadFromRO hCells (epPort (EVar "rc") nat1))
                        , SIfElse
                            (EEq (EVar "ep0") epNone)
                            ( seqAll
                                [ SWriteBuf WriteToRW hOutTags EGidX tagFree
                                , SWriteBuf WriteToRW hOutVals EGidX (ELitU32 nat0)
                                ]
                            )
                            ( seqAll
                                [ SLetU32 "res" (EShr (EVar "ep0") nat2)
                                , SWriteBuf WriteToRW hOutTags EGidX (EReadBuf ReadFromRO hCells (epPort (EVar "res") nat0))
                                , SWriteBuf WriteToRW hOutVals EGidX (EReadBuf ReadFromRO hCells (epPort (EVar "res") nat2))
                                ]
                            )
                        ]
                    )
            }

--------------------------------------------------------------------------------
-- Certified DeltaNet Looped Transformer VM Kernel
--------------------------------------------------------------------------------

{- Note [DeltaNet Looped Transformer GPU Kernel]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
`deltaLoopedVMKernel` executes `B` independent hybrid Looped Transformer +
orthogonal-key DeltaNet fast-weight RAM instances in parallel on a GPU using
only 3 storage buffers (well within WebGPU 1.0's 8-buffer minimum):

  * `buf_0` (`params`, ReadOnly u32, length 4):
      `[batchSize, dk, ticks, wTableStride]` where `dk = 9 + m` is the VM
      alphabet and DeltaNet column count (`bosTok = dk - 1`) and
      `wTableStride = dk * dk`.
  * `buf_1` (`weights`, ReadOnly u32, length `3 * wTableStride`):
      The three analytically compiled `dk x dk` 2-ary `TCatMLP2` matrices
      `wRoleTag`, `wSpCheck`, and `wStatusAct` concatenated in row-major order.
  * `buf_2` (`state`, ReadWrite u32, length `(8 + 3 * dk) * B`):
      Structure-of-arrays (SoA) layout `state[row * B + b]` for coalesced
      stride-1 memory transactions across batch instances `b` in `0 .. B - 1`:
        rows `0 .. 7`           = persistent 8-slot register bus `regs[0..7]`
        rows `8 + r * dk + c`   = DeltaNet fast-weight matrix entry `S[r, c]`
                                  for `r in {0, 1, 2}` and `c in 0 .. dk - 1`.

Each tick executes the exact hybrid architecture:
  1. Orthogonal-key DeltaNet matrix-vector retrieval `S e_{curPort}`,
     `S e_{pred(sp)}`, and `S e_{sp}` in one coalesced pass over `c = 0 .. dk-1`.
  2. 8-slot bus assembly (`bosTok`, `curPort`, `w1`, `w2`, `status`, `sp`,
     `pRole`, `topTag`) using exact signed-to-bounded clamping.
  3. 6-layer analytical `LoopedTProgram` controller: 3 causal `PosPrev`
     right-shifts aligning `pRole`, `sp`, and `status` with `topTag` at slot 7,
     followed by 3 `TCatMLP2` lookups in `wRoleTag`, `wSpCheck`, `wStatusAct`.
  4. Register latch (`nextPort`, `nextStatus`, `nextSp`) and exact gated rank-1
     DeltaNet fast-weight update
       `S' = (1 - beta) * S + beta * (S + (v - S k) k^T)`
     in 32-bit two's-complement modular arithmetic (bit-exact with signed
     integers for all bounded VM payloads).
-}

type N3 = Succ N2

-- | Storage buffer context for 'deltaLoopedVMKernel' (3 buffers: params, weights, state).
type DeltaVMCtx =
    VCons
        (MkBinding ReadOnly TyU32)
        ( VCons
            (MkBinding ReadOnly TyU32)
            (VCons (MkBinding ReadWrite TyU32) VNil)
        )

clampFinExpr ::
    forall {k :: Nat} {ctx :: BufferCtx k}.
    GPUExpr ctx TyU32 ->
    GPUExpr ctx TyU32 ->
    GPUExpr ctx TyU32 ->
    GPUExpr ctx TyU32
clampFinExpr x dk bos =
    ESelectU32
        (EGe x (ELitU32Hex "0x80000000"))
        (ELitU32 nat0)
        (ESelectU32 (EGe x dk) bos x)

clampTagExpr ::
    forall {k :: Nat} {ctx :: BufferCtx k}.
    GPUExpr ctx TyU32 ->
    GPUExpr ctx TyU32
clampTagExpr x =
    ESelectU32
        (EGe x (ELitU32Hex "0x80000000"))
        (ELitU32 nat0)
        (ESelectU32 (EGe x (ELitU32 nat4)) (ELitU32 nat4) x)

roleToTagExpr ::
    forall {k :: Nat} {ctx :: BufferCtx k}.
    GPUExpr ctx TyU32 ->
    GPUExpr ctx TyU32
roleToTagExpr r =
    ESelectU32
        (EEq r (ELitU32 nat3))
        (ELitU32 nat1)
        ( ESelectU32
            (EEq r (ELitU32 nat4))
            (ELitU32 nat2)
            ( ESelectU32
                (EEq r (ELitU32 nat6))
                (ELitU32 nat3)
                (ESelectU32 (EEq r (ELitU32 nat7)) (ELitU32 nat4) (ELitU32 nat0))
            )
        )

{- | Portable batch compute kernel executing @B@ independent certified
@DeltaLoopedTP@ instances (6-layer @LoopedTProgram@ controller + gated rank-1
@DeltaNetMem@ fast-weight RAM) in parallel on GPU.
-}
deltaLoopedVMKernel :: KernelSpec N64 N3 DeltaVMCtx
deltaLoopedVMKernel =
    let hParams = BHere
        hWeights = BThere BHere
        hState = BThere (BThere BHere)
        eBatch = EVar "batch"
        eDk = EVar "dk"
        eTicks = EVar "ticks"
        eWStride = EVar "wStride"
        eW2Off = EVar "w2Off"
        eBos = EVar "bosTok"
        eCur = EVar "curPort"
        eSt = EVar "status"
        eSp = EVar "sp"
        eSpPrev = EVar "spPrev"
        eR0Base = EVar "r0Base"
        eR1Base = EVar "r1Base"
        eR2Base = EVar "r2Base"
        eAct = EVar "act"
        ePRole = EVar "pRole"
        eTopTag = EVar "topTag"
        eW1 = EVar "w1"
        eW2 = EVar "w2"
        eBeta = EVar "beta"
        eOneMinusBeta = EVar "oneMinusBeta"
        eD0 = EVar "d0"
        eD1 = EVar "d1"
        eD2 = EVar "d2"
        eTick = EVar "tick"
        eCol = EVar "col"
        eUCol = EVar "ucol"
     in MkKernel
            { kernelEntry = "delta_looped_vm"
            , kernelWorkgroup = wg64
            , kernelWorkgroupNZ = IsNonZero
            , kernelBindings =
                VCons
                    (MkBinding ReadOnly TyU32)
                    ( VCons
                        (MkBinding ReadOnly TyU32)
                        (VCons (MkBinding ReadWrite TyU32) VNil)
                    )
            , kernelShared = NoShared
            , kernelBody =
                seqAll
                    [ SLetU32 "batch" (EReadBuf ReadFromRO hParams (ELitU32 nat0))
                    , SIf
                        (ELt EGidX eBatch)
                        ( seqAll
                            [ SLetU32 "dk" (EReadBuf ReadFromRO hParams (ELitU32 nat1))
                            , SLetU32 "ticks" (EReadBuf ReadFromRO hParams (ELitU32 nat2))
                            , SLetU32 "wStride" (EReadBuf ReadFromRO hParams (ELitU32 nat3))
                            , SLetU32 "w2Off" (EAdd eWStride eWStride)
                            , SLetU32 "bosTok" (ESub eDk (ELitU32 nat1))
                            , SLetU32 "dkBatch" (EMul eDk eBatch)
                            , SLetU32 "r0Base" (EAdd (EMul (ELitU32 nat8) eBatch) EGidX)
                            , SLetU32 "r1Base" (EAdd eR0Base (EVar "dkBatch"))
                            , SLetU32 "r2Base" (EAdd eR1Base (EVar "dkBatch"))
                            , SVarU32 "curPort" (EReadBuf ReadFromRW hState (EAdd eBatch EGidX))
                            , SVarU32 "status" (EReadBuf ReadFromRW hState (EAdd (EMul (ELitU32 nat4) eBatch) EGidX))
                            , SVarU32 "sp" (EReadBuf ReadFromRW hState (EAdd (EMul (ELitU32 nat5) eBatch) EGidX))
                            , SVarU32 "tick" (ELitU32 nat0)
                            , SWhile
                                (ELt eTick eTicks)
                                ( seqAll
                                    [ SLetU32 "spPrev" (ESelectU32 (ELt (ELitU32 nat0) eSp) (ESub eSp (ELitU32 nat1)) (ELitU32 nat0))
                                    , -- 1. Exact orthogonal-key DeltaNet reads: S * e_{curPort}, S * e_{spPrev}, S * e_{sp}
                                      SVarU32 "cell0" (ELitU32 nat0)
                                    , SVarU32 "cell1" (ELitU32 nat0)
                                    , SVarU32 "cell2" (ELitU32 nat0)
                                    , SVarU32 "stk0" (ELitU32 nat0)
                                    , SVarU32 "old0" (ELitU32 nat0)
                                    , SVarU32 "old1" (ELitU32 nat0)
                                    , SVarU32 "old2" (ELitU32 nat0)
                                    , SVarU32 "col" (ELitU32 nat0)
                                    , SVarU32 "idx0" eR0Base
                                    , SVarU32 "idx1" eR1Base
                                    , SVarU32 "idx2" eR2Base
                                    , SWhile
                                        (ELt eCol eDk)
                                        ( seqAll
                                            [ SLetU32 "s0" (EReadBuf ReadFromRW hState (EVar "idx0"))
                                            , SLetU32 "s1" (EReadBuf ReadFromRW hState (EVar "idx1"))
                                            , SLetU32 "s2" (EReadBuf ReadFromRW hState (EVar "idx2"))
                                            , SLetU32 "kc" (ESelectU32 (EEq eCol eCur) (ELitU32 nat1) (ELitU32 nat0))
                                            , SLetU32 "ks" (ESelectU32 (EEq eCol eSpPrev) (ELitU32 nat1) (ELitU32 nat0))
                                            , SLetU32 "kw" (ESelectU32 (EEq eCol eSp) (ELitU32 nat1) (ELitU32 nat0))
                                            , SAssignU32 "cell0" (EAdd (EVar "cell0") (EMul (EVar "s0") (EVar "kc")))
                                            , SAssignU32 "cell1" (EAdd (EVar "cell1") (EMul (EVar "s1") (EVar "kc")))
                                            , SAssignU32 "cell2" (EAdd (EVar "cell2") (EMul (EVar "s2") (EVar "kc")))
                                            , SAssignU32 "stk0" (EAdd (EVar "stk0") (EMul (EVar "s0") (EVar "ks")))
                                            , SAssignU32 "old0" (EAdd (EVar "old0") (EMul (EVar "s0") (EVar "kw")))
                                            , SAssignU32 "old1" (EAdd (EVar "old1") (EMul (EVar "s1") (EVar "kw")))
                                            , SAssignU32 "old2" (EAdd (EVar "old2") (EMul (EVar "s2") (EVar "kw")))
                                            , SAssignU32 "idx0" (EAdd (EVar "idx0") eBatch)
                                            , SAssignU32 "idx1" (EAdd (EVar "idx1") eBatch)
                                            , SAssignU32 "idx2" (EAdd (EVar "idx2") eBatch)
                                            , SAssignU32 "col" (EAdd eCol (ELitU32 nat1))
                                            ]
                                        )
                                    , -- 2. Assemble 8-slot injected register bus (goiInjectReadsWith)
                                      SLetU32 "w1" (clampFinExpr (EVar "cell1") eDk eBos)
                                    , SLetU32 "w2" (clampFinExpr (EVar "cell2") eDk eBos)
                                    , SLetU32 "pRole" (clampFinExpr (EVar "cell0") eDk eBos)
                                    , SLetU32 "topTag" (clampTagExpr (EVar "stk0"))
                                    , -- 3. 6-layer analytical LoopedTProgram controller:
                                      --    L1..L3: three causal PosPrev right-shifts aligning pRole, sp, status at slot 7
                                      SLetU32 "sh1_5" eSt
                                    , SLetU32 "sh1_6" eSp
                                    , SLetU32 "sh1_7" ePRole
                                    , SLetU32 "sh2_6" (EVar "sh1_5")
                                    , SLetU32 "sh2_7" (EVar "sh1_6")
                                    , SLetU32 "sh3_7" (EVar "sh2_6")
                                    , --    L4..L6: three compiled TCatMLP2 lookup matrices (wRoleTag, wSpCheck, wStatusAct)
                                      SLetU32 "km" (EReadBuf ReadFromRO hWeights (EAdd (EMul (EVar "sh1_7") eDk) eTopTag))
                                    , SLetU32 "rawAct" (EReadBuf ReadFromRO hWeights (EAdd eWStride (EAdd (EMul (EVar "km") eDk) (EVar "sh2_7"))))
                                    , SLetU32 "act" (EReadBuf ReadFromRO hWeights (EAdd eW2Off (EAdd (EMul (EVar "sh3_7") eDk) (EVar "rawAct"))))
                                    , -- 4. Register latch (goiLatchRegs)
                                      SLetU32
                                        "nextPort"
                                        ( ESelectU32
                                            (EOr (EEq eAct (ELitU32 nat3)) (EEq eAct (ELitU32 nat4)))
                                            eW1
                                            (ESelectU32 (EEq eAct (ELitU32 nat5)) eW2 eCur)
                                        )
                                    , SLetU32
                                        "nextStatus"
                                        ( ESelectU32
                                            (EEq eAct (ELitU32 nat1))
                                            (ELitU32 nat1)
                                            ( ESelectU32
                                                (EEq eAct (ELitU32 nat2))
                                                (ELitU32 nat2)
                                                (ESelectU32 (EAnd (EGe eAct (ELitU32 nat3)) (ELt eAct (ELitU32 nat6))) (ELitU32 nat0) eSt)
                                            )
                                        )
                                    , SLetU32 "spSucc" (ESelectU32 (ELt (EAdd eSp (ELitU32 nat1)) eDk) (EAdd eSp (ELitU32 nat1)) eBos)
                                    , SLetU32
                                        "nextSp"
                                        ( ESelectU32
                                            (EEq eAct (ELitU32 nat3))
                                            (EVar "spSucc")
                                            (ESelectU32 (EOr (EEq eAct (ELitU32 nat4)) (EEq eAct (ELitU32 nat5))) eSpPrev eSp)
                                        )
                                    , -- 5. Exact gated rank-1 DeltaNet update: S' = (1 - beta) * S + beta * (S + (v - S k) k^T)
                                      SLetU32 "beta" (ESelectU32 (EEq eAct (ELitU32 nat3)) (ELitU32 nat1) (ELitU32 nat0))
                                    , SLetU32 "oneMinusBeta" (ESub (ELitU32 nat1) eBeta)
                                    , SLetU32 "wTag" (roleToTagExpr ePRole)
                                    , SLetU32 "d0" (ESub (EVar "wTag") (EVar "old0"))
                                    , SLetU32 "d1" (ESub (ELitU32 nat0) (EVar "old1"))
                                    , SLetU32 "d2" (ESub (ELitU32 nat0) (EVar "old2"))
                                    , SVarU32 "ucol" (ELitU32 nat0)
                                    , SVarU32 "ui0" eR0Base
                                    , SVarU32 "ui1" eR1Base
                                    , SVarU32 "ui2" eR2Base
                                    , SWhile
                                        (ELt eUCol eDk)
                                        ( seqAll
                                            [ SLetU32 "kw" (ESelectU32 (EEq eUCol eSp) (ELitU32 nat1) (ELitU32 nat0))
                                            , SLetU32 "m0" (EReadBuf ReadFromRW hState (EVar "ui0"))
                                            , SLetU32 "m1" (EReadBuf ReadFromRW hState (EVar "ui1"))
                                            , SLetU32 "m2" (EReadBuf ReadFromRW hState (EVar "ui2"))
                                            , SWriteBuf
                                                WriteToRW
                                                hState
                                                (EVar "ui0")
                                                (EAdd (EMul eOneMinusBeta (EVar "m0")) (EMul eBeta (EAdd (EVar "m0") (EMul eD0 (EVar "kw")))))
                                            , SWriteBuf
                                                WriteToRW
                                                hState
                                                (EVar "ui1")
                                                (EAdd (EMul eOneMinusBeta (EVar "m1")) (EMul eBeta (EAdd (EVar "m1") (EMul eD1 (EVar "kw")))))
                                            , SWriteBuf
                                                WriteToRW
                                                hState
                                                (EVar "ui2")
                                                (EAdd (EMul eOneMinusBeta (EVar "m2")) (EMul eBeta (EAdd (EVar "m2") (EMul eD2 (EVar "kw")))))
                                            , SAssignU32 "ui0" (EAdd (EVar "ui0") eBatch)
                                            , SAssignU32 "ui1" (EAdd (EVar "ui1") eBatch)
                                            , SAssignU32 "ui2" (EAdd (EVar "ui2") eBatch)
                                            , SAssignU32 "ucol" (EAdd eUCol (ELitU32 nat1))
                                            ]
                                        )
                                    , SAssignU32 "curPort" (EVar "nextPort")
                                    , SAssignU32 "status" (EVar "nextStatus")
                                    , SAssignU32 "sp" (EVar "nextSp")
                                    , SAssignU32 "tick" (EAdd eTick (ELitU32 nat1))
                                    ]
                                )
                            , -- Commit final persistent 8-slot register bus
                              SWriteBuf WriteToRW hState EGidX eBos
                            , SWriteBuf WriteToRW hState (EAdd eBatch EGidX) eCur
                            , SWriteBuf WriteToRW hState (EAdd (EMul (ELitU32 nat2) eBatch) EGidX) (ELitU32 nat0)
                            , SWriteBuf WriteToRW hState (EAdd (EMul (ELitU32 nat3) eBatch) EGidX) (ELitU32 nat0)
                            , SWriteBuf WriteToRW hState (EAdd (EMul (ELitU32 nat4) eBatch) EGidX) eSt
                            , SWriteBuf WriteToRW hState (EAdd (EMul (ELitU32 nat5) eBatch) EGidX) eSp
                            , SWriteBuf WriteToRW hState (EAdd (EMul (ELitU32 nat6) eBatch) EGidX) (ELitU32 nat0)
                            , SWriteBuf WriteToRW hState (EAdd (EMul (ELitU32 nat7) eBatch) EGidX) (ELitU32 nat0)
                            ]
                        )
                    ]
            }
