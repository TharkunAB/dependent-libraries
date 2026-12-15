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

  * Tag encoding (`buf_0` = `tags[cellId]`):
      0 = FREE, 1 = ROOT (boundary port), 2 = ERA, 3 = CON,
      4 = NUM (u32 payload in slot 3), 5 = OP2 (opcode in slot 3),
      6 = SWI (zero/nonzero branch switch), 7 = REF ((len << 20) | base in slot 3),
      8 = CLO (lazy 1-ary closure: slot 1 = captured env, slot 3 = template ref),
      16 + op = OP1(op) (curried lhs in slot 3; op in 0..11),
      32 + level = DUP(level), 0xFFFFFFFE = FWD (forwarding tombstone).
  * Endpoint and payload encoding (`buf_1` = `ports[cellId * 4 + slot]`):
      slot 0 = SPrin, slot 1 = SAux1, slot 2 = SAux2, slot 3 = payload u32.
      Endpoints: 0xFFFFFFFF = NONE, 0xFFFFFFFE = EXT (template root placeholder),
      otherwise `(cellId << 2) | slot`.
  * Counters (`buf_4`, atomic u32, 8 entries):
      [0] = freePtr (next fresh cell >= bookEnd),
      [1] = nextActiveCount (output of Phase 2, consumed by next prep),
      [2] = activeInCount (input to Phase 1 and Phase 2),
      [3] = totalInteractions (cumulative across supersteps),
      [4] = bookEnd (immutable template book prefix `[0 .. bookEnd)`),
      [5] = stepId (monotonically incremented by prep iff `nextActiveCount > 0`),
      [6] = touchedCount (live pre-existing cells adjacent to Phase 1 rewrites),
      [7] = oldFreePtr (snapshot of `freePtr` saved by prep before Phase 1).

`inetStepPrepKernel` runs on 1 thread to advance counters on-device so the host
can batch multiple supersteps per synchronization; converged steps exit in one
check (`activeInCount == 0`). Phase 1 decodes active pairs via a grid-stride
loop, records forwarding tombstones in `fwd`, and deduplicates external neighbor
cells (`bookEnd <= c < oldFreePtr`) into `touched` (`buf_5`) via
`atomicExchange(&seenStep[c], stepId) != stepId` (`buf_6`). Phase 2 visits only
newly allocated cells `[oldFreePtr .. freePtr)` and `touched[0 .. touchedCount)`,
achieving O(|active|) work per superstep with zero dead-cell rescanning.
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

nat0, nat1, nat2, nat3, nat4, nat5, nat6, nat7, nat8, nat9, nat10, nat16, nat20, nat32 :: Nat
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
nat16 = plus nat8 nat8
nat20 = plus nat16 nat4
nat32 = plus nat16 nat16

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
--   buf_0: counters (ReadWriteAtomic, u32, 8 entries)
type INetPrepCtx = VCons (MkBinding ReadWriteAtomic TyU32) VNil

-- Phase 1 context (7 buffers <= 8 WebGPU core limit):
--   buf_0: tags     (ReadWrite, u32)
--   buf_1: ports    (ReadWrite, u32, stride 4 per cell)
--   buf_2: fwd      (ReadWrite, u32, stride 4 per cell)
--   buf_3: activeIn (ReadOnly,  u32, pairs [u0, v0, u1, v1, ...])
--   buf_4: counters (ReadWriteAtomic, u32, 8 entries)
--   buf_5: touched  (ReadWrite, u32, deduplicated neighbor cell IDs)
--   buf_6: seenStep (ReadWriteAtomic, u32, per-cell monotonic stepId stamp)
type INetRewriteCtx =
    VCons
        (MkBinding ReadWrite TyU32)
        ( VCons
            (MkBinding ReadWrite TyU32)
            ( VCons
                (MkBinding ReadWrite TyU32)
                ( VCons
                    (MkBinding ReadOnly TyU32)
                    ( VCons
                        (MkBinding ReadWriteAtomic TyU32)
                        ( VCons
                            (MkBinding ReadWrite TyU32)
                            (VCons (MkBinding ReadWriteAtomic TyU32) VNil)
                        )
                    )
                )
            )
        )

-- Phase 2 context (6 buffers <= 8 WebGPU core limit):
--   buf_0: tags       (ReadOnly,  u32)
--   buf_1: ports      (ReadWrite, u32, stride 4 per cell)
--   buf_2: fwd        (ReadOnly,  u32, stride 4 per cell)
--   buf_3: nextActive (ReadWrite, u32, pairs [u0, v0, ...])
--   buf_4: counters   (ReadWriteAtomic, u32, 8 entries)
--   buf_5: touched    (ReadOnly,  u32, deduplicated neighbor cell IDs)
type INetLinkCtx =
    VCons
        (MkBinding ReadOnly TyU32)
        ( VCons
            (MkBinding ReadWrite TyU32)
            ( VCons
                (MkBinding ReadOnly TyU32)
                ( VCons
                    (MkBinding ReadWrite TyU32)
                    ( VCons
                        (MkBinding ReadWriteAtomic TyU32)
                        (VCons (MkBinding ReadOnly TyU32) VNil)
                    )
                )
            )
        )

-- Persistent superstep loop context (8 buffers <= 8 WebGPU core minimum):
--   buf_0: tags     (ReadWrite, u32)
--   buf_1: ports    (ReadWrite, u32, stride 4 per cell)
--   buf_2: fwd      (ReadWrite, u32, stride 4 per cell)
--   buf_3: actA     (ReadWrite, u32, ping-pong active pairs buffer A)
--   buf_4: actB     (ReadWrite, u32, ping-pong active pairs buffer B)
--   buf_5: counters (ReadWriteAtomic, u32, 384 entries = 12 cache-line-aligned counters)
--   buf_6: touched  (ReadWrite, u32, deduplicated neighbor cell IDs)
--   buf_7: seenStep (ReadWriteAtomic, u32, per-cell monotonic stepId stamp)
type INetLoopCtx =
    VCons
        (MkBinding ReadWrite TyU32)
        ( VCons
            (MkBinding ReadWrite TyU32)
            ( VCons
                (MkBinding ReadWrite TyU32)
                ( VCons
                    (MkBinding ReadWrite TyU32)
                    ( VCons
                        (MkBinding ReadWrite TyU32)
                        ( VCons
                            (MkBinding ReadWriteAtomic TyU32)
                            ( VCons
                                (MkBinding ReadWrite TyU32)
                                (VCons (MkBinding ReadWriteAtomic TyU32) VNil)
                            )
                        )
                    )
                )
            )
        )

-- 128-byte cache-line-aligned counter indices (stride 32 u32s = 128 bytes)
-- to eliminate L2 false sharing across hot atomic counters.
ctrFreePtr, ctrNextAct, ctrActIn, ctrInters, ctrBookEnd, ctrStepId, ctrTouched, ctrOldFP, ctrLoopMax, ctrActThresh, ctrParity, ctrSoftLim :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32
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

{- | Single-thread device-side superstep counter handoff kernel.

Moves @nextActiveCount@ into @activeInCount@, resets @nextActiveCount@ and
@touchedCount@ to zero, snapshots @freePtr@ into @oldFreePtr@, adds
@nextActiveCount@ into @totalInteractions@ once per superstep, and increments
@stepId@ whenever @nextActiveCount > 0@.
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
                        [ SLetU32 "nextA" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrNextAct)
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

tagFree, tagRoot, tagEra, tagCon, tagNum, tagOp2, tagSwi, tagRef, tagClo, tagOp1Base, tagDupBase, tagFwd, epNone, epExt :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32
tagFree = ELitU32 nat0
tagRoot = ELitU32 nat1
tagEra = ELitU32 nat2
tagCon = ELitU32 nat3
tagNum = ELitU32 nat4
tagOp2 = ELitU32 nat5
tagSwi = ELitU32 nat6
tagRef = ELitU32 nat7
tagClo = ELitU32 nat8
tagOp1Base = ELitU32 nat16
tagDupBase = ELitU32 nat32
tagFwd = ELitU32Hex "0xFFFFFFFE"
epNone = ELitU32Hex "0xFFFFFFFF"
epExt = ELitU32Hex "0xFFFFFFFE"

-- Shared Phase 1 rewrite body parameterized over storage buffer handles so
-- standalone multi-workgroup and persistent-loop kernels share one total source
-- of truth for every Interaction Calculus rewrite rule.
emitINetPhase1Body ::
    forall {k :: Nat} {ctx :: BufferCtx k}.
    HasBinding ctx ReadWrite TyU32 ->
    HasBinding ctx ReadWrite TyU32 ->
    HasBinding ctx ReadWrite TyU32 ->
    (GPUExpr ctx TyU32 -> GPUStmt ctx) ->
    HasBinding ctx ReadWriteAtomic TyU32 ->
    HasBinding ctx ReadWrite TyU32 ->
    HasBinding ctx ReadWriteAtomic TyU32 ->
    GPUStmt ctx
emitINetPhase1Body hTags hPorts hFwd loadPairUV hCtrs hTouched hSeen =
    let wrTag c v = SWriteBuf WriteToRW hTags c v
        rdTag c = EReadBuf ReadFromRW hTags c
        wrPort p v = SWriteBuf WriteToRW hPorts p v
        rdPort p = EReadBuf ReadFromRW hPorts p
        wrFwd p v = SWriteBuf WriteToRW hFwd p v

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

        vU = EVar "u"
        vV = EVar "v"
        vTU = EVar "tU"
        vTV = EVar "tV"
        vU1 = EVar "u1"
        vU2 = EVar "u2"
        vV1 = EVar "v1"
        vV2 = EVar "v2"

        isOp1Tag t = EAnd (EGe t tagOp1Base) (ELt t tagDupBase)
        isUnaryTag t = EOr (isOp1Tag t) (EEq t tagClo)

        -- Helper: ERA cell `eCell` erasing binary cell `bCell` (CON/DUP/OP2/SWI)
        emitEraBin eCell bCell =
            seqAll
                [ SAtomicAddLetU32 "eb" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat2)
                , SLetU32 "eL" (EVar "eb")
                , SLetU32 "eR" (EAdd (EVar "eb") (ELitU32 nat1))
                , wrTag (EVar "eL") tagEra
                , wrTag (EVar "eR") tagEra
                , wrPort (epPort (EVar "eL") nat0) (rdPort (epPort bCell nat1))
                , wrPort (epPort (EVar "eL") nat1) epNone
                , wrPort (epPort (EVar "eL") nat2) epNone
                , wrPort (epPort (EVar "eL") nat3) (ELitU32 nat0)
                , wrPort (epPort (EVar "eR") nat0) (rdPort (epPort bCell nat2))
                , wrPort (epPort (EVar "eR") nat1) epNone
                , wrPort (epPort (EVar "eR") nat2) epNone
                , wrPort (epPort (EVar "eR") nat3) (ELitU32 nat0)
                , wrFwd (epPort bCell nat1) (epPort (EVar "eL") nat0)
                , wrFwd (epPort bCell nat2) (epPort (EVar "eR") nat0)
                , wrTag eCell tagFree
                , wrTag bCell tagFwd
                ]

        -- Helper: ERA cell `eCell` erasing any cell `oCell` of tag `oTag`
        emitEraAny eCell oCell oTag =
            SIfElse
                (EOr (EEq oTag tagNum) (EEq oTag tagRef))
                (seqAll [wrTag eCell tagFree, wrTag oCell tagFree])
                ( SIfElse
                    (isUnaryTag oTag)
                    ( seqAll
                        [ SAtomicAddLetU32 "e1" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat1)
                        , wrTag (EVar "e1") tagEra
                        , wrPort (epPort (EVar "e1") nat0) (rdPort (epPort oCell nat1))
                        , wrPort (epPort (EVar "e1") nat1) epNone
                        , wrPort (epPort (EVar "e1") nat2) epNone
                        , wrPort (epPort (EVar "e1") nat3) (ELitU32 nat0)
                        , wrFwd (epPort oCell nat1) (epPort (EVar "e1") nat0)
                        , wrTag eCell tagFree
                        , wrTag oCell tagFwd
                        ]
                    )
                    (emitEraBin eCell oCell)
                )

        -- Helper: DUP cell `dupC` duplicating 0-ary payload cell `nullC` (NUM or REF)
        emitDupNullary dupC nullC =
            seqAll
                [ SLetU32 "dnTag" (rdTag nullC)
                , SLetU32 "dnPay" (rdPort (epPort nullC nat3))
                , SAtomicAddLetU32 "dnb" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat2)
                , SLetU32 "dnL" (EVar "dnb")
                , SLetU32 "dnR" (EAdd (EVar "dnb") (ELitU32 nat1))
                , wrTag (EVar "dnL") (EVar "dnTag")
                , wrTag (EVar "dnR") (EVar "dnTag")
                , wrPort (epPort (EVar "dnL") nat0) (rdPort (epPort dupC nat1))
                , wrPort (epPort (EVar "dnL") nat1) epNone
                , wrPort (epPort (EVar "dnL") nat2) epNone
                , wrPort (epPort (EVar "dnL") nat3) (EVar "dnPay")
                , wrPort (epPort (EVar "dnR") nat0) (rdPort (epPort dupC nat2))
                , wrPort (epPort (EVar "dnR") nat1) epNone
                , wrPort (epPort (EVar "dnR") nat2) epNone
                , wrPort (epPort (EVar "dnR") nat3) (EVar "dnPay")
                , wrFwd (epPort dupC nat1) (epPort (EVar "dnL") nat0)
                , wrFwd (epPort dupC nat2) (epPort (EVar "dnR") nat0)
                , wrTag nullC tagFree
                , wrTag dupC tagFwd
                ]

        -- Helper: DUP cell `dupC` duplicating 1-ary OP1 cell `op1C`
        emitDupUnary dupC op1C op1Tag =
            let oL = EVar "duL"
                oR = EVar "duR"
                dRes = EVar "duD"
             in seqAll
                    [ SLetU32 "duPay" (rdPort (epPort op1C nat3))
                    , SLetU32 "duDT" (rdTag dupC)
                    , SAtomicAddLetU32 "dub" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat3)
                    , SLetU32 "duL" (EVar "dub")
                    , SLetU32 "duR" (EAdd (EVar "dub") (ELitU32 nat1))
                    , SLetU32 "duD" (EAdd (EVar "dub") (ELitU32 nat2))
                    , wrTag oL op1Tag
                    , wrTag oR op1Tag
                    , wrTag dRes (EVar "duDT")
                    , wrPort (epPort oL nat0) (rdPort (epPort dupC nat1))
                    , wrPort (epPort oL nat1) (epPort dRes nat1)
                    , wrPort (epPort oL nat2) epNone
                    , wrPort (epPort oL nat3) (EVar "duPay")
                    , wrPort (epPort oR nat0) (rdPort (epPort dupC nat2))
                    , wrPort (epPort oR nat1) (epPort dRes nat2)
                    , wrPort (epPort oR nat2) epNone
                    , wrPort (epPort oR nat3) (EVar "duPay")
                    , wrPort (epPort dRes nat0) (rdPort (epPort op1C nat1))
                    , wrPort (epPort dRes nat1) (epPort oL nat1)
                    , wrPort (epPort dRes nat2) (epPort oR nat1)
                    , wrPort (epPort dRes nat3) (ELitU32 nat0)
                    , wrFwd (epPort dupC nat1) (epPort oL nat0)
                    , wrFwd (epPort dupC nat2) (epPort oR nat0)
                    , wrFwd (epPort op1C nat1) (epPort dRes nat0)
                    , wrTag dupC tagFwd
                    , wrTag op1C tagFwd
                    ]

        -- Helper: Unfold closed template REF `refC` connected to live cell `otherC`
        emitRefSlot tpName refC otherC baseVar dstVar srcVar slot =
            let tpVar = EVar tpName
             in seqAll
                    [ SLetU32 tpName (rdPort (epPort srcVar slot))
                    , SIfElse
                        (EEq tpVar epNone)
                        (wrPort (epPort dstVar slot) epNone)
                        ( SIfElse
                            (EEq tpVar epExt)
                            ( seqAll
                                [ wrPort (epPort dstVar slot) (epPort otherC nat0)
                                , wrFwd (epPort refC nat0) (epPort dstVar slot)
                                ]
                            )
                            ( wrPort
                                (epPort dstVar slot)
                                (EBitOr (EShl (EAdd baseVar (EShr tpVar nat2)) nat2) (EBitAnd tpVar (ELitU32 nat3)))
                            )
                        )
                    ]

        emitRefUnfold refC otherC =
            let rfBase = EVar "rfBase"
                rfLen = EVar "rfLen"
                rfAlloc = EVar "rfAlloc"
                rfI = EVar "rfI"
                rfSrc = EVar "rfSrc"
                rfDst = EVar "rfDst"
             in seqAll
                    [ SLetU32 "rfPl" (rdPort (epPort refC nat3))
                    , SLetU32 "rfBase" (EBitAnd (EVar "rfPl") (ELitU32Hex "0x000FFFFF"))
                    , SLetU32 "rfLen" (EShr (EVar "rfPl") nat20)
                    , SAtomicAddLetU32 "rfAlloc" AtomicOnU32 hCtrs (ELitU32 nat0) rfLen
                    , SVarU32 "rfI" (ELitU32 nat0)
                    , SWhile
                        (ELt rfI rfLen)
                        ( seqAll
                            [ SLetU32 "rfSrc" (EAdd rfBase rfI)
                            , SLetU32 "rfDst" (EAdd rfAlloc rfI)
                            , wrTag rfDst (rdTag rfSrc)
                            , wrPort (epPort rfDst nat3) (rdPort (epPort rfSrc nat3))
                            , emitRefSlot "rfTp0" refC otherC rfAlloc rfDst rfSrc nat0
                            , emitRefSlot "rfTp1" refC otherC rfAlloc rfDst rfSrc nat1
                            , emitRefSlot "rfTp2" refC otherC rfAlloc rfDst rfSrc nat2
                            , SAssignU32 "rfI" (EAdd rfI (ELitU32 nat1))
                            ]
                        )
                    , wrTag refC tagFwd
                    , markTouchedCell "rf" otherC
                    ]

        -- Helper: Unfold lazy 1-ary closure CLO `cloC` (slot 1 = env) applied to live `otherC`
        emitCloSlot tpName appEnvVar baseVar dstVar srcVar slot =
            let tpVar = EVar tpName
             in seqAll
                    [ SLetU32 tpName (rdPort (epPort srcVar slot))
                    , SIfElse
                        (EEq tpVar epNone)
                        (wrPort (epPort dstVar slot) epNone)
                        ( SIfElse
                            (EEq tpVar epExt)
                            ( seqAll
                                [ wrPort (epPort dstVar slot) (epPort appEnvVar nat0)
                                , wrPort (epPort appEnvVar nat0) (epPort dstVar slot)
                                ]
                            )
                            ( wrPort
                                (epPort dstVar slot)
                                (EBitOr (EShl (EAdd baseVar (EShr tpVar nat2)) nat2) (EBitAnd tpVar (ELitU32 nat3)))
                            )
                        )
                    ]

        emitCloUnfold cloC otherC =
            let clBase = EVar "clBase"
                clLen = EVar "clLen"
                clAlloc = EVar "clAlloc"
                clApp = EVar "clApp"
                clI = EVar "clI"
                clSrc = EVar "clSrc"
                clDst = EVar "clDst"
             in seqAll
                    [ SLetU32 "clPl" (rdPort (epPort cloC nat3))
                    , SLetU32 "clEnv" (rdPort (epPort cloC nat1))
                    , SLetU32 "clBase" (EBitAnd (EVar "clPl") (ELitU32Hex "0x000FFFFF"))
                    , SLetU32 "clLen" (EShr (EVar "clPl") nat20)
                    , SAtomicAddLetU32 "clAlloc" AtomicOnU32 hCtrs (ELitU32 nat0) (EAdd clLen (ELitU32 nat1))
                    , SLetU32 "clApp" (EAdd clAlloc clLen)
                    , wrTag clApp tagCon
                    , wrPort (epPort clApp nat0) epNone
                    , wrPort (epPort clApp nat1) (EVar "clEnv")
                    , wrPort (epPort clApp nat2) (epPort otherC nat0)
                    , wrPort (epPort clApp nat3) (ELitU32 nat0)
                    , SVarU32 "clI" (ELitU32 nat0)
                    , SWhile
                        (ELt clI clLen)
                        ( seqAll
                            [ SLetU32 "clSrc" (EAdd clBase clI)
                            , SLetU32 "clDst" (EAdd clAlloc clI)
                            , wrTag clDst (rdTag clSrc)
                            , wrPort (epPort clDst nat3) (rdPort (epPort clSrc nat3))
                            , emitCloSlot "clTp0" clApp clAlloc clDst clSrc nat0
                            , emitCloSlot "clTp1" clApp clAlloc clDst clSrc nat1
                            , emitCloSlot "clTp2" clApp clAlloc clDst clSrc nat2
                            , SAssignU32 "clI" (EAdd clI (ELitU32 nat1))
                            ]
                        )
                    , wrFwd (epPort cloC nat0) (epPort clApp nat2)
                    , wrFwd (epPort cloC nat1) (epPort clApp nat1)
                    , wrTag cloC tagFwd
                    , markTouchedCell "cl" otherC
                    ]

        -- Helper: NUM `numC` currying binary OP2 `op2C` into OP1
        emitNumOp2 numC op2C =
            let oc = EVar "no2C"
             in seqAll
                    [ SLetU32 "no2X" (rdPort (epPort numC nat3))
                    , SLetU32 "no2Op" (rdPort (epPort op2C nat3))
                    , SAtomicAddLetU32 "no2C" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat1)
                    , wrTag oc (EAdd tagOp1Base (EVar "no2Op"))
                    , wrPort (epPort oc nat0) (rdPort (epPort op2C nat1))
                    , wrPort (epPort oc nat1) (rdPort (epPort op2C nat2))
                    , wrPort (epPort oc nat2) epNone
                    , wrPort (epPort oc nat3) (EVar "no2X")
                    , wrFwd (epPort op2C nat1) (epPort oc nat0)
                    , wrFwd (epPort op2C nat2) (epPort oc nat1)
                    , wrTag numC tagFree
                    , wrTag op2C tagFwd
                    ]

        -- Helper: NUM `numC` evaluating curried OP1 `op1C` into NUM
        emitNumOp1 numC op1C op1Tag =
            let vx = EVar "opX"
                vy = EVar "opY"
                op = EVar "opCode"
                res = EVar "opRes"
                oc = EVar "opCell"
             in seqAll
                    [ SLetU32 "opX" (rdPort (epPort op1C nat3))
                    , SLetU32 "opY" (rdPort (epPort numC nat3))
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
                                                                (SAssignU32 "opRes" (ESelectU32 (ELt vx vy) vy vx))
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
                    , SAtomicAddLetU32 "opCell" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat1)
                    , wrTag oc tagNum
                    , wrPort (epPort oc nat0) (rdPort (epPort op1C nat1))
                    , wrPort (epPort oc nat1) epNone
                    , wrPort (epPort oc nat2) epNone
                    , wrPort (epPort oc nat3) res
                    , wrFwd (epPort op1C nat1) (epPort oc nat0)
                    , wrTag numC tagFree
                    , wrTag op1C tagFwd
                    ]

        -- Helper: NUM `numC` driving SWI `swiC` (0 -> select z, k+1 -> apply nz to k)
        emitNumSwi numC swiC =
            let vk = EVar "swK"
                br = EVar "swBr"
                out = EVar "swOut"
                sel = EVar "swSel"
                er = EVar "swEr"
                app = EVar "swApp"
                pr = EVar "swPr"
             in seqAll
                    [ SLetU32 "swK" (rdPort (epPort numC nat3))
                    , SLetU32 "swBr" (rdPort (epPort swiC nat1))
                    , SLetU32 "swOut" (rdPort (epPort swiC nat2))
                    , SIfElse
                        (EEq vk (ELitU32 nat0))
                        ( seqAll
                            [ SAtomicAddLetU32 "swb" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat2)
                            , SLetU32 "swSel" (EVar "swb")
                            , SLetU32 "swEr" (EAdd (EVar "swb") (ELitU32 nat1))
                            , wrTag sel tagCon
                            , wrTag er tagEra
                            , wrPort (epPort sel nat0) br
                            , wrPort (epPort sel nat1) out
                            , wrPort (epPort sel nat2) (epPort er nat0)
                            , wrPort (epPort sel nat3) (ELitU32 nat0)
                            , wrPort (epPort er nat0) (epPort sel nat2)
                            , wrPort (epPort er nat1) epNone
                            , wrPort (epPort er nat2) epNone
                            , wrPort (epPort er nat3) (ELitU32 nat0)
                            , wrFwd (epPort swiC nat1) (epPort sel nat0)
                            , wrFwd (epPort swiC nat2) (epPort sel nat1)
                            , wrTag numC tagFree
                            , wrTag swiC tagFwd
                            ]
                        )
                        ( seqAll
                            [ SAtomicAddLetU32 "swb" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat4)
                            , SLetU32 "swSel" (EVar "swb")
                            , SLetU32 "swEr" (EAdd (EVar "swb") (ELitU32 nat1))
                            , SLetU32 "swApp" (EAdd (EVar "swb") (ELitU32 nat2))
                            , SLetU32 "swPr" (EAdd (EVar "swb") (ELitU32 nat3))
                            , wrTag sel tagCon
                            , wrTag er tagEra
                            , wrTag app tagCon
                            , wrTag pr tagNum
                            , wrPort (epPort sel nat0) br
                            , wrPort (epPort sel nat1) (epPort er nat0)
                            , wrPort (epPort sel nat2) (epPort app nat0)
                            , wrPort (epPort sel nat3) (ELitU32 nat0)
                            , wrPort (epPort er nat0) (epPort sel nat1)
                            , wrPort (epPort er nat1) epNone
                            , wrPort (epPort er nat2) epNone
                            , wrPort (epPort er nat3) (ELitU32 nat0)
                            , wrPort (epPort app nat0) (epPort sel nat2)
                            , wrPort (epPort app nat1) (epPort pr nat0)
                            , wrPort (epPort app nat2) out
                            , wrPort (epPort app nat3) (ELitU32 nat0)
                            , wrPort (epPort pr nat0) (epPort app nat1)
                            , wrPort (epPort pr nat1) epNone
                            , wrPort (epPort pr nat2) epNone
                            , wrPort (epPort pr nat3) (ESub vk (ELitU32 nat1))
                            , wrFwd (epPort swiC nat1) (epPort sel nat0)
                            , wrFwd (epPort swiC nat2) (epPort app nat2)
                            , wrTag numC tagFree
                            , wrTag swiC tagFwd
                            ]
                        )
                    ]

        -- Helper: NUM `numC` interacting with non-ERA, non-REF cell `otherC`
        emitNumInteract numC otherC otherTag =
            SIfElse
                (EGe otherTag tagDupBase)
                (emitDupNullary otherC numC)
                ( SIfElse
                    (EEq otherTag tagOp2)
                    (emitNumOp2 numC otherC)
                    ( SIfElse
                        (isOp1Tag otherTag)
                        (emitNumOp1 numC otherC otherTag)
                        ( SIfElse
                            (EEq otherTag tagSwi)
                            (emitNumSwi numC otherC)
                            (seqAll [wrTag numC tagFree, wrTag otherC tagFree])
                        )
                    )
                )

        -- Helper: Commutation square between binary cells `(u, tU)` and `(v, tV)`
        emitCommute =
            let uL = EVar "uL"
                uR = EVar "uR"
                vL = EVar "vL"
                vR = EVar "vR"
                pU = EVar "pU"
                pV = EVar "pV"
             in seqAll
                    [ SLetU32 "pU" (rdPort (epPort vU nat3))
                    , SLetU32 "pV" (rdPort (epPort vV nat3))
                    , SAtomicAddLetU32 "cb" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat4)
                    , SLetU32 "uL" (EVar "cb")
                    , SLetU32 "uR" (EAdd (EVar "cb") (ELitU32 nat1))
                    , SLetU32 "vL" (EAdd (EVar "cb") (ELitU32 nat2))
                    , SLetU32 "vR" (EAdd (EVar "cb") (ELitU32 nat3))
                    , wrTag uL vTV
                    , wrTag uR vTV
                    , wrTag vL vTU
                    , wrTag vR vTU
                    , wrPort (epPort uL nat3) pV
                    , wrPort (epPort uR nat3) pV
                    , wrPort (epPort vL nat3) pU
                    , wrPort (epPort vR nat3) pU
                    , wrPort (epPort uL nat1) (epPort vL nat1)
                    , wrPort (epPort vL nat1) (epPort uL nat1)
                    , wrPort (epPort uL nat2) (epPort vR nat1)
                    , wrPort (epPort vR nat1) (epPort uL nat2)
                    , wrPort (epPort uR nat1) (epPort vL nat2)
                    , wrPort (epPort vL nat2) (epPort uR nat1)
                    , wrPort (epPort uR nat2) (epPort vR nat2)
                    , wrPort (epPort vR nat2) (epPort uR nat2)
                    , wrPort (epPort uL nat0) vU1
                    , wrPort (epPort uR nat0) vU2
                    , wrPort (epPort vL nat0) vV1
                    , wrPort (epPort vR nat0) vV2
                    , wrFwd (epPort vU nat1) (epPort uL nat0)
                    , wrFwd (epPort vU nat2) (epPort uR nat0)
                    , wrFwd (epPort vV nat1) (epPort vL nat0)
                    , wrFwd (epPort vV nat2) (epPort vR nat0)
                    , wrTag vU tagFwd
                    , wrTag vV tagFwd
                    ]

        -- Helper: Annihilation (`CON-CON` or same-level `DUP-DUP`)
        emitAnnihilate =
            seqAll
                [ wrFwd (epPort vU nat1) vV1
                , wrFwd (epPort vV nat1) vU1
                , wrFwd (epPort vU nat2) vV2
                , wrFwd (epPort vV nat2) vU2
                , wrTag vU tagFwd
                , wrTag vV tagFwd
                ]
     in seqAll
            [ SLetU32 "bookEnd" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrBookEnd)
            , SLetU32 "stepId" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrStepId)
            , SLetU32 "oldFP" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrOldFP)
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
                    , SLetU32 "u1" (rdPort (epPort vU nat1))
                    , SLetU32 "u2" (rdPort (epPort vU nat2))
                    , SLetU32 "v1" (rdPort (epPort vV nat1))
                    , SLetU32 "v2" (rdPort (epPort vV nat2))
                    , SIf
                        (ENe (EVar "spMode") (ELitU32 nat0))
                        ( seqAll
                            [ SVarU32 "tn" (ELitU32 nat0)
                            , SVarU32 "tc0" (ELitU32 nat0)
                            , SVarU32 "tc1" (ELitU32 nat0)
                            , SVarU32 "tc2" (ELitU32 nat0)
                            , SVarU32 "tc3" (ELitU32 nat0)
                            , collectTouchedEp "u1" vU1
                            , collectTouchedEp "u2" vU2
                            , collectTouchedEp "v1" vV1
                            , collectTouchedEp "v2" vV2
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
                            (seqAll [wrTag vU tagFree, wrTag vV tagFree])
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
                                                            (EAnd (isOp1Tag vTU) (EGe vTV tagDupBase))
                                                            (emitDupUnary vV vU vTU)
                                                            ( SIfElse
                                                                (EAnd (isOp1Tag vTV) (EGe vTU tagDupBase))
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
-- Dynamically switches between sparse O(|active|) traversal ([oldFP..curFP) U
-- touched) and dense coalesced traversal ([bookEnd..curFP)) using the same
-- threshold as Phase 1.
emitINetPhase2Body ::
    forall {k :: Nat} {ctx :: BufferCtx k} {mT :: AccessMode} {mF :: AccessMode} {mTu :: AccessMode}.
    CanRead mT ->
    HasBinding ctx mT TyU32 ->
    HasBinding ctx ReadWrite TyU32 ->
    CanRead mF ->
    HasBinding ctx mF TyU32 ->
    (GPUExpr ctx TyU32 -> GPUExpr ctx TyU32 -> GPUStmt ctx) ->
    HasBinding ctx ReadWriteAtomic TyU32 ->
    CanRead mTu ->
    HasBinding ctx mTu TyU32 ->
    GPUStmt ctx
emitINetPhase2Body crT hTags hPorts crF hFwd writeNextAct hCtrs crTu hTouched =
    let rdTag c = EReadBuf crT hTags c
        rdPort p = EReadBuf ReadFromRW hPorts p
        wrPort p v = SWriteBuf WriteToRW hPorts p v
        rdFwd p = EReadBuf crF hFwd p
        vCid = EVar "cid"

        resolveSlot vName slot =
            let pExpr = epPort vCid slot
             in seqAll
                    [ SVarU32 vName (rdPort pExpr)
                    , SWhile
                        (EAnd (ENe (EVar vName) epNone) (EEq (rdTag (EShr (EVar vName) nat2)) tagFwd))
                        (SAssignU32 vName (rdFwd (EVar vName)))
                    , wrPort pExpr (EVar vName)
                    ]
     in seqAll
            [ SLetU32 "curFP2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreePtr)
            , SLetU32 "oldFP2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrOldFP)
            , SLetU32 "bookEnd2" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrBookEnd)
            , SLetU32 "spMode2" (ESelectU32 (ELt (EVar "actCnt") (EShr (ESub (EVar "oldFP2") (EVar "bookEnd2")) nat5)) (ELitU32 nat1) (ELitU32 nat0))
            , SLetU32 "newAlloc" (ESub (EVar "curFP2") (EVar "oldFP2"))
            , SLetU32 "tCnt" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrTouched)
            , SLetU32
                "totalWork"
                ( ESelectU32
                    (ENe (EVar "spMode2") (ELitU32 nat0))
                    (EAdd (EVar "newAlloc") (EVar "tCnt"))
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
                            (ELt (EVar "idx2") (EVar "newAlloc"))
                            (SAssignU32 "cid" (EAdd (EVar "oldFP2") (EVar "idx2")))
                            (SAssignU32 "cid" (EReadBuf crTu hTouched (ESub (EVar "idx2") (EVar "newAlloc"))))
                        )
                        (SAssignU32 "cid" (EAdd (EVar "bookEnd2") (EVar "idx2")))
                    , SLetU32 "t" (rdTag vCid)
                    , SIf
                        (EAnd (EGe (EVar "t") tagRoot) (ENe (EVar "t") tagFwd))
                        ( seqAll
                            [ resolveSlot "ep0" nat0
                            , SIf
                                ( EAnd
                                    (ENe (EVar "t") tagRoot)
                                    ( EAnd
                                        (ENe (EVar "t") tagEra)
                                        (EAnd (ENe (EVar "t") tagNum) (ENe (EVar "t") tagRef))
                                    )
                                )
                                ( seqAll
                                    [ resolveSlot "ep1" nat1
                                    , SIf
                                        (EAnd (ENe (EVar "t") tagClo) (EOr (ELt (EVar "t") tagOp1Base) (EGe (EVar "t") tagDupBase)))
                                        (resolveSlot "ep2" nat2)
                                    ]
                                )
                            , SIf
                                (EGe (EVar "t") tagEra)
                                ( seqAll
                                    [ SLetU32 "p" (rdPort (epPort vCid nat0))
                                    , SIf
                                        ( EAnd
                                            (ENe (EVar "p") epNone)
                                            (EEq (EBitAnd (EVar "p") (ELitU32 nat3)) (ELitU32 nat0))
                                        )
                                        ( seqAll
                                            [ SLetU32 "partner" (EShr (EVar "p") nat2)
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
                                    ]
                                )
                            ]
                        )
                    , SAssignU32 "idx2" (EAdd (EVar "idx2") EGridStrideX)
                    ]
                )
            ]

{- | Phase 1 of the lock-free Interaction Calculus superstep: rewrites all active
pairs in parallel via a grid-stride loop across @CON@, @DUP@, @ERA@, @NUM@,
@OP2@, @OP1@, @SWI@, @REF@, and @CLO@, with adaptive sparse @touched@ tracking.
-}
inetRewriteKernel :: KernelSpec N64 N7 INetRewriteCtx
inetRewriteKernel =
    let hTags = BHere
        hPorts = BThere BHere
        hFwd = BThere (BThere BHere)
        hActIn = BThere (BThere (BThere BHere))
        hCtrs = BThere (BThere (BThere (BThere BHere)))
        hTouched = BThere (BThere (BThere (BThere (BThere BHere))))
        hSeen = BThere (BThere (BThere (BThere (BThere (BThere BHere)))))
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
                        (MkBinding ReadWrite TyU32)
                        ( VCons
                            (MkBinding ReadWrite TyU32)
                            ( VCons
                                (MkBinding ReadOnly TyU32)
                                ( VCons
                                    (MkBinding ReadWriteAtomic TyU32)
                                    ( VCons
                                        (MkBinding ReadWrite TyU32)
                                        (VCons (MkBinding ReadWriteAtomic TyU32) VNil)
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
                        (emitINetPhase1Body hTags hPorts hFwd loadUV hCtrs hTouched hSeen)
                    ]
            }

{- | Phase 2 of the lock-free Interaction Calculus superstep: chases @FWD@
tombstones using adaptive sparse (@[oldFreePtr .. freePtr) U touched@) or dense
(@[bookEnd .. freePtr)@) traversal and discovers canonical active pairs.
-}
inetLinkDiscoverKernel :: KernelSpec N64 N6 INetLinkCtx
inetLinkDiscoverKernel =
    let hTags = BHere
        hPorts = BThere BHere
        hFwd = BThere (BThere BHere)
        hNextAct = BThere (BThere (BThere BHere))
        hCtrs = BThere (BThere (BThere (BThere BHere)))
        hTouched = BThere (BThere (BThere (BThere (BThere BHere))))
        wrAct idxE valE = SWriteBuf WriteToRW hNextAct idxE valE
     in MkKernel
            { kernelEntry = "inet_link_discover"
            , kernelWorkgroup = wg64
            , kernelWorkgroupNZ = IsNonZero
            , kernelBindings =
                VCons
                    (MkBinding ReadOnly TyU32)
                    ( VCons
                        (MkBinding ReadWrite TyU32)
                        ( VCons
                            (MkBinding ReadOnly TyU32)
                            ( VCons
                                (MkBinding ReadWrite TyU32)
                                ( VCons
                                    (MkBinding ReadWriteAtomic TyU32)
                                    (VCons (MkBinding ReadOnly TyU32) VNil)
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
                        (emitINetPhase2Body ReadFromRO hTags hPorts ReadFromRO hFwd wrAct hCtrs ReadFromRO hTouched)
                    ]
            }

-- Shared persistent superstep loop generator:
--   * isCoop = False: 1-workgroup statically uniform 64-step loop using
--     SBarrier (WebGPU WGSL Naga uniformity-safe fast path when actCnt <= thresh).
--   * isCoop = True: full-GPU multi-SM dynamic cooperative loop using
--     SGridBarrier (CUDA cuLaunchCooperativeKernel running to completion in 1 launch).
mkINetLoopKernel :: Bool -> List Char -> KernelSpec N64 N8 INetLoopCtx
mkINetLoopKernel isCoop entryName =
    let hTags = BHere
        hPorts = BThere BHere
        hFwd = BThere (BThere BHere)
        hActA = BThere (BThere (BThere BHere))
        hActB = BThere (BThere (BThere (BThere BHere)))
        hCtrs = BThere (BThere (BThere (BThere (BThere BHere))))
        hTouched = BThere (BThere (BThere (BThere (BThere (BThere BHere)))))
        hSeen = BThere (BThere (BThere (BThere (BThere (BThere (BThere BHere))))))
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
                    [ SLetU32 "remL" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrLoopMax)
                    , SLetU32 "curNext" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrNextAct)
                    , SLetU32 "actTh" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrActThresh)
                    , SLetU32 "curFP0" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrFreePtr)
                    , SLetU32 "softLim" (EAtomicLoadU32 AtomicOnU32 hCtrs ctrSoftLim)
                    , SIfElse
                        ( EAnd
                            (EAnd (ENe (EVar "remL") (ELitU32 nat0)) (ENe (EVar "curNext") (ELitU32 nat0)))
                            (EAnd (EOr (ELt (EVar "curNext") (EVar "actTh")) (EEq (EVar "curNext") (EVar "actTh"))) (ELt (EVar "curFP0") (EVar "softLim")))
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
        phase1 = emitINetPhase1Body hTags hPorts hFwd loadUV hCtrs hTouched hSeen
        phase2 = emitINetPhase2Body ReadFromRW hTags hPorts ReadFromRW hFwd wrAct hCtrs ReadFromRW hTouched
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
                                (MkBinding ReadWrite TyU32)
                                ( VCons
                                    (MkBinding ReadWrite TyU32)
                                    ( VCons
                                        (MkBinding ReadWriteAtomic TyU32)
                                        ( VCons
                                            (MkBinding ReadWrite TyU32)
                                            (VCons (MkBinding ReadWriteAtomic TyU32) VNil)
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

-- Gather-roots context:
--   buf_0: tags      (ReadOnly,  u32)
--   buf_1: ports     (ReadOnly,  u32, stride 4 per cell)
--   buf_2: rootCells (ReadOnly,  u32)
--   buf_3: outTags   (ReadWrite, u32)
--   buf_4: outVals   (ReadWrite, u32)
type INetGatherCtx =
    VCons
        (MkBinding ReadOnly TyU32)
        ( VCons
            (MkBinding ReadOnly TyU32)
            ( VCons
                (MkBinding ReadOnly TyU32)
                ( VCons
                    (MkBinding ReadWrite TyU32)
                    (VCons (MkBinding ReadWrite TyU32) VNil)
                )
            )
        )

{- | Compact GPU root-readback kernel: gathers @(tag, payload)@ for each boundary
root cell into dense output arrays so D2H transfer scales with @numRoots@ rather
than total allocated arena cells.
-}
inetGatherRootsKernel :: KernelSpec N64 N5 INetGatherCtx
inetGatherRootsKernel =
    let hTags = BHere
        hPorts = BThere BHere
        hRoots = BThere (BThere BHere)
        hOutTags = BThere (BThere (BThere BHere))
        hOutVals = BThere (BThere (BThere (BThere BHere)))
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
                            (MkBinding ReadOnly TyU32)
                            ( VCons
                                (MkBinding ReadWrite TyU32)
                                (VCons (MkBinding ReadWrite TyU32) VNil)
                            )
                        )
                    )
            , kernelShared = NoShared
            , kernelBody =
                SGuardLen
                    hRoots
                    ( seqAll
                        [ SLetU32 "rc" (EReadBuf ReadFromRO hRoots EGidX)
                        , SLetU32 "ep0" (EReadBuf ReadFromRO hPorts (epPort (EVar "rc") nat0))
                        , SIfElse
                            (EEq (EVar "ep0") epNone)
                            ( seqAll
                                [ SWriteBuf WriteToRW hOutTags EGidX tagFree
                                , SWriteBuf WriteToRW hOutVals EGidX (ELitU32 nat0)
                                ]
                            )
                            ( seqAll
                                [ SLetU32 "res" (EShr (EVar "ep0") nat2)
                                , SWriteBuf WriteToRW hOutTags EGidX (EReadBuf ReadFromRO hTags (EVar "res"))
                                , SWriteBuf WriteToRW hOutVals EGidX (EReadBuf ReadFromRO hPorts (epPort (EVar "res") nat3))
                                ]
                            )
                        ]
                    )
            }
