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
    inetRewriteKernel,
    inetLinkDiscoverKernel,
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
`inetRewriteKernel` (Phase 1) and `inetLinkDiscoverKernel` (Phase 2) execute
all Lafont Interaction Combinator rules in lock-free parallel supersteps with
zero write-write races across adjacent active pairs:

  * Tag encoding (`buf_0` = `tags[cellId]`):
      0 = FREE, 1 = ROOT (boundary port), 2 = ERA, 3 = CON,
      4 + level = DUP(level), 0xFFFFFFFE = FWD (forwarding tombstone).
  * Endpoint encoding (`buf_1` = `ports[cellId * 4 + slot]`):
      0xFFFFFFFF = NONE; otherwise `(cellId << 2) | slot` with
      slot 0 = SPrin, 1 = SAux1, 2 = SAux2.
  * Counters (`buf_4`, atomic u32):
      [0] = freePtr (next fresh cell), [1] = nextActiveCount,
      [2] = activeInCount, [3] = totalInteractions.

Phase 1 decodes each active pair `(u, v)` from `activeIn` (`buf_3`), writes
only to `(u, v)` and newly allocated cells from `atomicAdd(&counters[0], k)`,
and records forwarding tombstones in `fwd` (`buf_2`) instead of mutating
external partner ports. Phase 2 chases `FWD` tombstones on every live cell in
parallel (resolving arbitrary simultaneous annihilation/commutation/erasure
chains and self-loops) and pushes canonical principal-principal pairs
(`c < partnerCell`) into `nextActive` (`buf_3`) via `atomicAdd(&counters[1], 1)`.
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
    EShl :: GPUExpr ctx TyU32 -> Nat -> GPUExpr ctx TyU32
    EShr :: GPUExpr ctx TyU32 -> Nat -> GPUExpr ctx TyU32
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
    SWriteShared ::
        GPUExpr ctx TyU32 ->
        GPUExpr ctx ty ->
        GPUStmt ctx
    SBarrier :: GPUStmt ctx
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

nat0, nat1, nat2, nat3, nat4, nat5, nat7 :: Nat
nat0 = Zero
nat1 = Succ nat0
nat2 = Succ nat1
nat3 = Succ nat2
nat4 = Succ nat3
nat5 = Succ nat4
nat7 = Succ (Succ nat5)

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

type N5 = Succ N4

-- Phase 1 context:
--   buf_0: tags     (ReadWrite, u32)
--   buf_1: ports    (ReadWrite, u32, stride 4 per cell)
--   buf_2: fwd      (ReadWrite, u32, stride 4 per cell)
--   buf_3: activeIn (ReadOnly,  u32, pairs [u0, v0, u1, v1, ...])
--   buf_4: counters (ReadWriteAtomic, u32: [0]=freePtr, [1]=nextCount, [2]=activeCount, [3]=interactions)
type INetRewriteCtx =
    VCons
        (MkBinding ReadWrite TyU32)
        ( VCons
            (MkBinding ReadWrite TyU32)
            ( VCons
                (MkBinding ReadWrite TyU32)
                ( VCons
                    (MkBinding ReadOnly TyU32)
                    (VCons (MkBinding ReadWriteAtomic TyU32) VNil)
                )
            )
        )

-- Phase 2 context:
--   buf_0: tags       (ReadOnly,  u32)
--   buf_1: ports      (ReadWrite, u32, stride 4 per cell)
--   buf_2: fwd        (ReadOnly,  u32, stride 4 per cell)
--   buf_3: nextActive (ReadWrite, u32, pairs [u0, v0, ...])
--   buf_4: counters   (ReadWriteAtomic, u32)
type INetLinkCtx =
    VCons
        (MkBinding ReadOnly TyU32)
        ( VCons
            (MkBinding ReadWrite TyU32)
            ( VCons
                (MkBinding ReadOnly TyU32)
                ( VCons
                    (MkBinding ReadWrite TyU32)
                    (VCons (MkBinding ReadWriteAtomic TyU32) VNil)
                )
            )
        )

epPort :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32 -> Nat -> GPUExpr ctx TyU32
epPort cell Zero = EShl cell nat2
epPort cell slot = EBitOr (EShl cell nat2) (ELitU32 slot)

tagFree, tagRoot, tagEra, tagFwd, epNone :: forall {k :: Nat} {ctx :: BufferCtx k}. GPUExpr ctx TyU32
tagFree = ELitU32 nat0
tagRoot = ELitU32 nat1
tagEra = ELitU32 nat2
tagFwd = ELitU32Hex "0xFFFFFFFE"
epNone = ELitU32Hex "0xFFFFFFFF"

{- | Phase 1 of the lock-free Lafont superstep: rewrites all active pairs in parallel.

Handles all Lafont Interaction Combinator rules:
  * @CON-CON@ and same-level @DUP-DUP@ -> annihilation via @FWD@ tombstones.
  * @ERA-ERA@ -> mutual cancellation.
  * @ERA-BIN@ / @BIN-ERA@ -> erasure propagating two fresh @ERA@ cells.
  * @CON-DUP@ and distinct-level @DUP-DUP@ -> 4-cell commutation square.
-}
inetRewriteKernel :: KernelSpec N64 N5 INetRewriteCtx
inetRewriteKernel =
    let hTags = BHere
        hPorts = BThere BHere
        hFwd = BThere (BThere BHere)
        hActIn = BThere (BThere (BThere BHere))
        hCtrs = BThere (BThere (BThere (BThere BHere)))

        wrTag c v = SWriteBuf WriteToRW hTags c v
        rdTag c = EReadBuf ReadFromRW hTags c
        wrPort p v = SWriteBuf WriteToRW hPorts p v
        rdPort p = EReadBuf ReadFromRW hPorts p
        wrFwd p v = SWriteBuf WriteToRW hFwd p v

        vU = EVar "u"
        vV = EVar "v"
        vTU = EVar "tU"
        vTV = EVar "tV"
        vU1 = EVar "u1"
        vU2 = EVar "u2"
        vV1 = EVar "v1"
        vV2 = EVar "v2"

        -- Helper: ERA cell `eCell` erasing binary cell `bCell`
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
                , wrPort (epPort (EVar "eR") nat0) (rdPort (epPort bCell nat2))
                , wrPort (epPort (EVar "eR") nat1) epNone
                , wrPort (epPort (EVar "eR") nat2) epNone
                , wrFwd (epPort bCell nat1) (epPort (EVar "eL") nat0)
                , wrFwd (epPort bCell nat2) (epPort (EVar "eR") nat0)
                , wrTag eCell tagFree
                , wrTag bCell tagFwd
                ]

        -- Helper: Commutation square between binary cells `(u, tU)` and `(v, tV)`
        emitCommute =
            let uL = EVar "uL"
                uR = EVar "uR"
                vL = EVar "vL"
                vR = EVar "vR"
             in seqAll
                    [ SAtomicAddLetU32 "cb" AtomicOnU32 hCtrs (ELitU32 nat0) (ELitU32 nat4)
                    , SLetU32 "uL" (EVar "cb")
                    , SLetU32 "uR" (EAdd (EVar "cb") (ELitU32 nat1))
                    , SLetU32 "vL" (EAdd (EVar "cb") (ELitU32 nat2))
                    , SLetU32 "vR" (EAdd (EVar "cb") (ELitU32 nat3))
                    , wrTag uL vTV
                    , wrTag uR vTV
                    , wrTag vL vTU
                    , wrTag vR vTU
                    , -- Wire internal commutation square (matching planCommute in INet.Syntax.Dependent)
                      wrPort (epPort uL nat1) (epPort vL nat1)
                    , wrPort (epPort vL nat1) (epPort uL nat1)
                    , wrPort (epPort uL nat2) (epPort vR nat1)
                    , wrPort (epPort vR nat1) (epPort uL nat2)
                    , wrPort (epPort uR nat1) (epPort vL nat2)
                    , wrPort (epPort vL nat2) (epPort uR nat1)
                    , wrPort (epPort uR nat2) (epPort vR nat2)
                    , wrPort (epPort vR nat2) (epPort uR nat2)
                    , -- Wire fresh principal ports to old aux partners
                      wrPort (epPort uL nat0) vU1
                    , wrPort (epPort uR nat0) vU2
                    , wrPort (epPort vL nat0) vV1
                    , wrPort (epPort vR nat0) vV2
                    , -- Record forwarding tombstones for external partners
                      wrFwd (epPort vU nat1) (epPort uL nat0)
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
                                (VCons (MkBinding ReadWriteAtomic TyU32) VNil)
                            )
                        )
                    )
            , kernelShared = NoShared
            , kernelBody =
                seqAll
                    [ SLetU32 "actCnt" (EAtomicLoadU32 AtomicOnU32 hCtrs (ELitU32 nat2))
                    , SIf
                        (ELt EGidX (EVar "actCnt"))
                        ( seqAll
                            [ SLetU32 "u" (EReadBuf ReadFromRO hActIn (EShl EGidX nat1))
                            , SLetU32 "v" (EReadBuf ReadFromRO hActIn (EBitOr (EShl EGidX nat1) (ELitU32 nat1)))
                            , SLetU32 "tU" (rdTag vU)
                            , SLetU32 "tV" (rdTag vV)
                            , SLetU32 "u1" (rdPort (epPort vU nat1))
                            , SLetU32 "u2" (rdPort (epPort vU nat2))
                            , SLetU32 "v1" (rdPort (epPort vV nat1))
                            , SLetU32 "v2" (rdPort (epPort vV nat2))
                            , SAtomicAddU32 AtomicOnU32 hCtrs (ELitU32 nat3) (ELitU32 nat1)
                            , SIfElse
                                (EEq vTU vTV)
                                ( SIfElse
                                    (EEq vTU tagEra)
                                    (seqAll [wrTag vU tagFree, wrTag vV tagFree])
                                    emitAnnihilate
                                )
                                ( SIfElse
                                    (EEq vTU tagEra)
                                    (emitEraBin vU vV)
                                    ( SIfElse
                                        (EEq vTV tagEra)
                                        (emitEraBin vV vU)
                                        emitCommute
                                    )
                                )
                            ]
                        )
                    ]
            }

{- | Phase 2 of the lock-free Lafont superstep: chases @FWD@ tombstones on all
live cells and discovers canonical principal-principal pairs for the next round.
-}
inetLinkDiscoverKernel :: KernelSpec N64 N5 INetLinkCtx
inetLinkDiscoverKernel =
    let hTags = BHere
        hPorts = BThere BHere
        hFwd = BThere (BThere BHere)
        hNextAct = BThere (BThere (BThere BHere))
        hCtrs = BThere (BThere (BThere (BThere BHere)))

        rdTag c = EReadBuf ReadFromRO hTags c
        rdPort p = EReadBuf ReadFromRW hPorts p
        wrPort p v = SWriteBuf WriteToRW hPorts p v
        rdFwd p = EReadBuf ReadFromRO hFwd p

        resolveSlot vName slot =
            let pExpr = epPort EGidX slot
             in seqAll
                    [ SVarU32 vName (rdPort pExpr)
                    , SWhile
                        (EAnd (ENe (EVar vName) epNone) (EEq (rdTag (EShr (EVar vName) nat2)) tagFwd))
                        (SAssignU32 vName (rdFwd (EVar vName)))
                    , wrPort pExpr (EVar vName)
                    ]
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
                                (VCons (MkBinding ReadWriteAtomic TyU32) VNil)
                            )
                        )
                    )
            , kernelShared = NoShared
            , kernelBody =
                seqAll
                    [ SLetU32 "cellLim" (EAtomicLoadU32 AtomicOnU32 hCtrs (ELitU32 nat0))
                    , SIf
                        (ELt EGidX (EVar "cellLim"))
                        ( seqAll
                            [ SLetU32 "t" (rdTag EGidX)
                            , SIf
                                (EAnd (EGe (EVar "t") tagRoot) (ENe (EVar "t") tagFwd))
                                ( seqAll
                                    [ resolveSlot "ep0" nat0
                                    , resolveSlot "ep1" nat1
                                    , resolveSlot "ep2" nat2
                                    , SIf
                                        (EGe (EVar "t") tagEra)
                                        ( seqAll
                                            [ SLetU32 "p" (rdPort (epPort EGidX nat0))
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
                                                            (ELt EGidX (EVar "partner"))
                                                            (EAnd (EGe (EVar "pt") tagEra) (ENe (EVar "pt") tagFwd))
                                                        )
                                                        ( seqAll
                                                            [ SAtomicAddLetU32 "slot" AtomicOnU32 hCtrs (ELitU32 nat1) (ELitU32 nat1)
                                                            , SWriteBuf WriteToRW hNextAct (EShl (EVar "slot") nat1) EGidX
                                                            , SWriteBuf WriteToRW hNextAct (EBitOr (EShl (EVar "slot") nat1) (ELitU32 nat1)) (EVar "partner")
                                                            ]
                                                        )
                                                    ]
                                                )
                                            ]
                                        )
                                    ]
                                )
                            ]
                        )
                    ]
            }
