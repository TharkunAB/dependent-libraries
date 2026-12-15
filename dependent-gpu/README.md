# dependent-gpu

`dependent-gpu` provides a pure, total Dependent Haskell compute kernel IR
(`Data.GPU.Kernel.Dependent`) with WebGPU WGSL, CUDA C, and x86-64 AVX-512
emitters, a Lafont Interaction Calculus compiler, a certified 6-layer looped
transformer GoI VM (`DeltaLoopedTP`), a plugin-free typed HOAS `runViaGoI`
API (`Data.GPU.GoI`), a GPU-offloaded dependent typechecker
(`Data.GPU.GoI.Typecheck`), and a hybrid neural-symbolic `DeltaLoopedTP`
bridge (`Data.GPU.Hybrid`).

All pure core modules depend only on `base` and `dependent-base`, verify
`100%` `Totality: total`, and compile identically on native GHC and
WebAssembly GHC.

## Quick Start (`cabal.project`)

Add `dependent.head.hackage` (`https://dh-hackage.tharkun.se/`) to your
`cabal.project` to pull `dependent-base`, `dependent-gpu`, and (optionally)
`dependent-gpu-plugin`:

```cabal
packages: .

repository head.hackage.ghc.haskell.org
  url: https://ghc.gitlab.haskell.org/head.hackage/
  secure: True
  key-threshold: 3
  root-keys:
    f76d08be13e9a61a377a85e2fb63f4c5435d40f8feb3e12eb05905edb8cdea89
    26021a13b401500c8eb2761ca95c61f2d625bfef951b939a8124ed12ecf07329
    7541f32a4ccca4f97aea3b22f5e593ba2c0267546016b992dfadcd2fe944e55d

repository dependent.head.hackage
  url: https://dh-hackage.tharkun.se/
  secure: True
  key-threshold: 3
  root-keys:
    1ad4d9522ed07750746d4c5fca5fe2dc72f47ba643f9eb337a7b332cb50db4c3
    650abe1aaf95bfe819c0b6d5f41f756ac71652ea3e62064ad4eb00805bcec45d
    fc14639fb76e8b8d3e6b9fcfbdc16c8a095483438642a8291a6da37c8d9643cb

active-repositories:
  hackage.haskell.org,
  head.hackage.ghc.haskell.org:merge,
  dependent.head.hackage:override

-- Optional: enable native compute backends (default is pure CPU, zero C deps)
-- package dependent-gpu
--   flags: +cuda +avx512
```

Run `cabal update` and `cabal build -w /path/to/ghc`.

## Using `runViaGoI` (Plugin-Free HOAS)

`Data.GPU.GoI` runs typed HOAS functions with zero compiler plugins. It
supports single inputs (`runViaGoI`), uniform batches (`runViaGoIBatchWith`),
heterogeneous batches of distinct programs (`runViaGoIProgramsWith`), and
amortized kernel sessions (`withGoISession`).

```haskell
module Main (main) where

import Data.GPU.GoI (
    GoIBackend (..),
    GoIConfig (..),
    GoIEngine (..),
    GoIExpr,
    GoIMode (..),
    defaultGoIConfig,
    gAdd,
    gAddNat,
    gApp,
    gFst,
    gIf0,
    gIterExp2,
    gLam,
    gLetPair,
    gLt,
    gMul,
    gNat,
    gNot,
    gPair,
    gRec,
    gSub,
    gWord32,
    gXor,
    letShare,
    runGoISessionBatch,
    runViaGoI,
    runViaGoIBatchWith,
    runViaGoIProgramsWith,
    withGoISession,
 )
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)

-- Optimal DUP sharing via letShare.
polyGoI :: GoIExpr Word32 -> GoIExpr Word32
polyGoI x =
    letShare (x `gMul` gWord32 3 `gAdd` gWord32 5) $ \y ->
        (y `gMul` y) `gXor` x

-- Optimal 2^k composition: 2^16 = 65,536 tuple rotations in O(16) DUP steps.
rot5 ::
    GoIExpr
        ( (Word32, (Word32, (Word32, (Word32, Word32)))) ->
          (Word32, (Word32, (Word32, (Word32, Word32))))
        )
rot5 = gLam $ \t ->
    gLetPair t $ \a r1 ->
        gLetPair r1 $ \b r2 ->
            gLetPair r2 $ \c r3 ->
                gLetPair r3 $ \d e ->
                    gPair b (gPair c (gPair d (gPair e a)))

churchExp16 :: GoIExpr Word32 -> GoIExpr Word32
churchExp16 s =
    let k16 = iterate Succ Zero !! 16
        inp = gPair s (gPair (gAdd s (gWord32 1)) (gPair (gAdd s (gWord32 2)) (gPair (gAdd s (gWord32 3)) (gAdd s (gWord32 4)))))
     in gFst (gIterExp2 k16 rot5 `gApp` inp)

-- Recursive function lowered to a lazy Interaction Net REF template.
fibGoI :: GoIExpr Word32 -> GoIExpr Word32
fibGoI n =
    let f = gRec $ \rec k ->
            gIf0 (k `gLt` gWord32 2) k (rec `gApp` (k `gSub` gWord32 1) `gAdd` (rec `gApp` (k `gSub` gWord32 2)))
     in f `gApp` n

main :: IO ()
main = do
    -- 1. Single call using Auto backend (CUDA -> AVX512 -> WebGPU -> CPU).
    y <- runViaGoI polyGoI (7 :: Word32)

    -- 2. Uniform batch on CUDA (or AVX512 / WebGPU / CPU).
    let cfgCuda = defaultGoIConfig{goiBackend = CUDA, goiEngine = INet, goiMode = Primops, goiSuperopt = True}
    ys <- runViaGoIBatchWith cfgCuda polyGoI [1, 2, 3, 4]

    -- 3. Reuse one compiled kernel handle across multiple calls.
    cs <- withGoISession cfgCuda $ \sess ->
        runGoISessionBatch sess churchExp16 [100, 200, 300]

    -- 4. Heterogeneous batch of distinct closed programs in one dispatch.
    het <- runViaGoIProgramsWith cfgCuda
        [ gAdd (gMul (gWord32 3) (gWord32 7)) (gWord32 1)
        , gSub (gWord32 100) (gWord32 58)
        , letShare (gWord32 9) (\t -> gMul t t)
        ]

    -- 5. Pure 0-ALU certified DeltaVM (6-layer DeltaLoopedTP) execution.
    let cfgDvm =
            defaultGoIConfig
                { goiBackend = Auto
                , goiEngine = DeltaVM
                , goiMode = Pure
                , goiSuperopt = True
                , goiDeltaCap = 24
                , goiDeltaTicks = 512
                }
    bs <- runViaGoIBatchWith cfgDvm gNot [True, False]
    ns <- runViaGoIBatchWith cfgDvm (\n -> gAddNat n (gNat (Succ (Succ Zero)))) [Zero, Succ Zero]
    print (y, ys, cs, het, bs, ns)
```

## Using Ordinary Dependent Haskell (`dependent-gpu-plugin`)

If you prefer writing ordinary Haskell functions instead of HOAS, install
`dependent-gpu-plugin` from `https://dh-hackage.tharkun.se/` and enable
`-fplugin=Dependent.Plugin.GoI`. The plugin validates totality and purity at
compile time and splices a static `FProg` template with zero runtime
recompilation:

```haskell
{-# LANGUAGE LogicalTypes #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.GoI -fplugin-opt=Dependent.Plugin.GoI:superopt #-}

import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)
import Dependent.GoI
import GHC.TerminationMode (L)

poly :: Word32 -> Word32
poly x = let y = x * 3 + 5 in y * y + x

notL :: Bool %L -> Bool
notL True = False
notL False = True

main :: IO ()
main = do
    ys <- runViaGoIBatchWith defaultGoIConfig{goiBackend = CUDA} poly [1, 2, 3, 4]
    bs <- runViaGoILBoolBatchWith defaultGoIConfig{goiEngine = DeltaVM, goiMode = Pure} notL [True, False]
    print (ys, bs)
```

See [`dependent-gpu-plugin/README.md`](https://github.com/TharkunAB/dependent-plugins/blob/main/dependent-gpu-plugin/README.md)
for plugin flags (`:primops`, `:pure`, `:superopt`, `:trace`) and compile-time
rejection rules.

## Backend Flags, Engines, and Modes

All native C flags default to `False`, so `cabal build dependent-gpu` and
`cabal haddock dependent-gpu` require zero C, Vulkan, CUDA, or OpenMP headers
and work identically on native GHC and WebAssembly GHC.

| Flag | Backend | Requirements |
| :--- | :--- | :--- |
| *(none)* | `CPU` (Pure total reference) | None (works on native and Wasm GHC) |
| `-f+cuda` | `CUDA` (`cbits/cuda_shim.c`) | `nvcc` on `PATH` and `libcuda.so.1` via `dlopen` (no `-lcuda` link dep) |
| `-f+avx512` | `AVX512` (`cbits/avx512_shim.c`) | `gcc` with AVX-512 + OpenMP (`-march=native -fopenmp`) |
| `-f+wgpu` | `WebGPU` (`cbits/wgpu_shim.c`) | `libwgpu_native` + `webgpu.h` (hardware Vulkan/Metal/D3D12 or CI Lavapipe) |

Browser consumers can also load `js/webgpu_shim.mjs` directly against the WGSL
emitted by `Data.GPU.Emit.WGSL`.

- **`goiEngine = INet` vs `DeltaVM`:**
  - `INet` runs the parallel two-phase Lafont Interaction Calculus reducer
    (`CON`, `DUP`, `ERA`, plus `NUM`/`OP2`/`OP1`/`SWI`/`REF` in `Primops`
    mode). Use it for general recursive functions, optimal `DUP` sharing,
    conversion checking, and heterogeneous synthesis batches.
  - `DeltaVM` runs the certified 6-layer looped transformer + orthogonal-key
    DeltaNet fast-weight RAM VM (`DeltaLoopedTP`). It executes pure static GoI
    combinator graphs in lock-step (`goiMode = Pure`, `Bool` and `Nat` outputs)
    and fits hybrid neural-symbolic pipelines.
- **`goiMode = Primops` vs `Pure`:**
  - `Primops` (default) lowers 32-bit `Word32`/`Int` operations to fused
    hardware ALU cells and scalar supercombinators.
  - `Pure` emits strictly `CON`/`DUP`/`ERA` combinators (`0` ALU cells) and
    rejects hardware numeric primops.

## Where GoI/INet Wins (and Where Flat Kernels or GHC `-O2` Win)

- **Optimal sharing (`DUP`):** shared higher-order composition and dependent
  type conversion checking run in `O(k)` interactions instead of `O(2^k)` STG
  re-evaluation (measured `3,000x–29,000x+` faster than strict GHC `-O2` at
  `k = 28`, and `262x–674x` faster on `B = 1,024` batches).
- **Heterogeneous program batches:** evaluating `16K–65K` distinct candidate
  functional programs in one GPU launch beats strict GHC `-O2 -N1`/`-N24` end to
  end on CUDA SM 8.9 (`>32M` candidates/sec, `>1B` interactions/sec).
- **Lock-step `DeltaVM` batches:** evaluating thousands of pure GoI graphs in
  parallel hits `>1.8B` ticks/sec on CUDA SM 8.9 and zero-PCIe-overhead
  microsecond latency on AVX-512 Zen 4.
- **Flat dense numeric arrays:** write direct kernels in
  `Data.GPU.Kernel.Dependent` (`vecAddKernel`, `reduceSumKernel`, custom
  `KernelSpec`) instead of encoding flat math as Interaction Nets.
- **Small, shallow, non-shared derivations:** strict GHC `-O2` avoids graph
  serialization (`netBuild`) and PCIe transfer overhead; offload the heavy
  shared conversion or large heterogeneous batch step instead.

## Architecture and Modules

- **Pure functional core (`base` + `dependent-base` only, `100%` `Totality: total`):**
  - `Data.GPU.Kernel.Dependent`: typed GPU kernel AST with static buffer
    contexts (`HasBinding`), access permissions (`CanRead`, `CanWrite`,
    `CanAtomic`), `NonZero` proofs, and `AssocOp` witnesses.
  - `Data.GPU.Emit.WGSL`, `Data.GPU.Emit.CUDA`, `Data.GPU.Emit.AVX512`: total
    code emitters from the same `KernelSpec`.
  - `Data.GPU.INet.Bridge`, `Data.GPU.INet.Compile`, `Data.GPU.INet.CombLoader`:
    Lafont Interaction Calculus flat-SoA reducer, linear-tier compiler with
    scalar supercombinators, and `.comb` / JSON combinator loader.
  - `Data.GPU.DeltaVM`, `Data.GPU.DeltaVM.Comb`: certified 6-layer
    `DeltaLoopedTP` reference, weights compiler, and combinator-to-GoI bridge.
  - `Data.GPU.GoI.Core`, `Data.GPU.GoI`: plugin-free typed HOAS offload API.
  - `Data.GPU.GoI.Typecheck`: GPU-offloaded dependent conversion checker and
    bidirectional derivation checker.
  - `Data.GPU.Hybrid`: pure total linear/affine Boolean combinator circuits
    lowered directly to `DeltaLoopedTP` fast-weight RAM for hybrid
    neural-symbolic execution.
- **Optional imperative shell:** `Data.GPU.Runtime.Native` (`-f+wgpu`,
  `-f+cuda`, `-f+avx512`) and `js/webgpu_shim.mjs`.

## Build, Test, and Benchmarks

```bash
# Pure core build, totality check, and CPU law suite (zero system GPU deps)
cabal build -w /path/to/ghc dependent-gpu
cabal test -w /path/to/ghc dependent-gpu

# Enable native CUDA, AVX-512, and/or WebGPU backends
cabal test -w /path/to/ghc dependent-gpu -f+cuda -f+avx512 -f+wgpu

# Benchmarks and demos
cabal bench -w /path/to/ghc dependent-gpu:dependent-gpu-bench -f+cuda -f+avx512
cabal bench -w /path/to/ghc dependent-gpu:dependent-gpu-synth -f+cuda -f+avx512
cabal bench -w /path/to/ghc dependent-gpu:dependent-gpu-typecheck -f+cuda -f+avx512
cabal bench -w /path/to/ghc dependent-gpu:dependent-gpu-hybrid -f+cuda -f+avx512
```
