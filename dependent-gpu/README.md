# dependent-gpu

Backend-neutral Dependent Haskell GPU compute kernel IR with total WebGPU WGSL,
CUDA C, and AVX-512 C emitters, Lafont Interaction Calculus compiler, certified
DeltaLoopedTP VM, and plugin-free HOAS `Data.GPU.GoI` offload API.

## Design

`dependent-gpu` follows a functional core, imperative shell design:

- **Pure functional core (`base` + `dependent-base` only):**
  - `Data.GPU.Kernel.Dependent`: typed compute kernel AST (`KernelSpec`) with static buffer context proofs (`HasBinding`), access permissions (`CanRead`, `CanWrite`, `CanAtomic`), non-zero workgroup/denominator proofs (`NonZero`), and compile-time associativity witnesses (`AssocOp`, taking `plusAssoc`).
  - `Data.GPU.Emit.WGSL`, `Data.GPU.Emit.CUDA`, `Data.GPU.Emit.AVX512`: pure total emitters to core WebGPU 1.0 WGSL, CUDA C (`extern "C" __global__`), and 16-wide AVX-512 / OpenMP C.
  - `Data.GPU.INet.Bridge`: pure total Interaction Calculus flat-SoA representation (`CON`, `DUP`, `ERA`, `NUM`, `OP2`, `OP1`, `SWI`, `REF`), CPU reference reducer, and normal-form tree readout.
  - `Data.GPU.INet.Compile` & `Data.GPU.INet.CombLoader`: linear-tier (`BCI`/`OneLambda`) functional-to-Interaction-Calculus compiler with fused scalar supercombinators and verified combinator loader (`--primops` / `--pure`).
  - `Data.GPU.DeltaVM` & `Data.GPU.DeltaVM.Comb`: certified 6-layer looped transformer + orthogonal-key DeltaNet RAM GoI virtual machine.
  - `Data.GPU.GoI.Core` & `Data.GPU.GoI`: plugin-free typed HOAS `runViaGoI` / `runViaGoIBatch` / `runViaGoIProgramsWith` API targeting Lafont INet and DeltaVM across `CUDA`, `AVX512`, `WebGPU`, and pure `CPU`.
- **Optional imperative shells (disabled by default):**
  - `-f+wgpu`: builds `cbits/wgpu_shim.c` against `libwgpu_native` (hardware Vulkan/Metal/D3D12 GPUs and headless CI Lavapipe CPU Vulkan).
  - `-f+cuda`: builds `cbits/cuda_shim.c` (`nvcc --ptx` + `dlopen("libcuda.so.1")`, no `-lcuda` link-time dependency).
  - `-f+avx512`: builds `cbits/avx512_shim.c` (`gcc -O3 -march=native -fopenmp` + `dlopen`).
  - `js/webgpu_shim.mjs`: zero-dependency browser `navigator.gpu` runner consuming the exact same `emitWGSL` output.

Because all native flags default to `False`, plain `cabal build` and `cabal haddock` require no C headers, Vulkan libraries, or CUDA toolkit, and compile identically on native GHC and WebAssembly GHC.

## Build and Test

```bash
# Pure core build, totality check, and CPU law suite (works everywhere, zero system GPU deps)
cabal build dependent-gpu
cabal test dependent-gpu

# Enable native WebGPU, CUDA, and/or AVX-512 backends
cabal test dependent-gpu -f+wgpu -f+cuda -f+avx512
# Run head-to-head CPU (-N1 / -N24) vs GPU/AVX-512 benchmarks and program synthesis demo
cabal bench dependent-gpu:dependent-gpu-bench -f+wgpu -f+cuda -f+avx512
cabal bench dependent-gpu:dependent-gpu-synth -f+wgpu -f+cuda -f+avx512
```
