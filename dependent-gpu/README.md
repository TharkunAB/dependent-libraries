# dependent-gpu

Backend-neutral Dependent Haskell GPU compute kernel IR with total WebGPU WGSL and CUDA C emitters.

## Design

`dependent-gpu` follows a functional core, imperative shell design:

- **Pure functional core (`base` + `dependent-base` only):**
  - `Data.GPU.Kernel.Dependent`: typed compute kernel AST (`KernelSpec`) with static buffer context proofs (`HasBinding`), access permissions (`CanRead`, `CanWrite`, `CanAtomic`), non-zero workgroup/denominator proofs (`NonZero`), and compile-time associativity witnesses (`AssocOp`, taking `plusAssoc`).
  - `Data.GPU.Emit.WGSL`: pure total emitter to core WebGPU 1.0 WGSL.
  - `Data.GPU.Emit.CUDA`: pure total emitter to CUDA C (`extern "C" __global__`).
  - `Data.GPU.INet.Bridge`: pure total Interaction Calculus flat-SoA representation (`CON`, `DUP`, `ERA`, `NUM`, `OP2`, `OP1`, `SWI`, `REF`), CPU reference reducer, and normal-form tree readout.
  - `Data.GPU.INet.Compile`: functional-to-Interaction-Calculus compiler supporting lambda abstractions, `let`, pairs, 32-bit unsigned arithmetic/comparisons, termination-safe branch-lifted `switch`/`if`, recursive top-level `REF` templates, and MicroHs/SKI combinator expressions.
  - `Data.GPU.INet.CombLoader`: zero-dependency parser and lowerer for MicroHs `.comb` (`v8.4`) and Combinate JSON combinator closures.
  - `Data.GPU.DeltaVM`: pure total flat-buffer reference and GPU kernel (`deltaLoopedVMKernel`) for the hybrid Looped Transformer + DeltaNet fast-weight RAM GoI virtual machine.
  - `Data.GPU.DeltaVM.Comb`: combinator and `FProg`-to-`GoIGraphFlat` bridge with GoI token probes and Scott normal-form decoders.
- **Optional imperative shells (disabled by default):**
  - `-f+wgpu`: builds `cbits/wgpu_shim.c` against `libwgpu_native` (runs on hardware Vulkan/Metal/D3D12 GPUs and headless CI Lavapipe CPU Vulkan).
  - `-f+cuda`: builds `cbits/cuda_shim.c` (`nvcc --ptx` + `dlopen("libcuda.so.1")`, no `-lcuda` link-time dependency).
  - `js/webgpu_shim.mjs`: zero-dependency browser `navigator.gpu` runner consuming the exact same `emitWGSL` output.

Because both native flags default to `False`, plain `cabal build` and `cabal haddock` require no C headers, Vulkan libraries, or CUDA toolkit, and compile identically on native GHC and WebAssembly GHC.

## Build and Test

```bash
# Pure core build, totality check, and CPU law suite (works everywhere, zero system GPU deps)
cabal build dependent-gpu
cabal test dependent-gpu

# Enable native WebGPU (wgpu-native) and/or CUDA backends
cabal test dependent-gpu -f+wgpu
cabal test dependent-gpu -f+cuda
cabal test dependent-gpu -f+wgpu -f+cuda
# Run head-to-head CPU (-N1 / -N24) vs GPU benchmarks
cabal bench dependent-gpu -f+wgpu -f+cuda
```
