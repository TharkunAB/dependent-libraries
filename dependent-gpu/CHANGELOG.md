# Revision history for dependent-gpu

## 0.2.1.1 -- 2026-12-17

* Preserve all 32 key bits in the interaction-net and DeltaVM lookup tables.
* Reject missing or cyclic entry aliases and unsupported uses of `seq`.
* Check unrolling cutoffs before static GoI lowering. Reject incomplete
  successor evidence when decoding Scott numerals.

## 0.2.1.0 -- 2026-12-15

* Add pure total `Data.GPU.Hybrid` hybrid neural-symbolic `DeltaLoopedTP`
  module and `examples/HybridNeuralSymbolic.hs` benchmark.
* Expand `dependent-gpu/README.md` with a `runViaGoI` user guide and update the
  root `README.md` module catalog.

## 0.2.0.0 -- 2026-12-15

* Add pure total `Data.GPU.Emit.AVX512` 16-wide AVX-512 + OpenMP C emitter and
  optional `-f+avx512` native runtime (`cbits/avx512_shim.c`).
* Add CUDA warp-atomic and shared-memory `DeltaLoopedTP` optimizations in
  `Data.GPU.Emit.CUDA` and `cbits/cuda_shim.c`.
* Add plugin-free HOAS `Data.GPU.GoI` and `Data.GPU.GoI.Core` execution entry
  points (`runViaGoI`, `runViaGoIBatch`, `runViaGoIProgramsWith`) and parallel
  program synthesis benchmark (`examples/SynthDemo.hs`).
* Add `Data.GPU.GoI.Typecheck` and `examples/TypecheckDemo.hs` for GPU-offloaded
  bidirectional dependent typechecking and optimal-sharing conversion.

## 0.1.0.0 -- 2026-12-15

* Initial release with backend-neutral `Data.GPU.Kernel.Dependent` IR, total
  `Data.GPU.Emit.WGSL` and `Data.GPU.Emit.CUDA` emitters, and pure total
  `Data.GPU.INet.Bridge` Lafont Interaction Combinator compiler and CPU reducer.
* Added optional native compute shims behind manual Cabal flags `wgpu` and
  `cuda` (`default: False`), plus `js/webgpu_shim.mjs` for browser WebGPU.
