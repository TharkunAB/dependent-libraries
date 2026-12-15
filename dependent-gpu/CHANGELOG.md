# Revision history for dependent-gpu

## 0.1.0.0 -- 2026-12-15

* Initial release with backend-neutral `Data.GPU.Kernel.Dependent` IR, total
  `Data.GPU.Emit.WGSL` and `Data.GPU.Emit.CUDA` emitters, and pure total
  `Data.GPU.INet.Bridge` Lafont Interaction Combinator compiler and CPU reducer.
* Added optional native compute shims behind manual Cabal flags `wgpu` and
  `cuda` (`default: False`), plus `js/webgpu_shim.mjs` for browser WebGPU.
