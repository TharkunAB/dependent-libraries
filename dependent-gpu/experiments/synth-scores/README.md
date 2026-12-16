# SynthDemo scoring across backends

This experiment uses the candidate enumeration, Haskell scorer and interaction-net builder in [SynthDemo.hs](../../examples/SynthDemo.hs). The runner changes the module header in a private copy so the benchmark can import these functions. It reverses that change and checks the original bytes with `cmp`.

Pass an isolated output directory and a runtime `Word32` seed to `run.sh`. Set `GHC` to the compiler that built the in-place `dependent-base` and `dependent-gpu` packages and set `PACKAGE_DB` to their database. Set `CHROMIUM` and `PLAYWRIGHT` to the paths of an installed Chromium executable and Playwright module to attempt the browser check. The runner leaves Chromium's sandbox enabled. Optional positional arguments select the list of batch sizes and the number of warm samples. The defaults are `[64,512,4096]` and 3. Use the host's capped job runner where required.

Each score counts mismatches on four training pairs. The runtime seed varies across rows and drives both small and full-width inputs. An independent `Word32` evaluator checks every score in order. The miniature net also runs through `reduceINetCPU` and its verifier rejects missing, swapped and incorrect scores. This is a finite comparison over the supplied data.

The Haskell path computes complete score lists at `-O2 -N1` and `-O2 -N24`. The latter assigns contiguous chunks to separate capabilities and checks their actual placement. The AVX-512 reducer uses grid size one. This comparison uses the stock scheduler with one OpenMP thread requested. Each native backend opens a fresh context and compiles the stock emitted interaction-net kernels once per process. Report context creation and compilation separately. Each native row measures net construction, wall time for the native call and all tag and score readout, the shim's own end-to-end time, and its reduction time. Candidate enumeration, oracle evaluation and score verification have separate measurements. Sample zero is the first execution at each size. Only the smallest sample zero follows a newly opened context and freshly compiled kernels. Later sample-zero rows can include larger arena allocation. Unobserved subcomponents of pack and readout are included in wall time.

The miniature also produces an annotated readout fixture for the stock emitted WGSL `inet_gather_roots` kernel. The input cells are from the CPU model after reduction. The browser bridge dispatches the readout and checks both the tags and scores. This fixture covers browser readout of reduced cells. Full browser interaction-net reduction and browser performance are outside the comparison.

## Measured run

GHC 10.1.20261213 at `12b7340f52`, GCC 13.3.0, a Ryzen 9 7950X, and an RTX 4070 SUPER (SM 8.9) under WSL2. The job had affinity to CPUs 0–21 and shared a 22-CPU quota. The stock AVX-512 shim uses grid size one for the reducer. For these sizes the gather stays below the emitter's OpenMP parallel threshold. The Haskell parallel run executed all 24 nonempty chunks on their selected capabilities.

All 48 rows in the warning-clean run matched every independent score. The warm values below are medians of three samples at distinct runtime seeds. They include complete output readout and, for the native backends, net construction. They exclude one-time context creation, kernel compilation, candidate enumeration and independent verification.

| Scores | GHC -N1 (ms) | GHC -N24 (ms) | AVX-512 (ms) | CUDA (ms) |
| -----: | -----------: | ------------: | -----------: | --------: |
| 64 | 0.007 | 0.463 | 2.236 | 2.588 |
| 512 | 0.059 | 0.514 | 20.764 | 21.045 |
| 4,096 | 0.299 | 0.588 | 430.648 | 386.022 |

At 4,096 scores, warm observed ranges were 0.267–0.406, 0.531–0.698, 393.492–444.275 and 359.354–435.514 ms in table order. AVX-512 and CUDA median call times were 7.388 and 3.557 ms after net construction. Reduction took 3.961 and 0.231 ms for the same 12 steps and 135,168 interactions. CUDA events exclude the later gather and transfers. Warm oracle plus score-check medians at this size were 0.46–2.75 ms across the four runs. There was no end-to-end crossover.

Fresh context plus kernel preparation took 924 ms on AVX-512 and 1,822 ms on CUDA. The first 64-score calls after preparation took 4.875 and 8.108 ms including net construction. The host was shared and the ranges above describe this run.

The model returned `[4,3,4,4,4,0,4,4]` for the miniature. The sandboxed Chromium check reached the bridge and reported no WebGPU adapter on this host. The generated HTML, shader and expected buffers can be opened on a host with a WebGPU adapter.
