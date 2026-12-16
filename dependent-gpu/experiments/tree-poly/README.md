# Compute-rich treePoly calibration

This experiment uses the existing tree hash fold in [Workload 1b](../../bench/Main.hs). The runner copies its declarations into a private module byte for byte and records the source hashes. It builds with stock `compileProgram`, then runs the emitted AVX-512 and CUDA reducers. Haskell uses the existing numeric fold at `-O2 -N1` and its spark-based variant at `-O2 -N24`. The latter sparks the upper six levels and records the RTS spark totals.

Set `GHC` to the compiler that built the in-place `dependent-base` and `dependent-gpu` packages. Set `PACKAGE_DB` to their database. Pass a new output directory, a runtime `Word32` seed, and either `pilot` or `full`. A full run also takes the subtree depth and the extra levels to distribute over separate roots. The measured full command used `2147483667 full 18 2`. Use the host's capped job runner where required.

A depth-`d` tree has `2^d` leaves. Their seeds form the contiguous range starting at `seed * 2^d` with `Word32` wraparound. The result is the sum modulo `2^32` of the existing leaf hash on that range. The independent evaluator walks the range directly and uses explicit modulus operations for the leaf arithmetic. It checks every native subtree and the full result, with zero tolerance. The pilot also checks small nets through `reduceINetCPU`.

The full run uses one logical depth-20 result for each trial, covering 1,048,576 leaves. Haskell recursively folds all 20 levels. Each native backend sums four depth-18 results from contiguous subranges. The latter uses four 28-cell input nets and reuses the native arena. Initial net size stays small while reduction expands the tree. Each timed native row includes all net construction, calls, readout and the forced sum. The runner reports construction, call, reduction and independent verification times separately. CUDA reduction events exclude the later gather and transfers. Context and kernel preparation are measured once in a fresh process. The first result can include arena setup. Samples 1–3 reuse the context and arena and use distinct runtime seeds.

## Measured run

GHC 10.1.20261213 at `12b7340f52`, GCC 13.3.0, a Ryzen 9 7950X, and an RTX 4070 SUPER (SM 8.9) under WSL2. The job had affinity to CPUs 0–21 with a shared 22-CPU quota. The stock AVX reducer launches on one core. The `-N24` process converted 30 sparks out of 321. Other work shared the host.

The AVX pilot took 20, 168 and 897 ms of reduction time at depths 14, 16 and 18. The full run used four separate depth-18 subtrees to reach the intended 1–10 second range on the slowest backend. All 16 full results and 32 native subtree values matched the independent reference. The two native backends each performed 25,165,764 interactions per full row, with at most 133 supersteps and 9,175,043 final cells per subtree.

| Backend | Fresh preparation (ms) | First work (ms) | Warm work median (range), ms | Warm reduction (ms) | Warm verifier (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| GHC -N1 | | 3.272 | 3.291 (3.224–3.339) | | 58.271 |
| GHC -N24 | | 3.317 | 3.204 (1.600–3.238) | | 196.934 |
| AVX-512 | 842.474 | 3,317.478 | 3,182.963 (3,165.822–3,307.819) | 3,182.231 | 116.722 |
| CUDA | 1,835.080 | 78.378 | 50.359 (50.234–51.230) | 47.877 | 115.898 |

The spec performs the same leaf hash on all backends. Haskell evaluates it directly. The emitted backends reduce the dynamic interaction net and return a scalar. CUDA completed full native work about 63 times faster than AVX-512 here. The direct Haskell fold finished about 15 times faster than CUDA. The separate verifier covers these concrete outputs.
