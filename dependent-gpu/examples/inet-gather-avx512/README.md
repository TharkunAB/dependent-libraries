# AVX-512 interaction-net root readout

This experiment compares the stock `emitAVX512 inetGatherRootsKernel` with a
handwritten AVX-512 gather. Both use the same arena layout, kernel ABI, and
native preparation, rewrite and link kernels. Both load their gather from the
shared library. The harness requires a non-null kernel pointer for each arm.

Each lane observes the link in word 1 of a boundary cell. The disconnected
sentinel produces two zeros. A connected lane reads the target tag and payload
from words 0 and 2. The handwritten kernel processes 16 roots at a time. Masks
protect unused lanes and disconnected targets. The scalar branch handles arena
lengths that exceed the signed gather index range. Both variants require valid
root cells and valid nonsentinel link targets.

## Reproduce

Run `./run.sh OUTPUT_DIR` on an AVX-512 host with GNU C, OpenMP, binutils, and
the project GHC. Set `GHC` to the driver and `PACKAGE_DB` to the database that
provides `dependent-base-0.1.4.0-inplace` for that driver. The script compiles
the emitter, reduction model and compiler modules from the checkout. It writes
the emitted and handwritten C, disassembly, measurements and artifact hashes
to the output directory. It pins the timed process to one available logical
CPU with one OpenMP thread and one Haskell capability.

The full-runtime rows use three `FRef` batches lowered by `compileBatchPrograms`.
The shared function computes `(x * 7) xor 0xA5A5A5A5` on 32-bit words. Its input
sequence includes zero and high-bit words. The harness checks every native
root against the same numeric expectations that it checks against
`reduceINetCPU` and `readoutAllRoots`. It also requires equal native counts,
at least one interaction, and completion within the fuel limit. Guard-page
tests compare raw tag and payload words to a scalar model at zero, partial
and short-grid widths with duplicate roots, mixed sentinel lanes and every
endpoint slot. An alternate declared arena length exercises the handwritten
scalar branch using the same actual addresses.

## Measurement

Job 23229 used a Ryzen 9 7950X under WSL2 with GCC 13.3.0, GHC 10.1.20261213
(`12b7340f52`), and library source `2af99924416d`. Both C variants used the
native JIT flags, including `-O3 -march=native -mavx512f -mavx512dq -mavx512bw
-mavx512vl -fopenmp`. The benchmark executable also compiled its copy of the
C shim at `-O3` with these flags. Disassembly showed scalar indexed reads in
the generated gather and three masked `vpgatherdd` instructions in the
handwritten gather. The job peaked at 501 MiB with a 4 GiB cap.

Times are microseconds per call, reported as median [Q1, Q3] over 25 paired
warm samples with alternating order. Native time includes arena packing,
reduction, and root readout into caller-owned arrays. The gather-only samples
share the same completed native arena and average 4,096 calls per sample
at 17 roots and 256 calls per sample at the other sizes.

| Roots | Emitted gather | Handwritten gather | Emitted native | Handwritten native |
| ---: | ---: | ---: | ---: | ---: |
| 17 | 0.273 [0.267, 0.281] | 0.279 [0.275, 0.291] | 4.71 [4.62, 4.86] | 4.69 [4.61, 4.85] |
| 1,024 | 1.099 [1.057, 1.113] | 1.729 [1.693, 1.848] | 63.06 [60.20, 74.50] | 62.38 [60.44, 63.48] |
| 8,192 | 6.763 [6.613, 6.831] | 12.039 [11.971, 12.151] | 475.67 [467.54, 502.91] | 497.26 [487.45, 520.96] |

The paired handwritten/emitted gather latency ratios were 1.03, 1.60 and 1.80.
The corresponding native ratios were 1.01, 1.00 and 1.04. Each native run
took three supersteps, with 51, 3,072 or 24,576 interactions. The comparison
found no speedup for this handwritten kernel.

| Roots | First emitted native (µs) | First handwritten native (µs) | Warm arena pack (µs) | Net construction (ms) | Haskell marshalling (ms) | CPU reduction and readout (ms) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 17 | 22.76 | 16.78 | 0.081 | 0.254 | 0.010 | 1.185 |
| 1,024 | 175.02 | 185.16 | 4.816 | 69.286 | 0.449 | 375.804 |
| 8,192 | 6,587.68 | 4,978.90 | 47.280 | 750.290 | 6.219 | 7,924.886 |

The first native samples include arena allocation and first touch. The emitted
arm ran first for those samples. One emission plus source write took 44.9 ms.
The first JIT compile and load took 1,253.6 ms for the emitted arm and
1,116.5 ms for the handwritten arm, in that order. Treat these first-run
observations as single samples subject to run order. Host marshalling ran once
per fixture, before both native arms. There is no device transfer on this
backend. The gather itself writes the compact readout arrays.

These results cover one CPU, one pinned logical core on a shared host, and
one family of numeric nets plus raw packed-array edge cases. They leave layout
safety, reduction correctness, other processor architectures, and parallel
performance beyond those cases open.
