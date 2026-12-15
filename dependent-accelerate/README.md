# dependent-accelerate

Zero-overhead shape-indexed and law-checked GPU/CPU arrays over [Accelerate](https://github.com/AccelerateHS/accelerate) for Dependent Haskell (`-XDependentTypes`).

## Overview

`dependent-accelerate` wraps `accelerate` `1.4` with Dependent Haskell static guarantees while keeping the exact runtime representation of Accelerate ASTs and arrays:

- **Shape-indexed arrays:** `DVec n a`, `DMat m n a`, `DScalar a`, `HostVec n a`, and `HostMat m n a` track dimensions with `foreach (n :: Int)` (O(1) runtime length passing for large GPU arrays, plus `PeanoNat` bridge helpers `peanoToInt` and `nonEmptyPeano`).
- **Bounds-checked device indices:** `FinExp n` guarantees `0 <= i < n` inside `dGenerate`, `dBackpermute`, `dReverse`, and `dRotate`.
- **Non-emptiness witnesses:** `NonEmpty n` statically guards `dFold1` and `dScanl1`.
- **Law-checked reductions and scans:** `dFold`, `dFold1`, `dScanlExcl`, and `dScanl1` require an `AssocOp` or `MonoidOp`. `mkVerifiedAssocOp` and `mkVerifiedMonoidOp` check Dependent Haskell `Associative`, `LeftIdentity`, and `RightIdentity` proofs at compile time and discard them via `INLINE` with zero runtime overhead. Exact fixed-width integer rings (`ExactIntRing`) are separated from opt-in IEEE-754 floating-point operators (`fastFloatAddMonoid`, `fastDoubleAddMonoid`).
- **Dual execution backends:** supports both multicore CPU (`accelerate-llvm-native`) and NVIDIA GPU (`accelerate-llvm-ptx`, gated by Cabal flag `+ptx` and runtime `isPtxAvailable`).

## Building and testing

Build and test from the `dependent-libraries` repository root using the dedicated project file:

```sh
cabal --project-file=cabal.project.accelerate build all
cabal --project-file=cabal.project.accelerate test all
```

Disable the CUDA PTX backend on CPU-only machines with `-f-ptx`:

```sh
cabal --project-file=cabal.project.accelerate build -f-ptx all
cabal --project-file=cabal.project.accelerate test -f-ptx all
```
