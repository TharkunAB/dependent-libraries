#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
gpu=$(cd -- "$here/../.." && pwd)
ghc=${GHC:?Set GHC to the compiler for the package DB}
db=${PACKAGE_DB:?Set PACKAGE_DB to the matching package database}
output=${1:?Pass an isolated output directory}
seed=${2:?Pass a runtime Word32 input seed}
mode=${3:-pilot}
mkdir -p "$output/ghc" "$output/import/Data/GPU/Runtime"
output=$(cd -- "$output" && pwd)
export LC_ALL=C OMP_NUM_THREADS=1
rg Cpus_allowed_list /proc/self/status
parent=$(dirname "/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)")
cat "$parent/cpu.max" "$parent/memory.max"

if [[ -x "$output/tree-poly" ]]; then
    printf 'Output directory already contains a binary\n' >&2
    exit 2
fi
{
    bench="$gpu/bench/Main.hs"
    native="$gpu/src/Data/GPU/Runtime/Native.hs"
    {
        cat <<'HASKELL'
{-# LANGUAGE BangPatterns #-}
module TreeWorkload (mkTreePolyProg, treePolyHsPar, treePolyHsSeq) where
import Data.Bits (shiftR, xor)
import Data.GPU.INet.Compile (FExpr (..), FOp (..), FProg (..))
import Data.Word (Word32)
import GHC.Conc (par, pseq)
HASKELL
        sed -n '/^{\-# NOINLINE polyHashHs #-}/,/^-- Workload 2:/{ /^-- Workload 2:/!p; }' "$bench"
    } > "$output/import/TreeWorkload.hs"
    cp "$native" "$output/import/Data/GPU/Runtime/Native.hs"
    cmp "$native" "$output/import/Data/GPU/Runtime/Native.hs"
    sha256sum "$bench" "$output/import/TreeWorkload.hs" "$native"
    for bk in cuda avx512; do
        cc -O2 -c "$gpu/cbits/${bk}_shim.c" -o "$output/$bk.o"
    done
    "$ghc" --make -O2 -v0 -Wall -Werror -threaded -rtsopts -package-env - \
        -package-db "$db" -package-id dependent-base-0.1.4.0-inplace -package-id dependent-gpu-0.2.1.0-inplace \
        -DDEPENDENT_GPU_CUDA -DDEPENDENT_GPU_AVX512 -i"$output/import" \
        -outputdir "$output/ghc" "$here/Main.hs" "$output/"{cuda,avx512}.o -ldl -o "$output/tree-poly"
}

run_case() {
    local mode=$1 threads=$2 log=$3 depth=$4 split=$5
    /usr/bin/time -f 'process,wall_sec,%e,peak_kib,%M' timeout 75 \
        "$output/tree-poly" "$mode" "$seed" "$depth" "$split" \
        +RTS "-N$threads" -M2G "-s$output/$log.rts" -RTS | tee "$output/$log.log"
}

case "$mode" in
    pilot)
        run_case mini 1 mini 0 0
        run_case pilot 1 pilot 0 0
        ;;
    full)
        depth=${4:?Pass the calibrated depth}
        split=${5:?Pass the split depth}
        run_case hs 1 ghc-N1 "$depth" "$split"
        run_case hs 24 ghc-N24 "$depth" "$split"
        run_case avx 1 avx512 "$depth" "$split"
        run_case cuda 1 cuda "$depth" "$split"
        ;;
    *) printf 'Expected pilot or full\n' >&2; exit 2 ;;
esac
