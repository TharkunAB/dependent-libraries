#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
gpu=$(cd -- "$here/../.." && pwd)
ghc=${GHC:?Set GHC to the compiler for the dependent-base package DB}
db=${PACKAGE_DB:?Set PACKAGE_DB to the matching package database}
output=${1:?Pass an isolated output directory}
mkdir -p "$output/ghc"
export OMP_NUM_THREADS=1
export LC_ALL=C

flags=(-std=gnu11 -O3 -march=native -mavx512f -mavx512dq -mavx512bw -mavx512vl -fopenmp)
uname -a
lscpu | sed -n '/^Model name:/p'
gcc --version | sed -n '1p'
"$ghc" --version
"$ghc" --print-libdir

gcc "${flags[@]}" -Wall -Wextra -Werror -I"$gpu/cbits" -c "$here/bench.c" -o "$output/bench.o"
"$ghc" --make -O2 -Wall -threaded -rtsopts -package-env - \
    -package-db "$db" -package-id dependent-base-0.1.4.0-inplace -i"$gpu/src" \
    -outputdir "$output/ghc" "$here/Main.hs" "$output/bench.o" \
    -optl-fopenmp -optl-ldl -optl-lm -o "$output/inet-gather"

cpu=$(sed -n 's/^Cpus_allowed_list:[[:space:]]*\([0-9]*\).*/\1/p' /proc/self/status)
printf 'pinned_cpu,%s\n' "$cpu"
timeout 120 taskset -c "$cpu" "$output/inet-gather" "$here/gather.c" "$output" +RTS -N1 -M2G -s -RTS \
    | tee "$output/measurements.csv"

for variant in generated handwritten; do
    gcc "${flags[@]}" -shared -fPIC "$output/$variant.c" -o "$output/$variant.so" -lgomp -lm
    objdump -d "$output/$variant.so" > "$output/$variant.dis"
    sed -n '/^[0-9a-f]* <inet_gather_roots/,/^$/p' "$output/$variant.dis" > "$output/$variant.gather.dis"
done
sha256sum "$output/"{generated,handwritten}.{c,so} "$output/measurements.csv"
