#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
gpu=$(cd -- "$here/../.." && pwd)
ghc=${GHC:?Set GHC to the compiler for the package DB}
db=${PACKAGE_DB:?Set PACKAGE_DB to the matching package database}
output=${1:?Pass an isolated output directory}
seed=${2:?Pass a runtime Word32 input seed}
matrix=${3:-'[64,512,4096]'}
warm=${4:-3}
mkdir -p "$output/ghc" "$output/import/Data/GPU/Runtime"
output=$(cd -- "$output" && pwd)
export LC_ALL=C OMP_NUM_THREADS=1

printf 'host,'
uname -srm
lscpu | sed -n '/^Model name:/p'
cc --version | sed -n '1p'
"$ghc" --version
"$ghc" --print-libdir
rg 'Cpus_allowed_list' /proc/self/status
cgroup=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
for scope in "$cgroup" "$(dirname "$cgroup")" "$(dirname "$(dirname "$cgroup")")"; do
    printf '%s\n' "$scope"
    for field in cpu.max cpuset.cpus.effective memory.max memory.swap.max; do
        printf '%s ' "$field"
        if [[ -r "$scope/$field" ]]; then
            cat "$scope/$field"
        else
            printf 'inherited\n'
        fi
    done
done

demo="$gpu/examples/SynthDemo.hs"
sed 's/^module Main (main) where$/module SynthDemo where/' "$demo" > "$output/import/SynthDemo.hs"
rg -q '^module SynthDemo where$' "$output/import/SynthDemo.hs"
sed 's/^module SynthDemo where$/module Main (main) where/' "$output/import/SynthDemo.hs" | cmp "$demo" -
native="$gpu/src/Data/GPU/Runtime/Native.hs"
cp "$native" "$output/import/Data/GPU/Runtime/Native.hs"
cmp "$native" "$output/import/Data/GPU/Runtime/Native.hs"
sha256sum "$demo" "$native" "$gpu/cbits/"{cuda,avx512}_shim.c

for bk in cuda avx512; do
    cc -O2 -c "$gpu/cbits/${bk}_shim.c" -o "$output/$bk.o"
done
"$ghc" --make -O2 -v0 -Wall -Werror -threaded -rtsopts -package-env - \
    -package-db "$db" -package-id dependent-base-0.1.4.0-inplace -package-id dependent-gpu-0.2.1.0-inplace \
    -DDEPENDENT_GPU_CUDA -DDEPENDENT_GPU_AVX512 -i"$output/import" \
    -outputdir "$output/ghc" "$here/Main.hs" "$output/"{cuda,avx512}.o -ldl -o "$output/synth-scores"

run_case() {
    local mode=$1 threads=$2 log=$3
    /usr/bin/time -f 'process,wall_sec,%e,peak_kib,%M' timeout 65 \
        "$output/synth-scores" "$mode" "$seed" "$output" "$warm" "$matrix" \
        +RTS "-N$threads" -M2G -RTS | tee "$output/$log.log"
}

run_case mini 1 mini
run_case hs 1 ghc-N1
run_case hs 24 ghc-N24
run_case avx512 1 avx512
run_case cuda 1 cuda

python3 "$here/browser.py" "$output" "$gpu/js/webgpu_shim.mjs"
if [[ -n ${CHROMIUM:-} && -n ${PLAYWRIGHT:-} ]]; then
    timeout 20 node - "$output/gather.html" <<'JAVASCRIPT'
const { chromium } = require(process.env.PLAYWRIGHT);
const { pathToFileURL } = require("node:url");

(async () => {
    const browser = await chromium.launch({
        executablePath: process.env.CHROMIUM,
        chromiumSandbox: true,
        timeout: 6000,
    });
    try {
        const page = await browser.newPage();
        page.on("pageerror", error => console.error("Page error:", error));
        await page.goto(pathToFileURL(process.argv[2]).href);
        await page.waitForFunction(() => document.body.textContent !== "WGSL pending", { polling: 50 }, { timeout: 8000 });
        const status = await page.locator("body").textContent();
        console.log(status);
        if (!status.startsWith("WGSL PASS ") && !status.startsWith("WGSL UNAVAILABLE ")) process.exitCode = 1;
    } finally {
        await browser.close();
    }
})().catch(error => {
    console.error(error);
    process.exitCode = 1;
});
JAVASCRIPT
fi
sha256sum "$output/"{gather.wgsl,gather.json,synth-scores}
