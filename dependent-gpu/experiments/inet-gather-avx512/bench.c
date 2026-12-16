#define _DEFAULT_SOURCE
/* Use the production packing, JIT, allocation and rewrite/link scheduling. */
#include "avx512_shim.c"
#include <sys/mman.h>

enum { BASELINE, HANDWRITTEN, VARIANTS };
enum { SAMPLES = 25, MAX_STEPS = 32 };

static const char *names[] = {"emitted", "intrinsics"};

typedef struct {
    AvxCtx *ctx;
    AvxINetProg *program[VARIANTS];
} Bench;

typedef struct {
    char *mapping;
    uint32_t *words;
    size_t size;
} Guarded;

static Guarded guarded_words(size_t count)
{
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    char *map = mmap(NULL, page * 2, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED || count * 4 > page ||
        mprotect(map + page, page, PROT_NONE) != 0) {
        perror("guarded_words");
        exit(1);
    }
    return (Guarded){map, (uint32_t *)(map + page) - count, page * 2};
}

/* The scalar comparison reports raw packed words, including non-NUM results. */
static void scalar_root(const uint32_t *cells, uint32_t root, uint32_t *tag, uint32_t *val)
{
    uint32_t ep = cells[root * 4u + 1u];
    *tag = ep == UINT32_MAX ? 0u : cells[(ep >> 2) * 4u];
    *val = ep == UINT32_MAX ? 0u : cells[(ep >> 2) * 4u + 2u];
}

static int verify_guards(fn_avx_gather gather)
{
    const uint32_t lengths[] = {0, 1, 15, 16, 17, 31, 32, 63, 64, 65, 129};
    Guarded arena = guarded_words(128 * 4);
    for (uint32_t i = 0; i < 128; ++i) {
        arena.words[4 * i] = 0xBAD02000u + i;
        arena.words[4 * i + 1] = i % 3 == 0 ? UINT32_MAX : 4 * (19 + (71 * i % 109)) + i % 4;
        arena.words[4 * i + 2] = 0x9E3779B9u * i;
    }
    for (size_t j = 0; j < sizeof(lengths) / sizeof(*lengths); ++j) {
        uint32_t n = lengths[j];
        Guarded roots = guarded_words(n);
        Guarded tags = guarded_words(n);
        Guarded vals = guarded_words(n);
        for (uint32_t i = 0; i < n; ++i) roots.words[i] = (13 * i + 3) % 19;
        /* The second length selects the scalar path without huge allocation. */
        const uint32_t word_counts[] = {128 * 4, (uint32_t)INT32_MAX + 1};
        for (size_t w = 0; w < sizeof(word_counts) / sizeof(*word_counts); ++w) {
            for (uint32_t grid = 0; grid <= (n + 63) / 64; ++grid) {
                uint32_t count = n < grid * 64 ? n : grid * 64;
                for (uint32_t i = 0; i < n; ++i) tags.words[i] = vals.words[i] = UINT32_MAX;
                gather(grid, arena.words, word_counts[w], roots.words, n, tags.words, n, vals.words, n);
                for (uint32_t i = 0; i < n; ++i) {
                    uint32_t tag = UINT32_MAX, val = UINT32_MAX;
                    if (i < count) scalar_root(arena.words, roots.words[i], &tag, &val);
                    if (tag != tags.words[i] || val != vals.words[i]) return -1;
                }
            }
        }
        munmap(roots.mapping, roots.size);
        munmap(tags.mapping, tags.size);
        munmap(vals.mapping, vals.size);
    }
    munmap(arena.mapping, arena.size);
    return 0;
}

void bench_destroy(Bench *bench)
{
    if (!bench) return;
    for (int i = 0; i < VARIANTS; ++i) avx_inet_destroy(bench->program[i]);
    avx_ctx_destroy(bench->ctx);
    free(bench);
}

Bench *bench_create(const char *prep, const char *rewrite, const char *link,
                    const char *emitted, const char *intrinsics)
{
    if (!__builtin_cpu_supports("avx512f")) return NULL;
    Bench *bench = calloc(1, sizeof(*bench));
    if (!bench) return NULL;
    char info[256];
    bench->ctx = avx_ctx_create(info, sizeof(info));
    if (!bench->ctx) {
        bench_destroy(bench);
        return NULL;
    }
    printf("host,%s\n", info);
    const char *gather[] = {emitted, intrinsics};
    for (int i = 0; i < VARIANTS; ++i) {
        double compile;
        bench->program[i] = avx_inet_compile(bench->ctx, prep, rewrite, link, gather[i], &compile);
        if (!bench->program[i] || !bench->program[i]->fn_gather ||
            verify_guards(bench->program[i]->fn_gather) != 0) {
            bench_destroy(bench);
            return NULL;
        }
        printf("jit,%s,%.6f\n", names[i], compile);
        printf("guard_pages,%s,pass\n", names[i]);
    }
    fflush(stdout);
    return bench;
}

static int valid_numeric(uint32_t n, const uint32_t *tags, const uint32_t *vals,
                         const uint32_t *expected)
{
    for (uint32_t i = 0; i < n; ++i)
        if (tags[i] != 4u || vals[i] != expected[i]) {
            fprintf(stderr, "root %u: got (tag=%u, payload=%08x), expected NUM %08x\n",
                    i, tags[i], vals[i], expected[i]);
            return 0;
        }
    return 1;
}

__attribute__((noipa))
static void pack(uint32_t n, const uint32_t *tags, const uint32_t *ports, uint32_t *scratch)
{
    avx_pack_cells(n, tags, ports, scratch);
}

int bench_net(Bench *bench, const uint32_t *dims, const uint32_t *tags,
              const uint32_t *ports, const uint32_t *active, const uint32_t *scalar,
              const uint32_t *roots, const uint32_t *expected)
{
    uint32_t ncells = dims[0], book = dims[1], nactive = dims[2], nscalar = dims[3], n = dims[4];
    uint32_t space = ncells * 8 + 64, pairs = ncells * 4 + 64;
    uint32_t grid = (n + 63u) / 64u;
    uint32_t *scratch = malloc((size_t)ncells * 16);
    uint32_t *out_tags = malloc((size_t)n * 4);
    uint32_t *out_vals = malloc((size_t)n * 4);
    int status = -1;
    if (!scratch || !out_tags || !out_vals) goto done;

    for (int sample = -1; sample < SAMPLES; ++sample) {
        uint32_t counts[VARIANTS][3];
        for (int order = 0; order < VARIANTS; ++order) {
            int k = (order + (sample >= 0 ? sample % 2 : 0)) % VARIANTS;
            double reduction, e2e;
            uint32_t *stat = counts[k];
            double t = avx_now_ms();
            int rc = avx_inet_exec_roots(bench->program[k], space, book, ncells, pairs,
                         nactive, 4, MAX_STEPS, tags, ports, active, scalar, nscalar,
                         roots, n, out_tags, out_vals, &stat[0], &stat[1], &stat[2],
                         &reduction, &e2e);
            double wall = avx_now_ms() - t;
            if (rc != 0 || stat[1] >= MAX_STEPS || stat[2] == 0 ||
                !valid_numeric(n, out_tags, out_vals, expected)) goto done;
            printf("native,%u,%d,%s,%.6f,%.6f,%.6f,%u,%u,%u\n", n, sample, names[k],
                   wall, e2e, reduction, stat[0], stat[1], stat[2]);
        }
        if (memcmp(counts[0], counts[1], sizeof(counts[0])) != 0) goto done;

        int pack_reps = n == 17 ? 512 : 32;
        double t = avx_now_ms();
        for (int i = 0; i < pack_reps; ++i) pack(ncells, tags, ports, scratch);
        printf("pack,%u,%d,%.6f\n", n, sample, (avx_now_ms() - t) / pack_reps);

        /* Isolated timings share exactly the same completed arena. */
        const uint32_t *cells = bench->program[BASELINE]->cells;
        for (int order = 0; order < VARIANTS; ++order) {
            int k = (order + (sample >= 0 ? sample % 2 : 0)) % VARIANTS;
            fn_avx_gather gather = bench->program[k]->fn_gather;
            int reps = sample < 0 ? 1 : (n == 17 ? 4096 : 256);
            t = avx_now_ms();
            for (int i = 0; i < reps; ++i)
                gather(grid, cells, space * 4, roots, n, out_tags, n, out_vals, n);
            double one = (avx_now_ms() - t) / reps;
            if (!valid_numeric(n, out_tags, out_vals, expected)) goto done;
            printf("gather,%u,%d,%s,%.9f\n", n, sample, names[k], one);
        }
    }
    status = 0;
    fflush(stdout);

done:
    free(scratch);
    free(out_tags);
    free(out_vals);
    return status;
}
