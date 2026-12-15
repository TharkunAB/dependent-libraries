/* Minimal x86-64 AVX-512 + OpenMP CPU compute shim.
 * Compiles emitted C99 kernels into a cached shared library via gcc and loads
 * them with dlopen so binaries link with zero extra library dependencies.
 */

#define _POSIX_C_SOURCE 200809L

#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static double avx_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1.0e-6;
}

typedef struct AvxCtx {
    int n_threads;
    int has_avx512;
} AvxCtx;

AvxCtx *avx_ctx_create(char *info_buf, size_t info_cap) {
    /* Pin libgomp globally with RTLD_NODELETE so OpenMP worker threads remain
     * mapped across dlclose() of dynamically compiled kernel shared objects. */
    (void)dlopen("libgomp.so.1", RTLD_NOW | RTLD_GLOBAL | RTLD_NODELETE);
    AvxCtx *c = (AvxCtx *)calloc(1, sizeof(AvxCtx));
    if (!c) return NULL;
    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    c->n_threads = (ncpu > 0) ? (int)ncpu : 1;

    char model[128] = "x86-64 CPU";
    int has512 = 0;
    FILE *f = fopen("/proc/cpuinfo", "rb");
    if (f) {
        char line[1024];
        int got_model = 0;
        while (fgets(line, sizeof(line), f)) {
            if (!got_model && strncmp(line, "model name", 10) == 0) {
                char *colon = strchr(line, ':');
                if (colon) {
                    colon++;
                    while (*colon == ' ' || *colon == '\t') colon++;
                    size_t len = strcspn(colon, "\r\n");
                    if (len >= sizeof(model)) len = sizeof(model) - 1;
                    memcpy(model, colon, len);
                    model[len] = '\0';
                    got_model = 1;
                }
            }
            if (!has512 && strncmp(line, "flags", 5) == 0) {
                if (strstr(line, "avx512f") != NULL) has512 = 1;
            }
            if (got_model && has512) break;
        }
        fclose(f);
    }
    c->has_avx512 = has512;

    if (info_buf && info_cap > 0) {
        snprintf(info_buf, info_cap, "%s [%s / OpenMP %dT] (gcc -O3 -march=native)",
                 model, has512 ? "AVX-512" : "SIMD", c->n_threads);
    }
    return c;
}

void avx_ctx_destroy(AvxCtx *c) {
    free(c);
}

static void *compile_and_load_so(const char *c_src, int has_avx512, char *so_path_out, size_t so_cap) {
    char tmpdir[] = "/tmp/dgpu_avx_XXXXXX";
    if (!mkdtemp(tmpdir)) return NULL;

    char c_path[256], so_path[256];
    snprintf(c_path, sizeof(c_path), "%s/kernel.c", tmpdir);
    snprintf(so_path, sizeof(so_path), "%s/kernel.so", tmpdir);

    FILE *f = fopen(c_path, "wb");
    if (!f) { rmdir(tmpdir); return NULL; }
    fwrite(c_src, 1, strlen(c_src), f);
    fclose(f);

    pid_t pid = fork();
    if (pid == 0) {
        if (has_avx512) {
            execlp("gcc", "gcc", "-std=gnu11", "-O3", "-march=native",
                   "-mavx512f", "-mavx512dq", "-mavx512bw", "-mavx512vl",
                   "-fopenmp", "-shared", "-fPIC",
                   c_path, "-o", so_path, "-lgomp", "-lm", (char *)NULL);
        } else {
            execlp("gcc", "gcc", "-std=gnu11", "-O3", "-march=native",
                   "-fopenmp", "-shared", "-fPIC",
                   c_path, "-o", so_path, "-lgomp", "-lm", (char *)NULL);
        }
        _exit(127);
    }
    int status = 0;
    if (pid < 0 || waitpid(pid, &status, 0) < 0 || !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        unlink(c_path);
        rmdir(tmpdir);
        return NULL;
    }

    void *handle = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
    unlink(c_path);
    unlink(so_path);
    rmdir(tmpdir);
    if (!handle) {
        fprintf(stderr, "avx512_shim: dlopen failed: %s\n", dlerror());
        return NULL;
    }
    if (so_path_out && so_cap > 0) so_path_out[0] = '\0';
    return handle;
}

typedef void (*fn_avx_2)(uint32_t, void *, uint32_t, void *, uint32_t);
typedef void (*fn_avx_3)(uint32_t, void *, uint32_t, void *, uint32_t, void *, uint32_t);
typedef void (*fn_avx_4)(uint32_t, void *, uint32_t, void *, uint32_t, void *, uint32_t, void *, uint32_t);

int avx_run_compute(
    AvxCtx *c,
    const char *c_src,
    const char *entry_point,
    uint32_t grid_x,
    uint32_t num_bufs,
    const void *const *in_ptrs,
    const uint64_t *byte_sizes,
    const uint32_t *elem_counts,
    const uint32_t *is_rw,
    uint32_t out_idx,
    void *out_ptr,
    double *warm_ms_out
) {
    if (!c || !c_src || !entry_point || num_bufs < 2 || num_bufs > 4 || out_idx >= num_bufs) return -1;
    void *handle = compile_and_load_so(c_src, c->has_avx512, NULL, 0);
    if (!handle) return -2;
    void *sym = dlsym(handle, entry_point);
    if (!sym) { dlclose(handle); return -3; }

    void *bufs[4] = { NULL, NULL, NULL, NULL };
    int rc = 0;
    for (uint32_t i = 0; i < num_bufs; ++i) {
        size_t sz = (size_t)(byte_sizes[i] < 64 ? 64 : byte_sizes[i]);
        size_t aligned_sz = (sz + 63u) & ~(size_t)63u;
        bufs[i] = aligned_alloc(64u, aligned_sz);
        if (!bufs[i]) { rc = -4; break; }
        memset(bufs[i], 0, aligned_sz);
        if (in_ptrs[i] != NULL && byte_sizes[i] > 0) {
            memcpy(bufs[i], in_ptrs[i], (size_t)byte_sizes[i]);
        }
    }

    if (rc == 0) {
        for (int pass = 0; pass < 2; ++pass) {
            if (pass == 1) {
                for (uint32_t i = 0; i < num_bufs; ++i) {
                    if (is_rw[i]) {
                        if (in_ptrs[i] != NULL && byte_sizes[i] > 0) {
                            memcpy(bufs[i], in_ptrs[i], (size_t)byte_sizes[i]);
                        } else if (byte_sizes[i] > 0) {
                            memset(bufs[i], 0, (size_t)byte_sizes[i]);
                        }
                    }
                }
            }
            double t0 = avx_now_ms();
            if (num_bufs == 2) {
                ((fn_avx_2)sym)(grid_x, bufs[0], elem_counts[0], bufs[1], elem_counts[1]);
            } else if (num_bufs == 3) {
                ((fn_avx_3)sym)(grid_x, bufs[0], elem_counts[0], bufs[1], elem_counts[1], bufs[2], elem_counts[2]);
            } else {
                ((fn_avx_4)sym)(grid_x, bufs[0], elem_counts[0], bufs[1], elem_counts[1], bufs[2], elem_counts[2], bufs[3], elem_counts[3]);
            }
            double t1 = avx_now_ms();
            if (pass == 1 && warm_ms_out) *warm_ms_out = t1 - t0;
        }
        if (byte_sizes[out_idx] > 0) {
            memcpy(out_ptr, bufs[out_idx], (size_t)byte_sizes[out_idx]);
        }
    }

    for (uint32_t i = 0; i < num_bufs; ++i) free(bufs[i]);
    dlclose(handle);
    return rc;
}

/* --------------------------------------------------------------------------
 * Reusable Compiled Interaction Calculus CPU OpenMP/AVX-512 Handle
 * -------------------------------------------------------------------------- */

#define AVX_INET_CTR_FREEPTR    0
#define AVX_INET_CTR_NEXTACT   32
#define AVX_INET_CTR_ACTIN     64
#define AVX_INET_CTR_INTERS    96
#define AVX_INET_CTR_BOOKEND  128
#define AVX_INET_CTR_STEPID   160
#define AVX_INET_CTR_TOUCHED  192
#define AVX_INET_CTR_OLDFP    224
#define AVX_INET_CTR_LOOPMAX  256
#define AVX_INET_CTR_ACTTH    288
#define AVX_INET_CTR_PARITY   320
#define AVX_INET_CTR_SOFTLIM  352
#define AVX_INET_CTR_FHEAD    384
#define AVX_INET_CTR_FAVAIL   416
#define AVX_INET_CTR_FPOP     448
#define AVX_INET_CTR_FTAIL    480
#define AVX_INET_CTR_FPUSH    512
#define AVX_INET_CTR_RINGCAP  544
#define AVX_INET_CTR_LEN      576

static inline uint32_t avx_pack_gpu_ep(uint32_t ep) {
    return (ep >= 0xFFFFFFFEu) ? ep : (ep + 1u);
}

static inline uint32_t avx_unpack_host_ep(uint32_t ep) {
    return (ep >= 0xFFFFFFFEu) ? ep : (ep - 1u);
}

static void avx_pack_cells(uint32_t n, const uint32_t *tags_in, const uint32_t *ports_in, uint32_t *cells_out) {
    for (uint32_t c = 0; c < n; ++c) {
        uint32_t ht = tags_in[c];
        uint32_t p0 = ports_in[c * 4u + 0u];
        uint32_t p1 = ports_in[c * 4u + 1u];
        uint32_t p2 = ports_in[c * 4u + 2u];
        uint32_t p3 = ports_in[c * 4u + 3u];
        uint32_t gt, w1, w2, w3;
        w1 = avx_pack_gpu_ep(p0);
        if (ht == 5u) {
            gt = 32u + p3; w2 = avx_pack_gpu_ep(p1); w3 = avx_pack_gpu_ep(p2);
        } else if (ht == 6u) {
            gt = 5u; w2 = avx_pack_gpu_ep(p1); w3 = avx_pack_gpu_ep(p2);
        } else if (ht == 7u) {
            gt = 6u; w2 = p3; w3 = 0u;
        } else if (ht == 8u) {
            gt = 7u; w2 = avx_pack_gpu_ep(p1); w3 = p3;
        } else if (ht == 9u) {
            gt = 8u; w2 = avx_pack_gpu_ep(p1); w3 = p3;
        } else if (ht == 10u) {
            gt = 64u + p3; w2 = avx_pack_gpu_ep(p1); w3 = avx_pack_gpu_ep(p2);
        } else if (ht == 4u) {
            gt = 4u; w2 = p3; w3 = 0u;
        } else if (ht >= 16u && ht < 32u) {
            gt = ht; w2 = avx_pack_gpu_ep(p1); w3 = p3;
        } else if (ht >= 32u && ht < 48u) {
            gt = ht + 16u; w2 = avx_pack_gpu_ep(p1); w3 = p3;
        } else if (ht >= 64u && ht != 0xFFFFFFFEu) {
            gt = ht + 64u; w2 = avx_pack_gpu_ep(p1); w3 = avx_pack_gpu_ep(p2);
        } else {
            gt = ht; w2 = avx_pack_gpu_ep(p1); w3 = avx_pack_gpu_ep(p2);
        }
        cells_out[c * 4u + 0u] = gt;
        cells_out[c * 4u + 1u] = w1;
        cells_out[c * 4u + 2u] = w2;
        cells_out[c * 4u + 3u] = w3;
    }
}

static void avx_unpack_cells(uint32_t n, const uint32_t *cells_in, uint32_t *tags_out, uint32_t *ports_out) {
    for (uint32_t c = 0; c < n; ++c) {
        uint32_t gt = cells_in[c * 4u + 0u];
        uint32_t w1 = cells_in[c * 4u + 1u];
        uint32_t w2 = cells_in[c * 4u + 2u];
        uint32_t w3 = cells_in[c * 4u + 3u];
        uint32_t ht, p0, p1, p2, p3;
        p0 = avx_unpack_host_ep(w1);
        if (gt >= 32u && gt < 48u) {
            ht = 5u; p1 = avx_unpack_host_ep(w2); p2 = avx_unpack_host_ep(w3); p3 = gt - 32u;
        } else if (gt >= 48u && gt < 64u) {
            ht = gt - 16u; p1 = avx_unpack_host_ep(w2); p2 = 0xFFFFFFFFu; p3 = w3;
        } else if (gt >= 64u && gt < 80u) {
            ht = 10u; p1 = avx_unpack_host_ep(w2); p2 = avx_unpack_host_ep(w3); p3 = gt - 64u;
        } else if (gt == 5u) {
            ht = 6u; p1 = avx_unpack_host_ep(w2); p2 = avx_unpack_host_ep(w3); p3 = 0u;
        } else if (gt == 6u) {
            ht = 7u; p1 = 0xFFFFFFFFu; p2 = 0xFFFFFFFFu; p3 = w2;
        } else if (gt == 7u) {
            ht = 8u; p1 = avx_unpack_host_ep(w2); p2 = 0xFFFFFFFFu; p3 = w3;
        } else if (gt == 8u) {
            ht = 9u; p1 = avx_unpack_host_ep(w2); p2 = 0xFFFFFFFFu; p3 = w3;
        } else if (gt == 4u) {
            ht = 4u; p1 = 0xFFFFFFFFu; p2 = 0xFFFFFFFFu; p3 = w2;
        } else if (gt >= 16u && gt < 32u) {
            ht = gt; p1 = avx_unpack_host_ep(w2); p2 = 0xFFFFFFFFu; p3 = w3;
        } else if (gt >= 128u && gt != 0xFFFFFFFEu) {
            ht = gt - 64u; p1 = avx_unpack_host_ep(w2); p2 = avx_unpack_host_ep(w3); p3 = 0u;
        } else {
            ht = gt; p1 = avx_unpack_host_ep(w2); p2 = avx_unpack_host_ep(w3); p3 = 0u;
        }
        tags_out[c] = ht;
        ports_out[c * 4u + 0u] = p0;
        ports_out[c * 4u + 1u] = p1;
        ports_out[c * 4u + 2u] = p2;
        ports_out[c * 4u + 3u] = p3;
    }
}

typedef void (*fn_avx_prep)(uint32_t, uint32_t *, uint32_t);
typedef void (*fn_avx_rw)(
    uint32_t,
    uint32_t *, uint32_t,
    const uint32_t *, uint32_t,
    uint32_t *, uint32_t,
    uint32_t *, uint32_t,
    uint32_t *, uint32_t,
    uint32_t *, uint32_t,
    const uint32_t *, uint32_t);
typedef void (*fn_avx_lk)(
    uint32_t,
    uint32_t *, uint32_t,
    uint32_t *, uint32_t,
    uint32_t *, uint32_t,
    const uint32_t *, uint32_t,
    const uint32_t *, uint32_t);
typedef void (*fn_avx_gather)(
    uint32_t,
    const uint32_t *, uint32_t,
    const uint32_t *, uint32_t,
    uint32_t *, uint32_t,
    uint32_t *, uint32_t);

typedef struct AvxINetProg {
    AvxCtx *ctx;
    void *so;
    fn_avx_prep fn_prep;
    fn_avx_rw fn_rw;
    fn_avx_lk fn_lk;
    fn_avx_gather fn_gather;
    uint32_t cap_cells;
    uint32_t cap_pairs;
    uint32_t cap_scalar;
    uint32_t seen_epoch;
    uint32_t *cells;
    uint32_t *actA;
    uint32_t *actB;
    uint32_t *ctrs;
    uint32_t *touched;
    uint32_t *seen;
    uint32_t *free_ring;
    uint32_t *scalar;
} AvxINetProg;

static int avx_inet_ensure_arena(AvxINetProg *p, uint32_t max_cells, uint32_t max_pairs, uint32_t scalar_len) {
    uint32_t want_sc = scalar_len < 4096u ? 4096u : scalar_len;
    if (p->cap_cells >= max_cells && p->cap_pairs >= max_pairs && p->cap_scalar >= want_sc && p->ctrs != NULL) {
        return 0;
    }
    free(p->cells); p->cells = NULL;
    free(p->actA); p->actA = NULL;
    free(p->actB); p->actB = NULL;
    free(p->ctrs); p->ctrs = NULL;
    free(p->touched); p->touched = NULL;
    free(p->seen); p->seen = NULL;
    free(p->free_ring); p->free_ring = NULL;
    free(p->scalar); p->scalar = NULL;
    p->cap_cells = 0; p->cap_pairs = 0; p->cap_scalar = 0; p->seen_epoch = 0;

    p->cells = (uint32_t *)malloc((size_t)max_cells * 16u);
    p->actA = (uint32_t *)malloc((size_t)max_pairs * 8u);
    p->actB = (uint32_t *)malloc((size_t)max_pairs * 8u);
    p->ctrs = (uint32_t *)calloc(AVX_INET_CTR_LEN, 4u);
    p->touched = (uint32_t *)malloc((size_t)max_cells * 4u);
    p->seen = (uint32_t *)calloc((size_t)max_cells, 4u);
    p->free_ring = (uint32_t *)malloc((size_t)max_cells * 4u);
    p->scalar = (uint32_t *)calloc((size_t)want_sc, 4u);
    if (!p->cells || !p->actA || !p->actB || !p->ctrs || !p->touched || !p->seen || !p->free_ring || !p->scalar) {
        return -6;
    }
    p->cap_cells = max_cells;
    p->cap_pairs = max_pairs;
    p->cap_scalar = want_sc;
    return 0;
}

AvxINetProg *avx_inet_compile(
    AvxCtx *c,
    const char *prep_c,
    const char *rw_c,
    const char *lk_c,
    const char *gather_c,
    double *compile_ms_out
) {
    if (!c || !prep_c || !rw_c || !lk_c) return NULL;
    double t0 = avx_now_ms();
    size_t l0 = strlen(prep_c), l1 = strlen(rw_c), l2 = strlen(lk_c);
    size_t l3 = gather_c ? strlen(gather_c) : 0;
    char *comb = (char *)malloc(l0 + l1 + l2 + l3 + 32);
    if (!comb) return NULL;
    size_t off = 0;
    memcpy(comb + off, prep_c, l0); off += l0; comb[off++] = '\n';
    memcpy(comb + off, rw_c, l1); off += l1; comb[off++] = '\n';
    memcpy(comb + off, lk_c, l2); off += l2;
    if (gather_c && l3 > 0) { comb[off++] = '\n'; memcpy(comb + off, gather_c, l3); off += l3; }
    comb[off] = '\0';

    void *so = compile_and_load_so(comb, c->has_avx512, NULL, 0);
    free(comb);
    if (!so) return NULL;

    AvxINetProg *p = (AvxINetProg *)calloc(1, sizeof(AvxINetProg));
    if (!p) { dlclose(so); return NULL; }
    p->ctx = c;
    p->so = so;
    p->fn_prep = (fn_avx_prep)dlsym(so, "inet_step_prep");
    p->fn_rw = (fn_avx_rw)dlsym(so, "inet_rewrite");
    p->fn_lk = (fn_avx_lk)dlsym(so, "inet_link_discover");
    if (gather_c && l3 > 0) {
        p->fn_gather = (fn_avx_gather)dlsym(so, "inet_gather_roots");
    }
    if (!p->fn_prep || !p->fn_rw || !p->fn_lk) {
        dlclose(so);
        free(p);
        return NULL;
    }
    if (compile_ms_out) *compile_ms_out = avx_now_ms() - t0;
    return p;
}

void avx_inet_destroy(AvxINetProg *p) {
    if (!p) return;
    free(p->cells);
    free(p->actA);
    free(p->actB);
    free(p->ctrs);
    free(p->touched);
    free(p->seen);
    free(p->free_ring);
    free(p->scalar);
    if (p->so) dlclose(p->so);
    free(p);
}

static int avx_inet_loop(
    AvxINetProg *p,
    uint32_t max_cells,
    uint32_t book_end,
    uint32_t init_cells,
    uint32_t max_pairs,
    uint32_t init_active,
    uint32_t max_supersteps,
    const uint32_t *tags_in,
    const uint32_t *ports_in,
    const uint32_t *active_in,
    const uint32_t *scalar_in,
    uint32_t scalar_len,
    uint32_t *out_final_cells,
    uint32_t *out_supersteps,
    uint32_t *out_interactions,
    double *out_compute_ms
) {
    int rc = avx_inet_ensure_arena(p, max_cells, max_pairs, scalar_len);
    if (rc != 0) return rc;

    if (p->seen_epoch > 0xFFFF0000u - max_supersteps) {
        memset(p->seen, 0, (size_t)p->cap_cells * 4u);
        p->seen_epoch = 0u;
    }
    uint32_t step_id0 = p->seen_epoch;

    if (init_cells > 0) avx_pack_cells(init_cells, tags_in, ports_in, p->cells);
    if (init_active > 0) memcpy(p->actA, active_in, (size_t)init_active * 8u);
    if (scalar_len > 0 && scalar_in != NULL) memcpy(p->scalar, scalar_in, (size_t)scalar_len * 4u);

    memset(p->ctrs, 0, (size_t)AVX_INET_CTR_LEN * 4u);
    p->ctrs[AVX_INET_CTR_FREEPTR] = init_cells;
    p->ctrs[AVX_INET_CTR_NEXTACT] = init_active;
    p->ctrs[AVX_INET_CTR_BOOKEND] = book_end;
    p->ctrs[AVX_INET_CTR_STEPID] = step_id0;
    p->ctrs[AVX_INET_CTR_OLDFP] = init_cells;
    p->ctrs[AVX_INET_CTR_LOOPMAX] = max_supersteps;
    p->ctrs[AVX_INET_CTR_ACTTH] = 0xFFFFFFFFu;
    p->ctrs[AVX_INET_CTR_SOFTLIM] = max_cells;
    p->ctrs[AVX_INET_CTR_RINGCAP] = max_cells;

    uint32_t len_cells = max_cells * 4u;
    uint32_t len_act = max_pairs * 2u;
    uint32_t len_ctrs = AVX_INET_CTR_LEN;
    uint32_t len_touched = max_cells;
    uint32_t len_scalar = p->cap_scalar;

    uint32_t cur_active = init_active;
    double tg0 = avx_now_ms();
    uint32_t step = 0u;
    while (cur_active > 0u && step < max_supersteps) {
        uint32_t par = step & 1u;
        uint32_t *act_in = par ? p->actB : p->actA;
        uint32_t *act_out = par ? p->actA : p->actB;

        p->fn_prep(1u, p->ctrs, len_ctrs);
        /* Keep atomic-heavy Interaction Calculus supersteps on 1 Zen 4 core (grid=1)
         * to keep all counter atomics L1-resident with zero cross-CCD ping-pong. */
        p->fn_rw(1u, p->cells, len_cells, act_in, len_act, p->ctrs, len_ctrs,
                 p->touched, len_touched, p->seen, len_touched,
                 p->free_ring, len_touched, p->scalar, len_scalar);
        p->fn_lk(1u, p->cells, len_cells, act_out, len_act, p->ctrs, len_ctrs,
                 p->touched, len_touched, p->free_ring, len_touched);

        cur_active = p->ctrs[AVX_INET_CTR_NEXTACT];
        ++step;
        if (p->ctrs[AVX_INET_CTR_FREEPTR] > max_cells || cur_active > max_pairs) {
            rc = -8;
            break;
        }
    }
    double tg1 = avx_now_ms();

    uint32_t exact_steps = p->ctrs[AVX_INET_CTR_STEPID] - step_id0;
    p->seen_epoch = step_id0 + exact_steps + 1u;
    if (out_final_cells) *out_final_cells = p->ctrs[AVX_INET_CTR_FREEPTR];
    if (out_supersteps) *out_supersteps = exact_steps;
    if (out_interactions) *out_interactions = p->ctrs[AVX_INET_CTR_INTERS];
    if (out_compute_ms) *out_compute_ms = tg1 - tg0;
    return rc;
}

int avx_inet_exec_roots(
    AvxINetProg *p,
    uint32_t max_cells,
    uint32_t book_end,
    uint32_t init_cells,
    uint32_t max_pairs,
    uint32_t init_active,
    uint32_t max_alloc,
    uint32_t max_supersteps,
    const uint32_t *tags_in,
    const uint32_t *ports_in,
    const uint32_t *active_in,
    const uint32_t *scalar_in,
    uint32_t scalar_len,
    const uint32_t *root_cells,
    uint32_t num_roots,
    uint32_t *root_tags_out,
    uint32_t *root_vals_out,
    uint32_t *out_final_cells,
    uint32_t *out_supersteps,
    uint32_t *out_interactions,
    double *out_gpu_ms,
    double *out_e2e_ms
) {
    if (!p || max_cells == 0 || max_pairs == 0) return -1;
    (void)max_alloc;
    int prep = avx_inet_ensure_arena(p, max_cells, max_pairs, scalar_len);
    if (prep != 0) return prep;

    double t0 = avx_now_ms();
    uint32_t final_cells = 0u;
    int rc = avx_inet_loop(
        p, max_cells, book_end, init_cells, max_pairs, init_active,
        max_supersteps, tags_in, ports_in, active_in, scalar_in, scalar_len,
        &final_cells, out_supersteps, out_interactions, out_gpu_ms
    );
    if (rc == 0 && num_roots > 0) {
        if (p->fn_gather) {
            uint32_t g = (num_roots + 63u) / 64u;
            p->fn_gather(g, p->cells, max_cells * 4u, root_cells, num_roots,
                         root_tags_out, num_roots, root_vals_out, num_roots);
        } else {
            for (uint32_t i = 0; i < num_roots; ++i) {
                uint32_t ep0 = p->cells[root_cells[i] * 4u + 1u];
                if (ep0 == 0xFFFFFFFFu) {
                    root_tags_out[i] = 0u;
                    root_vals_out[i] = 0u;
                } else {
                    uint32_t res_c = ep0 >> 2;
                    root_tags_out[i] = p->cells[res_c * 4u + 0u];
                    root_vals_out[i] = p->cells[res_c * 4u + 2u];
                }
            }
        }
    }
    double t1 = avx_now_ms();
    if (out_final_cells) *out_final_cells = final_cells;
    if (out_e2e_ms) *out_e2e_ms = t1 - t0;
    return rc;
}

int avx_run_inet(
    AvxCtx *c,
    const char *prep_c,
    const char *rw_c,
    const char *lk_c,
    uint32_t max_cells,
    uint32_t book_end,
    uint32_t init_cells,
    uint32_t max_pairs,
    uint32_t init_active,
    uint32_t max_alloc,
    uint32_t max_supersteps,
    uint32_t *tags_io,
    uint32_t *ports_io,
    const uint32_t *active_in,
    const uint32_t *scalar_in,
    uint32_t scalar_len,
    uint32_t *out_final_cells,
    uint32_t *out_supersteps,
    uint32_t *out_interactions,
    double *out_reduce_ms
) {
    (void)max_alloc;
    AvxINetProg *p = avx_inet_compile(c, prep_c, rw_c, lk_c, NULL, NULL);
    if (!p) return -3;
    uint32_t cur_cells = 0u;
    int rc = avx_inet_loop(
        p, max_cells, book_end, init_cells, max_pairs, init_active,
        max_supersteps, tags_io, ports_io, active_in, scalar_in, scalar_len,
        &cur_cells, out_supersteps, out_interactions, out_reduce_ms
    );
    if (rc == 0 && cur_cells > 0) {
        avx_unpack_cells(cur_cells, p->cells, tags_io, ports_io);
    }
    if (out_final_cells) *out_final_cells = cur_cells;
    avx_inet_destroy(p);
    return rc;
}

/* --------------------------------------------------------------------------
 * Reusable Compiled DeltaNet Looped Transformer VM AVX-512 Handle
 * -------------------------------------------------------------------------- */

typedef void (*fn_avx_dvm)(
    uint32_t,
    const uint32_t *, uint32_t,
    const uint32_t *, uint32_t,
    uint32_t *, uint32_t);

typedef struct AvxDeltaVMProg {
    AvxCtx *ctx;
    void *so;
    fn_avx_dvm fn;
} AvxDeltaVMProg;

AvxDeltaVMProg *avx_dvm_compile(AvxCtx *c, const char *c_src, const char *entry, double *out_compile_ms) {
    if (!c || !c_src || !entry) return NULL;
    double t0 = avx_now_ms();
    void *so = compile_and_load_so(c_src, c->has_avx512, NULL, 0);
    if (!so) return NULL;
    fn_avx_dvm fn = (fn_avx_dvm)dlsym(so, entry);
    if (!fn) { dlclose(so); return NULL; }
    AvxDeltaVMProg *p = (AvxDeltaVMProg *)calloc(1, sizeof(AvxDeltaVMProg));
    if (!p) { dlclose(so); return NULL; }
    p->ctx = c;
    p->so = so;
    p->fn = fn;
    if (out_compile_ms) *out_compile_ms = avx_now_ms() - t0;
    return p;
}

void avx_dvm_destroy(AvxDeltaVMProg *p) {
    if (!p) return;
    if (p->so) dlclose(p->so);
    free(p);
}

int avx_dvm_exec(
    AvxDeltaVMProg *p,
    uint32_t batch,
    uint32_t dk,
    uint32_t ticks,
    uint32_t w_stride,
    const uint32_t *weights,
    uint32_t w_len,
    uint32_t *state_io,
    uint32_t state_len,
    double *out_gpu_ms,
    double *out_e2e_ms
) {
    if (!p || !weights || !state_io || batch == 0 || dk == 0 || w_len == 0 || state_len == 0) return -1;
    uint32_t params[4] = { batch, dk, ticks, w_stride };
    double t0 = avx_now_ms();
    p->fn((batch + 15u) / 16u, params, 4u, weights, w_len, state_io, state_len);
    double t1 = avx_now_ms();
    if (out_gpu_ms) *out_gpu_ms = t1 - t0;
    if (out_e2e_ms) *out_e2e_ms = t1 - t0;
    return 0;
}
