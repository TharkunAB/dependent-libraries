/* Minimal CUDA Driver API + nvcc --ptx compute shim (~150 lines).
 * Loads libcuda.so.1 dynamically via dlopen so binaries link without -lcuda
 * and remain runnable on CPU-only Vulkan CI machines.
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

static double cuda_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1.0e-6;
}

typedef int CUresult;
typedef int CUdevice;
typedef void *CUcontext;
typedef void *CUmodule;
typedef void *CUfunction;
typedef void *CUstream;
typedef void *CUevent;
typedef uint64_t CUdeviceptr;

typedef CUresult (*fn_cuInit)(unsigned int);
typedef CUresult (*fn_cuDeviceGet)(CUdevice *, int);
typedef CUresult (*fn_cuDeviceGetName)(char *, int, CUdevice);
typedef CUresult (*fn_cuDeviceGetAttribute)(int *, int, CUdevice);
typedef CUresult (*fn_cuCtxCreate_v2)(CUcontext *, unsigned int, CUdevice);
typedef CUresult (*fn_cuCtxDestroy_v2)(CUcontext);
typedef CUresult (*fn_cuModuleLoadData)(CUmodule *, const void *);
typedef CUresult (*fn_cuModuleUnload)(CUmodule);
typedef CUresult (*fn_cuModuleGetFunction)(CUfunction *, CUmodule, const char *);
typedef CUresult (*fn_cuMemAlloc_v2)(CUdeviceptr *, size_t);
typedef CUresult (*fn_cuMemFree_v2)(CUdeviceptr);
typedef CUresult (*fn_cuMemHostAlloc)(void **, size_t, unsigned int);
typedef CUresult (*fn_cuMemFreeHost)(void *);
typedef CUresult (*fn_cuMemsetD8_v2)(CUdeviceptr, unsigned char, size_t);
typedef CUresult (*fn_cuMemcpyHtoD_v2)(CUdeviceptr, const void *, size_t);
typedef CUresult (*fn_cuMemcpyDtoH_v2)(void *, CUdeviceptr, size_t);
typedef CUresult (*fn_cuLaunchKernel)(
    CUfunction, unsigned int, unsigned int, unsigned int,
    unsigned int, unsigned int, unsigned int,
    unsigned int, CUstream, void **, void **);
typedef CUresult (*fn_cuLaunchCooperativeKernel)(
    CUfunction, unsigned int, unsigned int, unsigned int,
    unsigned int, unsigned int, unsigned int,
    unsigned int, CUstream, void **);
typedef CUresult (*fn_cuOccupancyMaxActiveBlocksPerMultiprocessor)(
    int *, CUfunction, int, size_t);
typedef CUresult (*fn_cuCtxSynchronize)(void);
typedef CUresult (*fn_cuEventCreate)(CUevent *, unsigned int);
typedef CUresult (*fn_cuEventDestroy_v2)(CUevent);
typedef CUresult (*fn_cuEventRecord)(CUevent, CUstream);
typedef CUresult (*fn_cuEventSynchronize)(CUevent);
typedef CUresult (*fn_cuEventElapsedTime)(float *, CUevent, CUevent);

typedef struct CudaCtx {
    void *lib;
    CUdevice dev;
    CUcontext ctx;
    int sm_major;
    int sm_minor;
    int sm_count;
    int coop_launch;
    fn_cuInit cuInit;
    fn_cuDeviceGet cuDeviceGet;
    fn_cuDeviceGetName cuDeviceGetName;
    fn_cuDeviceGetAttribute cuDeviceGetAttribute;
    fn_cuCtxCreate_v2 cuCtxCreate;
    fn_cuCtxDestroy_v2 cuCtxDestroy;
    fn_cuModuleLoadData cuModuleLoadData;
    fn_cuModuleUnload cuModuleUnload;
    fn_cuModuleGetFunction cuModuleGetFunction;
    fn_cuMemAlloc_v2 cuMemAlloc;
    fn_cuMemFree_v2 cuMemFree;
    fn_cuMemHostAlloc cuMemHostAlloc;
    fn_cuMemFreeHost cuMemFreeHost;
    fn_cuMemsetD8_v2 cuMemsetD8;
    fn_cuMemcpyHtoD_v2 cuMemcpyHtoD;
    fn_cuMemcpyDtoH_v2 cuMemcpyDtoH;
    fn_cuLaunchKernel cuLaunchKernel;
    fn_cuLaunchCooperativeKernel cuLaunchCooperativeKernel;
    fn_cuOccupancyMaxActiveBlocksPerMultiprocessor cuOccupancyMaxActiveBlocks;
    fn_cuCtxSynchronize cuCtxSynchronize;
    fn_cuEventCreate cuEventCreate;
    fn_cuEventDestroy_v2 cuEventDestroy;
    fn_cuEventRecord cuEventRecord;
    fn_cuEventSynchronize cuEventSynchronize;
    fn_cuEventElapsedTime cuEventElapsedTime;
} CudaCtx;

static void *load_sym(void *lib, const char *name) {
    return dlsym(lib, name);
}

CudaCtx *cuda_ctx_create(char *info_buf, size_t info_cap) {
    void *lib = dlopen("/usr/lib/wsl/lib/libcuda.so.1", RTLD_LAZY);
    if (!lib) lib = dlopen("libcuda.so.1", RTLD_LAZY);
    if (!lib) {
        fprintf(stderr, "cuda_shim: dlopen(libcuda.so.1) failed: %s\n", dlerror());
        return NULL;
    }

    CudaCtx *c = (CudaCtx *)calloc(1, sizeof(CudaCtx));
    if (!c) { dlclose(lib); return NULL; }
    c->lib = lib;

    c->cuInit = (fn_cuInit)load_sym(lib, "cuInit");
    c->cuDeviceGet = (fn_cuDeviceGet)load_sym(lib, "cuDeviceGet");
    c->cuDeviceGetName = (fn_cuDeviceGetName)load_sym(lib, "cuDeviceGetName");
    c->cuDeviceGetAttribute = (fn_cuDeviceGetAttribute)load_sym(lib, "cuDeviceGetAttribute");
    c->cuCtxCreate = (fn_cuCtxCreate_v2)load_sym(lib, "cuCtxCreate_v2");
    c->cuCtxDestroy = (fn_cuCtxDestroy_v2)load_sym(lib, "cuCtxDestroy_v2");
    c->cuModuleLoadData = (fn_cuModuleLoadData)load_sym(lib, "cuModuleLoadData");
    c->cuModuleUnload = (fn_cuModuleUnload)load_sym(lib, "cuModuleUnload");
    c->cuModuleGetFunction = (fn_cuModuleGetFunction)load_sym(lib, "cuModuleGetFunction");
    c->cuMemAlloc = (fn_cuMemAlloc_v2)load_sym(lib, "cuMemAlloc_v2");
    c->cuMemFree = (fn_cuMemFree_v2)load_sym(lib, "cuMemFree_v2");
    c->cuMemHostAlloc = (fn_cuMemHostAlloc)load_sym(lib, "cuMemHostAlloc");
    c->cuMemFreeHost = (fn_cuMemFreeHost)load_sym(lib, "cuMemFreeHost");
    c->cuMemsetD8 = (fn_cuMemsetD8_v2)load_sym(lib, "cuMemsetD8_v2");
    c->cuMemcpyHtoD = (fn_cuMemcpyHtoD_v2)load_sym(lib, "cuMemcpyHtoD_v2");
    c->cuMemcpyDtoH = (fn_cuMemcpyDtoH_v2)load_sym(lib, "cuMemcpyDtoH_v2");
    c->cuLaunchKernel = (fn_cuLaunchKernel)load_sym(lib, "cuLaunchKernel");
    c->cuLaunchCooperativeKernel = (fn_cuLaunchCooperativeKernel)load_sym(lib, "cuLaunchCooperativeKernel");
    c->cuOccupancyMaxActiveBlocks = (fn_cuOccupancyMaxActiveBlocksPerMultiprocessor)load_sym(lib, "cuOccupancyMaxActiveBlocksPerMultiprocessor");
    c->cuCtxSynchronize = (fn_cuCtxSynchronize)load_sym(lib, "cuCtxSynchronize");
    c->cuEventCreate = (fn_cuEventCreate)load_sym(lib, "cuEventCreate");
    c->cuEventDestroy = (fn_cuEventDestroy_v2)load_sym(lib, "cuEventDestroy_v2");
    c->cuEventRecord = (fn_cuEventRecord)load_sym(lib, "cuEventRecord");
    c->cuEventSynchronize = (fn_cuEventSynchronize)load_sym(lib, "cuEventSynchronize");
    c->cuEventElapsedTime = (fn_cuEventElapsedTime)load_sym(lib, "cuEventElapsedTime");

    if (!c->cuInit || !c->cuDeviceGet || !c->cuCtxCreate || !c->cuLaunchKernel) {
        dlclose(lib);
        free(c);
        return NULL;
    }

    if (c->cuInit(0) != 0 || c->cuDeviceGet(&c->dev, 0) != 0 || c->cuCtxCreate(&c->ctx, 0, c->dev) != 0) {
        fprintf(stderr, "cuda_shim: CUDA driver initialization failed\n");
        dlclose(lib);
        free(c);
        return NULL;
    }

    char name[128] = "CUDA Device";
    if (c->cuDeviceGetName) c->cuDeviceGetName(name, (int)sizeof(name), c->dev);
    /* CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT = 16, COMPUTE_CAPABILITY = 75/76, COOPERATIVE_LAUNCH = 95 */
    c->sm_major = 8;
    c->sm_minor = 0;
    c->sm_count = 16;
    c->coop_launch = 0;
    if (c->cuDeviceGetAttribute) {
        c->cuDeviceGetAttribute(&c->sm_major, 75, c->dev);
        c->cuDeviceGetAttribute(&c->sm_minor, 76, c->dev);
        c->cuDeviceGetAttribute(&c->sm_count, 16, c->dev);
        c->cuDeviceGetAttribute(&c->coop_launch, 95, c->dev);
    }
    if (!c->cuLaunchCooperativeKernel || !c->cuOccupancyMaxActiveBlocks) {
        c->coop_launch = 0;
    }
    if (info_buf && info_cap > 0) {
        snprintf(info_buf, info_cap, "%s [CUDA Driver / SM %d.%d] (nvcc --ptx + libcuda.so.1)",
                 name, c->sm_major, c->sm_minor);
    }
    return c;
}

void cuda_ctx_destroy(CudaCtx *c) {
    if (!c) return;
    if (c->ctx && c->cuCtxDestroy) c->cuCtxDestroy(c->ctx);
    if (c->lib) dlclose(c->lib);
    free(c);
}

static char *compile_cuda_to_ptx(const char *cuda_src, int sm_major, int sm_minor) {
    char tmpdir[] = "/tmp/dgpu_cuda_XXXXXX";
    if (!mkdtemp(tmpdir)) return NULL;

    char cu_path[256], ptx_path[256], arch_flag[32];
    snprintf(cu_path, sizeof(cu_path), "%s/kernel.cu", tmpdir);
    snprintf(ptx_path, sizeof(ptx_path), "%s/kernel.ptx", tmpdir);
    snprintf(arch_flag, sizeof(arch_flag), "-arch=sm_%d%d", sm_major, sm_minor);

    FILE *f = fopen(cu_path, "wb");
    if (!f) { rmdir(tmpdir); return NULL; }
    fwrite(cuda_src, 1, strlen(cuda_src), f);
    fclose(f);

    pid_t pid = fork();
    if (pid == 0) {
        execl("/usr/bin/nvcc", "nvcc", "--ptx", "-O3", arch_flag, cu_path, "-o", ptx_path, (char *)NULL);
        _exit(127);
    }
    int status = 0;
    if (pid < 0 || waitpid(pid, &status, 0) < 0 || !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        unlink(cu_path);
        rmdir(tmpdir);
        return NULL;
    }

    FILE *pf = fopen(ptx_path, "rb");
    char *ptx = NULL;
    if (pf) {
        fseek(pf, 0, SEEK_END);
        long sz = ftell(pf);
        fseek(pf, 0, SEEK_SET);
        if (sz > 0) {
            ptx = (char *)malloc((size_t)sz + 1);
            if (ptx) {
                size_t got = fread(ptx, 1, (size_t)sz, pf);
                ptx[got] = '\0';
            }
        }
        fclose(pf);
    }
    unlink(ptx_path);
    unlink(cu_path);
    rmdir(tmpdir);
    return ptx;
}

int cuda_run_compute(
    CudaCtx *c,
    const char *cuda_src,
    const char *entry_point,
    uint32_t grid_x,
    uint32_t block_x,
    uint32_t num_bufs,
    const void *const *in_ptrs,
    const uint64_t *byte_sizes,
    const uint32_t *elem_counts,
    const uint32_t *is_rw,
    uint32_t out_idx,
    void *out_ptr,
    double *warm_ms_out
) {
    if (!c || !cuda_src || !entry_point || num_bufs == 0 || out_idx >= num_bufs) return -1;

    char *ptx = compile_cuda_to_ptx(cuda_src, c->sm_major, c->sm_minor);
    if (!ptx) {
        fprintf(stderr, "cuda_shim: nvcc --ptx compilation failed\n");
        return -2;
    }

    CUmodule mod = NULL;
    CUfunction fn = NULL;
    CUresult res = c->cuModuleLoadData(&mod, ptx);
    free(ptx);
    if (res != 0) {
        fprintf(stderr, "cuda_shim: cuModuleLoadData failed (%d)\n", res);
        return -3;
    }
    if (c->cuModuleGetFunction(&fn, mod, entry_point) != 0) {
        c->cuModuleUnload(mod);
        return -4;
    }

    CUdeviceptr *d_ptrs = (CUdeviceptr *)calloc(num_bufs, sizeof(CUdeviceptr));
    uint32_t *lens = (uint32_t *)calloc(num_bufs, sizeof(uint32_t));
    void **kargs = (void **)calloc(num_bufs * 2, sizeof(void *));
    if (!d_ptrs || !lens || !kargs) {
        free(d_ptrs); free(lens); free(kargs);
        c->cuModuleUnload(mod);
        return -5;
    }

    int rc = 0;
    for (uint32_t i = 0; i < num_bufs; ++i) {
        size_t sz = (size_t)(byte_sizes[i] < 4 ? 4 : byte_sizes[i]);
        if (c->cuMemAlloc(&d_ptrs[i], sz) != 0) { rc = -6; break; }
        if (in_ptrs[i] != NULL && byte_sizes[i] > 0) {
            c->cuMemcpyHtoD(d_ptrs[i], in_ptrs[i], (size_t)byte_sizes[i]);
        } else {
            c->cuMemsetD8(d_ptrs[i], 0, sz);
        }
        lens[i] = elem_counts[i];
        kargs[i * 2] = &d_ptrs[i];
        kargs[i * 2 + 1] = &lens[i];
    }

    CUevent ev_start = NULL, ev_stop = NULL;
    if (rc == 0) {
        c->cuEventCreate(&ev_start, 0);
        c->cuEventCreate(&ev_stop, 0);

        for (int pass = 0; pass < 2; ++pass) {
            if (pass == 1) {
                for (uint32_t i = 0; i < num_bufs; ++i) {
                    if (is_rw[i]) {
                        if (in_ptrs[i] != NULL && byte_sizes[i] > 0) {
                            c->cuMemcpyHtoD(d_ptrs[i], in_ptrs[i], (size_t)byte_sizes[i]);
                        } else {
                            c->cuMemsetD8(d_ptrs[i], 0, (size_t)(byte_sizes[i] < 4 ? 4 : byte_sizes[i]));
                        }
                    }
                }
                c->cuCtxSynchronize();
                c->cuEventRecord(ev_start, NULL);
            }
            if (c->cuLaunchKernel(fn, grid_x, 1, 1, block_x, 1, 1, 0, NULL, kargs, NULL) != 0) {
                rc = -7;
                break;
            }
            if (pass == 1) {
                c->cuEventRecord(ev_stop, NULL);
                c->cuEventSynchronize(ev_stop);
                float ms = 0.0f;
                c->cuEventElapsedTime(&ms, ev_start, ev_stop);
                if (warm_ms_out) *warm_ms_out = (double)ms;
            } else {
                c->cuCtxSynchronize();
            }
        }
    }

    if (rc == 0 && byte_sizes[out_idx] > 0) {
        if (c->cuMemcpyDtoH(out_ptr, d_ptrs[out_idx], (size_t)byte_sizes[out_idx]) != 0) {
            rc = -8;
        }
    }

    if (ev_start) c->cuEventDestroy(ev_start);
    if (ev_stop) c->cuEventDestroy(ev_stop);
    for (uint32_t i = 0; i < num_bufs; ++i) {
        if (d_ptrs[i]) c->cuMemFree(d_ptrs[i]);
    }
    free(d_ptrs);
    free(lens);
    free(kargs);
    c->cuModuleUnload(mod);
    return rc;
}

#define INET_CTR_FREEPTR    0
#define INET_CTR_NEXTACT   32
#define INET_CTR_ACTIN     64
#define INET_CTR_INTERS    96
#define INET_CTR_BOOKEND  128
#define INET_CTR_STEPID   160
#define INET_CTR_TOUCHED  192
#define INET_CTR_OLDFP    224
#define INET_CTR_LOOPMAX  256
#define INET_CTR_ACTTH    288
#define INET_CTR_PARITY   320
#define INET_CTR_SOFTLIM  352
#define INET_CTR_FHEAD    384
#define INET_CTR_FAVAIL   416
#define INET_CTR_FPOP     448
#define INET_CTR_FTAIL    480
#define INET_CTR_FPUSH    512
#define INET_CTR_RINGCAP  544
#define INET_CTR_LEN      576
#define INET_CTR_BYTES    (INET_CTR_LEN * 4)

static inline uint32_t cuda_pack_gpu_ep(uint32_t ep) {
    return (ep >= 0xFFFFFFFEu) ? ep : (ep + 1u);
}

static inline uint32_t cuda_unpack_host_ep(uint32_t ep) {
    return (ep >= 0xFFFFFFFEu) ? ep : (ep - 1u);
}

static void cuda_pack_cells(
    uint32_t n,
    const uint32_t *tags_in,
    const uint32_t *ports_in,
    uint32_t *cells_out
) {
    for (uint32_t c = 0; c < n; ++c) {
        uint32_t ht = tags_in[c];
        uint32_t p0 = ports_in[c * 4u + 0u];
        uint32_t p1 = ports_in[c * 4u + 1u];
        uint32_t p2 = ports_in[c * 4u + 2u];
        uint32_t p3 = ports_in[c * 4u + 3u];
        uint32_t gt, w1, w2, w3;
        w1 = cuda_pack_gpu_ep(p0);
        if (ht == 5u) {
            gt = 32u + p3;
            w2 = cuda_pack_gpu_ep(p1);
            w3 = cuda_pack_gpu_ep(p2);
        } else if (ht == 6u) {
            gt = 5u;
            w2 = cuda_pack_gpu_ep(p1);
            w3 = cuda_pack_gpu_ep(p2);
        } else if (ht == 7u) {
            gt = 6u;
            w2 = p3;
            w3 = 0u;
        } else if (ht == 8u) {
            gt = 7u;
            w2 = cuda_pack_gpu_ep(p1);
            w3 = p3;
        } else if (ht == 9u) {
            gt = 8u;
            w2 = cuda_pack_gpu_ep(p1);
            w3 = p3;
        } else if (ht == 10u) {
            gt = 64u + p3;
            w2 = cuda_pack_gpu_ep(p1);
            w3 = cuda_pack_gpu_ep(p2);
        } else if (ht == 4u) {
            gt = 4u;
            w2 = p3;
            w3 = 0u;
        } else if (ht >= 16u && ht < 32u) {
            gt = ht;
            w2 = cuda_pack_gpu_ep(p1);
            w3 = p3;
        } else if (ht >= 32u && ht < 48u) {
            gt = ht + 16u;
            w2 = cuda_pack_gpu_ep(p1);
            w3 = p3;
        } else if (ht >= 64u && ht != 0xFFFFFFFEu) {
            gt = ht + 64u;
            w2 = cuda_pack_gpu_ep(p1);
            w3 = cuda_pack_gpu_ep(p2);
        } else {
            gt = ht;
            w2 = cuda_pack_gpu_ep(p1);
            w3 = cuda_pack_gpu_ep(p2);
        }
        cells_out[c * 4u + 0u] = gt;
        cells_out[c * 4u + 1u] = w1;
        cells_out[c * 4u + 2u] = w2;
        cells_out[c * 4u + 3u] = w3;
    }
}

static void cuda_unpack_cells(
    uint32_t n,
    const uint32_t *cells_in,
    uint32_t *tags_out,
    uint32_t *ports_out
) {
    for (uint32_t c = 0; c < n; ++c) {
        uint32_t gt = cells_in[c * 4u + 0u];
        uint32_t w1 = cells_in[c * 4u + 1u];
        uint32_t w2 = cells_in[c * 4u + 2u];
        uint32_t w3 = cells_in[c * 4u + 3u];
        uint32_t ht, p0, p1, p2, p3;
        p0 = cuda_unpack_host_ep(w1);
        if (gt >= 32u && gt < 48u) {
            ht = 5u;
            p1 = cuda_unpack_host_ep(w2);
            p2 = cuda_unpack_host_ep(w3);
            p3 = gt - 32u;
        } else if (gt >= 48u && gt < 64u) {
            ht = gt - 16u;
            p1 = cuda_unpack_host_ep(w2);
            p2 = 0xFFFFFFFFu;
            p3 = w3;
        } else if (gt >= 64u && gt < 80u) {
            ht = 10u;
            p1 = cuda_unpack_host_ep(w2);
            p2 = cuda_unpack_host_ep(w3);
            p3 = gt - 64u;
        } else if (gt == 5u) {
            ht = 6u;
            p1 = cuda_unpack_host_ep(w2);
            p2 = cuda_unpack_host_ep(w3);
            p3 = 0u;
        } else if (gt == 6u) {
            ht = 7u;
            p1 = 0xFFFFFFFFu;
            p2 = 0xFFFFFFFFu;
            p3 = w2;
        } else if (gt == 7u) {
            ht = 8u;
            p1 = cuda_unpack_host_ep(w2);
            p2 = 0xFFFFFFFFu;
            p3 = w3;
        } else if (gt == 8u) {
            ht = 9u;
            p1 = cuda_unpack_host_ep(w2);
            p2 = 0xFFFFFFFFu;
            p3 = w3;
        } else if (gt == 4u) {
            ht = 4u;
            p1 = 0xFFFFFFFFu;
            p2 = 0xFFFFFFFFu;
            p3 = w2;
        } else if (gt >= 16u && gt < 32u) {
            ht = gt;
            p1 = cuda_unpack_host_ep(w2);
            p2 = 0xFFFFFFFFu;
            p3 = w3;
        } else if (gt >= 128u && gt != 0xFFFFFFFEu) {
            ht = gt - 64u;
            p1 = cuda_unpack_host_ep(w2);
            p2 = cuda_unpack_host_ep(w3);
            p3 = 0u;
        } else {
            ht = gt;
            p1 = cuda_unpack_host_ep(w2);
            p2 = cuda_unpack_host_ep(w3);
            p3 = 0u;
        }
        tags_out[c] = ht;
        ports_out[c * 4u + 0u] = p0;
        ports_out[c * 4u + 1u] = p1;
        ports_out[c * 4u + 2u] = p2;
        ports_out[c * 4u + 3u] = p3;
    }
}

typedef struct CudaINetProg {
    CudaCtx *ctx;
    CUmodule mod;
    CUfunction fn_prep;
    CUfunction fn_rw;
    CUfunction fn_lk;
    CUfunction fn_coop;
    CUfunction fn_gather;
    uint32_t coop_grid;
    CUevent ev0;
    CUevent ev1;
    uint32_t cap_cells;
    uint32_t cap_pairs;
    uint32_t cap_scalar;
    uint32_t seen_epoch;
    uint32_t h_pack_cap;
    int h_pack_pinned;
    uint32_t *h_pack_buf;
    CUdeviceptr d_cells;
    CUdeviceptr d_actA;
    CUdeviceptr d_actB;
    CUdeviceptr d_ctrs;
    CUdeviceptr d_touched;
    CUdeviceptr d_seen;
    CUdeviceptr d_free;
    CUdeviceptr d_scalar;
} CudaINetProg;

static int cuda_inet_ensure_arena(CudaINetProg *p, uint32_t max_cells, uint32_t max_pairs, uint32_t scalar_len) {
    CudaCtx *c = p->ctx;
    uint32_t want_sc = scalar_len < 4096u ? 4096u : scalar_len;
    if (p->cap_cells >= max_cells && p->cap_pairs >= max_pairs && p->cap_scalar >= want_sc && p->d_ctrs != 0) {
        return 0;
    }
    if (p->d_cells) { c->cuMemFree(p->d_cells); p->d_cells = 0; }
    if (p->d_actA) { c->cuMemFree(p->d_actA); p->d_actA = 0; }
    if (p->d_actB) { c->cuMemFree(p->d_actB); p->d_actB = 0; }
    if (p->d_ctrs) { c->cuMemFree(p->d_ctrs); p->d_ctrs = 0; }
    if (p->d_touched) { c->cuMemFree(p->d_touched); p->d_touched = 0; }
    if (p->d_seen) { c->cuMemFree(p->d_seen); p->d_seen = 0; }
    if (p->d_free) { c->cuMemFree(p->d_free); p->d_free = 0; }
    if (p->d_scalar) { c->cuMemFree(p->d_scalar); p->d_scalar = 0; }
    p->cap_cells = 0;
    p->cap_pairs = 0;
    p->cap_scalar = 0;
    p->seen_epoch = 0;

    if (c->cuMemAlloc(&p->d_cells, (size_t)max_cells * 16) != 0 ||
        c->cuMemAlloc(&p->d_actA, (size_t)max_pairs * 8) != 0 ||
        c->cuMemAlloc(&p->d_actB, (size_t)max_pairs * 8) != 0 ||
        c->cuMemAlloc(&p->d_ctrs, INET_CTR_BYTES) != 0 ||
        c->cuMemAlloc(&p->d_touched, (size_t)max_cells * 4) != 0 ||
        c->cuMemAlloc(&p->d_seen, (size_t)max_cells * 4) != 0 ||
        c->cuMemAlloc(&p->d_free, (size_t)max_cells * 4) != 0 ||
        c->cuMemAlloc(&p->d_scalar, (size_t)want_sc * 4) != 0) {
        return -6;
    }
    c->cuMemsetD8(p->d_seen, 0, (size_t)max_cells * 4);
    c->cuMemsetD8(p->d_scalar, 0, (size_t)want_sc * 4);
    p->cap_cells = max_cells;
    p->cap_pairs = max_pairs;
    p->cap_scalar = want_sc;
    return 0;
}

CudaINetProg *cuda_inet_compile(
    CudaCtx *c,
    const char *prep_cuda,
    const char *rewrite_cuda,
    const char *link_cuda,
    const char *coop_cuda,
    const char *gather_cuda,
    double *compile_ms_out
) {
    if (!c || !prep_cuda || !rewrite_cuda || !link_cuda) return NULL;
    double t0 = cuda_now_ms();
    size_t len_c = coop_cuda ? strlen(coop_cuda) : 0;
    size_t len0 = strlen(prep_cuda);
    size_t len1 = strlen(rewrite_cuda);
    size_t len2 = strlen(link_cuda);
    size_t len3 = gather_cuda ? strlen(gather_cuda) : 0;
    char *combined = (char *)malloc(len_c + len0 + len1 + len2 + len3 + 32);
    if (!combined) return NULL;
    size_t off = 0;
    /* Place coop_cuda first so #include <cooperative_groups.h> is at file top. */
    if (coop_cuda && len_c > 0) {
        memcpy(combined + off, coop_cuda, len_c); off += len_c;
        combined[off++] = '\n';
    }
    memcpy(combined + off, prep_cuda, len0); off += len0;
    combined[off++] = '\n';
    memcpy(combined + off, rewrite_cuda, len1); off += len1;
    combined[off++] = '\n';
    memcpy(combined + off, link_cuda, len2); off += len2;
    if (gather_cuda && len3 > 0) {
        combined[off++] = '\n';
        memcpy(combined + off, gather_cuda, len3); off += len3;
    }
    combined[off] = '\0';

    char *ptx = compile_cuda_to_ptx(combined, c->sm_major, c->sm_minor);
    free(combined);
    if (!ptx) {
        fprintf(stderr, "cuda_shim: nvcc --ptx failed for inet kernels\n");
        return NULL;
    }

    CudaINetProg *p = (CudaINetProg *)calloc(1, sizeof(CudaINetProg));
    if (!p) { free(ptx); return NULL; }
    p->ctx = c;
    if (c->cuModuleLoadData(&p->mod, ptx) != 0) {
        free(ptx);
        free(p);
        return NULL;
    }
    free(ptx);
    if (c->cuModuleGetFunction(&p->fn_prep, p->mod, "inet_step_prep") != 0 ||
        c->cuModuleGetFunction(&p->fn_rw, p->mod, "inet_rewrite") != 0 ||
        c->cuModuleGetFunction(&p->fn_lk, p->mod, "inet_link_discover") != 0) {
        c->cuModuleUnload(p->mod);
        free(p);
        return NULL;
    }
    if (coop_cuda && len_c > 0 && c->coop_launch) {
        if (c->cuModuleGetFunction(&p->fn_coop, p->mod, "inet_coop_loop") == 0) {
            int max_bpm = 0;
            if (c->cuOccupancyMaxActiveBlocks(&max_bpm, p->fn_coop, 128, 0) == 0 && max_bpm > 0) {
                p->coop_grid = (uint32_t)(c->sm_count * max_bpm);
            } else {
                p->fn_coop = NULL;
            }
        }
    }
    if (gather_cuda && len3 > 0) {
        if (c->cuModuleGetFunction(&p->fn_gather, p->mod, "inet_gather_roots") != 0) {
            c->cuModuleUnload(p->mod);
            free(p);
            return NULL;
        }
    }
    c->cuEventCreate(&p->ev0, 0);
    c->cuEventCreate(&p->ev1, 0);
    if (compile_ms_out) *compile_ms_out = cuda_now_ms() - t0;
    return p;
}

void cuda_inet_destroy(CudaINetProg *p) {
    if (!p) return;
    CudaCtx *c = p->ctx;
    if (p->ev0) c->cuEventDestroy(p->ev0);
    if (p->ev1) c->cuEventDestroy(p->ev1);
    if (p->d_cells) c->cuMemFree(p->d_cells);
    if (p->d_actA) c->cuMemFree(p->d_actA);
    if (p->d_actB) c->cuMemFree(p->d_actB);
    if (p->d_ctrs) c->cuMemFree(p->d_ctrs);
    if (p->d_touched) c->cuMemFree(p->d_touched);
    if (p->d_seen) c->cuMemFree(p->d_seen);
    if (p->d_free) c->cuMemFree(p->d_free);
    if (p->d_scalar) c->cuMemFree(p->d_scalar);
    if (p->h_pack_buf) {
        if (p->h_pack_pinned && c->cuMemFreeHost) {
            c->cuMemFreeHost(p->h_pack_buf);
        } else {
            free(p->h_pack_buf);
        }
    }
    if (p->mod) c->cuModuleUnload(p->mod);
    free(p);
}

static int cuda_inet_loop(
    CudaINetProg *p,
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
    uint32_t *out_final_cells,
    uint32_t *out_supersteps,
    uint32_t *out_interactions,
    double *out_gpu_ms
) {
    CudaCtx *c = p->ctx;
    (void)max_alloc;
    int rc = cuda_inet_ensure_arena(p, max_cells, max_pairs, scalar_len);
    if (rc != 0) return rc;

    if (p->seen_epoch > 0xFFFF0000u - max_supersteps) {
        c->cuMemsetD8(p->d_seen, 0, (size_t)p->cap_cells * 4);
        p->seen_epoch = 0u;
    }
    uint32_t step_id0 = p->seen_epoch;

    if (init_cells > 0) {
        if (p->h_pack_cap < init_cells) {
            if (p->h_pack_buf) {
                if (p->h_pack_pinned && c->cuMemFreeHost) {
                    c->cuMemFreeHost(p->h_pack_buf);
                } else {
                    free(p->h_pack_buf);
                }
                p->h_pack_buf = NULL;
                p->h_pack_cap = 0;
                p->h_pack_pinned = 0;
            }
            void *nb = NULL;
            size_t need_bytes = (size_t)init_cells * 16;
            if (c->cuMemHostAlloc && c->cuMemHostAlloc(&nb, need_bytes, 0) == 0 && nb != NULL) {
                p->h_pack_buf = (uint32_t *)nb;
                p->h_pack_pinned = 1;
            } else {
                nb = malloc(need_bytes);
                if (!nb) return -5;
                p->h_pack_buf = (uint32_t *)nb;
                p->h_pack_pinned = 0;
            }
            p->h_pack_cap = init_cells;
        }
        cuda_pack_cells(init_cells, tags_in, ports_in, p->h_pack_buf);
        c->cuMemcpyHtoD(p->d_cells, p->h_pack_buf, (size_t)init_cells * 16);
    }
    if (init_active > 0) {
        c->cuMemcpyHtoD(p->d_actA, active_in, (size_t)init_active * 8);
    }
    if (scalar_len > 0 && scalar_in != NULL) {
        c->cuMemcpyHtoD(p->d_scalar, scalar_in, (size_t)scalar_len * 4);
    }

    uint32_t init_ctrs[INET_CTR_LEN];
    memset(init_ctrs, 0, sizeof(init_ctrs));
    init_ctrs[INET_CTR_FREEPTR] = init_cells;
    init_ctrs[INET_CTR_NEXTACT] = init_active;
    init_ctrs[INET_CTR_ACTIN] = 0u;
    init_ctrs[INET_CTR_INTERS] = 0u;
    init_ctrs[INET_CTR_BOOKEND] = book_end;
    init_ctrs[INET_CTR_STEPID] = step_id0;
    init_ctrs[INET_CTR_TOUCHED] = 0u;
    init_ctrs[INET_CTR_OLDFP] = init_cells;
    init_ctrs[INET_CTR_LOOPMAX] = max_supersteps;
    init_ctrs[INET_CTR_ACTTH] = (init_active <= 512u) ? 1024u : 0xFFFFFFFFu;
    init_ctrs[INET_CTR_PARITY] = 0u;
    init_ctrs[INET_CTR_SOFTLIM] = max_cells;
    init_ctrs[INET_CTR_FHEAD] = 0u;
    init_ctrs[INET_CTR_FAVAIL] = 0u;
    init_ctrs[INET_CTR_FPOP] = 0u;
    init_ctrs[INET_CTR_FTAIL] = 0u;
    init_ctrs[INET_CTR_FPUSH] = 0u;
    init_ctrs[INET_CTR_RINGCAP] = max_cells;
    c->cuMemcpyHtoD(p->d_ctrs, init_ctrs, sizeof(init_ctrs));

    uint32_t len_cells = max_cells * 4u;
    uint32_t len_act = max_pairs * 2u;
    uint32_t len_ctrs = INET_CTR_LEN;
    uint32_t len_touched = max_cells;
    uint32_t len_scalar = p->cap_scalar;

    uint32_t cur_cells = init_cells;
    uint32_t cur_active = init_active;
    uint32_t total_interactions = 0;
    uint32_t exact_steps = 0;
    double total_gpu_ms = 0.0;

    if (p->fn_coop && p->coop_grid > 0 && cur_active > 0 && max_supersteps > 0) {
        void *args_coop[16] = {
            &p->d_cells, &len_cells,
            &p->d_actA, &len_act, &p->d_actB, &len_act,
            &p->d_ctrs, &len_ctrs, &p->d_touched, &len_touched,
            &p->d_seen, &len_touched, &p->d_free, &len_touched,
            &p->d_scalar, &len_scalar
        };
        uint32_t host_ctrs[INET_CTR_LEN];

        /* Pass 1: if narrow start (<= 512 active pairs), launch 1 persistent block
         * of 128 threads so low-parallelism chains finish with zero cross-SM traffic. */
        if (cur_active <= 512u) {
            c->cuEventRecord(p->ev0, NULL);
            if (c->cuLaunchCooperativeKernel(p->fn_coop, 1, 1, 1, 128, 1, 1, 0, NULL, args_coop) != 0) {
                rc = -7;
            }
            c->cuEventRecord(p->ev1, NULL);
            if (rc == 0) {
                c->cuMemcpyDtoH(host_ctrs, p->d_ctrs, sizeof(host_ctrs));
                float ms1 = 0.0f;
                c->cuEventElapsedTime(&ms1, p->ev0, p->ev1);
                total_gpu_ms += (double)ms1;
                cur_cells = host_ctrs[INET_CTR_FREEPTR];
                cur_active = host_ctrs[INET_CTR_NEXTACT];
                total_interactions = host_ctrs[INET_CTR_INTERS];
                exact_steps = host_ctrs[INET_CTR_STEPID] - step_id0;
                if (cur_cells > max_cells || cur_active > max_pairs) rc = -8;
            }
        }

        /* Pass 2: if frontier grew > 1024 (or started wide), run ALL remaining
         * supersteps to normal form in ONE full-GPU cooperative grid launch.
         * Scale grid blocks to workload arena size to minimize barrier latency on
         * deep-step/narrow-tail workloads while keeping full SM occupancy on wide nets. */
        if (rc == 0 && cur_active > 0 && exact_steps < max_supersteps) {
            uint32_t wide_th = 0xFFFFFFFFu;
            uint32_t grid_blocks = p->coop_grid;
            if (max_pairs <= 1500000u && grid_blocks > (uint32_t)(c->sm_count * 4)) {
                grid_blocks = (uint32_t)(c->sm_count * 4);
            }
            c->cuMemcpyHtoD(p->d_ctrs + (size_t)INET_CTR_ACTTH * 4, &wide_th, 4);
            c->cuEventRecord(p->ev0, NULL);
            if (c->cuLaunchCooperativeKernel(p->fn_coop, grid_blocks, 1, 1, 128, 1, 1, 0, NULL, args_coop) != 0) {
                rc = -7;
            }
            c->cuEventRecord(p->ev1, NULL);
            if (rc == 0) {
                c->cuMemcpyDtoH(host_ctrs, p->d_ctrs, sizeof(host_ctrs));
                float ms2 = 0.0f;
                c->cuEventElapsedTime(&ms2, p->ev0, p->ev1);
                total_gpu_ms += (double)ms2;
                cur_cells = host_ctrs[INET_CTR_FREEPTR];
                cur_active = host_ctrs[INET_CTR_NEXTACT];
                total_interactions = host_ctrs[INET_CTR_INTERS];
                exact_steps = host_ctrs[INET_CTR_STEPID] - step_id0;
                if (cur_cells > max_cells || cur_active > max_pairs) rc = -8;
            }
        }
    } else {
        /* Fallback batched multi-kernel path for non-cooperative devices. */
        void *args_prep[2] = { &p->d_ctrs, &len_ctrs };
        void *args_rw0[14] = {
            &p->d_cells, &len_cells,
            &p->d_actA, &len_act, &p->d_ctrs, &len_ctrs,
            &p->d_touched, &len_touched, &p->d_seen, &len_touched,
            &p->d_free, &len_touched, &p->d_scalar, &len_scalar
        };
        void *args_rw1[14] = {
            &p->d_cells, &len_cells,
            &p->d_actB, &len_act, &p->d_ctrs, &len_ctrs,
            &p->d_touched, &len_touched, &p->d_seen, &len_touched,
            &p->d_free, &len_touched, &p->d_scalar, &len_scalar
        };
        void *args_lk0[10] = {
            &p->d_cells, &len_cells,
            &p->d_actB, &len_act, &p->d_ctrs, &len_ctrs,
            &p->d_touched, &len_touched, &p->d_free, &len_touched
        };
        void *args_lk1[10] = {
            &p->d_cells, &len_cells,
            &p->d_actA, &len_act, &p->d_ctrs, &len_ctrs,
            &p->d_touched, &len_touched, &p->d_free, &len_touched
        };

        uint32_t launched = 0;
        uint32_t batch_idx = 0;
        while (cur_active > 0 && launched < max_supersteps) {
            uint32_t rem = max_supersteps - launched;
            uint32_t batch_k = (batch_idx == 0u) ? 8u : ((batch_idx == 1u) ? 16u : 32u);
            if (batch_k > rem) batch_k = rem;
            uint32_t grid_x = (max_cells <= 16384u) ? 64u : ((max_cells <= 524288u) ? 256u : 512u);

            c->cuEventRecord(p->ev0, NULL);
            for (uint32_t b = 0; b < batch_k; ++b) {
                uint32_t par = (launched + b) & 1u;
                if (c->cuLaunchKernel(p->fn_prep, 1, 1, 1, 1, 1, 1, 0, NULL, args_prep, NULL) != 0 ||
                    c->cuLaunchKernel(p->fn_rw, grid_x, 1, 1, 64, 1, 1, 0, NULL, par ? args_rw1 : args_rw0, NULL) != 0 ||
                    c->cuLaunchKernel(p->fn_lk, grid_x, 1, 1, 64, 1, 1, 0, NULL, par ? args_lk1 : args_lk0, NULL) != 0) {
                    rc = -7;
                    break;
                }
            }
            if (rc != 0) break;
            c->cuEventRecord(p->ev1, NULL);

            uint32_t host_ctrs[INET_CTR_LEN];
            c->cuMemcpyDtoH(host_ctrs, p->d_ctrs, sizeof(host_ctrs));
            float batch_ms = 0.0f;
            c->cuEventElapsedTime(&batch_ms, p->ev0, p->ev1);
            total_gpu_ms += (double)batch_ms;

            cur_cells = host_ctrs[INET_CTR_FREEPTR];
            cur_active = host_ctrs[INET_CTR_NEXTACT];
            total_interactions = host_ctrs[INET_CTR_INTERS];
            exact_steps = host_ctrs[INET_CTR_STEPID] - step_id0;
            launched += batch_k;
            ++batch_idx;
            if (cur_cells > max_cells || cur_active > max_pairs) { rc = -8; break; }
        }
    }

    p->seen_epoch = step_id0 + exact_steps + 1u;
    if (out_final_cells) *out_final_cells = cur_cells;
    if (out_supersteps) *out_supersteps = exact_steps;
    if (out_interactions) *out_interactions = total_interactions;
    if (out_gpu_ms) *out_gpu_ms = total_gpu_ms;
    return rc;
}

int cuda_inet_exec_roots(
    CudaINetProg *p,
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
    CudaCtx *c = p->ctx;
    int prep = cuda_inet_ensure_arena(p, max_cells, max_pairs, scalar_len);
    if (prep != 0) return prep;

    double t0 = cuda_now_ms();
    uint32_t final_cells = 0;
    int rc = cuda_inet_loop(
        p, max_cells, book_end, init_cells, max_pairs, init_active, max_alloc,
        max_supersteps, tags_in, ports_in, active_in, scalar_in, scalar_len,
        &final_cells, out_supersteps, out_interactions, out_gpu_ms
    );
    if (rc == 0 && num_roots > 0) {
        if (p->fn_gather && num_roots <= max_pairs * 2u && num_roots <= max_cells) {
            /* Gather dense (tag, payload) on GPU reusing d_actA/d_actB/d_touched so
             * D2H transfer is strictly 8 * num_roots bytes (0 host malloc). */
            c->cuMemcpyHtoD(p->d_actA, root_cells, (size_t)num_roots * 4);
            uint32_t len_cells = max_cells * 4u;
            uint32_t len_roots = num_roots;
            void *gargs[8] = {
                &p->d_cells, &len_cells,
                &p->d_actA, &len_roots,
                &p->d_actB, &len_roots,
                &p->d_touched, &len_roots
            };
            uint32_t g_groups = (num_roots + 63u) / 64u;
            if (c->cuLaunchKernel(p->fn_gather, g_groups, 1, 1, 64, 1, 1, 0, NULL, gargs, NULL) != 0) {
                rc = -9;
            } else {
                c->cuMemcpyDtoH(root_tags_out, p->d_actB, (size_t)num_roots * 4);
                c->cuMemcpyDtoH(root_vals_out, p->d_touched, (size_t)num_roots * 4);
            }
        } else {
            for (uint32_t i = 0; i < num_roots; ++i) {
                uint32_t ep0 = 0xFFFFFFFFu;
                c->cuMemcpyDtoH(&ep0, p->d_cells + (size_t)root_cells[i] * 16 + 4, 4);
                if (ep0 == 0xFFFFFFFFu) {
                    root_tags_out[i] = 0u;
                    root_vals_out[i] = 0u;
                } else {
                    uint32_t res_c = ep0 >> 2;
                    uint32_t cell4[4] = { 0, 0, 0, 0 };
                    c->cuMemcpyDtoH(cell4, p->d_cells + (size_t)res_c * 16, 16);
                    root_tags_out[i] = cell4[0];
                    root_vals_out[i] = cell4[2];
                }
            }
        }
    }
    double t1 = cuda_now_ms();
    if (out_final_cells) *out_final_cells = final_cells;
    if (out_e2e_ms) *out_e2e_ms = t1 - t0;
    return rc;
}

int cuda_run_inet(
    CudaCtx *c,
    const char *prep_cuda,
    const char *rewrite_cuda,
    const char *link_cuda,
    const char *coop_cuda,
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
    CudaINetProg *p = cuda_inet_compile(c, prep_cuda, rewrite_cuda, link_cuda, coop_cuda, NULL, NULL);
    if (!p) return -3;
    uint32_t cur_cells = 0;
    int rc = cuda_inet_loop(
        p, max_cells, book_end, init_cells, max_pairs, init_active, max_alloc,
        max_supersteps, tags_io, ports_io, active_in, scalar_in, scalar_len,
        &cur_cells, out_supersteps, out_interactions, out_reduce_ms
    );
    if (rc == 0 && cur_cells > 0) {
        uint32_t *tmp = (uint32_t *)malloc((size_t)cur_cells * 16);
        if (!tmp) {
            rc = -5;
        } else {
            c->cuMemcpyDtoH(tmp, p->d_cells, (size_t)cur_cells * 16);
            cuda_unpack_cells(cur_cells, tmp, tags_io, ports_io);
            free(tmp);
        }
    }
    if (out_final_cells) *out_final_cells = cur_cells;
    cuda_inet_destroy(p);
    return rc;
}

/* --------------------------------------------------------------------------
 * Reusable Compiled DeltaNet Looped Transformer VM Handle
 * -------------------------------------------------------------------------- */

typedef struct CudaDeltaVMProg {
    CudaCtx *c;
    CUmodule mod;
    CUfunction fn;
    CUfunction fn_warp;
    CUevent ev0;
    CUevent ev1;
    CUdeviceptr d_params;
    CUdeviceptr d_weights;
    uint64_t cap_weights;
    uint32_t cached_w_len;
    uint64_t cached_w_hash;
    CUdeviceptr d_state;
    uint64_t cap_state;
} CudaDeltaVMProg;

static uint64_t dvm_hash_weights(const uint32_t *w, uint32_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (uint32_t i = 0; i < n; ++i) {
        h ^= (uint64_t)w[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static int cuda_dvm_ensure(CudaCtx *c, CUdeviceptr *ptr, uint64_t *cap, uint64_t need) {
    if (need == 0) need = 4;
    if (*ptr && *cap >= need) return 0;
    if (*ptr) {
        c->cuMemFree(*ptr);
        *ptr = 0;
        *cap = 0;
    }
    if (c->cuMemAlloc(ptr, (size_t)need) != 0) return -1;
    *cap = need;
    return 0;
}

void cuda_dvm_destroy(CudaDeltaVMProg *p) {
    if (!p) return;
    CudaCtx *c = p->c;
    if (p->d_state) c->cuMemFree(p->d_state);
    if (p->d_weights) c->cuMemFree(p->d_weights);
    if (p->d_params) c->cuMemFree(p->d_params);
    if (p->ev1 && c->cuEventDestroy) c->cuEventDestroy(p->ev1);
    if (p->ev0 && c->cuEventDestroy) c->cuEventDestroy(p->ev0);
    if (p->mod && c->cuModuleUnload) c->cuModuleUnload(p->mod);
    free(p);
}

CudaDeltaVMProg *cuda_dvm_compile(
    CudaCtx *c,
    const char *cuda_src,
    const char *entry,
    double *out_compile_ms
) {
    if (!c || !cuda_src || !entry) return NULL;
    double t0 = cuda_now_ms();
    char *ptx = compile_cuda_to_ptx(cuda_src, c->sm_major, c->sm_minor);
    if (!ptx) {
        fprintf(stderr, "cuda_shim: nvcc --ptx failed for DeltaVM kernel\n");
        return NULL;
    }

    CudaDeltaVMProg *p = (CudaDeltaVMProg *)calloc(1, sizeof(CudaDeltaVMProg));
    if (!p) {
        free(ptx);
        return NULL;
    }
    p->c = c;

    if (c->cuModuleLoadData(&p->mod, ptx) != 0 ||
        c->cuModuleGetFunction(&p->fn, p->mod, entry) != 0) {
        fprintf(stderr, "cuda_shim: cuModuleLoadData/GetFunction failed for DeltaVM kernel\n");
        free(ptx);
        cuda_dvm_destroy(p);
        return NULL;
    }
    if (c->cuModuleGetFunction(&p->fn_warp, p->mod, "delta_looped_vm_warp") != 0) {
        p->fn_warp = NULL;
    }
    free(ptx);

    if (c->cuMemAlloc(&p->d_params, 16) != 0) {
        cuda_dvm_destroy(p);
        return NULL;
    }
    if (c->cuEventCreate) {
        c->cuEventCreate(&p->ev0, 0);
        c->cuEventCreate(&p->ev1, 0);
    }
    if (out_compile_ms) *out_compile_ms = cuda_now_ms() - t0;
    return p;
}

int cuda_dvm_exec(
    CudaDeltaVMProg *p,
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
    if (!p || !weights || !state_io || batch == 0 || dk == 0 || w_len == 0 || state_len == 0) {
        return -1;
    }
    CudaCtx *c = p->c;
    uint64_t w_bytes = (uint64_t)w_len * 4u;
    uint64_t s_bytes = (uint64_t)state_len * 4u;
    uint64_t old_w_cap = p->cap_weights;
    if (cuda_dvm_ensure(c, &p->d_weights, &p->cap_weights, w_bytes) != 0 ||
        cuda_dvm_ensure(c, &p->d_state, &p->cap_state, s_bytes) != 0) {
        return -2;
    }
    if (p->cap_weights != old_w_cap) p->cached_w_len = 0u;

    double t0 = cuda_now_ms();
    uint32_t params[4] = { batch, dk, ticks, w_stride };
    uint64_t w_hash = dvm_hash_weights(weights, w_len);
    int need_w_upload = (p->cached_w_len != w_len || p->cached_w_hash != w_hash);
    if (c->cuMemcpyHtoD(p->d_params, params, 16) != 0 ||
        (need_w_upload && c->cuMemcpyHtoD(p->d_weights, weights, (size_t)w_bytes) != 0) ||
        c->cuMemcpyHtoD(p->d_state, state_io, (size_t)s_bytes) != 0) {
        return -3;
    }
    p->cached_w_len = w_len;
    p->cached_w_hash = w_hash;

    uint32_t len_p = 4u;
    uint32_t len_w = w_len;
    uint32_t len_s = state_len;
    void *args[6] = {
        &p->d_params, &len_p,
        &p->d_weights, &len_w,
        &p->d_state, &len_s
    };

    const char *mode_env = getenv("DGPU_DVM_MODE");
    CUfunction launch_fn = p->fn;
    uint32_t grid_x = (batch + 63u) / 64u;
    uint32_t block_x = 64u;
    unsigned int smem_bytes = 0u;

    int force_thread = (mode_env && strcmp(mode_env, "thread") == 0);
    int force_warp = (mode_env && strcmp(mode_env, "warp") == 0);

    if (!force_thread && p->fn_warp && dk <= 1000u && (force_warp || batch < 2048u || (dk >= 300u && batch <= 8192u))) {
        launch_fn = p->fn_warp;
        grid_x = (batch + 3u) / 4u;
        block_x = 128u;
        smem_bytes = (unsigned int)(4u * 3u * dk * 4u);
    }

    double tg0 = cuda_now_ms();
    if (p->ev0 && p->ev1 && c->cuEventRecord) c->cuEventRecord(p->ev0, NULL);
    int rc = c->cuLaunchKernel(launch_fn, grid_x, 1, 1, block_x, 1, 1, smem_bytes, NULL, args, NULL);
    if (rc != 0) return -4;
    if (p->ev0 && p->ev1 && c->cuEventRecord && c->cuEventSynchronize && c->cuEventElapsedTime) {
        c->cuEventRecord(p->ev1, NULL);
        c->cuEventSynchronize(p->ev1);
        float ms_f = 0.0f;
        c->cuEventElapsedTime(&ms_f, p->ev0, p->ev1);
        if (out_gpu_ms) *out_gpu_ms = (double)ms_f;
    } else {
        c->cuCtxSynchronize();
        if (out_gpu_ms) *out_gpu_ms = cuda_now_ms() - tg0;
    }

    if (c->cuMemcpyDtoH(state_io, p->d_state, (size_t)s_bytes) != 0) {
        return -5;
    }
    if (out_e2e_ms) *out_e2e_ms = cuda_now_ms() - t0;
    return 0;
}
