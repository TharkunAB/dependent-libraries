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
#include <unistd.h>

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
typedef CUresult (*fn_cuMemsetD8_v2)(CUdeviceptr, unsigned char, size_t);
typedef CUresult (*fn_cuMemcpyHtoD_v2)(CUdeviceptr, const void *, size_t);
typedef CUresult (*fn_cuMemcpyDtoH_v2)(void *, CUdeviceptr, size_t);
typedef CUresult (*fn_cuLaunchKernel)(
    CUfunction, unsigned int, unsigned int, unsigned int,
    unsigned int, unsigned int, unsigned int,
    unsigned int, CUstream, void **, void **);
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
    fn_cuMemsetD8_v2 cuMemsetD8;
    fn_cuMemcpyHtoD_v2 cuMemcpyHtoD;
    fn_cuMemcpyDtoH_v2 cuMemcpyDtoH;
    fn_cuLaunchKernel cuLaunchKernel;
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
    c->cuMemsetD8 = (fn_cuMemsetD8_v2)load_sym(lib, "cuMemsetD8_v2");
    c->cuMemcpyHtoD = (fn_cuMemcpyHtoD_v2)load_sym(lib, "cuMemcpyHtoD_v2");
    c->cuMemcpyDtoH = (fn_cuMemcpyDtoH_v2)load_sym(lib, "cuMemcpyDtoH_v2");
    c->cuLaunchKernel = (fn_cuLaunchKernel)load_sym(lib, "cuLaunchKernel");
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
    /* CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR = 75, MINOR = 76 */
    c->sm_major = 8;
    c->sm_minor = 0;
    if (c->cuDeviceGetAttribute) {
        c->cuDeviceGetAttribute(&c->sm_major, 75, c->dev);
        c->cuDeviceGetAttribute(&c->sm_minor, 76, c->dev);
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

int cuda_run_inet(
    CudaCtx *c,
    const char *rewrite_cuda,
    const char *link_cuda,
    uint32_t max_cells,
    uint32_t init_cells,
    uint32_t max_pairs,
    uint32_t init_active,
    uint32_t max_supersteps,
    uint32_t *tags_io,
    uint32_t *ports_io,
    const uint32_t *active_in,
    uint32_t *out_final_cells,
    uint32_t *out_supersteps,
    uint32_t *out_interactions,
    double *out_reduce_ms
) {
    if (!c || !rewrite_cuda || !link_cuda || max_cells == 0 || max_pairs == 0) return -1;

    /* Compile both kernels in one CUDA translation unit so nvcc runs only once. */
    size_t len1 = strlen(rewrite_cuda), len2 = strlen(link_cuda);
    char *combined = (char *)malloc(len1 + len2 + 4);
    if (!combined) return -2;
    memcpy(combined, rewrite_cuda, len1);
    combined[len1] = '\n';
    memcpy(combined + len1 + 1, link_cuda, len2 + 1);

    char *ptx = compile_cuda_to_ptx(combined, c->sm_major, c->sm_minor);
    free(combined);
    if (!ptx) {
        fprintf(stderr, "cuda_shim: nvcc --ptx failed for inet kernels\n");
        return -3;
    }

    CUmodule mod = NULL;
    CUfunction fn_rw = NULL, fn_lk = NULL;
    if (c->cuModuleLoadData(&mod, ptx) != 0) { free(ptx); return -4; }
    free(ptx);
    if (c->cuModuleGetFunction(&fn_rw, mod, "inet_rewrite") != 0 ||
        c->cuModuleGetFunction(&fn_lk, mod, "inet_link_discover") != 0) {
        c->cuModuleUnload(mod);
        return -5;
    }

    size_t tags_bytes = (size_t)max_cells * 4;
    size_t ports_bytes = (size_t)max_cells * 16;
    size_t act_bytes = (size_t)max_pairs * 8;
    CUdeviceptr d_tags = 0, d_ports = 0, d_fwd = 0, d_actA = 0, d_actB = 0, d_ctrs = 0;

    int rc = 0;
    if (c->cuMemAlloc(&d_tags, tags_bytes) != 0 ||
        c->cuMemAlloc(&d_ports, ports_bytes) != 0 ||
        c->cuMemAlloc(&d_fwd, ports_bytes) != 0 ||
        c->cuMemAlloc(&d_actA, act_bytes) != 0 ||
        c->cuMemAlloc(&d_actB, act_bytes) != 0 ||
        c->cuMemAlloc(&d_ctrs, 16) != 0) {
        rc = -6;
    }

    if (rc == 0) {
        c->cuMemsetD8(d_tags, 0, tags_bytes);
        c->cuMemsetD8(d_fwd, 0, ports_bytes);
        if (init_cells > 0) {
            c->cuMemcpyHtoD(d_tags, tags_io, (size_t)init_cells * 4);
            c->cuMemcpyHtoD(d_ports, ports_io, (size_t)init_cells * 16);
        }
        if (init_active > 0) {
            c->cuMemcpyHtoD(d_actA, active_in, (size_t)init_active * 8);
        }
        uint32_t init_ctrs[4] = { init_cells, 0, init_active, 0 };
        c->cuMemcpyHtoD(d_ctrs, init_ctrs, 16);
        c->cuCtxSynchronize();
    }

    uint32_t len_tags = max_cells;
    uint32_t len_ports = max_cells * 4u;
    uint32_t len_act = max_pairs * 2u;
    uint32_t len_ctrs = 4u;

    uint32_t cur_cells = init_cells;
    uint32_t cur_active = init_active;
    uint32_t total_interactions = 0;
    uint32_t step = 0;
    double total_gpu_ms = 0.0;

    CUevent ev0 = NULL, ev1 = NULL;
    if (rc == 0) {
        c->cuEventCreate(&ev0, 0);
        c->cuEventCreate(&ev1, 0);

        while (cur_active > 0 && step < max_supersteps) {
            CUdeviceptr act_rd = ((step & 1u) == 0u) ? d_actA : d_actB;
            CUdeviceptr act_wr = ((step & 1u) == 0u) ? d_actB : d_actA;

            uint32_t step_ctrs[2] = { 0, cur_active };
            c->cuMemcpyHtoD(d_ctrs + 4, step_ctrs, 8);

            uint32_t rw_groups = (cur_active + 63u) / 64u;
            uint32_t cell_bound = cur_cells + cur_active * 4u;
            if (cell_bound > max_cells) cell_bound = max_cells;
            uint32_t lk_groups = (cell_bound + 63u) / 64u;

            void *args_rw[10] = {
                &d_tags, &len_tags, &d_ports, &len_ports, &d_fwd, &len_ports,
                &act_rd, &len_act, &d_ctrs, &len_ctrs
            };
            void *args_lk[10] = {
                &d_tags, &len_tags, &d_ports, &len_ports, &d_fwd, &len_ports,
                &act_wr, &len_act, &d_ctrs, &len_ctrs
            };

            c->cuEventRecord(ev0, NULL);
            if (c->cuLaunchKernel(fn_rw, rw_groups, 1, 1, 64, 1, 1, 0, NULL, args_rw, NULL) != 0 ||
                c->cuLaunchKernel(fn_lk, lk_groups, 1, 1, 64, 1, 1, 0, NULL, args_lk, NULL) != 0) {
                rc = -7;
                break;
            }
            c->cuEventRecord(ev1, NULL);
            c->cuEventSynchronize(ev1);
            float step_ms = 0.0f;
            c->cuEventElapsedTime(&step_ms, ev0, ev1);
            total_gpu_ms += (double)step_ms;

            uint32_t host_ctrs[4] = { 0, 0, 0, 0 };
            c->cuMemcpyDtoH(host_ctrs, d_ctrs, 16);
            cur_cells = host_ctrs[0];
            cur_active = host_ctrs[1];
            total_interactions = host_ctrs[3];
            ++step;
            if (cur_cells > max_cells || cur_active > max_pairs) { rc = -8; break; }
        }
    }

    if (rc == 0 && cur_cells > 0) {
        c->cuMemcpyDtoH(tags_io, d_tags, (size_t)cur_cells * 4);
        c->cuMemcpyDtoH(ports_io, d_ports, (size_t)cur_cells * 16);
    }

    if (out_final_cells) *out_final_cells = cur_cells;
    if (out_supersteps) *out_supersteps = step;
    if (out_interactions) *out_interactions = total_interactions;
    if (out_reduce_ms) *out_reduce_ms = total_gpu_ms;

    if (ev0) c->cuEventDestroy(ev0);
    if (ev1) c->cuEventDestroy(ev1);
    if (d_tags) c->cuMemFree(d_tags);
    if (d_ports) c->cuMemFree(d_ports);
    if (d_fwd) c->cuMemFree(d_fwd);
    if (d_actA) c->cuMemFree(d_actA);
    if (d_actB) c->cuMemFree(d_actB);
    if (d_ctrs) c->cuMemFree(d_ctrs);
    c->cuModuleUnload(mod);
    return rc;
}
