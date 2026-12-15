/* Minimal compute-only C shim over wgpu-native (webgpu.h 29.x).
 * Compiles WGSL shaders emitted by Dependent Haskell, dispatches 1D compute
 * workgroups using WebGPU auto bind-group layouts, and reads back one output
 * storage buffer. Zero dependencies outside standard libc and libwgpu_native.
 */

#define _POSIX_C_SOURCE 200809L

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <webgpu/webgpu.h>
#include <webgpu/wgpu.h>

typedef struct WgpuCtx {
    WGPUInstance instance;
    WGPUAdapter adapter;
    WGPUDevice device;
    WGPUQueue queue;
} WgpuCtx;

typedef struct AdapterReqState {
    WGPUAdapter adapter;
    int done;
    int ok;
} AdapterReqState;

typedef struct DeviceReqState {
    WGPUDevice device;
    int done;
    int ok;
} DeviceReqState;

typedef struct MapState {
    int done;
    int ok;
} MapState;

static WGPUStringView sv_from_cstr(const char *s) {
    WGPUStringView v;
    v.data = s;
    v.length = s ? strlen(s) : 0;
    return v;
}

static const char *backend_name(WGPUBackendType bt) {
    switch (bt) {
        case WGPUBackendType_Vulkan:   return "Vulkan";
        case WGPUBackendType_Metal:    return "Metal";
        case WGPUBackendType_D3D12:    return "D3D12";
        case WGPUBackendType_D3D11:    return "D3D11";
        case WGPUBackendType_OpenGL:   return "OpenGL";
        case WGPUBackendType_OpenGLES: return "OpenGLES";
        case WGPUBackendType_WebGPU:   return "WebGPU";
        default:                       return "Unknown";
    }
}

static const char *adapter_type_name(WGPUAdapterType at) {
    switch (at) {
        case WGPUAdapterType_DiscreteGPU:   return "DiscreteGPU";
        case WGPUAdapterType_IntegratedGPU: return "IntegratedGPU";
        case WGPUAdapterType_CPU:           return "CPU";
        default:                            return "Unknown";
    }
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1.0e6;
}

static void on_adapter(
    WGPURequestAdapterStatus status,
    WGPUAdapter adapter,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)userdata2;
    AdapterReqState *st = (AdapterReqState *)userdata1;
    st->done = 1;
    if (status == WGPURequestAdapterStatus_Success && adapter != NULL) {
        st->adapter = adapter;
        st->ok = 1;
    } else {
        fprintf(stderr, "wgpu_shim: requestAdapter failed: %.*s\n",
                (int)message.length, message.data ? message.data : "");
        st->ok = 0;
    }
}

static void on_device(
    WGPURequestDeviceStatus status,
    WGPUDevice device,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)userdata2;
    DeviceReqState *st = (DeviceReqState *)userdata1;
    st->done = 1;
    if (status == WGPURequestDeviceStatus_Success && device != NULL) {
        st->device = device;
        st->ok = 1;
    } else {
        fprintf(stderr, "wgpu_shim: requestDevice failed: %.*s\n",
                (int)message.length, message.data ? message.data : "");
        st->ok = 0;
    }
}

static void on_map(
    WGPUMapAsyncStatus status,
    WGPUStringView message,
    void *userdata1,
    void *userdata2
) {
    (void)userdata2;
    MapState *st = (MapState *)userdata1;
    st->done = 1;
    if (status == WGPUMapAsyncStatus_Success) {
        st->ok = 1;
    } else {
        fprintf(stderr, "wgpu_shim: mapAsync failed: %.*s\n",
                (int)message.length, message.data ? message.data : "");
        st->ok = 0;
    }
}

WgpuCtx *wgpu_ctx_create(char *info_buf, size_t info_cap) {
    WGPUInstanceExtras extras;
    memset(&extras, 0, sizeof(extras));
    extras.chain.sType = (WGPUSType)WGPUSType_InstanceExtras;
    extras.backends = WGPUInstanceBackend_Vulkan;
    extras.flags =
        WGPUInstanceFlag_AllowUnderlyingNoncompliantAdapter |
        WGPUInstanceFlag_WithEnv;

    WGPUInstanceDescriptor inst_desc = WGPU_INSTANCE_DESCRIPTOR_INIT;
    inst_desc.nextInChain = &extras.chain;
    WGPUInstance instance = wgpuCreateInstance(&inst_desc);
    if (!instance) {
        return NULL;
    }

    WGPURequestAdapterOptions opts = WGPU_REQUEST_ADAPTER_OPTIONS_INIT;
    opts.backendType = WGPUBackendType_Vulkan;
    opts.powerPreference = WGPUPowerPreference_HighPerformance;

    AdapterReqState ast = { NULL, 0, 0 };
    WGPURequestAdapterCallbackInfo acb = WGPU_REQUEST_ADAPTER_CALLBACK_INFO_INIT;
    acb.mode = WGPUCallbackMode_AllowSpontaneous;
    acb.callback = on_adapter;
    acb.userdata1 = &ast;
    wgpuInstanceRequestAdapter(instance, &opts, acb);
    if (!ast.ok || !ast.adapter) {
        wgpuInstanceRelease(instance);
        return NULL;
    }

    if (info_buf && info_cap > 0) {
        WGPUAdapterInfo info = WGPU_ADAPTER_INFO_INIT;
        wgpuAdapterGetInfo(ast.adapter, &info);
        snprintf(
            info_buf,
            info_cap,
            "%.*s [%s / %s] (%.*s)",
            (int)info.device.length, info.device.data ? info.device.data : "unknown",
            backend_name(info.backendType),
            adapter_type_name(info.adapterType),
            (int)info.description.length, info.description.data ? info.description.data : ""
        );
        wgpuAdapterInfoFreeMembers(info);
    }

    WGPUDeviceDescriptor ddesc = WGPU_DEVICE_DESCRIPTOR_INIT;
    DeviceReqState dst = { NULL, 0, 0 };
    WGPURequestDeviceCallbackInfo dcb = WGPU_REQUEST_DEVICE_CALLBACK_INFO_INIT;
    dcb.mode = WGPUCallbackMode_AllowSpontaneous;
    dcb.callback = on_device;
    dcb.userdata1 = &dst;
    wgpuAdapterRequestDevice(ast.adapter, &ddesc, dcb);
    if (!dst.ok || !dst.device) {
        wgpuAdapterRelease(ast.adapter);
        wgpuInstanceRelease(instance);
        return NULL;
    }

    WgpuCtx *ctx = (WgpuCtx *)calloc(1, sizeof(WgpuCtx));
    if (!ctx) {
        wgpuDeviceRelease(dst.device);
        wgpuAdapterRelease(ast.adapter);
        wgpuInstanceRelease(instance);
        return NULL;
    }
    ctx->instance = instance;
    ctx->adapter = ast.adapter;
    ctx->device = dst.device;
    ctx->queue = wgpuDeviceGetQueue(dst.device);
    return ctx;
}

void wgpu_ctx_destroy(WgpuCtx *ctx) {
    if (!ctx) return;
    if (ctx->queue) wgpuQueueRelease(ctx->queue);
    if (ctx->device) wgpuDeviceRelease(ctx->device);
    if (ctx->adapter) wgpuAdapterRelease(ctx->adapter);
    if (ctx->instance) wgpuInstanceRelease(ctx->instance);
    free(ctx);
}

int wgpu_run_compute(
    WgpuCtx *ctx,
    const char *wgsl_src,
    const char *entry_point,
    uint32_t workgroups_x,
    uint32_t num_bufs,
    const void *const *in_ptrs,
    const uint64_t *sizes,
    const uint32_t *is_rw,
    uint32_t out_idx,
    void *out_ptr,
    double *warm_ms_out
) {
    if (!ctx || !wgsl_src || !entry_point || num_bufs == 0 || out_idx >= num_bufs) {
        return -1;
    }

    WGPUShaderSourceWGSL wgsl = WGPU_SHADER_SOURCE_WGSL_INIT;
    wgsl.code = sv_from_cstr(wgsl_src);
    WGPUShaderModuleDescriptor sm_desc = WGPU_SHADER_MODULE_DESCRIPTOR_INIT;
    sm_desc.nextInChain = &wgsl.chain;
    WGPUShaderModule shader = wgpuDeviceCreateShaderModule(ctx->device, &sm_desc);
    if (!shader) return -2;

    WGPUComputePipelineDescriptor pipe_desc = WGPU_COMPUTE_PIPELINE_DESCRIPTOR_INIT;
    pipe_desc.compute.module = shader;
    pipe_desc.compute.entryPoint = sv_from_cstr(entry_point);
    WGPUComputePipeline pipeline = wgpuDeviceCreateComputePipeline(ctx->device, &pipe_desc);
    if (!pipeline) {
        wgpuShaderModuleRelease(shader);
        return -3;
    }

    WGPUBuffer *bufs = (WGPUBuffer *)calloc(num_bufs, sizeof(WGPUBuffer));
    WGPUBindGroupEntry *entries = (WGPUBindGroupEntry *)calloc(num_bufs, sizeof(WGPUBindGroupEntry));
    if (!bufs || !entries) {
        free(bufs);
        free(entries);
        wgpuComputePipelineRelease(pipeline);
        wgpuShaderModuleRelease(shader);
        return -4;
    }

    for (uint32_t i = 0; i < num_bufs; ++i) {
        uint64_t sz = sizes[i] < 4 ? 4 : ((sizes[i] + 3) & ~(uint64_t)3);
        WGPUBufferDescriptor bdesc = WGPU_BUFFER_DESCRIPTOR_INIT;
        bdesc.size = sz;
        bdesc.usage = WGPUBufferUsage_Storage | WGPUBufferUsage_CopyDst;
        if (is_rw[i] || i == out_idx) {
            bdesc.usage |= WGPUBufferUsage_CopySrc;
        }
        bufs[i] = wgpuDeviceCreateBuffer(ctx->device, &bdesc);
        if (in_ptrs[i] != NULL && sizes[i] > 0) {
            wgpuQueueWriteBuffer(ctx->queue, bufs[i], 0, in_ptrs[i], (size_t)sizes[i]);
        }
        entries[i] = (WGPUBindGroupEntry)WGPU_BIND_GROUP_ENTRY_INIT;
        entries[i].binding = i;
        entries[i].buffer = bufs[i];
        entries[i].offset = 0;
        entries[i].size = sz;
    }

    WGPUBindGroupLayout bgl = wgpuComputePipelineGetBindGroupLayout(pipeline, 0);
    WGPUBindGroupDescriptor bg_desc = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
    bg_desc.layout = bgl;
    bg_desc.entryCount = num_bufs;
    bg_desc.entries = entries;
    WGPUBindGroup bind_group = wgpuDeviceCreateBindGroup(ctx->device, &bg_desc);

    uint64_t out_sz = sizes[out_idx] < 4 ? 4 : ((sizes[out_idx] + 3) & ~(uint64_t)3);
    WGPUBufferDescriptor st_desc = WGPU_BUFFER_DESCRIPTOR_INIT;
    st_desc.size = out_sz;
    st_desc.usage = WGPUBufferUsage_MapRead | WGPUBufferUsage_CopyDst;
    WGPUBuffer staging = wgpuDeviceCreateBuffer(ctx->device, &st_desc);

    /* One warmup dispatch, then one timed dispatch + copy + poll. */
    int rc = 0;
    for (int pass = 0; pass < 2; ++pass) {
        if (pass == 1) {
            /* Re-upload initial inputs before timed pass for in-place kernels. */
            for (uint32_t i = 0; i < num_bufs; ++i) {
                if (in_ptrs[i] != NULL && sizes[i] > 0 && is_rw[i]) {
                    wgpuQueueWriteBuffer(ctx->queue, bufs[i], 0, in_ptrs[i], (size_t)sizes[i]);
                }
            }
            wgpuDevicePoll(ctx->device, 1, NULL);
        }

        double t0 = now_ms();
        WGPUCommandEncoder enc = wgpuDeviceCreateCommandEncoder(ctx->device, NULL);
        WGPUComputePassEncoder cp = wgpuCommandEncoderBeginComputePass(enc, NULL);
        wgpuComputePassEncoderSetPipeline(cp, pipeline);
        wgpuComputePassEncoderSetBindGroup(cp, 0, bind_group, 0, NULL);
        wgpuComputePassEncoderDispatchWorkgroups(cp, workgroups_x, 1, 1);
        wgpuComputePassEncoderEnd(cp);
        wgpuComputePassEncoderRelease(cp);

        if (pass == 1) {
            wgpuCommandEncoderCopyBufferToBuffer(enc, bufs[out_idx], 0, staging, 0, out_sz);
        }
        WGPUCommandBuffer cmd = wgpuCommandEncoderFinish(enc, NULL);
        wgpuCommandEncoderRelease(enc);

        wgpuQueueSubmit(ctx->queue, 1, &cmd);
        wgpuCommandBufferRelease(cmd);
        wgpuDevicePoll(ctx->device, 1, NULL);
        double t1 = now_ms();

        if (pass == 1 && warm_ms_out) {
            *warm_ms_out = t1 - t0;
        }
    }

    MapState mst = { 0, 0 };
    WGPUBufferMapCallbackInfo mcb = WGPU_BUFFER_MAP_CALLBACK_INFO_INIT;
    mcb.mode = WGPUCallbackMode_AllowSpontaneous;
    mcb.callback = on_map;
    mcb.userdata1 = &mst;
    wgpuBufferMapAsync(staging, WGPUMapMode_Read, 0, (size_t)out_sz, mcb);
    wgpuDevicePoll(ctx->device, 1, NULL);

    if (!mst.ok) {
        rc = -5;
    } else {
        const void *mapped = wgpuBufferGetConstMappedRange(staging, 0, (size_t)out_sz);
        if (!mapped) {
            rc = -6;
        } else {
            memcpy(out_ptr, mapped, (size_t)sizes[out_idx]);
        }
        wgpuBufferUnmap(staging);
    }

    wgpuBufferRelease(staging);
    wgpuBindGroupRelease(bind_group);
    wgpuBindGroupLayoutRelease(bgl);
    for (uint32_t i = 0; i < num_bufs; ++i) {
        if (bufs[i]) wgpuBufferRelease(bufs[i]);
    }
    free(bufs);
    free(entries);
    wgpuComputePipelineRelease(pipeline);
    wgpuShaderModuleRelease(shader);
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

static inline uint32_t wgpu_pack_gpu_ep(uint32_t ep) {
    return (ep >= 0xFFFFFFFEu) ? ep : (ep + 1u);
}

static inline uint32_t wgpu_unpack_host_ep(uint32_t ep) {
    return (ep >= 0xFFFFFFFEu) ? ep : (ep - 1u);
}

static void wgpu_pack_cells(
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
        w1 = wgpu_pack_gpu_ep(p0);
        if (ht == 5u) {
            gt = 32u + p3;
            w2 = wgpu_pack_gpu_ep(p1);
            w3 = wgpu_pack_gpu_ep(p2);
        } else if (ht == 6u) {
            gt = 5u;
            w2 = wgpu_pack_gpu_ep(p1);
            w3 = wgpu_pack_gpu_ep(p2);
        } else if (ht == 7u) {
            gt = 6u;
            w2 = p3;
            w3 = 0u;
        } else if (ht == 8u) {
            gt = 7u;
            w2 = wgpu_pack_gpu_ep(p1);
            w3 = p3;
        } else if (ht == 9u) {
            gt = 8u;
            w2 = wgpu_pack_gpu_ep(p1);
            w3 = p3;
        } else if (ht == 10u) {
            gt = 64u + p3;
            w2 = wgpu_pack_gpu_ep(p1);
            w3 = wgpu_pack_gpu_ep(p2);
        } else if (ht == 4u) {
            gt = 4u;
            w2 = p3;
            w3 = 0u;
        } else if (ht >= 16u && ht < 32u) {
            gt = ht;
            w2 = wgpu_pack_gpu_ep(p1);
            w3 = p3;
        } else if (ht >= 32u && ht < 48u) {
            gt = ht + 16u;
            w2 = wgpu_pack_gpu_ep(p1);
            w3 = p3;
        } else if (ht >= 64u && ht != 0xFFFFFFFEu) {
            gt = ht + 64u;
            w2 = wgpu_pack_gpu_ep(p1);
            w3 = wgpu_pack_gpu_ep(p2);
        } else {
            gt = ht;
            w2 = wgpu_pack_gpu_ep(p1);
            w3 = wgpu_pack_gpu_ep(p2);
        }
        cells_out[c * 4u + 0u] = gt;
        cells_out[c * 4u + 1u] = w1;
        cells_out[c * 4u + 2u] = w2;
        cells_out[c * 4u + 3u] = w3;
    }
}

static void wgpu_unpack_cells(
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
        p0 = wgpu_unpack_host_ep(w1);
        if (gt >= 32u && gt < 48u) {
            ht = 5u;
            p1 = wgpu_unpack_host_ep(w2);
            p2 = wgpu_unpack_host_ep(w3);
            p3 = gt - 32u;
        } else if (gt >= 48u && gt < 64u) {
            ht = gt - 16u;
            p1 = wgpu_unpack_host_ep(w2);
            p2 = 0xFFFFFFFFu;
            p3 = w3;
        } else if (gt >= 64u && gt < 80u) {
            ht = 10u;
            p1 = wgpu_unpack_host_ep(w2);
            p2 = wgpu_unpack_host_ep(w3);
            p3 = gt - 64u;
        } else if (gt == 5u) {
            ht = 6u;
            p1 = wgpu_unpack_host_ep(w2);
            p2 = wgpu_unpack_host_ep(w3);
            p3 = 0u;
        } else if (gt == 6u) {
            ht = 7u;
            p1 = 0xFFFFFFFFu;
            p2 = 0xFFFFFFFFu;
            p3 = w2;
        } else if (gt == 7u) {
            ht = 8u;
            p1 = wgpu_unpack_host_ep(w2);
            p2 = 0xFFFFFFFFu;
            p3 = w3;
        } else if (gt == 8u) {
            ht = 9u;
            p1 = wgpu_unpack_host_ep(w2);
            p2 = 0xFFFFFFFFu;
            p3 = w3;
        } else if (gt == 4u) {
            ht = 4u;
            p1 = 0xFFFFFFFFu;
            p2 = 0xFFFFFFFFu;
            p3 = w2;
        } else if (gt >= 16u && gt < 32u) {
            ht = gt;
            p1 = wgpu_unpack_host_ep(w2);
            p2 = 0xFFFFFFFFu;
            p3 = w3;
        } else if (gt >= 128u && gt != 0xFFFFFFFEu) {
            ht = gt - 64u;
            p1 = wgpu_unpack_host_ep(w2);
            p2 = wgpu_unpack_host_ep(w3);
            p3 = 0u;
        } else {
            ht = gt;
            p1 = wgpu_unpack_host_ep(w2);
            p2 = wgpu_unpack_host_ep(w3);
            p3 = 0u;
        }
        tags_out[c] = ht;
        ports_out[c * 4u + 0u] = p0;
        ports_out[c * 4u + 1u] = p1;
        ports_out[c * 4u + 2u] = p2;
        ports_out[c * 4u + 3u] = p3;
    }
}

typedef struct WgpuINetProg {
    WgpuCtx *ctx;
    WGPUShaderModule sm_prep;
    WGPUShaderModule sm_rw;
    WGPUShaderModule sm_lk;
    WGPUShaderModule sm_loop;
    WGPUShaderModule sm_gather;
    WGPUComputePipeline pipe_prep;
    WGPUComputePipeline pipe_rw;
    WGPUComputePipeline pipe_lk;
    WGPUComputePipeline pipe_loop;
    WGPUComputePipeline pipe_gather;
    WGPUBindGroupLayout bgl_prep;
    WGPUBindGroupLayout bgl_rw;
    WGPUBindGroupLayout bgl_lk;
    WGPUBindGroupLayout bgl_loop;
    WGPUBindGroupLayout bgl_gather;
    uint32_t cap_cells;
    uint32_t cap_pairs;
    uint32_t cap_scalar;
    uint32_t cap_roots;
    uint32_t seen_epoch;
    uint32_t h_pack_cap;
    uint32_t *h_pack_buf;
    WGPUBuffer d_cells;
    WGPUBuffer d_actA;
    WGPUBuffer d_actB;
    WGPUBuffer d_ctrs;
    WGPUBuffer d_touched;
    WGPUBuffer d_seen;
    WGPUBuffer d_free;
    WGPUBuffer d_scalar;
    WGPUBuffer st_ctrs;
    WGPUBuffer d_roots;
    WGPUBuffer d_out_tags;
    WGPUBuffer d_out_vals;
    WGPUBuffer st_out_tags;
    WGPUBuffer st_out_vals;
    WGPUBindGroup bg_prep;
    WGPUBindGroup bg_rw[2];
    WGPUBindGroup bg_lk[2];
    WGPUBindGroup bg_loop;
} WgpuINetProg;

static void wgpu_inet_release_roots(WgpuINetProg *p) {
    if (p->d_roots) { wgpuBufferRelease(p->d_roots); p->d_roots = NULL; }
    if (p->d_out_tags) { wgpuBufferRelease(p->d_out_tags); p->d_out_tags = NULL; }
    if (p->d_out_vals) { wgpuBufferRelease(p->d_out_vals); p->d_out_vals = NULL; }
    if (p->st_out_tags) { wgpuBufferRelease(p->st_out_tags); p->st_out_tags = NULL; }
    if (p->st_out_vals) { wgpuBufferRelease(p->st_out_vals); p->st_out_vals = NULL; }
    p->cap_roots = 0;
}

static int wgpu_inet_ensure_roots(WgpuINetProg *p, uint32_t num_roots) {
    if (p->cap_roots >= num_roots && p->d_roots != NULL) {
        return 0;
    }
    wgpu_inet_release_roots(p);
    WgpuCtx *ctx = p->ctx;
    uint32_t cap = num_roots < 256u ? 256u : num_roots;
    uint64_t rbytes = (uint64_t)cap * 4;
    WGPUBufferDescriptor bd = WGPU_BUFFER_DESCRIPTOR_INIT;
    bd.size = rbytes;
    bd.usage = WGPUBufferUsage_Storage | WGPUBufferUsage_CopyDst | WGPUBufferUsage_CopySrc;
    p->d_roots = wgpuDeviceCreateBuffer(ctx->device, &bd);
    p->d_out_tags = wgpuDeviceCreateBuffer(ctx->device, &bd);
    p->d_out_vals = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.usage = WGPUBufferUsage_MapRead | WGPUBufferUsage_CopyDst;
    p->st_out_tags = wgpuDeviceCreateBuffer(ctx->device, &bd);
    p->st_out_vals = wgpuDeviceCreateBuffer(ctx->device, &bd);
    p->cap_roots = cap;
    return 0;
}

static void wgpu_inet_release_arena(WgpuINetProg *p) {
    if (p->bg_loop) { wgpuBindGroupRelease(p->bg_loop); p->bg_loop = NULL; }
    if (p->bg_prep) { wgpuBindGroupRelease(p->bg_prep); p->bg_prep = NULL; }
    for (int i = 0; i < 2; ++i) {
        if (p->bg_rw[i]) { wgpuBindGroupRelease(p->bg_rw[i]); p->bg_rw[i] = NULL; }
        if (p->bg_lk[i]) { wgpuBindGroupRelease(p->bg_lk[i]); p->bg_lk[i] = NULL; }
    }
    if (p->st_ctrs) { wgpuBufferRelease(p->st_ctrs); p->st_ctrs = NULL; }
    if (p->d_cells) { wgpuBufferRelease(p->d_cells); p->d_cells = NULL; }
    if (p->d_actA) { wgpuBufferRelease(p->d_actA); p->d_actA = NULL; }
    if (p->d_actB) { wgpuBufferRelease(p->d_actB); p->d_actB = NULL; }
    if (p->d_ctrs) { wgpuBufferRelease(p->d_ctrs); p->d_ctrs = NULL; }
    if (p->d_touched) { wgpuBufferRelease(p->d_touched); p->d_touched = NULL; }
    if (p->d_seen) { wgpuBufferRelease(p->d_seen); p->d_seen = NULL; }
    if (p->d_free) { wgpuBufferRelease(p->d_free); p->d_free = NULL; }
    if (p->d_scalar) { wgpuBufferRelease(p->d_scalar); p->d_scalar = NULL; }
    p->cap_cells = 0;
    p->cap_pairs = 0;
    p->cap_scalar = 0;
    p->seen_epoch = 0;
}

static int wgpu_inet_ensure_arena(WgpuINetProg *p, uint32_t max_cells, uint32_t max_pairs, uint32_t scalar_len) {
    uint32_t want_sc = scalar_len < 4096u ? 4096u : scalar_len;
    if (p->cap_cells >= max_cells && p->cap_pairs >= max_pairs && p->cap_scalar >= want_sc && p->d_ctrs != NULL) {
        return 0;
    }
    wgpu_inet_release_arena(p);
    WgpuCtx *ctx = p->ctx;
    uint64_t aux_bytes = (uint64_t)max_cells * 4;
    uint64_t cells_bytes = (uint64_t)max_cells * 16;
    uint64_t act_bytes = (uint64_t)max_pairs * 8;
    uint64_t ctrs_bytes = INET_CTR_BYTES;
    uint64_t scalar_bytes = (uint64_t)want_sc * 4;

    WGPUBufferDescriptor bd = WGPU_BUFFER_DESCRIPTOR_INIT;
    bd.usage = WGPUBufferUsage_Storage | WGPUBufferUsage_CopyDst | WGPUBufferUsage_CopySrc;
    bd.size = cells_bytes;  p->d_cells = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = act_bytes;    p->d_actA = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = act_bytes;    p->d_actB = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = ctrs_bytes;   p->d_ctrs = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = aux_bytes;    p->d_touched = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = aux_bytes;    p->d_seen = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = aux_bytes;    p->d_free = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = scalar_bytes; p->d_scalar = wgpuDeviceCreateBuffer(ctx->device, &bd);

    bd.usage = WGPUBufferUsage_MapRead | WGPUBufferUsage_CopyDst;
    bd.size = ctrs_bytes;  p->st_ctrs = wgpuDeviceCreateBuffer(ctx->device, &bd);

    WGPUBindGroupEntry e_prep = WGPU_BIND_GROUP_ENTRY_INIT;
    e_prep.binding = 0;
    e_prep.buffer = p->d_ctrs;
    e_prep.size = ctrs_bytes;
    WGPUBindGroupDescriptor dp = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
    dp.layout = p->bgl_prep;
    dp.entryCount = 1;
    dp.entries = &e_prep;
    p->bg_prep = wgpuDeviceCreateBindGroup(ctx->device, &dp);

    if (p->bgl_loop) {
        WGPUBindGroupEntry e_lp[8];
        WGPUBuffer lp_bufs[8] = { p->d_cells, p->d_actA, p->d_actB, p->d_ctrs, p->d_touched, p->d_seen, p->d_free, p->d_scalar };
        uint64_t lp_szs[8] = { cells_bytes, act_bytes, act_bytes, ctrs_bytes, aux_bytes, aux_bytes, aux_bytes, scalar_bytes };
        for (uint32_t i = 0; i < 8; ++i) {
            e_lp[i] = (WGPUBindGroupEntry)WGPU_BIND_GROUP_ENTRY_INIT;
            e_lp[i].binding = i;
            e_lp[i].buffer = lp_bufs[i];
            e_lp[i].size = lp_szs[i];
        }
        WGPUBindGroupDescriptor dl = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
        dl.layout = p->bgl_loop;
        dl.entryCount = 8;
        dl.entries = e_lp;
        p->bg_loop = wgpuDeviceCreateBindGroup(ctx->device, &dl);
    }

    uint64_t rw_szs[7] = { cells_bytes, act_bytes, ctrs_bytes, aux_bytes, aux_bytes, aux_bytes, scalar_bytes };
    uint64_t lk_szs[5] = { cells_bytes, act_bytes, ctrs_bytes, aux_bytes, aux_bytes };
    for (int par = 0; par < 2; ++par) {
        WGPUBuffer act_read = (par == 0) ? p->d_actA : p->d_actB;
        WGPUBuffer act_write = (par == 0) ? p->d_actB : p->d_actA;

        WGPUBindGroupEntry e_rw[7];
        WGPUBuffer rw_bufs[7] = { p->d_cells, act_read, p->d_ctrs, p->d_touched, p->d_seen, p->d_free, p->d_scalar };
        for (uint32_t i = 0; i < 7; ++i) {
            e_rw[i] = (WGPUBindGroupEntry)WGPU_BIND_GROUP_ENTRY_INIT;
            e_rw[i].binding = i;
            e_rw[i].buffer = rw_bufs[i];
            e_rw[i].size = rw_szs[i];
        }
        WGPUBindGroupDescriptor d1 = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
        d1.layout = p->bgl_rw;
        d1.entryCount = 7;
        d1.entries = e_rw;
        p->bg_rw[par] = wgpuDeviceCreateBindGroup(ctx->device, &d1);

        WGPUBindGroupEntry e_lk[5];
        WGPUBuffer lk_bufs[5] = { p->d_cells, act_write, p->d_ctrs, p->d_touched, p->d_free };
        for (uint32_t i = 0; i < 5; ++i) {
            e_lk[i] = (WGPUBindGroupEntry)WGPU_BIND_GROUP_ENTRY_INIT;
            e_lk[i].binding = i;
            e_lk[i].buffer = lk_bufs[i];
            e_lk[i].size = lk_szs[i];
        }
        WGPUBindGroupDescriptor d2 = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
        d2.layout = p->bgl_lk;
        d2.entryCount = 5;
        d2.entries = e_lk;
        p->bg_lk[par] = wgpuDeviceCreateBindGroup(ctx->device, &d2);
    }

    p->cap_cells = max_cells;
    p->cap_pairs = max_pairs;
    p->cap_scalar = want_sc;
    p->seen_epoch = 0;
    return 0;
}

static WGPUShaderModule wgpu_make_shader(WGPUDevice dev, const char *src) {
    WGPUShaderSourceWGSL wgsl = WGPU_SHADER_SOURCE_WGSL_INIT;
    wgsl.code = sv_from_cstr(src);
    WGPUShaderModuleDescriptor sm_desc = WGPU_SHADER_MODULE_DESCRIPTOR_INIT;
    sm_desc.nextInChain = &wgsl.chain;
    return wgpuDeviceCreateShaderModule(dev, &sm_desc);
}

static WGPUComputePipeline wgpu_make_pipe(WGPUDevice dev, WGPUShaderModule sm, const char *entry) {
    WGPUComputePipelineDescriptor p_desc = WGPU_COMPUTE_PIPELINE_DESCRIPTOR_INIT;
    p_desc.compute.module = sm;
    p_desc.compute.entryPoint = sv_from_cstr(entry);
    return wgpuDeviceCreateComputePipeline(dev, &p_desc);
}

WgpuINetProg *wgpu_inet_compile(
    WgpuCtx *ctx,
    const char *prep_wgsl,
    const char *rewrite_wgsl,
    const char *link_wgsl,
    const char *loop_wgsl,
    const char *gather_wgsl,
    double *compile_ms_out
) {
    if (!ctx || !prep_wgsl || !rewrite_wgsl || !link_wgsl) return NULL;
    double t0 = now_ms();
    WgpuINetProg *p = (WgpuINetProg *)calloc(1, sizeof(WgpuINetProg));
    if (!p) return NULL;
    p->ctx = ctx;

    p->sm_prep = wgpu_make_shader(ctx->device, prep_wgsl);
    p->sm_rw = wgpu_make_shader(ctx->device, rewrite_wgsl);
    p->sm_lk = wgpu_make_shader(ctx->device, link_wgsl);
    if (loop_wgsl && loop_wgsl[0] != '\0') {
        p->sm_loop = wgpu_make_shader(ctx->device, loop_wgsl);
    }
    if (gather_wgsl && gather_wgsl[0] != '\0') {
        p->sm_gather = wgpu_make_shader(ctx->device, gather_wgsl);
    }
    if (!p->sm_prep || !p->sm_rw || !p->sm_lk) {
        if (p->sm_prep) wgpuShaderModuleRelease(p->sm_prep);
        if (p->sm_rw) wgpuShaderModuleRelease(p->sm_rw);
        if (p->sm_lk) wgpuShaderModuleRelease(p->sm_lk);
        if (p->sm_loop) wgpuShaderModuleRelease(p->sm_loop);
        if (p->sm_gather) wgpuShaderModuleRelease(p->sm_gather);
        free(p);
        return NULL;
    }

    p->pipe_prep = wgpu_make_pipe(ctx->device, p->sm_prep, "inet_step_prep");
    p->pipe_rw = wgpu_make_pipe(ctx->device, p->sm_rw, "inet_rewrite");
    p->pipe_lk = wgpu_make_pipe(ctx->device, p->sm_lk, "inet_link_discover");
    if (p->sm_loop) {
        p->pipe_loop = wgpu_make_pipe(ctx->device, p->sm_loop, "inet_small_loop");
    }
    if (p->sm_gather) {
        p->pipe_gather = wgpu_make_pipe(ctx->device, p->sm_gather, "inet_gather_roots");
    }
    if (!p->pipe_prep || !p->pipe_rw || !p->pipe_lk) {
        if (p->pipe_prep) wgpuComputePipelineRelease(p->pipe_prep);
        if (p->pipe_rw) wgpuComputePipelineRelease(p->pipe_rw);
        if (p->pipe_lk) wgpuComputePipelineRelease(p->pipe_lk);
        if (p->pipe_loop) wgpuComputePipelineRelease(p->pipe_loop);
        if (p->pipe_gather) wgpuComputePipelineRelease(p->pipe_gather);
        if (p->sm_gather) wgpuShaderModuleRelease(p->sm_gather);
        if (p->sm_loop) wgpuShaderModuleRelease(p->sm_loop);
        wgpuShaderModuleRelease(p->sm_lk);
        wgpuShaderModuleRelease(p->sm_rw);
        wgpuShaderModuleRelease(p->sm_prep);
        free(p);
        return NULL;
    }

    p->bgl_prep = wgpuComputePipelineGetBindGroupLayout(p->pipe_prep, 0);
    p->bgl_rw = wgpuComputePipelineGetBindGroupLayout(p->pipe_rw, 0);
    p->bgl_lk = wgpuComputePipelineGetBindGroupLayout(p->pipe_lk, 0);
    if (p->pipe_loop) {
        p->bgl_loop = wgpuComputePipelineGetBindGroupLayout(p->pipe_loop, 0);
    }
    if (p->pipe_gather) {
        p->bgl_gather = wgpuComputePipelineGetBindGroupLayout(p->pipe_gather, 0);
    }
    if (compile_ms_out) *compile_ms_out = now_ms() - t0;
    return p;
}

void wgpu_inet_destroy(WgpuINetProg *p) {
    if (!p) return;
    wgpu_inet_release_arena(p);
    wgpu_inet_release_roots(p);
    free(p->h_pack_buf);
    if (p->bgl_gather) wgpuBindGroupLayoutRelease(p->bgl_gather);
    if (p->bgl_loop) wgpuBindGroupLayoutRelease(p->bgl_loop);
    if (p->bgl_prep) wgpuBindGroupLayoutRelease(p->bgl_prep);
    if (p->bgl_rw) wgpuBindGroupLayoutRelease(p->bgl_rw);
    if (p->bgl_lk) wgpuBindGroupLayoutRelease(p->bgl_lk);
    if (p->pipe_gather) wgpuComputePipelineRelease(p->pipe_gather);
    if (p->pipe_loop) wgpuComputePipelineRelease(p->pipe_loop);
    if (p->pipe_prep) wgpuComputePipelineRelease(p->pipe_prep);
    if (p->pipe_rw) wgpuComputePipelineRelease(p->pipe_rw);
    if (p->pipe_lk) wgpuComputePipelineRelease(p->pipe_lk);
    if (p->sm_gather) wgpuShaderModuleRelease(p->sm_gather);
    if (p->sm_loop) wgpuShaderModuleRelease(p->sm_loop);
    if (p->sm_prep) wgpuShaderModuleRelease(p->sm_prep);
    if (p->sm_lk) wgpuShaderModuleRelease(p->sm_lk);
    if (p->sm_rw) wgpuShaderModuleRelease(p->sm_rw);
    free(p);
}

static int wgpu_inet_loop(
    WgpuINetProg *p,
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
    double *out_reduce_ms
) {
    WgpuCtx *ctx = p->ctx;
    (void)max_alloc;
    int rc = wgpu_inet_ensure_arena(p, max_cells, max_pairs, scalar_len);
    if (rc != 0) return rc;

    if (p->seen_epoch > 0xFFFF0000u - max_supersteps) {
        WGPUCommandEncoder clr = wgpuDeviceCreateCommandEncoder(ctx->device, NULL);
        wgpuCommandEncoderClearBuffer(clr, p->d_seen, 0, (uint64_t)p->cap_cells * 4);
        WGPUCommandBuffer ccmd = wgpuCommandEncoderFinish(clr, NULL);
        wgpuCommandEncoderRelease(clr);
        wgpuQueueSubmit(ctx->queue, 1, &ccmd);
        wgpuCommandBufferRelease(ccmd);
        p->seen_epoch = 0u;
    }
    uint32_t step_id0 = p->seen_epoch;

    if (init_cells > 0) {
        if (p->h_pack_cap < init_cells) {
            uint32_t *nb = (uint32_t *)realloc(p->h_pack_buf, (size_t)init_cells * 16);
            if (!nb) return -4;
            p->h_pack_buf = nb;
            p->h_pack_cap = init_cells;
        }
        wgpu_pack_cells(init_cells, tags_in, ports_in, p->h_pack_buf);
        wgpuQueueWriteBuffer(ctx->queue, p->d_cells, 0, p->h_pack_buf, (size_t)init_cells * 16);
    }
    if (init_active > 0) {
        wgpuQueueWriteBuffer(ctx->queue, p->d_actA, 0, active_in, (size_t)init_active * 8);
    }
    if (scalar_len > 0 && scalar_in != NULL) {
        wgpuQueueWriteBuffer(ctx->queue, p->d_scalar, 0, scalar_in, (size_t)scalar_len * 4);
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
    init_ctrs[INET_CTR_ACTTH] = 256u;
    init_ctrs[INET_CTR_PARITY] = 0u;
    init_ctrs[INET_CTR_SOFTLIM] = max_cells;
    init_ctrs[INET_CTR_FHEAD] = 0u;
    init_ctrs[INET_CTR_FAVAIL] = 0u;
    init_ctrs[INET_CTR_FPOP] = 0u;
    init_ctrs[INET_CTR_FTAIL] = 0u;
    init_ctrs[INET_CTR_FPUSH] = 0u;
    init_ctrs[INET_CTR_RINGCAP] = max_cells;
    wgpuQueueWriteBuffer(ctx->queue, p->d_ctrs, 0, init_ctrs, sizeof(init_ctrs));
    wgpuDevicePoll(ctx->device, 1, NULL);

    uint32_t cur_cells = init_cells;
    uint32_t cur_active = init_active;
    uint32_t total_interactions = 0;
    uint32_t exact_steps = 0;
    uint32_t cur_parity = 0;
    uint32_t wide_batches = 0;

    double t0 = now_ms();
    while (cur_active > 0 && exact_steps < max_supersteps) {
        uint32_t rem = max_supersteps - exact_steps;
        WGPUCommandEncoder enc = wgpuDeviceCreateCommandEncoder(ctx->device, NULL);
        int used_small = 0;

        if (p->pipe_loop && p->bg_loop && cur_active <= 256u) {
            /* Narrow fast path: dispatch 1 workgroup running 64 supersteps per pass
             * (up to 4 passes = 256 supersteps per single host submit!). */
            used_small = 1;
            uint32_t passes = (rem + 63u) / 64u;
            if (passes > 4u) passes = 4u;
            for (uint32_t k = 0; k < passes; ++k) {
                WGPUComputePassEncoder cp = wgpuCommandEncoderBeginComputePass(enc, NULL);
                wgpuComputePassEncoderSetPipeline(cp, p->pipe_loop);
                wgpuComputePassEncoderSetBindGroup(cp, 0, p->bg_loop, 0, NULL);
                wgpuComputePassEncoderDispatchWorkgroups(cp, 1, 1, 1);
                wgpuComputePassEncoderEnd(cp);
                wgpuComputePassEncoderRelease(cp);
            }
        } else {
            /* Wide multi-workgroup path: batch K supersteps in one command encoder. */
            uint32_t batch_k = (wide_batches == 0u) ? 8u : ((wide_batches == 1u) ? 16u : 32u);
            if (batch_k > rem) batch_k = rem;
            uint32_t wg_x = (max_cells <= 262144u) ? 128u : ((max_cells <= 2097152u) ? 256u : 512u);

            for (uint32_t b = 0; b < batch_k; ++b) {
                int parity = (int)((cur_parity + b) & 1u);

                WGPUComputePassEncoder cp0 = wgpuCommandEncoderBeginComputePass(enc, NULL);
                wgpuComputePassEncoderSetPipeline(cp0, p->pipe_prep);
                wgpuComputePassEncoderSetBindGroup(cp0, 0, p->bg_prep, 0, NULL);
                wgpuComputePassEncoderDispatchWorkgroups(cp0, 1, 1, 1);
                wgpuComputePassEncoderEnd(cp0);
                wgpuComputePassEncoderRelease(cp0);

                WGPUComputePassEncoder cp1 = wgpuCommandEncoderBeginComputePass(enc, NULL);
                wgpuComputePassEncoderSetPipeline(cp1, p->pipe_rw);
                wgpuComputePassEncoderSetBindGroup(cp1, 0, p->bg_rw[parity], 0, NULL);
                wgpuComputePassEncoderDispatchWorkgroups(cp1, wg_x, 1, 1);
                wgpuComputePassEncoderEnd(cp1);
                wgpuComputePassEncoderRelease(cp1);

                WGPUComputePassEncoder cp2 = wgpuCommandEncoderBeginComputePass(enc, NULL);
                wgpuComputePassEncoderSetPipeline(cp2, p->pipe_lk);
                wgpuComputePassEncoderSetBindGroup(cp2, 0, p->bg_lk[parity], 0, NULL);
                wgpuComputePassEncoderDispatchWorkgroups(cp2, wg_x, 1, 1);
                wgpuComputePassEncoderEnd(cp2);
                wgpuComputePassEncoderRelease(cp2);
            }
            ++wide_batches;
        }

        wgpuCommandEncoderCopyBufferToBuffer(enc, p->d_ctrs, 0, p->st_ctrs, 0, INET_CTR_BYTES);
        WGPUCommandBuffer cmd = wgpuCommandEncoderFinish(enc, NULL);
        wgpuCommandEncoderRelease(enc);
        wgpuQueueSubmit(ctx->queue, 1, &cmd);
        wgpuCommandBufferRelease(cmd);
        wgpuDevicePoll(ctx->device, 1, NULL);

        MapState mst = { 0, 0 };
        WGPUBufferMapCallbackInfo mcb = WGPU_BUFFER_MAP_CALLBACK_INFO_INIT;
        mcb.mode = WGPUCallbackMode_AllowSpontaneous;
        mcb.callback = on_map;
        mcb.userdata1 = &mst;
        wgpuBufferMapAsync(p->st_ctrs, WGPUMapMode_Read, 0, INET_CTR_BYTES, mcb);
        wgpuDevicePoll(ctx->device, 1, NULL);
        if (!mst.ok) { rc = -5; break; }
        const uint32_t *cptr = (const uint32_t *)wgpuBufferGetConstMappedRange(p->st_ctrs, 0, INET_CTR_BYTES);
        if (!cptr) { wgpuBufferUnmap(p->st_ctrs); rc = -6; break; }
        uint32_t prev_steps = exact_steps;
        cur_cells = cptr[INET_CTR_FREEPTR];
        cur_active = cptr[INET_CTR_NEXTACT];
        total_interactions = cptr[INET_CTR_INTERS];
        exact_steps = cptr[INET_CTR_STEPID] - step_id0;
        if (used_small) {
            cur_parity = cptr[INET_CTR_PARITY];
        } else {
            cur_parity = (cur_parity + (exact_steps - prev_steps)) & 1u;
        }
        wgpuBufferUnmap(p->st_ctrs);

        if (cur_cells > max_cells || cur_active > max_pairs) { rc = -7; break; }
        /* Sync parity & remaining loop budget back to device before a narrow handoff. */
        if (!used_small && cur_active > 0 && cur_active <= 256u && exact_steps < max_supersteps) {
            uint32_t new_rem = max_supersteps - exact_steps;
            wgpuQueueWriteBuffer(ctx->queue, p->d_ctrs, (uint64_t)INET_CTR_LOOPMAX * 4, &new_rem, 4);
            wgpuQueueWriteBuffer(ctx->queue, p->d_ctrs, (uint64_t)INET_CTR_PARITY * 4, &cur_parity, 4);
        }
    }
    double t1 = now_ms();

    p->seen_epoch = step_id0 + exact_steps + 1u;
    if (out_final_cells) *out_final_cells = cur_cells;
    if (out_supersteps) *out_supersteps = exact_steps;
    if (out_interactions) *out_interactions = total_interactions;
    if (out_reduce_ms) *out_reduce_ms = t1 - t0;
    return rc;
}

int wgpu_inet_exec_roots(
    WgpuINetProg *p,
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
    WgpuCtx *ctx = p->ctx;
    int prep = wgpu_inet_ensure_arena(p, max_cells, max_pairs, scalar_len);
    if (prep != 0) return prep;
    if (num_roots > 0) {
        wgpu_inet_ensure_roots(p, num_roots);
    }

    double t0 = now_ms();
    uint32_t cur_cells = 0;
    int rc = wgpu_inet_loop(
        p, max_cells, book_end, init_cells, max_pairs, init_active, max_alloc,
        max_supersteps, tags_in, ports_in, active_in, scalar_in, scalar_len,
        &cur_cells, out_supersteps, out_interactions, out_gpu_ms
    );

    if (rc == 0 && cur_cells > 0 && num_roots > 0 && p->pipe_gather) {
        uint64_t rbytes = (uint64_t)num_roots * 4;
        wgpuQueueWriteBuffer(ctx->queue, p->d_roots, 0, root_cells, (size_t)rbytes);

        WGPUBindGroupEntry eg[4];
        WGPUBuffer g_bufs[4] = { p->d_cells, p->d_roots, p->d_out_tags, p->d_out_vals };
        uint64_t g_szs[4] = { (uint64_t)p->cap_cells * 16, rbytes, rbytes, rbytes };
        for (uint32_t i = 0; i < 4; ++i) {
            eg[i] = (WGPUBindGroupEntry)WGPU_BIND_GROUP_ENTRY_INIT;
            eg[i].binding = i;
            eg[i].buffer = g_bufs[i];
            eg[i].size = g_szs[i];
        }
        WGPUBindGroupDescriptor dg = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
        dg.layout = p->bgl_gather;
        dg.entryCount = 4;
        dg.entries = eg;
        WGPUBindGroup bg_g = wgpuDeviceCreateBindGroup(ctx->device, &dg);

        WGPUCommandEncoder enc = wgpuDeviceCreateCommandEncoder(ctx->device, NULL);
        WGPUComputePassEncoder cp = wgpuCommandEncoderBeginComputePass(enc, NULL);
        wgpuComputePassEncoderSetPipeline(cp, p->pipe_gather);
        wgpuComputePassEncoderSetBindGroup(cp, 0, bg_g, 0, NULL);
        wgpuComputePassEncoderDispatchWorkgroups(cp, (num_roots + 63u) / 64u, 1, 1);
        wgpuComputePassEncoderEnd(cp);
        wgpuComputePassEncoderRelease(cp);
        wgpuCommandEncoderCopyBufferToBuffer(enc, p->d_out_tags, 0, p->st_out_tags, 0, rbytes);
        wgpuCommandEncoderCopyBufferToBuffer(enc, p->d_out_vals, 0, p->st_out_vals, 0, rbytes);
        WGPUCommandBuffer cmd = wgpuCommandEncoderFinish(enc, NULL);
        wgpuCommandEncoderRelease(enc);
        wgpuQueueSubmit(ctx->queue, 1, &cmd);
        wgpuCommandBufferRelease(cmd);
        wgpuDevicePoll(ctx->device, 1, NULL);
        wgpuBindGroupRelease(bg_g);

        MapState mt = { 0, 0 }, mv = { 0, 0 };
        WGPUBufferMapCallbackInfo cb1 = WGPU_BUFFER_MAP_CALLBACK_INFO_INIT;
        cb1.mode = WGPUCallbackMode_AllowSpontaneous; cb1.callback = on_map; cb1.userdata1 = &mt;
        wgpuBufferMapAsync(p->st_out_tags, WGPUMapMode_Read, 0, (size_t)rbytes, cb1);
        WGPUBufferMapCallbackInfo cb2 = WGPU_BUFFER_MAP_CALLBACK_INFO_INIT;
        cb2.mode = WGPUCallbackMode_AllowSpontaneous; cb2.callback = on_map; cb2.userdata1 = &mv;
        wgpuBufferMapAsync(p->st_out_vals, WGPUMapMode_Read, 0, (size_t)rbytes, cb2);
        wgpuDevicePoll(ctx->device, 1, NULL);

        if (!mt.ok || !mv.ok) {
            rc = -8;
        } else {
            const void *pt = wgpuBufferGetConstMappedRange(p->st_out_tags, 0, (size_t)rbytes);
            const void *pv = wgpuBufferGetConstMappedRange(p->st_out_vals, 0, (size_t)rbytes);
            if (pt && pv) {
                memcpy(root_tags_out, pt, (size_t)rbytes);
                memcpy(root_vals_out, pv, (size_t)rbytes);
            } else {
                rc = -9;
            }
            wgpuBufferUnmap(p->st_out_tags);
            wgpuBufferUnmap(p->st_out_vals);
        }
    }
    double t1 = now_ms();
    if (out_final_cells) *out_final_cells = cur_cells;
    if (out_e2e_ms) *out_e2e_ms = t1 - t0;
    return rc;
}

int wgpu_run_inet(
    WgpuCtx *ctx,
    const char *prep_wgsl,
    const char *rewrite_wgsl,
    const char *link_wgsl,
    const char *loop_wgsl,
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
    WgpuINetProg *p = wgpu_inet_compile(ctx, prep_wgsl, rewrite_wgsl, link_wgsl, loop_wgsl, NULL, NULL);
    if (!p) return -2;
    uint32_t cur_cells = 0;
    int rc = wgpu_inet_loop(
        p, max_cells, book_end, init_cells, max_pairs, init_active, max_alloc,
        max_supersteps, tags_io, ports_io, active_in, scalar_in, scalar_len,
        &cur_cells, out_supersteps, out_interactions, out_reduce_ms
    );

    if (rc == 0 && cur_cells > 0) {
        uint64_t rd_cells = (uint64_t)cur_cells * 16;
        WGPUBufferDescriptor bd = WGPU_BUFFER_DESCRIPTOR_INIT;
        bd.usage = WGPUBufferUsage_MapRead | WGPUBufferUsage_CopyDst;
        bd.size = rd_cells;
        WGPUBuffer st_cells = wgpuDeviceCreateBuffer(ctx->device, &bd);

        WGPUCommandEncoder enc = wgpuDeviceCreateCommandEncoder(ctx->device, NULL);
        wgpuCommandEncoderCopyBufferToBuffer(enc, p->d_cells, 0, st_cells, 0, rd_cells);
        WGPUCommandBuffer cmd = wgpuCommandEncoderFinish(enc, NULL);
        wgpuCommandEncoderRelease(enc);
        wgpuQueueSubmit(ctx->queue, 1, &cmd);
        wgpuCommandBufferRelease(cmd);
        wgpuDevicePoll(ctx->device, 1, NULL);

        MapState mc = { 0, 0 };
        WGPUBufferMapCallbackInfo cb1 = WGPU_BUFFER_MAP_CALLBACK_INFO_INIT;
        cb1.mode = WGPUCallbackMode_AllowSpontaneous; cb1.callback = on_map; cb1.userdata1 = &mc;
        wgpuBufferMapAsync(st_cells, WGPUMapMode_Read, 0, (size_t)rd_cells, cb1);
        wgpuDevicePoll(ctx->device, 1, NULL);

        if (!mc.ok) {
            rc = -8;
        } else {
            const uint32_t *pc = (const uint32_t *)wgpuBufferGetConstMappedRange(st_cells, 0, (size_t)rd_cells);
            if (pc) {
                wgpu_unpack_cells(cur_cells, pc, tags_io, ports_io);
            } else {
                rc = -9;
            }
            wgpuBufferUnmap(st_cells);
        }
        wgpuBufferRelease(st_cells);
    }
    if (out_final_cells) *out_final_cells = cur_cells;
    wgpu_inet_destroy(p);
    return rc;
}

/* --------------------------------------------------------------------------
 * Reusable Compiled DeltaNet Looped Transformer VM Handle
 * -------------------------------------------------------------------------- */

typedef struct WgpuDeltaVMProg {
    WgpuCtx *ctx;
    WGPUShaderModule shader;
    WGPUComputePipeline pipe;
    WGPUBindGroupLayout bgl;
    WGPUBuffer d_params;
    WGPUBuffer d_weights;
    uint64_t cap_weights;
    WGPUBuffer d_state;
    uint64_t cap_state;
    WGPUBuffer st_state;
    uint64_t cap_st_state;
    WGPUBindGroup bg;
} WgpuDeltaVMProg;

static void wgpu_dvm_release_bg(WgpuDeltaVMProg *p) {
    if (p->bg) {
        wgpuBindGroupRelease(p->bg);
        p->bg = NULL;
    }
}

void wgpu_dvm_destroy(WgpuDeltaVMProg *p) {
    if (!p) return;
    wgpu_dvm_release_bg(p);
    if (p->st_state) wgpuBufferRelease(p->st_state);
    if (p->d_state) wgpuBufferRelease(p->d_state);
    if (p->d_weights) wgpuBufferRelease(p->d_weights);
    if (p->d_params) wgpuBufferRelease(p->d_params);
    if (p->bgl) wgpuBindGroupLayoutRelease(p->bgl);
    if (p->pipe) wgpuComputePipelineRelease(p->pipe);
    if (p->shader) wgpuShaderModuleRelease(p->shader);
    free(p);
}

WgpuDeltaVMProg *wgpu_dvm_compile(
    WgpuCtx *ctx,
    const char *wgsl_src,
    const char *entry,
    double *out_compile_ms
) {
    if (!ctx || !wgsl_src || !entry) return NULL;
    double t0 = now_ms();

    WGPUShaderSourceWGSL wgsl = WGPU_SHADER_SOURCE_WGSL_INIT;
    wgsl.code = sv_from_cstr(wgsl_src);
    WGPUShaderModuleDescriptor sm_desc = WGPU_SHADER_MODULE_DESCRIPTOR_INIT;
    sm_desc.nextInChain = &wgsl.chain;
    WGPUShaderModule shader = wgpuDeviceCreateShaderModule(ctx->device, &sm_desc);
    if (!shader) return NULL;

    WGPUComputePipelineDescriptor pipe_desc = WGPU_COMPUTE_PIPELINE_DESCRIPTOR_INIT;
    pipe_desc.compute.module = shader;
    pipe_desc.compute.entryPoint = sv_from_cstr(entry);
    WGPUComputePipeline pipe = wgpuDeviceCreateComputePipeline(ctx->device, &pipe_desc);
    if (!pipe) {
        wgpuShaderModuleRelease(shader);
        return NULL;
    }

    WgpuDeltaVMProg *p = (WgpuDeltaVMProg *)calloc(1, sizeof(WgpuDeltaVMProg));
    if (!p) {
        wgpuComputePipelineRelease(pipe);
        wgpuShaderModuleRelease(shader);
        return NULL;
    }
    p->ctx = ctx;
    p->shader = shader;
    p->pipe = pipe;
    p->bgl = wgpuComputePipelineGetBindGroupLayout(pipe, 0);

    WGPUBufferDescriptor bd = WGPU_BUFFER_DESCRIPTOR_INIT;
    bd.size = 16;
    bd.usage = WGPUBufferUsage_Storage | WGPUBufferUsage_CopyDst;
    p->d_params = wgpuDeviceCreateBuffer(ctx->device, &bd);
    if (!p->bgl || !p->d_params) {
        wgpu_dvm_destroy(p);
        return NULL;
    }

    if (out_compile_ms) *out_compile_ms = now_ms() - t0;
    return p;
}

static int wgpu_dvm_ensure(WgpuDeltaVMProg *p, uint64_t w_bytes, uint64_t s_bytes) {
    WgpuCtx *ctx = p->ctx;
    int rebind = 0;

    if (w_bytes < 4) w_bytes = 4;
    if (s_bytes < 4) s_bytes = 4;

    if (!p->d_weights || p->cap_weights < w_bytes) {
        wgpu_dvm_release_bg(p);
        if (p->d_weights) wgpuBufferRelease(p->d_weights);
        WGPUBufferDescriptor bd = WGPU_BUFFER_DESCRIPTOR_INIT;
        bd.size = w_bytes;
        bd.usage = WGPUBufferUsage_Storage | WGPUBufferUsage_CopyDst;
        p->d_weights = wgpuDeviceCreateBuffer(ctx->device, &bd);
        if (!p->d_weights) { p->cap_weights = 0; return -1; }
        p->cap_weights = w_bytes;
        rebind = 1;
    }

    if (!p->d_state || p->cap_state < s_bytes) {
        wgpu_dvm_release_bg(p);
        if (p->d_state) wgpuBufferRelease(p->d_state);
        WGPUBufferDescriptor bd = WGPU_BUFFER_DESCRIPTOR_INIT;
        bd.size = s_bytes;
        bd.usage = WGPUBufferUsage_Storage | WGPUBufferUsage_CopyDst | WGPUBufferUsage_CopySrc;
        p->d_state = wgpuDeviceCreateBuffer(ctx->device, &bd);
        if (!p->d_state) { p->cap_state = 0; return -1; }
        p->cap_state = s_bytes;
        rebind = 1;
    }

    if (!p->st_state || p->cap_st_state < s_bytes) {
        if (p->st_state) wgpuBufferRelease(p->st_state);
        WGPUBufferDescriptor bd = WGPU_BUFFER_DESCRIPTOR_INIT;
        bd.size = s_bytes;
        bd.usage = WGPUBufferUsage_MapRead | WGPUBufferUsage_CopyDst;
        p->st_state = wgpuDeviceCreateBuffer(ctx->device, &bd);
        if (!p->st_state) { p->cap_st_state = 0; return -1; }
        p->cap_st_state = s_bytes;
    }

    if (rebind || !p->bg) {
        wgpu_dvm_release_bg(p);
        WGPUBindGroupEntry entries[3];
        memset(entries, 0, sizeof(entries));
        entries[0].binding = 0; entries[0].buffer = p->d_params;  entries[0].size = 16;
        entries[1].binding = 1; entries[1].buffer = p->d_weights; entries[1].size = p->cap_weights;
        entries[2].binding = 2; entries[2].buffer = p->d_state;   entries[2].size = p->cap_state;
        WGPUBindGroupDescriptor bgd = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
        bgd.layout = p->bgl;
        bgd.entryCount = 3;
        bgd.entries = entries;
        p->bg = wgpuDeviceCreateBindGroup(ctx->device, &bgd);
        if (!p->bg) return -2;
    }
    return 0;
}

int wgpu_dvm_exec(
    WgpuDeltaVMProg *p,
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
    WgpuCtx *ctx = p->ctx;
    uint64_t w_bytes = (uint64_t)w_len * 4u;
    uint64_t s_bytes = (uint64_t)state_len * 4u;
    if (wgpu_dvm_ensure(p, w_bytes, s_bytes) != 0) {
        return -2;
    }

    double t0 = now_ms();
    uint32_t params[4] = { batch, dk, ticks, w_stride };
    wgpuQueueWriteBuffer(ctx->queue, p->d_params, 0, params, 16);
    wgpuQueueWriteBuffer(ctx->queue, p->d_weights, 0, weights, (size_t)w_bytes);
    wgpuQueueWriteBuffer(ctx->queue, p->d_state, 0, state_io, (size_t)s_bytes);

    double tg0 = now_ms();
    WGPUCommandEncoder enc = wgpuDeviceCreateCommandEncoder(ctx->device, NULL);
    WGPUComputePassEncoder pass = wgpuCommandEncoderBeginComputePass(enc, NULL);
    wgpuComputePassEncoderSetPipeline(pass, p->pipe);
    wgpuComputePassEncoderSetBindGroup(pass, 0, p->bg, 0, NULL);
    wgpuComputePassEncoderDispatchWorkgroups(pass, (batch + 63u) / 64u, 1, 1);
    wgpuComputePassEncoderEnd(pass);
    wgpuComputePassEncoderRelease(pass);
    WGPUCommandBuffer cmd = wgpuCommandEncoderFinish(enc, NULL);
    wgpuCommandEncoderRelease(enc);
    wgpuQueueSubmit(ctx->queue, 1, &cmd);
    wgpuCommandBufferRelease(cmd);
    wgpuDevicePoll(ctx->device, 1, NULL);
    double tg1 = now_ms();
    if (out_gpu_ms) *out_gpu_ms = tg1 - tg0;

    WGPUCommandEncoder enc2 = wgpuDeviceCreateCommandEncoder(ctx->device, NULL);
    wgpuCommandEncoderCopyBufferToBuffer(enc2, p->d_state, 0, p->st_state, 0, s_bytes);
    WGPUCommandBuffer cmd2 = wgpuCommandEncoderFinish(enc2, NULL);
    wgpuCommandEncoderRelease(enc2);
    wgpuQueueSubmit(ctx->queue, 1, &cmd2);
    wgpuCommandBufferRelease(cmd2);
    wgpuDevicePoll(ctx->device, 1, NULL);

    MapState ms = { 0, 0 };
    WGPUBufferMapCallbackInfo cb = WGPU_BUFFER_MAP_CALLBACK_INFO_INIT;
    cb.mode = WGPUCallbackMode_AllowSpontaneous;
    cb.callback = on_map;
    cb.userdata1 = &ms;
    wgpuBufferMapAsync(p->st_state, WGPUMapMode_Read, 0, (size_t)s_bytes, cb);
    wgpuDevicePoll(ctx->device, 1, NULL);

    int rc = 0;
    if (!ms.ok) {
        rc = -3;
    } else {
        const void *mapped = wgpuBufferGetConstMappedRange(p->st_state, 0, (size_t)s_bytes);
        if (mapped) {
            memcpy(state_io, mapped, (size_t)s_bytes);
        } else {
            rc = -4;
        }
        wgpuBufferUnmap(p->st_state);
    }
    if (out_e2e_ms) *out_e2e_ms = now_ms() - t0;
    return rc;
}
