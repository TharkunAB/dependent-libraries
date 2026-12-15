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

int wgpu_run_inet(
    WgpuCtx *ctx,
    const char *rewrite_wgsl,
    const char *link_wgsl,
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
    if (!ctx || !rewrite_wgsl || !link_wgsl || max_cells == 0 || max_pairs == 0) {
        return -1;
    }

    WGPUShaderSourceWGSL wgsl_rw = WGPU_SHADER_SOURCE_WGSL_INIT;
    wgsl_rw.code = sv_from_cstr(rewrite_wgsl);
    WGPUShaderModuleDescriptor sm_rw_desc = WGPU_SHADER_MODULE_DESCRIPTOR_INIT;
    sm_rw_desc.nextInChain = &wgsl_rw.chain;
    WGPUShaderModule sm_rw = wgpuDeviceCreateShaderModule(ctx->device, &sm_rw_desc);
    if (!sm_rw) return -2;

    WGPUShaderSourceWGSL wgsl_lk = WGPU_SHADER_SOURCE_WGSL_INIT;
    wgsl_lk.code = sv_from_cstr(link_wgsl);
    WGPUShaderModuleDescriptor sm_lk_desc = WGPU_SHADER_MODULE_DESCRIPTOR_INIT;
    sm_lk_desc.nextInChain = &wgsl_lk.chain;
    WGPUShaderModule sm_lk = wgpuDeviceCreateShaderModule(ctx->device, &sm_lk_desc);
    if (!sm_lk) { wgpuShaderModuleRelease(sm_rw); return -3; }

    WGPUComputePipelineDescriptor p_rw_desc = WGPU_COMPUTE_PIPELINE_DESCRIPTOR_INIT;
    p_rw_desc.compute.module = sm_rw;
    p_rw_desc.compute.entryPoint = sv_from_cstr("inet_rewrite");
    WGPUComputePipeline pipe_rw = wgpuDeviceCreateComputePipeline(ctx->device, &p_rw_desc);

    WGPUComputePipelineDescriptor p_lk_desc = WGPU_COMPUTE_PIPELINE_DESCRIPTOR_INIT;
    p_lk_desc.compute.module = sm_lk;
    p_lk_desc.compute.entryPoint = sv_from_cstr("inet_link_discover");
    WGPUComputePipeline pipe_lk = wgpuDeviceCreateComputePipeline(ctx->device, &p_lk_desc);
    if (!pipe_rw || !pipe_lk) {
        if (pipe_rw) wgpuComputePipelineRelease(pipe_rw);
        if (pipe_lk) wgpuComputePipelineRelease(pipe_lk);
        wgpuShaderModuleRelease(sm_lk);
        wgpuShaderModuleRelease(sm_rw);
        return -4;
    }

    uint64_t tags_bytes = (uint64_t)max_cells * 4;
    uint64_t ports_bytes = (uint64_t)max_cells * 16;
    uint64_t act_bytes = (uint64_t)max_pairs * 8;
    uint64_t ctrs_bytes = 16;

    WGPUBufferDescriptor bd = WGPU_BUFFER_DESCRIPTOR_INIT;
    bd.usage = WGPUBufferUsage_Storage | WGPUBufferUsage_CopyDst | WGPUBufferUsage_CopySrc;
    bd.size = tags_bytes;  WGPUBuffer d_tags = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = ports_bytes; WGPUBuffer d_ports = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = ports_bytes; WGPUBuffer d_fwd = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = act_bytes;   WGPUBuffer d_actA = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = act_bytes;   WGPUBuffer d_actB = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = ctrs_bytes;  WGPUBuffer d_ctrs = wgpuDeviceCreateBuffer(ctx->device, &bd);

    bd.usage = WGPUBufferUsage_MapRead | WGPUBufferUsage_CopyDst;
    bd.size = ctrs_bytes;  WGPUBuffer st_ctrs = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = tags_bytes;  WGPUBuffer st_tags = wgpuDeviceCreateBuffer(ctx->device, &bd);
    bd.size = ports_bytes; WGPUBuffer st_ports = wgpuDeviceCreateBuffer(ctx->device, &bd);

    if (init_cells > 0) {
        wgpuQueueWriteBuffer(ctx->queue, d_tags, 0, tags_io, (size_t)init_cells * 4);
        wgpuQueueWriteBuffer(ctx->queue, d_ports, 0, ports_io, (size_t)init_cells * 16);
    }
    if (init_active > 0) {
        wgpuQueueWriteBuffer(ctx->queue, d_actA, 0, active_in, (size_t)init_active * 8);
    }
    uint32_t init_ctrs[4] = { init_cells, 0, init_active, 0 };
    wgpuQueueWriteBuffer(ctx->queue, d_ctrs, 0, init_ctrs, 16);
    wgpuDevicePoll(ctx->device, 1, NULL);

    WGPUBindGroupLayout bgl_rw = wgpuComputePipelineGetBindGroupLayout(pipe_rw, 0);
    WGPUBindGroupLayout bgl_lk = wgpuComputePipelineGetBindGroupLayout(pipe_lk, 0);

    WGPUBindGroup bg_rw[2], bg_lk[2];
    for (int p = 0; p < 2; ++p) {
        WGPUBuffer act_read = (p == 0) ? d_actA : d_actB;
        WGPUBuffer act_write = (p == 0) ? d_actB : d_actA;

        WGPUBindGroupEntry e_rw[5];
        WGPUBuffer rw_bufs[5] = { d_tags, d_ports, d_fwd, act_read, d_ctrs };
        uint64_t rw_szs[5] = { tags_bytes, ports_bytes, ports_bytes, act_bytes, ctrs_bytes };
        for (uint32_t i = 0; i < 5; ++i) {
            e_rw[i] = (WGPUBindGroupEntry)WGPU_BIND_GROUP_ENTRY_INIT;
            e_rw[i].binding = i;
            e_rw[i].buffer = rw_bufs[i];
            e_rw[i].size = rw_szs[i];
        }
        WGPUBindGroupDescriptor d1 = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
        d1.layout = bgl_rw;
        d1.entryCount = 5;
        d1.entries = e_rw;
        bg_rw[p] = wgpuDeviceCreateBindGroup(ctx->device, &d1);

        WGPUBindGroupEntry e_lk[5];
        WGPUBuffer lk_bufs[5] = { d_tags, d_ports, d_fwd, act_write, d_ctrs };
        for (uint32_t i = 0; i < 5; ++i) {
            e_lk[i] = (WGPUBindGroupEntry)WGPU_BIND_GROUP_ENTRY_INIT;
            e_lk[i].binding = i;
            e_lk[i].buffer = lk_bufs[i];
            e_lk[i].size = rw_szs[i];
        }
        WGPUBindGroupDescriptor d2 = WGPU_BIND_GROUP_DESCRIPTOR_INIT;
        d2.layout = bgl_lk;
        d2.entryCount = 5;
        d2.entries = e_lk;
        bg_lk[p] = wgpuDeviceCreateBindGroup(ctx->device, &d2);
    }

    uint32_t cur_cells = init_cells;
    uint32_t cur_active = init_active;
    uint32_t total_interactions = 0;
    uint32_t step = 0;
    int rc = 0;

    double t0 = now_ms();
    while (cur_active > 0 && step < max_supersteps) {
        int parity = (int)(step & 1u);
        uint32_t step_ctrs[2] = { 0, cur_active };
        wgpuQueueWriteBuffer(ctx->queue, d_ctrs, 4, step_ctrs, 8);

        uint32_t rw_groups = (cur_active + 63u) / 64u;
        uint32_t cell_bound = cur_cells + cur_active * 4u;
        if (cell_bound > max_cells) cell_bound = max_cells;
        uint32_t lk_groups = (cell_bound + 63u) / 64u;

        WGPUCommandEncoder enc = wgpuDeviceCreateCommandEncoder(ctx->device, NULL);
        WGPUComputePassEncoder cp1 = wgpuCommandEncoderBeginComputePass(enc, NULL);
        wgpuComputePassEncoderSetPipeline(cp1, pipe_rw);
        wgpuComputePassEncoderSetBindGroup(cp1, 0, bg_rw[parity], 0, NULL);
        wgpuComputePassEncoderDispatchWorkgroups(cp1, rw_groups, 1, 1);
        wgpuComputePassEncoderEnd(cp1);
        wgpuComputePassEncoderRelease(cp1);

        WGPUComputePassEncoder cp2 = wgpuCommandEncoderBeginComputePass(enc, NULL);
        wgpuComputePassEncoderSetPipeline(cp2, pipe_lk);
        wgpuComputePassEncoderSetBindGroup(cp2, 0, bg_lk[parity], 0, NULL);
        wgpuComputePassEncoderDispatchWorkgroups(cp2, lk_groups, 1, 1);
        wgpuComputePassEncoderEnd(cp2);
        wgpuComputePassEncoderRelease(cp2);

        wgpuCommandEncoderCopyBufferToBuffer(enc, d_ctrs, 0, st_ctrs, 0, ctrs_bytes);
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
        wgpuBufferMapAsync(st_ctrs, WGPUMapMode_Read, 0, (size_t)ctrs_bytes, mcb);
        wgpuDevicePoll(ctx->device, 1, NULL);
        if (!mst.ok) { rc = -5; break; }
        const uint32_t *cptr = (const uint32_t *)wgpuBufferGetConstMappedRange(st_ctrs, 0, (size_t)ctrs_bytes);
        if (!cptr) { wgpuBufferUnmap(st_ctrs); rc = -6; break; }
        cur_cells = cptr[0];
        cur_active = cptr[1];
        total_interactions = cptr[3];
        wgpuBufferUnmap(st_ctrs);
        ++step;
        if (cur_cells > max_cells || cur_active > max_pairs) { rc = -7; break; }
    }
    double t1 = now_ms();

    if (rc == 0 && cur_cells > 0) {
        uint64_t rd_tags = (uint64_t)cur_cells * 4;
        uint64_t rd_ports = (uint64_t)cur_cells * 16;
        WGPUCommandEncoder enc = wgpuDeviceCreateCommandEncoder(ctx->device, NULL);
        wgpuCommandEncoderCopyBufferToBuffer(enc, d_tags, 0, st_tags, 0, rd_tags);
        wgpuCommandEncoderCopyBufferToBuffer(enc, d_ports, 0, st_ports, 0, rd_ports);
        WGPUCommandBuffer cmd = wgpuCommandEncoderFinish(enc, NULL);
        wgpuCommandEncoderRelease(enc);
        wgpuQueueSubmit(ctx->queue, 1, &cmd);
        wgpuCommandBufferRelease(cmd);
        wgpuDevicePoll(ctx->device, 1, NULL);

        MapState mt = { 0, 0 }, mp = { 0, 0 };
        WGPUBufferMapCallbackInfo cb1 = WGPU_BUFFER_MAP_CALLBACK_INFO_INIT;
        cb1.mode = WGPUCallbackMode_AllowSpontaneous; cb1.callback = on_map; cb1.userdata1 = &mt;
        wgpuBufferMapAsync(st_tags, WGPUMapMode_Read, 0, (size_t)rd_tags, cb1);
        WGPUBufferMapCallbackInfo cb2 = WGPU_BUFFER_MAP_CALLBACK_INFO_INIT;
        cb2.mode = WGPUCallbackMode_AllowSpontaneous; cb2.callback = on_map; cb2.userdata1 = &mp;
        wgpuBufferMapAsync(st_ports, WGPUMapMode_Read, 0, (size_t)rd_ports, cb2);
        wgpuDevicePoll(ctx->device, 1, NULL);

        if (!mt.ok || !mp.ok) {
            rc = -8;
        } else {
            const void *pt = wgpuBufferGetConstMappedRange(st_tags, 0, (size_t)rd_tags);
            const void *pp = wgpuBufferGetConstMappedRange(st_ports, 0, (size_t)rd_ports);
            if (pt && pp) {
                memcpy(tags_io, pt, (size_t)rd_tags);
                memcpy(ports_io, pp, (size_t)rd_ports);
            } else {
                rc = -9;
            }
            wgpuBufferUnmap(st_tags);
            wgpuBufferUnmap(st_ports);
        }
    }

    if (out_final_cells) *out_final_cells = cur_cells;
    if (out_supersteps) *out_supersteps = step;
    if (out_interactions) *out_interactions = total_interactions;
    if (out_reduce_ms) *out_reduce_ms = t1 - t0;

    for (int p = 0; p < 2; ++p) {
        wgpuBindGroupRelease(bg_rw[p]);
        wgpuBindGroupRelease(bg_lk[p]);
    }
    wgpuBindGroupLayoutRelease(bgl_rw);
    wgpuBindGroupLayoutRelease(bgl_lk);
    wgpuBufferRelease(st_ctrs);
    wgpuBufferRelease(st_tags);
    wgpuBufferRelease(st_ports);
    wgpuBufferRelease(d_tags);
    wgpuBufferRelease(d_ports);
    wgpuBufferRelease(d_fwd);
    wgpuBufferRelease(d_actA);
    wgpuBufferRelease(d_actB);
    wgpuBufferRelease(d_ctrs);
    wgpuComputePipelineRelease(pipe_rw);
    wgpuComputePipelineRelease(pipe_lk);
    wgpuShaderModuleRelease(sm_rw);
    wgpuShaderModuleRelease(sm_lk);
    return rc;
}
