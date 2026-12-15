// Minimal browser WebGPU imperative shell (~50 lines) consuming the exact same
// WGSL source strings emitted by Data.WGSL.Dependent.emitWGSL.

export async function runDependentWgslKernel({
  wgslSource,
  entryPoint = "kernel_main",
  workgroupsX,
  buffers, // Array of { data: TypedArray | null, byteLength: number, readWrite?: boolean }
  outputIndex,
}) {
  if (typeof navigator === "undefined" || !navigator.gpu) {
    throw new Error("WebGPU (navigator.gpu) is unavailable in this browser.");
  }
  const adapter =
    (await navigator.gpu.requestAdapter()) ||
    (await navigator.gpu.requestAdapter({ forceFallbackAdapter: true }));
  if (!adapter) {
    throw new Error("No WebGPU adapter is available.");
  }
  const device = await adapter.requestDevice();
  const module = device.createShaderModule({ code: wgslSource });
  const info = await module.getCompilationInfo();
  const errs = info.messages.filter((m) => m.type === "error");
  if (errs.length > 0) {
    throw new Error(errs.map((e) => `${e.lineNum}:${e.linePos} ${e.message}`).join("\n"));
  }

  const pipeline = device.createComputePipeline({
    layout: "auto",
    compute: { module, entryPoint },
  });

  const gpuBufs = buffers.map((b, i) => {
    const size = Math.max(4, Math.ceil(b.byteLength / 4) * 4);
    const usage =
      GPUBufferUsage.STORAGE |
      GPUBufferUsage.COPY_DST |
      (b.readWrite || i === outputIndex ? GPUBufferUsage.COPY_SRC : 0);
    const buf = device.createBuffer({ size, usage });
    if (b.data) device.queue.writeBuffer(buf, 0, b.data);
    return { buf, size };
  });

  const bindGroup = device.createBindGroup({
    layout: pipeline.getBindGroupLayout(0),
    entries: gpuBufs.map((g, i) => ({ binding: i, resource: { buffer: g.buf } })),
  });

  const outSpec = gpuBufs[outputIndex];
  const staging = device.createBuffer({
    size: outSpec.size,
    usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST,
  });

  const t0 = performance.now();
  const enc = device.createCommandEncoder();
  const pass = enc.beginComputePass();
  pass.setPipeline(pipeline);
  pass.setBindGroup(0, bindGroup);
  pass.dispatchWorkgroups(workgroupsX);
  pass.end();
  enc.copyBufferToBuffer(outSpec.buf, 0, staging, 0, outSpec.size);
  device.queue.submit([enc.finish()]);
  await staging.mapAsync(GPUMapMode.READ);
  const bytes = new Uint8Array(staging.getMappedRange()).slice();
  const elapsedMs = performance.now() - t0;

  staging.unmap();
  staging.destroy();
  for (const g of gpuBufs) g.buf.destroy();
  device.destroy();
  return { bytes, elapsedMs, adapterInfo: adapter.info || null };
}
