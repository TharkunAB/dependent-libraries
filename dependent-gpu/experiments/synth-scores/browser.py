import json
import sys
from pathlib import Path

output, bridge = (Path(arg) for arg in sys.argv[1:])
fixture = json.loads((output / "gather.json").read_text())
fixture["shader"] = (output / "gather.wgsl").read_text()
script = '''
const fixture = DATA;
try {
  const sized = (data) => ({data, byteLength: data.byteLength});
  const result = async (outputIndex) => {
    const run = await runDependentWgslKernel({
      wgslSource: fixture.shader,
      entryPoint: "inet_gather_roots",
      workgroupsX: Math.ceil(fixture.roots.length / 64),
      buffers: [
        sized(new Uint32Array(fixture.cells)),
        sized(new Uint32Array(fixture.roots)),
        sized(new Uint32Array(fixture.roots.length)),
        sized(new Uint32Array(fixture.roots.length)),
      ],
      outputIndex,
    });
    return { output: [...new Uint32Array(run.bytes.buffer)], adapter: run.adapterInfo?.description };
  };
  const tags = await result(2);
  const values = await result(3);
  if (String(tags.output) !== String(fixture.tags) || String(values.output) !== String(fixture.values)) {
    throw new Error(JSON.stringify({ tags, values }));
  }
  document.body.textContent = "WGSL PASS " + JSON.stringify({ tags, values });
} catch (error) {
  const unavailable = /unavailable|No WebGPU adapter/.test(String(error));
  document.body.textContent = (unavailable ? "WGSL UNAVAILABLE " : "WGSL FAIL ") + error;
}
'''
(output / "gather.html").write_text(
    "<!doctype html><meta charset=utf-8><body>WGSL pending</body><script type=module>\n"
    + bridge.read_text()
    + "\n"
    + script.replace("DATA", json.dumps(fixture), 1)
    + "</script>\n"
)
