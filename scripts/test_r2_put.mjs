import assert from "node:assert/strict";
import test from "node:test";
import { upload } from "./r2_put.mjs";

function source(size, available = size) {
  return {
    closed: false,
    openSync: () => 1,
    fstatSync: () => ({ size }),
    readSync(fd, buf, pos, len, offset) {
      assert.equal(this.closed, false);
      if (offset >= available) return 0;
      buf[pos] = offset;
      return 1; // Legitimate short reads must be accumulated.
    },
    closeSync() { this.closed = true; },
  };
}

const created = { json: async () => ({ uploadId: "test" }) };
const part = (partNumber) => ({ json: async () => ({ partNumber, etag: "ok" }) });

test("short reads preserve exact bodies and completion order", async () => {
  for (const length of [0, 3, 7]) {
    const io = source(length);
    const received = [];
    let completed = false;
    async function request(method, url, body) {
      if (url.endsWith("=create")) return created;
      if (url.endsWith("&complete")) {
        completed = true;
        assert.deepEqual(JSON.parse(body).map(p => p.partNumber), [1, 2, 3]);
        return {};
      }
      received.push(...body);
      return part(Number(url.split("=").at(-1)));
    }
    const { size } = await upload("test", "mock", { io, request, partSize: 3 });
    assert.equal(size, length);
    assert.deepEqual(received, Array.from({length}, (_, i) => i));
    assert.equal(completed, length > 3);
    assert.ok(io.closed);
  }
});

test("premature EOF never uploads a short body or completes", async () => {
  for (const length of [3, 8]) {
    const io = source(length, length - 1);
    const calls = [];
    async function request(method, url, body) {
      calls.push(url);
      if (url.endsWith("=create")) return created;
      assert.equal(body.length, 3);
      return part(Number(url.split("=").at(-1)));
    }
    await assert.rejects(upload("test", "mock", { io, request, partSize: 3 }), /Unexpected EOF/);
    assert.equal(calls.length, length === 3 ? 0 : 3);
    assert.ok(io.closed);
  }
});

test("a failed part stops scheduling and drains peers before close", async () => {
  const io = source(30);
  const events = [];
  async function request(method, url) {
    if (url.endsWith("=create")) return created;
    const n = Number(url.split("=").at(-1));
    events.push(n);
    if (n === 1) throw new Error("part failure");
    await new Promise(resolve => setImmediate(resolve));
    assert.equal(io.closed, false);
    events.push(-n);
    return part(n);
  }
  await assert.rejects(upload("test", "mock", { io, request, partSize: 3 }), /part failure/);
  assert.deepEqual(events, [1, 2, 3, 4, -2, -3, -4]);
  assert.ok(io.closed);
});

test("changed source size precludes completion", async () => {
  const io = source(7);
  let size = 7;
  io.fstatSync = () => ({size});
  async function request(method, url) {
    if (url.endsWith("=create")) return created;
    assert.ok(url.includes("&part="));
    size = 6;
    return part(Number(url.split("=").at(-1)));
  }
  await assert.rejects(upload("test", "mock", { io, request, partSize: 3 }), /source size changed/);
  assert.ok(io.closed);
});

test("an incorrect part acknowledgement prevents completion", async () => {
  const io = source(7);
  const calls = [];
  async function request(method, url) {
    calls.push(url);
    if (url.endsWith("=create")) return created;
    return part(1);
  }
  await assert.rejects(upload("test", "mock", { io, request, partSize: 3 }), /Unexpected part number/);
  assert.ok(calls.every(url => !url.endsWith("&complete")));
  assert.ok(io.closed);
});
