#!/usr/bin/env node
// Upload a file to a cfbox signed R2 URL (single PUT through 32 MiB).
import * as fs from "node:fs";
import { pathToFileURL } from "node:url";

const PART = 32 * 1024 * 1024;

function readChunk(io, fd, offset, length) {
  const buf = Buffer.allocUnsafe(length);
  let pos = 0;
  while (pos < length) {
    const n = io.readSync(fd, buf, pos, length - pos, offset + pos);
    if (n === 0) throw new Error(`Unexpected EOF at byte ${offset + pos}`);
    pos += n;
  }
  return buf;
}

async function req(method, target, body, headers = {}) {
  for (let i = 1; ; i++) {
    try {
      const r = await fetch(target, { method, body, headers });
      if (r.ok) return r;
      const txt = await r.text();
      if (i >= 4) throw new Error(`${method} ${r.status}: ${txt}`);
    } catch (e) {
      if (i >= 4) throw e;
    }
    await new Promise((ok) => setTimeout(ok, 1000 * i));
  }
}

export async function upload(file, url, { io = fs, request = req, partSize = PART } = {}) {
  const fd = io.openSync(file, "r");
  try {
    const size = io.fstatSync(fd).size;
    function verify(bytes) {
      if (bytes !== size || io.fstatSync(fd).size !== size) {
        throw new Error("Upload byte count or source size changed");
      }
    }
    if (size <= partSize) {
      const body = readChunk(io, fd, 0, size);
      verify(body.length);
      const response = await request("PUT", url, body);
      verify(body.length);
      return { size, response };
    }

    const sep = url.includes("?") ? "&" : "?";
    const { uploadId } = await (await request("POST", `${url}${sep}mpu=create`)).json();
    if (!uploadId) throw new Error("Missing multipart upload ID");
    const target = `${url}${sep}mpu=${encodeURIComponent(uploadId)}`;
    const total = Math.ceil(size / partSize);
    const parts = new Array(total);
    let next = 0;
    let bytes = 0;
    let stopped = false;
    async function worker() {
      try {
        while (!stopped && next < total) {
          const idx = next++;
          const offset = idx * partSize;
          const body = readChunk(io, fd, offset, Math.min(partSize, size - offset));
          const r = await request("PUT", `${target}&part=${idx + 1}`, body);
          const part = await r.json();
          if (part.partNumber !== idx + 1) throw new Error("Unexpected part number");
          parts[idx] = part;
          bytes += body.length;
        }
      } catch (err) {
        stopped = true;
        throw err;
      }
    }

    // The signed helper protocol here only defines create, part and complete.
    // Never send an object DELETE as a substitute for multipart cancellation.
    const results = await Promise.allSettled(Array.from({ length: Math.min(4, total) }, worker));
    const failure = results.find((result) => result.status === "rejected");
    if (failure) throw failure.reason;
    verify(bytes);
    const response = await request("POST", `${target}&complete`, JSON.stringify(parts),
      { "content-type": "application/json" });
    return { size, response };
  } finally {
    io.closeSync(fd);
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [file, url] = process.argv.slice(2);
  if (!file || !url) {
    console.error("Usage: node r2_put.mjs <file> <signed-url>");
    process.exitCode = 2;
  } else {
    const start = Date.now();
    const { size, response } = await upload(file, url);
    const parts = size > PART ? ` (${Math.ceil(size / PART)} parts)` : "";
    console.log(`Uploaded ${(size / 1048576).toFixed(1)} MiB${parts} in ${((Date.now() - start) / 1000).toFixed(1)}s: ${await response.text()}`);
  }
}
