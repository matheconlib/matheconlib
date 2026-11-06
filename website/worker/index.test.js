import test from "node:test";
import assert from "node:assert/strict";
import worker, { preconditionStatus } from "./index.js";

const object = {
  httpEtag: '"v1"',
  uploaded: new Date("2026-01-01T00:00:00Z"),
  writeHttpMetadata() {},
};

function fakeEnv() {
  return {
    ASSETS: { fetch: async () => new Response("asset", { status: 404 }) },
    DOCS: {
      async get(key, options) {
        if (key === "matheconlib/html/current.json") {
          return { json: async () => ({ prefix: "matheconlib/html/t/" }) };
        }
        const headers = options.onlyIf;
        const ifMatch = headers.get("If-Match");
        const ifNoneMatch = headers.get("If-None-Match");
        const unmodifiedSince = Date.parse(headers.get("If-Unmodified-Since"));
        const matchFails = ifMatch !== null && ifMatch.trim() !== "*" &&
          !ifMatch.split(",").some((tag) => tag.trim() === object.httpEtag);
        const dateFails = ifMatch === null && !Number.isNaN(unmodifiedSince) &&
          object.uploaded.getTime() > unmodifiedSince;
        const noneMatchFails = ifNoneMatch !== null &&
          (ifNoneMatch.trim() === "*" || ifNoneMatch.split(",").some(
            (tag) => tag.trim().replace(/^W\//, "") === object.httpEtag,
          ));
        return matchFails || dateFails || noneMatchFails
          ? { ...object }
          : { ...object, body: "document" };
      },
    },
  };
}

for (const { name, method = "GET", headers = {}, status } of [
  { name: "GET with a current If-None-Match", headers: { "If-None-Match": '"v1"' }, status: 304 },
  { name: "HEAD with a current If-None-Match", method: "HEAD", headers: { "If-None-Match": '"v1"' }, status: 304 },
  { name: "GET with a failing If-Match", headers: { "If-Match": '"v0"' }, status: 412 },
  { name: "GET with a failing If-Unmodified-Since", headers: { "If-Unmodified-Since": "Wed, 31 Dec 2025 00:00:00 GMT" }, status: 412 },
  { name: "GET with a passing If-Match", headers: { "If-Match": '"v1"' }, status: 200 },
  { name: "GET without conditional headers", status: 200 },
]) {
  test(name, async () => {
    const response = await worker.fetch(
      new Request("https://example.com/docs/index.html", { method, headers }),
      fakeEnv(),
    );
    assert.equal(response.status, status);
    assert.equal(response.headers.get("ETag"), '"v1"');
    assert.equal(response.headers.get("Cache-Control"), "public, max-age=300");
    assert.equal(await response.text(), status === 200 ? "document" : "");
    if (status !== 200) assert.equal(response.body, null);
  });
}

for (const { name, headers, status } of [
  { name: "If-Match wildcard passes", headers: { "If-Match": "*" }, status: 304 },
  { name: "If-Match list containing the ETag passes", headers: { "If-Match": '"x", "v1"' }, status: 304 },
  { name: "weak If-Match fails strong comparison", headers: { "If-Match": 'W/"v1"' }, status: 412 },
  { name: "unparsable If-Unmodified-Since is ignored", headers: { "If-Unmodified-Since": "invalid" }, status: 304 },
]) {
  test(name, () => {
    assert.equal(preconditionStatus(new Headers(headers), object), status);
  });
}
