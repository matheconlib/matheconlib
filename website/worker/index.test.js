import test from "node:test";
import assert from "node:assert/strict";
import worker, { parseHttpDate, preconditionStatus } from "./index.js";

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
  { name: "GET with a current If-None-Match and an ISO If-Unmodified-Since", headers: { "If-None-Match": '"v1"', "If-Unmodified-Since": "2025-12-31" }, status: 304 },
  { name: "HEAD with a current If-None-Match and an ISO If-Unmodified-Since", method: "HEAD", headers: { "If-None-Match": '"v1"', "If-Unmodified-Since": "2025-12-31" }, status: 304 },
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
  { name: "failing RFC 850 If-Unmodified-Since", headers: { "If-Unmodified-Since": "Wednesday, 31-Dec-25 00:00:00 GMT" }, status: 412 },
  { name: "failing asctime If-Unmodified-Since", headers: { "If-Unmodified-Since": "Wed Dec 31 00:00:00 2025" }, status: 412 },
  { name: "passing If-Unmodified-Since at the upload second", headers: { "If-Unmodified-Since": "Thu, 01 Jan 2026 00:00:00 GMT" }, status: 304 },
  { name: "If-Unmodified-Since with two members is ignored", headers: { "If-Unmodified-Since": "Wed, 31 Dec 2025 00:00:00 GMT, Wed, 31 Dec 2025 00:00:00 GMT" }, status: 304 },
]) {
  test(name, () => {
    assert.equal(preconditionStatus(new Headers(headers), object), status);
  });
}

test("parseHttpDate accepts the three HTTP-date formats", () => {
  const expected = Date.UTC(1994, 10, 6, 8, 49, 37);
  assert.equal(parseHttpDate("Sun, 06 Nov 1994 08:49:37 GMT"), expected);
  assert.equal(parseHttpDate("Sunday, 06-Nov-94 08:49:37 GMT"), expected);
  assert.equal(parseHttpDate("Sun Nov  6 08:49:37 1994"), expected);
});

test("parseHttpDate rejects values outside the HTTP-date grammar", () => {
  for (const value of [
    null,
    "",
    "2025-12-31",
    "2025-12-31T00:00:00Z",
    "Wed, 31 Dec 2025 00:00:00 UTC",
    "Wed, 31 Dec 2025 00:00:00 +0000",
    "wed, 31 dec 2025 00:00:00 GMT",
    "Wed, 31 Dec 2025 00:00 GMT",
    "Wed,  31 Dec 2025 00:00:00 GMT",
    " Wed, 31 Dec 2025 00:00:00 GMT",
    "Wed, 31 Feb 2025 00:00:00 GMT",
    "Wed, 00 Dec 2025 00:00:00 GMT",
    "Wed, 31 Dec 2025 24:00:00 GMT",
    "Wed, 31 Dec 2025 00:60:00 GMT",
  ]) {
    assert.ok(Number.isNaN(parseHttpDate(value)), `accepted ${JSON.stringify(value)}`);
  }
});
