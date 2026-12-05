// Serve the generated API documentation from R2 under /docs/. Only paths listed
// in `assets.run_worker_first` reach this script; everything else is a static
// asset. CI uploads each documentation tree and then points current.json at it.

const DOCS = "/docs/";
const POINTER = "matheconlib/html/current.json";
const POINTER_TTL_MS = 60_000;
const CONTENT_TYPES = {
  css: "text/css; charset=utf-8",
  html: "text/html; charset=utf-8",
  js: "text/javascript; charset=utf-8",
  json: "application/json",
  md: "text/markdown; charset=utf-8",
  svg: "image/svg+xml",
};

let pointer = null;

const MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
const MONTH = MONTHS.join("|");
const TIME = "(\\d{2}):(\\d{2}):(\\d{2})";
const IMF_FIXDATE = new RegExp(`^(?:Mon|Tue|Wed|Thu|Fri|Sat|Sun), (\\d{2}) (${MONTH}) (\\d{4}) ${TIME} GMT$`);
const RFC850_DATE = new RegExp(
  `^(?:Monday|Tuesday|Wednesday|Thursday|Friday|Saturday|Sunday), (\\d{2})-(${MONTH})-(\\d{2}) ${TIME} GMT$`,
);
const ASCTIME_DATE = new RegExp(`^(?:Mon|Tue|Wed|Thu|Fri|Sat|Sun) (${MONTH}) ([ \\d]\\d) ${TIME} (\\d{4})$`);

// Parse an RFC 9110 section 5.6.7 HTTP-date, returning NaN for anything else.
// `Date.parse` also accepts forms such as ISO dates, which section 13.1.4 says to ignore.
export function parseHttpDate(value) {
  if (value === null) return NaN;
  let day, month, year, hour, minute, second, match;
  if ((match = IMF_FIXDATE.exec(value))) {
    [, day, month, year, hour, minute, second] = match;
  } else if ((match = RFC850_DATE.exec(value))) {
    [, day, month, year, hour, minute, second] = match;
    // A two-digit year more than 50 years ahead names the most recent such past year.
    const now = new Date().getUTCFullYear();
    year = now - (now % 100) + Number(year);
    if (year > now + 50) year -= 100;
  } else if ((match = ASCTIME_DATE.exec(value))) {
    [, month, day, hour, minute, second, year] = match;
  } else {
    return NaN;
  }
  [day, year, hour, minute, second] = [day, year, hour, minute, second].map(Number);
  const monthIndex = MONTHS.indexOf(month);
  if (day < 1 || hour > 23 || minute > 59 || second > 60) return NaN;
  const time = Date.UTC(year, monthIndex, day, hour, minute, Math.min(second, 59));
  // Reject calendar overflow such as 31 Feb.
  if (new Date(time).getUTCDate() !== day) return NaN;
  return time + (second === 60 ? 1000 : 0);
}

// R2 does not say which precondition failed. RFC 9110 section 13.2.2 answers 412
// for a failed If-Match or If-Unmodified-Since and 304 for a current GET or HEAD.
export function preconditionStatus(headers, object) {
  const ifMatch = headers.get("If-Match");
  if (ifMatch !== null) {
    const matches = ifMatch.trim() === "*" ||
      (ifMatch.match(/(?:W\/)?"[^"]*"/g) ?? []).some(
        (tag) => !tag.startsWith("W/") && tag === object.httpEtag,
      );
    if (!matches) return 412;
  } else {
    const unmodifiedSince = parseHttpDate(headers.get("If-Unmodified-Since"));
    if (!Number.isNaN(unmodifiedSince) &&
        Math.floor(object.uploaded.getTime() / 1000) * 1000 > unmodifiedSince) {
      return 412;
    }
  }
  return 304;
}

async function currentPrefix(bucket) {
  if (pointer && pointer.expires > Date.now()) return pointer.prefix;
  const object = await bucket.get(POINTER);
  if (!object) return null;
  const { prefix } = await object.json();
  pointer = { prefix, expires: Date.now() + POINTER_TTL_MS };
  return prefix;
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (url.pathname === "/docs") {
      return Response.redirect(`${url.origin}${DOCS}${url.search}`, 301);
    }
    if (!url.pathname.startsWith(DOCS)) return env.ASSETS.fetch(request);
    if (request.method !== "GET" && request.method !== "HEAD") {
      return new Response(null, { status: 405, headers: { Allow: "GET, HEAD" } });
    }

    let path;
    try {
      path = decodeURIComponent(url.pathname.slice(DOCS.length));
    } catch {
      return new Response("Bad Request", { status: 400 });
    }
    if (path === "" || path.endsWith("/")) path += "index.html";

    const prefix = await currentPrefix(env.DOCS);
    const object = prefix && (await env.DOCS.get(prefix + path, { onlyIf: request.headers }));
    // Static assets have nothing under /docs/, so this renders the site's 404 page.
    if (!object) return env.ASSETS.fetch(request);

    const headers = new Headers();
    object.writeHttpMetadata(headers);
    headers.set("ETag", object.httpEtag);
    headers.set("Cache-Control", "public, max-age=300");
    const type = CONTENT_TYPES[path.slice(path.lastIndexOf(".") + 1)];
    if (type) headers.set("Content-Type", type);
    // R2 omits the body when a conditional request's precondition fails.
    if (!("body" in object)) {
      return new Response(null, { status: preconditionStatus(request.headers, object), headers });
    }
    return new Response(request.method === "HEAD" ? null : object.body, { headers });
  },
};
