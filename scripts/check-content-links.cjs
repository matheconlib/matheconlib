'use strict';

const { execFileSync } = require('node:child_process');
const { createRequire } = require('node:module');
const { posix, resolve } = require('node:path');

// The workflow reads this script from the base commit into a temporary file.
const requireWebsite = createRequire(resolve('website/package.json'));
const markdown = requireWebsite('markdown-it')({ html: true });

function headingAnchors(tokens) {
  const generated = new Set();
  const anchors = new Set();
  for (const token of tokens) {
    const inlineHtml = token.children?.filter(child => child.type === 'html_inline') ?? [];
    if (token.type === 'html_block') inlineHtml.push(token);
    for (const html of inlineHtml) {
      // GitHub permits explicit anchors such as <a name="custom-anchor"></a>.
      for (const match of html.content.matchAll(/<a\b[^>]*?\s(?:name|id)\s*=\s*["']([^"']+)["']/gi)) {
        anchors.add(match[1]);
      }
    }
  }
  for (let index = 0; index < tokens.length; index++) {
    if (tokens[index].type !== 'heading_open') continue;
    const title = tokens[index + 1].children
      .map(child => {
        if (child.type === 'text' || child.type === 'code_inline') return child.content;
        return child.type === 'softbreak' ? ' ' : '';
      })
      .join('');
    const base = title.toLowerCase().trim()
      .replace(/[^\p{L}\p{M}\p{N} _-]/gu, '')
      .replaceAll(' ', '-');
    let anchor = base;
    for (let suffix = 1; generated.has(anchor); suffix++) anchor = `${base}-${suffix}`;
    generated.add(anchor);
    anchors.add(anchor);
  }
  return anchors;
}

function destinations(tokens) {
  return tokens.flatMap(token => {
    if (token.type === 'link_open') return [token.attrGet('href')];
    if (token.type === 'image') return [token.attrGet('src')];
    return token.children ? destinations(token.children) : [];
  });
}

function localTarget(source, destination) {
  if (/^(?:[a-z][a-z0-9+.-]*:|\/\/)/i.test(destination)) return null;
  const index = destination.indexOf('#');
  const urlPath = (index < 0 ? destination : destination.slice(0, index)).split('?', 1)[0];
  const fragment = index < 0 ? '' : decodeURIComponent(destination.slice(index + 1));
  const decodedPath = decodeURIComponent(urlPath);
  let target = source;
  if (decodedPath) {
    target = decodedPath.startsWith('/')
      ? posix.normalize(decodedPath.slice(1))
      : posix.join(posix.dirname(source), decodedPath);
    target = target.replace(/\/$/, '');
  }
  return { target, fragment };
}

function checkLinks(sources) {
  const tracked = new Set(
    execFileSync('git', ['ls-files', '-z'], { encoding: 'utf8' }).split('\0').filter(Boolean),
  );
  const directories = new Set(['.']);
  for (const file of tracked) {
    for (let directory = posix.dirname(file); !directories.has(directory); directory = posix.dirname(directory)) {
      directories.add(directory);
    }
  }
  const parsed = new Map();
  function parse(file) {
    if (!parsed.has(file)) {
      // Read the tracked blob, so symlinks can't make us read outside the checkout.
      const contents = execFileSync('git', ['cat-file', 'blob', `:${file}`], { encoding: 'utf8' });
      parsed.set(file, markdown.parse(contents, {}));
    }
    return parsed.get(file);
  }
  const anchorCache = new Map();
  const errors = [];
  for (const source of sources) {
    if (!tracked.has(source) || !source.endsWith('.md')) {
      errors.push(`Expected a tracked Markdown file: ${source}`);
      continue;
    }
    for (const href of destinations(parse(source))) {
      let link;
      try {
        link = localTarget(source, href);
      } catch (error) {
        if (!(error instanceof URIError)) throw error;
        errors.push(`${source}: malformed URL encoding in ${JSON.stringify(href)}`);
        continue;
      }
      if (!link) continue;
      const { target, fragment } = link;
      if (!tracked.has(target) && !directories.has(target)) {
        errors.push(`${source}: no repository file or directory for ${JSON.stringify(href)}`);
        continue;
      }
      const page = directories.has(target) ? posix.join(target, 'README.md') : target;
      if (!fragment || !page.endsWith('.md') || !tracked.has(page)) continue;
      if (!anchorCache.has(page)) anchorCache.set(page, headingAnchors(parse(page)));
      if (!anchorCache.get(page).has(fragment)) {
        errors.push(`${source}: no anchor ${JSON.stringify(fragment)} in ${JSON.stringify(page)} (${JSON.stringify(href)})`);
      }
    }
  }
  return errors;
}

try {
  const sources = JSON.parse(process.argv[2]);
  if (!Array.isArray(sources) || !sources.length || sources.some(source => typeof source !== 'string')) {
    throw new Error('Pass a JSON array of changed Markdown paths.');
  }
  const errors = checkLinks(sources);
  if (errors.length) {
    console.error(errors.join('\n'));
    process.exitCode = 1;
  } else {
    console.log(`Checked local links in ${sources.length} Markdown file(s).`);
  }
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
