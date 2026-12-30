'use strict';

const assert = require('node:assert/strict');
const { execFileSync, spawnSync } = require('node:child_process');
const { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } = require('node:fs');
const { tmpdir } = require('node:os');
const { dirname, join, resolve } = require('node:path');
const test = require('node:test');

const repository = resolve(__dirname, '../..');
const checker = join(repository, 'scripts/check-content-links.cjs');

function checkInFixture(t, files, sources = ['guide.md']) {
  const cwd = mkdtempSync(join(tmpdir(), 'content-links-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  execFileSync('git', ['init', '--quiet'], { cwd });
  symlinkSync(join(repository, 'website'), join(cwd, 'website'), 'dir');
  for (const [name, contents] of Object.entries(files)) {
    const path = join(cwd, name);
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, contents);
  }
  execFileSync('git', ['add', '--', ...Object.keys(files)], { cwd });
  return spawnSync(process.execPath, [checker, JSON.stringify(sources)], { cwd, encoding: 'utf8' });
}

test('validates relative paths, references, images and heading anchors', t => {
  const result = checkInFixture(t, {
    'guide.md': [
      '# Project setup',
      '[Go up](#project-setup)',
      '[Setup][ref]',
      '[Duplicate heading](docs/Other%20Guide.md#déjà-vu-1)',
      '[Directory](docs/#contents)',
      '[Explicit anchor](docs/README.md#custom)',
      '![Local image](docs/logo.svg)',
      '[ref]: <docs/Other Guide.md#using-a-code-sample>',
    ].join('\n\n'),
    'docs/Other Guide.md': [
      '## Using a `code` sample',
      '### Déjà vu!',
      '### Déjà vu?',
    ].join('\n\n'),
    'docs/README.md': '# Contents\n\n<a name="custom"></a>\n',
    'docs/logo.svg': '<svg></svg>',
  });
  assert.equal(result.status, 0, result.stderr);
});

test('reports missing paths, anchors and links outside the checkout', t => {
  const result = checkInFixture(t, {
    'guide.md': [
      '[Missing](absent.md)',
      '[Stale anchor](other.md#old)',
      '[Invalid encoding](other.md#%FF)',
      '[Escape](../outside.md)',
    ].join('\n'),
    'other.md': '# New',
  });
  assert.equal(result.status, 1);
  assert.match(result.stderr, /absent\.md/);
  assert.match(result.stderr, /no anchor "old"/);
  assert.match(result.stderr, /malformed URL encoding/);
  assert.match(result.stderr, /\.\.\/outside\.md/);
});

test('ignores examples and external URLs', t => {
  const result = checkInFixture(t, {
    'guide.md': [
      '[External](https://invalid.invalid/missing)',
      '`[Inline code](absent.md)`',
      '```markdown',
      '[Code block](absent.md)',
      '```',
    ].join('\n\n'),
  });
  assert.equal(result.status, 0, result.stderr);
});
