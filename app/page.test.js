// The page's inline scripts parse (a stray ' in a single-quoted string broke the whole page on 2026-11-30).
'use strict';
const test = require('node:test');
const vm = require('node:vm');
const fs = require('node:fs');
const path = require('node:path');

test('index.html: every inline <script> compiles', () => {
  const html = fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8');
  const scripts = [...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map((m) => m[1]);
  if (!scripts.length) throw new Error('no inline script found');
  scripts.forEach((s, i) => new vm.Script(s, { filename: `index.html inline script ${i}` }));
});
