// The page's inline scripts parse (a stray ' in a single-quoted string broke the whole page on 2026-11-30).
'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const vm = require('node:vm');
const fs = require('node:fs');
const path = require('node:path');

test('index.html: every inline <script> compiles', () => {
  const html = fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8');
  const scripts = [...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map((m) => m[1]);
  if (!scripts.length) throw new Error('no inline script found');
  scripts.forEach((s, i) => new vm.Script(s, { filename: `index.html inline script ${i}` }));
});

const html = fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8');
const E = require('./engine.js');

test('page: switches for unequal histories and group sizes exist and feed the world', () => {
  for (const id of ['f-ragged', 's-minT', 'ragged-row', 'ragged-note', 'fit-ragged-note', 'f-gsizes', 'gsizes-feature']) assert.ok(html.includes(`id="${id}"`), id);
  assert.match(html, /p\.minT = state\.raggedOn \? state\.minTVal : 0/);
  assert.match(html, /p\.groupSizes = state\.groupsOn && state\.gsizesOn \? groupSizesFor\(state\.J, state\.groupsN\) : null/);
  // the fit panel says that ragged data uses the average history
  assert.match(html, /id="fit-ragged-note"[^>]*>[^]*?average history/);
});

test('page: groupSizesFor gives G positive blocks summing to J, falling in size, and the engine accepts them', () => {
  const m = html.match(/function groupSizesFor\(J, G\) \{[\s\S]*?\n  \}\n/);
  assert.ok(m, 'groupSizesFor found');
  const f = vm.runInNewContext(`const sum = (a) => a.reduce((s, x) => s + x, 0); (${m[0]})`);
  for (let J = 3; J <= 20; J++) for (let G = 2; G <= 4; G++) {
    const sz = f(J, G);
    if (J < G) { assert.equal(sz, null); continue; }
    assert.equal(sz.length, G); assert.equal(sz.reduce((a, b) => a + b, 0), J);
    assert.ok(sz.every((x, g) => x >= 1 && Number.isInteger(x) && (g === 0 || x <= sz[g - 1])), `J=${J} G=${G}: ${sz}`);
    assert.doesNotThrow(() => E.makeWorld({ J, groups: G, groupSizes: sz }));
  }
  assert.deepEqual([...f(8, 3)], [4, 3, 1]);
});

test('page: the default fit with unequal histories runs without the full-table estimators', () => {
  // balance works with ragged data, the fits on the menu except those that need the full table work
  assert.ok(!/state\.balance && !state\.raggedOn/.test(html), 'balance stays available with ragged data');
  const { data } = E.draw(E.makeWorld({ J: 8, T: 8, minT: 4, rho: 0.5, groups: 3, groupSizes: [5, 2, 1] }), E.rng(5));
  for (const id of Object.keys(E.MODELS)) {
    if (!E.MODELS[id].ready || /^vcGP$/.test(id)) continue;
    assert.doesNotThrow(() => E.fitWith(id, data, { balance: false }), id);
  }
  assert.throws(() => E.fitWith('vcGP', data, { balance: false }), /unequal history/);
  assert.match(html, /NEEDS_FULL = \['vcGP'\]/);
});

test('offline: sw.js precaches every file the page loads, they exist, and CI publishes sw.js', () => {
  const sw = fs.readFileSync(path.join(__dirname, 'sw.js'), 'utf8');
  const list = [...sw.match(/const SHELL = \[([\s\S]*?)\];/)[1].matchAll(/'([^']+)'/g)].map((x) => x[1]);
  const needed = [...html.matchAll(/<script src="([^"]+)"/g)].map((x) => x[1])
    .concat([...html.matchAll(/<link rel="(?:icon|apple-touch-icon|manifest)" href="([^"]+)"/g)].map((x) => x[1]), ['index.html']);
  for (const f of needed) assert.ok(list.includes(f), `${f} precached`);
  for (const f of list) if (f !== './') assert.ok(fs.existsSync(path.join(__dirname, f)), `${f} exists`);
  const man = JSON.parse(fs.readFileSync(path.join(__dirname, 'manifest.webmanifest'), 'utf8'));
  for (const i of man.icons) assert.ok(list.includes(i.src), `${i.src} precached`);
  assert.match(html, /serviceWorker\.register\('sw\.js'\)/);
  new vm.Script(sw, { filename: 'sw.js' });
  const ci = fs.readFileSync(path.join(__dirname, '..', '.github', 'workflows', 'blueprint.yml'), 'utf8');
  assert.match(ci, /app\/sw\.js/);
});

test('page in a browser: the new switches run without errors (skipped without Playwright)', async (t) => {
  let pw; try { pw = require('playwright'); } catch (e) { return t.skip('no playwright'); }
  let browser; try { browser = await pw.chromium.launch(); } catch (e) { return t.skip('no browser'); }
  try {
    const pg = await browser.newPage({ viewport: { width: 390, height: 800 } }), errs = [];
    pg.on('pageerror', (e) => errs.push(e.message));
    await pg.goto('file://' + path.join(__dirname, 'index.html')); await pg.waitForTimeout(800);
    await pg.check('#f-rho'); await pg.check('#f-groups'); await pg.check('#f-gsizes'); await pg.check('#f-ragged');
    await pg.fill('#s-minT', '5'); await pg.waitForTimeout(1500);
    assert.equal(await pg.$eval('#o-minT', (e) => e.textContent), '5');
    assert.equal(await pg.$eval('#f-balance', (e) => e.disabled), false);
    assert.equal(await pg.$eval('#fit-ragged-note', (e) => e.hidden), false);
    await pg.click('#ho-regions-one'); await pg.waitForTimeout(500);
    await pg.uncheck('#f-ragged'); await pg.waitForTimeout(800);
    assert.equal(await pg.$eval('#f-balance', (e) => e.disabled), false);
    assert.deepEqual(errs, []);
  } finally { await browser.close(); }
});

test('development tab: the pooled Ẑ is off by default and says its φ is told, not fitted (PLAN-ultimates U0)', () => {
  const ui = fs.readFileSync(path.join(__dirname, 'ui-development.js'), 'utf8');
  assert.match(html, /<input type="checkbox" id="dv-fitz">[^<]*Pooled Ẑ[^]*?φ told \(0\.5\), not fitted/);
  assert.match(html, /<input type="checkbox" id="dv-clip" disabled>/);
  assert.match(ui, /const dvf = \{ fitZ: false, clip: false \}/);
  assert.match(ui, /zh: 'Pooled Ẑ \(φ told, not fitted\)'/);
});

test('CI publishes every precached file: the cp line copies app/*.js except tests (slices.js was once left out)', () => {
  const ci = fs.readFileSync(path.join(__dirname, '..', '.github', 'workflows', 'blueprint.yml'), 'utf8');
  const line = ci.split('\n').find((l) => /cp -r app\/index\.html/.test(l));
  assert.ok(line, 'cp line found');
  const sw = fs.readFileSync(path.join(__dirname, 'sw.js'), 'utf8');
  const list = [...sw.match(/const SHELL = \[([\s\S]*?)\];/)[1].matchAll(/'([^']+)'/g)].map((x) => x[1]).filter((f) => f.endsWith('.js'));
  for (const f of list) {
    const named = line.includes(`app/${f}`), globbed = /ls app\/\*\.js/.test(line) && !/test/.test(f);
    assert.ok(named || globbed, `${f} is copied by CI`);
  }
});

test('monthly tab: the estimated-ultimates card offers the current year k months in, wired to collectYear/summarizeYear (S140)', () => {
  const ui = fs.readFileSync(path.join(__dirname, 'ui-monthly.js'), 'utf8');
  assert.match(html, /<select id="mu-k"><option value="0" selected>next 12 months<\/option>(<option value="\d+">current year, \d+ months? in<\/option>){11}<\/select>/);
  assert.match(ui, /MonthlyUltimates\.collectYear\(world/);
  assert.match(ui, /MU\.summarizeYear\(world, MU\.mergeYear\(parts\)\)/);
  assert.match(ui, /\$\('mu-k'\)\.addEventListener\('change', mRenderUlt\)/);
  assert.match(ui, /unconditional predictor is the safer default/);
});

test('page: Trend lines offers the hosted Hachemeister data and keeps the Decide errors in dollars for it', () => {
  for (const id of ['tl-src', 'tl-real-note', 'tl-world-card', 'tl-many-card']) assert.ok(html.includes(`id="${id}"`), id);
  assert.match(html, /<option value="hach">Public: Hachemeister \(1975\)/);
  const ui = fs.readFileSync(path.join(__dirname, 'ui-lines.js'), 'utf8');
  assert.match(ui, /DSets\.hachemeister\(\)/); assert.match(ui, /fmt: \(x\) => \(tr\.on \? '\$'/);
});

test('regions tab: the "Smoothed ultimates" card is wired to Ultimates.smoothOne / smoothCompare and carries its "How it\'s computed" text (S162)', () => {
  for (const id of ['sm-on', 'sm-theta', 'sm-drift', 'sm-region', 'sm-table', 'sm-many']) assert.ok(html.includes(`id="${id}"`), id);
  assert.match(html, /U\.smoothOne\(world/); assert.match(html, /U\.smoothCompare\(world/);
  assert.match(html, /<summary>How it’s computed<\/summary>[^]*Why not fixed weights[^]*Gluck/);
  assert.match(html, /clearTimeout\(smpending\); smpending = setTimeout\(renderSmooth, 700\)/);
});
