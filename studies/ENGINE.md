# The study engine

How to write, run and cite a study. One import gives everything a study needs, for simulated and for
real data: `const L = require('./lib.js')` (`studies/runs/lib.js`; its header lists the parts). The fits
are the app's own (`L.E` = `app/engine.js`), so a study and the page always agree.

## The one shape of data

`{ X, w }`: `X[j][t]` is the ratio (claims per volume) of unit j in period t, `w[j][t]` its volume.
**`w = 0` means "not observed"**, whatever number `X` holds (write 0, not NaN); a year with volume and no claims is `w > 0, X = 0`.
Every named fit takes this and returns at least `{ rates, z, mu }` (`z` is null for the BLUPs, `mu` for the fit without a collective, `own/1`). A unit with no observed year gets the
portfolio level; one with a single year gets the others' pooled noise variance.

**Named fits** (`L.fit(name)`): `own/1` (own mean), `pool/1` (one level), `BS/1`, `thesis/1` (the thesis's full
covariance table), `corrBS/1`, `/2`, `/3` and `BLUP/1`, `/2`, `/3`; the highest number is the app's fit today. What the numbers mean:
the comment above `FITS` in `app/engine.js`.

## A simulated study

```js
// S999. Question: how much does corrBS gain over BS when rho = 0.6? (Example, not a logged study.)
// PROTOCOL: score = volume-weighted MSE in % of the best blend; paired 2 SE; against the idea: BS equal or better.
// Run: node studies/runs/example.js [draws]
'use strict';
const L = require('./lib.js'), { E } = L, { N } = L.args({ N: 200 }), SEED = 2026;
const bs = L.fit('BS/1'), corr = L.fit('corrBS/3');
L.study({ S: 'S999', seed: SEED }, () => {
  for (const p of L.grid({ regime: ['app', 'thesis'], T: [5, 10] })) {
    const world = E.makeWorld({ J: 8, T: p.T, rho: 0.6, ...L.regimes[p.regime] }), best = E.floorBlend(world), r = E.rng(SEED);
    const s = { best: [], bs: [], corr: [] };
    for (let k = 0; k < N; k++) {
      const { data, levels } = E.draw(world, r), se = (f) => E.weightedSE(data, f.rates, levels);   // levels = the truth
      s.best.push(se(best.apply(data))); s.bs.push(se(bs(data))); s.corr.push(se(corr(data)));
    }
    const m = L.meanSE(s.best).m;
    console.log(`${p.regime} T=${p.T}: BS ${(100 * L.meanSE(s.bs).m / m).toFixed(0)}, corrBS ${(100 * L.meanSE(s.corr).m / m).toFixed(0)}; corrBS - BS ${L.pm(L.paired(s.corr, s.bs), 100 / m)}`);
  }
});
```

A fit never sees `levels` or `world.truth`; only the score does. `best` is the floor: the best blend with the
true parameters. The options of a world and their defaults: the comments at `DEFAULTS` in `app/engine.js`
(`rho`, `noiseSpread`, `spread`, `minT`, ...). Report the three regimes (`L.regimes`), not one; `thesisShape` sets
`noiseSpread` and `spread` itself, so spread it last and don't cross it with those axes.

Many worlds, on all cores:

```js
function runWorld(p) { /* its own E.rng(seed); returns plain data, no functions */ return { d: L.paired(a, b), f: floor }; }
L.study({ S: 'S999', seed: SEED }, async () => {
  const rows = await L.mapWorlds(__filename, worlds, runWorld, jobs);   // jobs from L.args; print only after this line
  const t = L.tally(rows);   // { worse, better, even, n, mean, min, max }: beyond 2 SE, in % of each floor
});
```

`runWorld` stands at the top level of the file. One seed for all worlds makes the worlds dependent: a ± for a
mean over worlds then has to be computed draw by draw. Models: `gain-price-app.js` (simple, with a full protocol),
`blup-verdict.js`. Check with `grep -l 2026 studies/runs/*.js` whether your seed has been used on the same worlds.

## A study on real data

```js
// S998. Question: does credibility beat the class's own mean on next year's loss ratio? (Example.)
'use strict';
const L = require('./lib.js');
const data = L.table(L.csv('workerscomp.csv'), { unit: 'CL', period: 'YR', w: (r) => r.PR / 1e6, x: (r) => r.LOSS / r.PR });
L.study({ S: 'S998', seed: 'none' }, () => {
  const T = data.periods.length, loss = {}, ids = ['own/1', 'pool/1', 'BS/1', 'corrBS/3'];
  for (const { held, fit } of L.holdOut(T, 3)) {   // fit on the 3 years before the held-out one
    const train = L.keepYears(data, (t) => fit.includes(t));
    for (const id of ids) {
      const { rates } = L.fit(id)(train), w = data.w.map((r) => r[held]);
      (loss[id] = loss[id] || []).push(L.dot(w, rates.map((p, j) => L.LOSS.se(p, data.X[j][held]))));
    }
  }
  for (const id of ids) { const r = L.relative(loss[id], loss['pool/1'], loss['BS/1']); console.log(`${id}: ${r.v.toFixed(1)}% of pool; difference to BS ± ${(2 * r.se).toFixed(1)} (2 SE, ${T - 3} years)`); }
});
```

Models: `nfip-zone.js` (held-out years), `article3-sizecurve.js` (triangles, bootstrap over companies).
Few held-out years make the SE itself uncertain: say how many there were.

## Which error a fit reports, and what the default rests on

- *Errors.* `L.E.jackknifeMSEP` (corrBS) and `jackknifeMSEPBlup` give `msep`, the error to report: it adds both parts that the plug-in error misses, the price of
  fitting and the shortfall of the stated error itself. `naive` in the same object, `premium()` without its last argument and the portfolio errors in `balanceAuto` are plug-in figures:
  too small on average for the best linear predictor on unbiased moments with `K̂ ≻ 0` (Finding 144). With a `τ̂²` cut at zero they can also be too large. In a study with a known truth, score against the truth, never a stated error.
- *The default `corrBS/3`* shrinks each cohort's noise variance by a weight from the volumes. It was chosen by simulation (S92) and is not proved best: with variances up to 256 times apart it
  lost to the own-data weight in 8 of 8 worlds (S229), and no fixed weight is safe in every portfolio (Finding 150). Compare with `thesis/1` when the variances may differ that much.

## Adding something

- **A world**: new arguments of `E.makeWorld` (see its comment), or change the object it returns
  (`world.w`, `world.truth`) in the study. Move it into the engine when a third study needs it.
- **A data set**: the file in `studies/data/` with its source and licence in `#` lines at the top or a
  `README.md`; read it with `L.csv` (its hash then appears in the reference). `L.table` makes `{ X, w }`;
  `L.cas()` reads the Schedule P triangles. A file that may not be redistributed stays out of git.
- **A fit**: a function data → `{ rates }`. In one study: write it there. For several: a named entry in
  `FITS` (`app/engine.js`), `name/1`. A change that alters any number is a **new** name (`corrBS/4`); the
  old entry stays as it is. Add nothing to a page's `MODELS` without the owner.
- **A score**: a function of (prediction, outcome) in `L.LOSS`, or pass your own array of losses, one
  per draw or held-out year, to `L.meanSE`, `L.paired`, `L.relative`.

`L.fit('corrBS')` without a number does not exist: name the version. `E.fitVC` and `E.fitBLUP` called
without options use the default of the day, which has changed twice. With every option written out they are fine:
`E.fitVC(d, { vcW: 'kappa', tau: 'minque', pooled: true })` is `corrBS/3` with one pooled variance. Other fits of the page
(`E.fitVCGP`, `E.fitGroups`, `E.gainPrice`, the `MODELS` entries) also call the default inside: give the one you study a name in
`FITS`, or check on every draw that it equals the named fit it builds on. Some of them need complete histories.

## Running, saving, citing

1. Commit and push the script with its `PROTOCOL` (`CLAUDE.md`, "Truth first") before the first run that
   shows results.
2. `python3 scripts/studies.py save example.js 400` runs the committed script in a clean copy, writes
   `example.out.txt` and its row in `studies/manifest.json`. It never overwrites an output; another
   setting gets `--as other-name`, and flags for the study go after `--`: `save example.js -- 400 --only=a`.
3. The last line of the output is the reference. Cite it like this:
   `S230, seed 2026, engine 968798e` (plus the arguments, if any). `+` after the commit means uncommitted code: not citable.
4. The log entry goes in `studies/LOG.md` (index row and text).

To repeat any study: `python3 scripts/studies.py show S230` prints where it ran,
`python3 scripts/studies.py rerun S230` repeats it there and compares, `--at HEAD` repeats it on today's
engine. The manifest says per output whether its commit is **verified** (rerun, identical), **saved** (by
`save`) or **inferred** (from git history, not confirmed).

## Guard

CI runs `python3 scripts/studies.py ci`: the rows marked `"ci": true` must print their saved numbers on the
current engine. `reference.js` prints every named fit on eight small data sets, to 10 digits (6 where ρ̂ is capped and `K̂` nearly singular), and checks that the page's corrBS and BLUP are the
highest-numbered names. If it fails, a name
changed its meaning: undo it, or give the new behaviour a new name. A new name makes the output longer:
save it under a new `--as` name, mark that row `ci` and unmark the old one. Never edit a saved output.
Not guarded: changes that touch none of the eight data sets, worlds' options and fits outside `FITS` (the app's tests cover part of them).

## What must stay separate

Scripts that check another one independently (`article1-sim.js`, `article2-price.py`, `price-formula.js`
and any whose header says it shares no code) do not use this library. Studies from before 2026-12-23 are
converted only when they are reused.
