# Plan: ultimates for pricing, and an app that can carry them

Written 2026-12-07 after an app review (owner request). Companion to `studies/PLAN.md`
(the app plan); the steps here are chat-sized and numbered `U1…` (features) and `R1…`
(refactors). Tick them off here; when one is done, say so in one line and move on.

## What "reserving" means here (owner, 2026-12-07)
Not capital or Solvency II. The job is the **ultimate loss of each accident period**:
1. **Past years** (developed, but not final): ultimates that enter *pricing* as the
   observed loss ratio / loss cost of each cohort.
2. **The current year** (partly earned, barely developed): an "ultimate view" for
   management and for the year's running rate.
What the pricing actuary needs from an ultimate is the **number and how much to trust
it**: a young year's ultimate is noisier than an old one's, and the errors of
neighbouring years are correlated (shared pattern, shared level shocks). That is
exactly the setting of the thesis (correlated, unequal-precision data), so the bridge to
the credibility core (U4) is the main prize.

## Where the app stands (review 2026-12-07)
- Development tab (`app/development.js`, `app/slices.js`): simulated triangle by cover ×
  layer; CL / BF / Benktander (`Z = p̂`) per accident **month**; optional pooled-MINQUE
  `Ẑ`; accuracy against the true ultimate; slice-fitting panel (Findings 83–87).
- Missing for the job above: public real data (no upload: the app illustrates the framework, it is not a tool); accident **years** with a partial current
  year; a spread on each ultimate; ultimates fed into the pricing worlds; `Ẑ` is told
  φ = 0.5 (breaks `PLAN.md` §1, principle 5); the pooled model cannot see this world's
  pattern-proportional level shock.
- The pooled-reserving thread (Findings 78–80, S132–S135) is **parked** by the owner
  (2026-12-06). This plan reopens only what the pricing use needs; do not resume
  the `Ẑ`-shrinkage / REML side-threads unless a step below says so.
- Structure: `index.html` (238 KB, ~1,780 script lines, all six worlds) and
  `engine.js` (195 KB) are the weak spots; modules are otherwise clean.

## Order and why
`R1` first (so features land in a small file, not the 238 KB one), then `U0` (label the
hand-set φ, minutes), `U1 → U2` (the app can show public data and accident years),
`U4 → U5` (error, then the bridge to pricing), `U3` only if U5 shows the pooled `Ẑ` matters
for pricing (revised 2026-12-07: U4 and U5 do not need `Ẑ`, and U3 reopens the parked
MINQUE thread), `U6–U7` as exploration. Refactors `R2–R5` are not a batch: each runs in
the chat just before the `U1b–U1e` step for the same world, so a world is refactored when
a feature is about to land in it; never in the same chat as a feature.

**Owner decisions** (2026-12-07):
- **GPL sets** (actuar, insuranceData, CASdatasets: `eumtpl`, `pg15`, `workerscomp`) are not
  hosted. The page links to the source and the repo's builder script. Layers stays
  simulated-only in the app until a non-GPL source is found; the studies keep using them offline.
- **Hachemeister (1975)** is hosted for the Trend lines world and cited to the 1975
  Berkeley credibility proceedings paper, not to actuar (no file copied from the package).
  The 60 numbers move from `studies/runs/hachemeister.js` to a data file.
- **CAS Schedule P**: freely downloadable, but no redistribution terms found, and the CAS
  server sends no CORS header, so the page cannot fetch the file from casact.org at runtime.
  The owner emails the CAS (general request: hosting derived data from CAS research data
  sets in a free educational app). **U1a waits for the answer** (the loader and its
  tests can be built on the files already in `studies/data/`, but nothing is deployed
  until the answer). If yes: host, with the source line the CAS asks for. If no: U1a is
  dropped (not turned into an upload feature); real-data scoring stays in the offline studies
  and Regions / Table fall back to simulated-only.

**Budget note:** U4 (Opus derivation) and U5 (Opus) are about four chats of Opus work, so
the three-chat depth check will fire mid-thread, during U5. That is expected; the check
then asks whether U5's Lean target is in reach.

## Track R: structure (all Sonnet; `node --test app/*.test.js` green after each step)
- [x] **R1 Development UI out of `index.html`** into `app/ui-development.js` (the
  `// ---------- development` block from line ~2204, plus the slice panel wiring). Page
  keeps markup; script gets the module's state through one init function. Move the
  tests that regex `index.html` for this world to import the module or read its file.
  Done when: `index.html` loses ≥ 600 script lines, all 232 tests pass, the tab works
  (check with the `run` skill / a Playwright screenshot).
  *Done 2026-12-07:* `app/ui-development.js` (212 lines, `UIDevelopment.init(ctx)` → `{start, redraw}`); the block was only ~200 lines, not 600, so `index.html` went 2,438 → 2,237 lines (the 600 target was an overestimate; the real gain is that Development features now land in the small file). 232 tests pass, tab checked in Playwright. `sw.js` lists the new file.
- [x] **R2 Monthly UI** into `app/ui-monthly.js` (`UIMonthly.init(ctx)` → `{start, redraw}`).
  *Done 2026-12-07:* the whole monthly block (world, draw, fits, many draws, rolling-origin comparison, "Estimated ultimates" card with `mRenderUlt`), 412 lines; `index.html` 2,364 → 1,952 lines. `page.test.js` regexes for the card now read `ui-monthly.js`; 283 tests pass; Monthly tab text identical before/after in Playwright, no page errors. `sw.js` lists the file.
- [x] **R3 Layers UI** into `app/ui-layers.js` (`UILayers.init(ctx)` → `{start, redraw}`).
  *Done 2026-12-07:* the world, draw, break-even card, many draws and the exact Frequency × severity card; `index.html` loses the same lines. No `page.test.js` regex read the Layers block, so none needed repointing.
- [x] **R4 Table (crossed) UI** into `app/ui-crossed.js` (`UICrossed.init(ctx)` → `{start, redraw}`).
  *Done 2026-12-07:* world, draw, fit, weights card, many draws (137 lines); `index.html` loses the same. No `page.test.js` regex read the block. 283 tests pass; Table tab text identical before/after in Playwright, no page errors. `sw.js` and `notes/layout.md` updated.
- [x] **R5 Trend lines UI** into `app/ui-lines.js` (`UILines.init(ctx)` → `{start, redraw}`).
  *Done 2026-12-07:* world, draw, fits, many draws (88 lines). 283 tests pass; Trend lines tab text identical before/after in Playwright, no page errors. Regions and the shared helpers stay in `index.html`; shared helpers move to `ui-common.js` when the third world needs them (rule of three; not yet).
- [ ] **R6 Split `engine.js`** (2,742 lines) along its own sections (BS core, ragged,
  noise, fits, balance: the test files already mirror this). Needs a one-page plan first
  (what goes where, public API unchanged, the browser load order in `index.html` and
  `sw.js`). Only after R1–R5, and only when `engine.js` actually gets in the way of a
  feature step (a refactor that changes no behaviour has to pay for itself).
- [x] **R7 Housekeeping** *(done 2026-12-07; `notes/layout.md` now has an app section)*: clear the 3 "*Done*" notes in `studies/PLAN.md` Pending
  (hook says so); add a `notes/layout.md` line for the new `ui-*.js` files.

## Track U: features (the order matters)
Each step answers: who uses it · how common · does it generalize · model.

- [x] **U0 Label the hand-set φ** (Sonnet, minutes; can share R1's chat). Until U3 is done
  or dropped, the pooled `Ẑ` in the Development tab is off by default and labelled
  "φ told (0.5), not fitted", so the page does not present a hand-set hyperparameter as a
  fit (`PLAN.md` §1, principle 5). Done when: the option is off by default, the label shows
  and a test checks the default. *Done 2026-12-07* (checkbox "Pooled Ẑ … φ told (0.5), not fitted", `page.test.js`; the library default `fitZ: true` is unchanged for the studies).

- [ ] **U1 Public data sets (U1a, U1e done; U1b–U1d open) in the app** (Sonnet; owner, 2026-12-07: the app illustrates the
  framework, it is not a reserving or pricing tool, so **no upload**; the user picks one of
  the public data sets the repo already uses). Each world gets a "Data: simulated | public
  data set" choice; the fit sees only the data, as with a simulated draw (principle 1).
  The repo's sets (`studies/data/`, `studies/runs/*-data.py`) and where they fit:
  - **Development**: CAS Schedule P workers' compensation, all lags 1–10
    (`cas-wkcomp-lags.csv`: 132 companies × accident years 1988–97, premium, incurred, paid).
    Cut at the latest diagonal to get a real triangle; the lag-10 value stands in for the
    ultimate, so the **Accuracy panel works on real data** (label: "10-year value, not
    final"). Pick one company or the sum of all. Annual, so it brings U2's year view.
  - **Regions / Table**: `workerscomp.csv` (121 classes × 7 years, payroll, loss) and the lag-10
    Schedule P loss ratios (`cas-wkcomp`, `cas-comauto`, `cas-othliab`: companies × years,
    premium as volume).
  - **Trend lines**: Hachemeister (1975) bodily injury, 5 states × 12 quarters; the numbers
    sit inline in `studies/runs/hachemeister.js`, move them to a data file.
  - **Layers / frequency × severity**: `eumtpl-cells.csv` and `pg15-cells.csv` (cohort-year
    cells with N, L, claim-free count Z).
  - Not offered: LGPIF (no CSV in the repo; its builder script downloads it).
  Real data have no truth to compare with, so the **Decide** panel (rolling origin on held-out
  years, `holdout.js`) is the scoring there, and the page says the data were not generated
  by the fitted model. Mechanics: one loader `app/data-sets.js` (parse, validate, one adapter
  per world), files copied to `app/data/` and loaded on demand (the lags file is 327 KB,
  eumtpl 480 KB; add them to `sw.js` only if offline use matters), and a source line per
  set (hosting rules per set: see "Owner decisions"). Split into
  chats: **U1a** loader + Development with CAS wkcomp (do this
  first, it serves the ultimates thread); **U1b–U1e** one world each.
  *Who:* a reader of the paper or handbook who asks "does this hold on real data?".
  *Common:* these are the data the repo's studies already used. *Generalizes:* no, it
  is an illustration; the general statements stay in Lean and `FINDINGS.md`.
  Done when: the same adapter code path serves simulated and public data (a test feeds
  the CAS file and checks a known cell and a known triangle sum), and bad files fail loudly.
  *U1a done 2026-12-07 (Development only):* `app/data-sets.js` (`casParse`, `casTriangle`, `casScore`), `app/data-sets.test.js` (known cell, triangle sums, bad files), a "Data: simulated | public" choice in the Development tab (company or sum, incurred or paid; world, fs and slice panels hidden on public data; Accuracy = error over companies against the lag-10 value). Findings: only **65 of the 132 companies** have a positive premium in every year (the others are left out and the page says so); 61 of those fit (4 skipped, non-finite estimate). First reading, not a result: BF 23.0%, Benktander 23.6%, CL 23.5% typical error, bias +5 to +6%. **Not deployed:** the page fetches `data/cas-wkcomp-lags.csv`, which is absent (gitignored `app/data/`), so the choice stays hidden until the CAS answers; to turn it on, copy the file to `app/data/`, add the source line the CAS asks for, and list it in `sw.js` only if offline matters. Also fixed: CI copied a fixed list of app files and had missed `slices.js` and `ui-development.js` (the live Development tab was broken for a few minutes after the R1 push); it now copies `app/*.js` except tests, and a test checks it.
  *U1e done 2026-12-07 (Trend lines, Hachemeister 1975):* the 60 numbers now live in `app/data-sets.js` (`hachemeister()` returns `{w, X}` like a simulated draw; `studies/runs/hachemeister.js` reads them from there, output unchanged), so the choice "Simulated | Public: Hachemeister" is always on (no fetch, works offline). On the real data the world and Accuracy cards and the seed/New draw buttons are hidden, the "True" column shows –, amounts print as dollars, the forecast table lists all five states, and **Decide** (rolling origin, `This draw` only; the 100-draw power button is hidden, it needs a world) is the scoring, with `fmt` so its errors read in dollars. First reading, not a result: Joint vs Common over 9 origins (burn 3), no evidence of a difference (p = 0.33). Sources: cited to the 1975 Berkeley proceedings paper. **Open:** U1b–U1d (Regions, Table, and Layers) wait on the CAS answer; Layers stays simulated-only (GPL). 286 tests.
- [x] **U2 Accident years and the current year** (Sonnet; the CAS data of U1 are annual, so the year view is native there; the part-earned current year is shown on the simulated monthly world). Aggregate months into accident
  **years** (or quarters); the current year enters with its **earned exposure to date**
  (months earned, or an earned-premium column), and the page shows its ultimate as
  *earned part so far + unexpired part at the expected rate*, labelled as an expectation
  not a development. Uses `DV.aggregate`-style views; BF is the natural default for the
  immature year (a-priori rate from the older years, credibility-weighted).
  *Who:* pricing and planning. *Common:* every portfolio has a part-earned year.
  *Generalizes:* a recipe. Open question to settle first in the chat: how the unexpired
  exposure's pattern is treated (assume uniform writing, say so on the page).
  Watch out: the "expected rate" for the unexpired part, like BF's a-priori, is built
  from the older years' ultimates, the same data U5 later credibility-weights. Say so on
  the page, and keep track of it for U5 (see the overlap question there).
  *Done 2026-12-07 (simulated monthly world; the CAS data are annual, so their year view is the triangle itself and the card is hidden there):* `Development.yearView` (tested) and the card "Accident years" in the Development tab. A year = sum of its twelve months' ultimates; the year in progress = earned months developed as before + **unexpired part** = remaining months × mean volume of the last 12 months (uniform writing) × the Cape Cod rate `est.rho`, shown separately and labelled an expectation. "True" includes the future months at the world's own volumes, so the uniform-writing error is in the comparison. First look (S = 18, seed 1, one draw, not a result): current year −1.7% (BF), −2.1% (Benktander), −2.7% (CL) against true. Open for U5: `est.rho` is built from the same months' data, said on the page. Not done: credibility-weighting the rate (a-priori from older years), quarters instead of years.
- [ ] **U3 No hand-set φ** (**Opus**; *conditional*, after U5: do it only if U5 shows
  the pooled `Ẑ` matters for pricing; otherwise park it with a line, and U0's label stays).
  The fit is told persistence φ = 0.5 (S132's value).
  Either estimate φ from the triangle (pooled MINQUE moment, check it is identified on
  short triangles) or change the fit so it does not need it; the same step lets the fit see
  a pattern-proportional level shock (what the simulated world has). Study first
  (`studies/runs/`), then the app. Literature check before deriving (credibility for
  chain ladder: Gisler–Wüthrich, Gisler's Bayesian CL estimation error; small-area /
  EBLUP; log in `studies/literature.md`). Edge cases get a Finding line, not a thread.
  Done when: `Dv.estimate` takes no φ; accuracy on the simulated world is not worse
  than with φ told, or the loss is stated as a number.
- [x] **U4 A spread on every ultimate** (Opus to derive, then Sonnet to show). Per accident
  year: ultimate ± standard error from the triangle alone (Mack-type process + parameter
  error for CL; the BF / Benktander variance from Finding 81's delta method), plus the
  correlation between years' errors. Check calibration before it is shown (a spread that
  is wrong is worse than none), in two places:
  - **simulated world**: coverage of ±1 SE / ±2 SE over many draws (tests the method on
    its own assumptions);
  - **real data**: the 132 companies of `cas-wkcomp-lags.csv` (U1a): cut each triangle at
    the latest diagonal, compute ultimate ± SE, and count how often the lag-10 value falls
    within ±1 SE / ±2 SE (tests it on data it was not built for; caveat: lag 10 is not
    final, so coverage is of the 10-year value).
  Order of work: calibrate the SE in a study, then display. Also the first thing U5 needs.
  Done when: both coverage tables are logged (an S-number in `studies/LOG.md`), and the
  page shows the SE only for the methods whose coverage is reported.
  *Who:* anyone who must say how sure an ultimate is. *Common:* always.
  *Generalizes:* a ranking in the worlds visited until a Lean statement exists; look
  for one (variance of `x/p̂` and of Benktander as a Core corollary).
  *First half done 2026-12-07 (S136, Finding 88, `notes/ultimate-se.md`, `studies/runs/ultimate-se.js`; literature §10ba):*
  Mack (1993) for CL and one delta method for CL, BF and Benktander (additive model with a random level, σ² and ν² fitted),
  covariance between periods included. Calibrated in the simulated world **within one cover** (±1/±2 SE 64–69% / 93–95%, per month and
  per accident year; error correlation right within ~0.05); raw Mack fails in the tail; on the **total of three covers** CL-type SEs
  undercover (41–49%) unless each cover is fitted and the parts added (65–69% / 94–95%). CAS wkcomp vs lag 10: incurred young lags fine,
  mature too wide; **paid too narrow** (54–56% / 82–85%, totals 23–39% / 61–65%), realized correlation twice the model's.
  Lean: no exact statement for `x/p̂` (a ratio: first order only); the process + prior part is exact, **target T4, done 2026-12-07 (`Benktander.errVar_noise_add`)** (`notes/ultimate-se.md` §2,
  a `ring` corollary of `Benktander.moments`, for a chat in the lean environment). Second half (display, Sonnet): move `ultimateSE` into
  `app/development.js` with tests, show the delta SE for CL / BF / Benktander, fitted per cover when the slice is the total; on the CAS
  data show the S136 coverage beside it; accident-year SEs from the covariance (`yearView`); the unexpired part of the current year has no SE
  yet (say so). Not the raw Mack SE (tail).
  *Second half done 2026-12-07 (Sonnet):* `ultimateSE` (delta method only), `ultimateSESlice` (total = each cover fitted, ultimates and covariances added), `yearSE`, `totalSE`, `SE_CAS` moved into `app/development.js` with 5 tests (agrees with `studies/runs/ultimate-se.js` on a fixed draw; covariance symmetric and PSD; the total is the sum of the covers; year SE from the summed block; `SE_CAS` equals the S136 output). Page: card "Ultimate ± standard error" in `app/ui-development.js` (`dvSE`): per accident month and per accident year (`yearView` rows, SE from the summed covariance) for CL, BF, Benktander; the unexpired part of the current year has no SE (said on the page). CAS: one company at a time (the pooled "All companies" sum is not fitted: a mixed total undercovers, Finding 88; the page says so), S136's coverage shown beside the SE and labelled not calibrated (paid about 1.8× too narrow). The SE table's total-slice ultimates are the sums of the covers', so they differ slightly from the table above it (said on the page).
- [ ] **U5 Ultimates into pricing** (**Opus**, the main prize). Treat a young year's
  ultimate as a **noisy observation** of its cohort mean: extra noise variance (U4's SE²)
  on top of `s²/w`, correlated across years. This is the existing credibility core with
  unequal, correlated noise; ask first which Lean result it instantiates (CLAUDE.md
  "Architecture") and prove only what is new.
  **First question (revised 2026-12-07):** adding an *independent* error block to `K` is
  free (PD + PSD is PD), so that is not where the content is. The core assumes the noise
  is uncorrelated with the cohort mean, and an estimated ultimate's error is not:
  - chain ladder: the error is multiplicative, so it scales with the cohort's own level;
  - BF / Benktander (and U2's expected rate): the a-priori is built from the older
    years' ultimates, the same observations the credibility step then weights (the data
    are used twice).
  So the chat starts by writing the ultimate's error as a linear combination of the
  triangle's cells, and asks which parts are correlated with the cohort mean and with the
  other years' observations, and whether the core result survives (with an extra term in
  `K` and in the cross-covariance) or needs a new statement. A counterexample, or the extra
  term, is likely the finding (`FINDINGS.md` + blueprint remark). App step: in the Regions /
  Monthly worlds a switch "cohorts' ultimates are estimated" that takes the Development
  tab's ultimates and SEs as inputs instead of true losses. Study: how much pricing
  accuracy is lost by treating estimated ultimates as exact (hypothesis, not a result).
  *Who:* pricing actuary using developing years. *Common:* every year but the oldest.
  *Generalizes:* aim for a statement for every world; the simulation only illustrates.
  *Derivation done 2026-12-07 (Opus; `notes/ultimates-pricing.md`, Finding 89, literature §10bb):* no new Core theorem is
  needed: the two-step is a predictor from aggregated data (`Core.predMse_aggregate_eq_blup_add`), and a recode changes
  nothing (`Core.blup_congr`). In the additive model with variance proportional to the pattern, a year's cells reduce
  losslessly to its CL ultimate, and the CL loss ratio is an observation with volume `w·p` whose error is uncorrelated with
  every level, so "s²/w + SE²" is exact for CL. BF with an external prior shrinks twice if fed with its SE (NCCI's `Z·D`).
  BF with the Cape Cod prior is an invertible recode of CL (harmless with the right `K`). Closed-form price of the naive
  treatments: "as exact" 5–13% (incurred) to 61–99% (paid); BF with an external prior up to 54%. Open, in order:
  - [x] **T5, T6 (Lean, lean environment, Opus for T5):** *Done 2026-12-07:* `Core.blup_eq_mulVec_blup_aggregate`, `Core.predMse_blup_aggregate_eq`; `Benktander.cov_clErr_level`, `cov_clErr_ult`, `cov_bfErr_level` (via new `covariance_affine_affine₃`). T5 = Core lifting lemma in `Blup.lean` (if `KA`, `ℓ`, `X` lie in
    `range B` with `AᵀB` invertible, then `blup = A·(aggregated blup)`); T6 = `Cov(e_CL, U) = 0`,
    `Cov(e_CL, T) = ((1 − p)/p)σ² − σ_V²`, `Cov(e_BF, U) = −(1 − p)τ²` in the moment layer
    (`BenktanderMoments.lean`, `ring`-level, Sonnet). Note §3–4.
  - [x] **Study (Sonnet):** §6's table by simulation with an estimated pattern, fitted `κ`, the Development world's level
    shock, and a CAS hold-out (pricing the next year from the cut triangles). *Done 2026-12-07 (S137, `runs/ultimates-pricing.js`):* known
    parameters reproduce §6; fitted, CL `w·p` is best in 11 of 30 cases and 3-year histories lose 40–110% to estimating κ (τ̂² = 0 in 25–77%);
    CAS paid: BF 17–21% worse, "as exact" 1–2% *better* than `w·p`; closed form with AR(1) year effects shows why (recency tilt).
  - [x] **T7 (study + target, Sonnet then Opus if a statement is wanted):** price with the Core BLUP whose `K` is `K_level(φ̂) + diag(σ̂²/(w p̂))`
    with a *fitted* year-persistence `φ̂` (AR(1) on the portfolio's year effects, no hand-set number); on the S137 CAS hold-out and the S137
    sim worlds (add a persistent-year world to the simulation), does it beat both exchangeable CL `w·p` and "as exact"? Statement to aim for:
    the fitted price's excess over the oracle is `(c − c*)ᵀΣ(c − c*)` (`Core.predMse_sub_blup_le_of_misspec`), small when `φ̂` is close.
    Open question: the CAS reversal may be a calendar/trend factor rather than year persistence (S137 does not separate them).
    *Study done 2026-12-07 (S138, `runs/ultimates-persist.js`):* fitted φ̂ (AR variogram) beats both in 5 of 27 sim cases (10 years, κ = 1, φ ≥ 0.5), loses at κ = 10 and 3 years;
    on CAS it closes the gap (paid 32.4 → 21.7, incurred 48.9 → 28.5) with φ̂ = 0.98 in every fit, and a market-level (accident-year common) forecast does as well on paid: the market movement, not company persistence, did it.
    Statement: not stated (fitted weights are random; the quadratic form holds for fixed weights). Open, if wanted: a local-level/trend term in `K_level` plus a market factor (Opus: model, then Lean), and a hold-out with a market reversal (no such data here).
    *Follow-up done 2026-12-07 (S139, `runs/ultimates-market.js`, Finding 90):* market factor (local level / local linear trend, REML on the cross-section means) plus the company level in one `Core.blup` (universal kriging);
    no new Lean (known variances: existing Core). Fitted, no ranking for every world (counterexample in Finding 90): local level −12…−56% where the market drifts, +4…+23% in an 8-year cycle; a fitted trend up to +84%.
    CAS: level paid 18.2 (cl 32.4); incurred's extra gain is company drift (φ̂ = 0.98 also after removing the market). Rule: fitted local level, plus company φ̂ when it fits at the ceiling; no fitted trend.
  - [x] **App (Sonnet):** the switch "cohorts' ultimates are estimated" in Regions / Monthly: CL loss ratios with volume
    `w·p̂` plus the pattern-error covariance (note §5: the delta covariance against the level, not the ultimate; a small
    change to `ultimateSE`), next to "as exact".
    *Done 2026-12-07 (Sonnet), Regions only (owner's choice; Monthly not done):* `Development.deltaCov` / `ultimateSE` take `target: 'level'` (c_t = ν²w²y, Var U = ν²w²); new `app/ultimates.js` (each region gets an annual triangle from the additive model, CL ratios, `estimatedData`: ratios, maturity p̂, pattern covariance = level delta covariance less its own noise diagonal; `fitTreatments`: ideal / as exact / estimated = Engine.fitBS on volume w·p̂ with K = diag(σ̂²/w'* + Pⱼ) + τ̂²I and τ̂² corrected for Pⱼ); card "Estimated ultimates" in the Regions tab (checkbox, pattern speed, 100 draws); 8 tests in `app/ultimates.test.js` (level covariance matches the simulated error against the true level, diagonal within 25%). Regions independent (ρ off, no groups), pattern errors independent across regions. First look (default world, 100 draws, not a result): rms above ideal, as exact / estimated: fast pattern +0.3% / +0.8%, medium +8% / +13% (draws vary: the page shows +7% / +5% at its seed), slow +47% / +28%; the estimated fit's mean z is much lower (0.17–0.30 vs 0.45), as Finding 89 says for young years. Not done: Monthly world, a pooled pattern across regions, skewed-noise checks.
    *Monthly assessed 2026-12-07 (Sonnet, read only, not started): more than a small change.* Per-cell noise is free: `fit` takes `data.w`, so volume `w·p̂` is just a different `w` (noise `s²/(w p̂)`). Cross-cell covariance has no input anywhere: `fit` / `minque` / `prepare` / `minqueDense` / `phiProfile` build `V` from the basis tables only, and `targetMoments` / `predictor` build `K` the same way. Needed: (1) MINQUE with a known extra covariance Σ (block diagonal, one T×T block per cohort, from `Ultimates.estimatedData`): `θ̂ = H⁻¹(q − h)`, `h_k = tr(R V_k R Σ)`, unbiased since `E q = Hθ + h`; in Kronecker form `h` is nonzero only for A_jj, C_jj, s²_j (`tr(PΦPΣ_j)`, `tr(PΣ_j)`, `tr(P D_j P Σ_j)`), in both `minque` and the dense twin; the badge is *not proved yet* (the Lean MINQUE has no offset); (2) Σ passed through `phiProfile` and `fit(data, {extra})`; (3) Σ added to `K` in `targetMoments`; (4) a monthly triangle per cohort consistent with the world's `X`: `drawCells` must expose the process-noise part (`s²/w`) so the triangle's development noise sums to it (a new draw function, the old stream untouched); (5) glue on `Ultimates.estimatedData` (world `{J, T: 12Y, w}`), a `compare` on next-12-month MSE, a card in the Monthly tab, tests. Open question to check first: monthly pattern from a 24-month triangle is noisy, p̂ of the youngest months small.
    *Monthly done 2026-12-07 (Sonnet).* Checked first: a monthly pattern fitted from a 24-month triangle is usable (60 draws × 4 cohorts, θ = 3, 6, 12 months, Y = 2 and 3: no failures or NaN, no p̂ below 0.02; mean p̂ of the youngest month 0.28 / 0.16 / 0.09, close to the true 0.28 / 0.15 / 0.08; noisy youngest ratios are what the w·p̂ volume is for). (1) `Monthly.minque` / `minqueDense` / `prepare` take a known extra covariance Σ (J blocks of T × T): `θ̂ = H⁻¹(q − h)`, `h` nonzero only on A_jj, C_jj, s²_j; Σ = 0 is bit-identical to before; tests: Kronecker = dense, exact `E q = Hθ + h`, Monte Carlo unbiased. (2) `phiProfile(data, extra)` (fit to rrᵀ − RΣR) and `fit(data, {extra})`, step badge *not proved yet*. (3) `targetMoments` adds Σ to K (so `predictor`, `ewmaYears`, `ownYearsBest` accept `tab.extra`). (4) `Monthly.drawCells` also returns the process-noise part `proc` (old stream untouched, tested); `MonthlyUltimates.drawMonthlyTriangles` gives each accident month a triangle whose development noise is a bridge: increments of variance w s² yₖ, uncorrelated, summing to the cell's own w·ε, so the fully developed ratio is the world's X exactly. (5) new `app/monthly-ultimates.js`: `Ultimates.estimatedData` on the monthly triangles (Σ as a T × T block, month 0 left out), `collect` / `merge` / `summarize` / `compare` on the next-12-month squared error: ideal / as exact / estimated, plus the true-table floor; 9 tests in `app/monthly-ultimates.test.js`, among them that s²/(w p̂) + Σ_tt matches the simulated error against the level (within 15%). (6) card "Estimated ultimates" in the Monthly tab (checkbox, pattern speed 3 / 6 / 12 months, 30 draws in chunks). First look (default world, 25 draws, seeds 1–5, not a result): squared error above ideal, as exact / estimated, fast pattern +3…+31% / −1…+26%, slow +49…+155% / +30…+107%; estimated below as exact in all ten runs, but the draw-to-draw spread is large (four cohorts, one next-12-month mean each). Open: the MINQUE offset is not in Lean (`Model.minqueForms` has no known-covariance term; unbiasedness is the one line E q = Hθ + h, a candidate Lean item); Σ is not clipped to PSD (its smallest eigenvalue is slightly negative, K stays positive definite through the diagonal); cohorts fit their own patterns (independent pattern errors); the market factor of Finding 90 is out of scope.
    *Monthly current year 2026-12-07 (card switch added the same day: Target select in the Monthly card).* The data end k months into the year; target the year's volume-weighted ratio (earned months' ultimates + unearned months). Derivation `notes/current-year-ultimate.md` (target weights bᵤ = volume shares; an earned month adds bᵤ(C + s²/w) to ℓ with its true volume, its CL error is in K only; the unconditional predictor = earned CL ratios + earlier years' season mean, a fixed-weight restricted predictor, exact gap `(d_U − d*)ᵀK(d_U − d*)`). Code `app/monthly-ultimates.js` (`drawCurrentYear`, new stream; `yearMoments`, `yearBlup`, `unconditionalWeights`, `fitCurrentYear`, `currentYearExact`, `compareYear`), tests `app/monthly-current-year.test.js` (8, exact MSE vs simulation). S140: exact gain of conditioning 2–12% (full data), up to 43% (slow pattern, k = 11); with φ̂ from two years the fitted BLUP loses at k ≤ 4 (+14…+44%) and ties at k = 8–11; φ given: ties early, wins 5–13% late. *S141 (2026-12-07):* φ̂ from the index (`estimatedIndex`) removes the early-year loss (tie at k ≤ 4, wins 4–15% late; Y = 3 alone does it from k = 4); the middle predictor (`middleWeights`: unearned at the season mean, earned months shrunk, no φ) never loses beyond noise (0…+18%) and takes 33% / 57% / 90% of the exact gain at k = 1 / 4 / 11; tests 15 in `app/monthly-current-year.test.js`. Open: weaker or shorter index, φ near 1; no app card yet.
  - [x] **T8 (Lean, lean environment): the volume rule as a theorem, past and current years** (planned 2026-12-13, Opus chat). *Why this is the first provable statement:* Finding 89 (i)–(ii) is "partly": the Core lifting lemma
    (T5, `Core.blup_eq_mulVec_blup_aggregate`) and the one-year covariances (T6, `BenktanderMoments`) are proved, but no theorem says a
    *triangle* meets T5's hypotheses, so "feed CL loss ratios with volume `w·p`" is still a derivation. Everything else open in U5
    (estimated pattern in sample, fitted moments, calendar factor) is first-order, numerical or a counterexample.
    **Goal.** Cells `i : n`, each in an accident year `yr i : m` with pattern increment `y i > 0` (any shape: annual or monthly
    triangle, paid or incurred, the current year's earned months; no ragged index needed), `p s = Σ_{yr i = s} y i`, volumes `w s > 0`,
    noise `s2 s > 0` (per year is fine), any level covariance `G ⪰ 0` (AR(1), market level, anything). Cell covariance
    `K_D i j = w_{yr i} w_{yr j} y_i y_j G_{yr i, yr j} + [i = j] w_{yr i} s2_{yr i} y_i` (variance proportional to the pattern),
    target covariance `ℓ_i = w_{yr i} y_i · lL_{yr i}`, design rows `w_{yr i} y_i · N_{yr i}`. Claim: the BLUP from all cells is the
    Core BLUP from the CL loss ratios `L̂_s = x_s/(w_s p_s)` with `K = G + diag(s2/(w p))`, `ℓ = lL`, design `N`, lifted (weight
    `c_s/(w_s p_s)` on each cell of year `s`), and the two have the same `predMse`. In words: CL ratios with volume `w·p` lose nothing,
    for every level covariance. **Past and current years in one statement:** `lL_s = Cov(level_s, Y) + b_s s2_s/w_s` when the target
    contains year `s`'s *true* ratio with weight `b_s` (its own noise enters `ℓ` at the full volume `w`, `K` at `w·p`;
    `notes/current-year-ultimate.md` §3); `b = 0` for next year's level. Checked numerically 2026-12-13 (4 years, ages 4/3/2/1, per-year
    `s2`, AR(1) + common `G`, targets "next year's level" and "current year's true ratio": cell BLUP = lifted CL BLUP to 3e-16).
    **Open questions.** (1) Moment layer: is a second theorem wanted, that random cells with these moments (`Core.Target`) make the CL
    ratios a `Core.Target` with `(G + diag(s2/(wp)), lL)` and the same true MSE (`Target.mse_portLin` on `A c`), or is the matrix
    statement plus `blup_mse_optimal` on the cells enough? (2) Estimated pattern: exact only for a pattern fitted outside the pricing
    cells (Finding 91 (iv), `PatternMoments.lean`); can T8 take `p̂` independent of the cells (ratios `L̂_s ρ_s`) as a corollary of that?
    In sample it stays first order. (3) Boundaries, to log, not chase: without proportional variance, or with a calendar (diagonal)
    effect, `K_D A` leaves the range of `B` and reducing has a positive price (numerical check with a diagonal effect: price 9e-5 against
    a cell MSE of 0.50, i.e. small there); a two-cell counterexample would make it a Finding line. (4) After T8, Finding 89's status:
    "proved" for the known-pattern part.
    **Suggested approach (Opus's, not binding).** New file `Credibility/Reserving/UltimatesPricing.lean`, part B (a restricted rule
    priced at zero). Copy the shape of `Model.blup_cells_eq_aggMat_mulVec_blupWeight` (`Core/CohortMeans.lean` l. 169–219). Take
    `A i s = [yr i = s]/(w_s p_s)` (straight to loss ratios, no separate `blup_congr` step) and `B i s = [yr i = s] w_s y_i`; then
    `AᵀB = 1`, `K_D A = B (G + diag(s2/(wp)))`-type identity (`(K_D A)_{i,t} = w_i y_i (G_{yr i, t} + [yr i = t] s2_t/(w_t p_t))`),
    `Aᵀ K_D A = G + diag(s2/(wp))`, `Aᵀℓ = lL`, `AᵀX_D = N`. `K_D ≻ 0`: the diagonal `w s2 y > 0` plus the PSD part `B' G B'ᵀ`
    (`PosDef.add_posSemidef`). Hypotheses: every year has a cell (so `p_s > 0`), `N` injective. Blueprint: theorem next to
    `rem:ultimates_pricing` (`10-moments.tex`) or in `22-reserving.tex`, `\uses{thm:Blup_aggregate}`.
    *Done 2026-12-13 (same chat):* `Credibility/Reserving/UltimatesPricing.lean`, `blup_cells_eq_clMat_mulVec_blup`,
    `predMse_blup_clRatios_eq_cells`, `cellCov_posDef` (hypotheses: `G ⪰ 0`, `w, s², y > 0`, every year has a cell, `N` injective);
    blueprint `thm:cl_volume_rule` (`22-reserving.tex`); Finding 89 updated (status stays "partly": the BF recodes' `M`, the
    estimated pattern and the numerical parts are not Lean). Still open from the questions above: (1) the moment-layer twin (not
    done; the matrix statement plus `Target.blup_mse_optimal` on the cells already gives the true-MSE reading), (2) an
    independent estimated pattern via Finding 91 (iv), (3) the boundary counterexample (calendar effect / non-proportional variance)
    as a Finding line. None is needed for practice; park unless the owner asks.
  - Not covered (logged, not chased unless the owner asks): a calendar (diagonal) factor, which also moves next year's loss (Finding 88's
    CAS correlation). The accident-year market factor is S139 / Finding 90; separating it from a diagonal effect is open.
- [x] **U6 Paid, incurred, counts** (Sonnet, *exploration*). Show ultimates from paid and
  incurred side by side, and from claim counts × severity (the coupled draw and
  `fitProduct` already exist); flag when they disagree by more than their SEs. Needs U4.
  *Done 2026-12-07 (first reading, not a result; `app/development.js` `disagree`, `productYears`; `app/paid-incurred.test.js`):*
  the two sources never meet in one data set: the simulated world draws incurred and claim counts (no paid), the CAS data has paid and
  incurred (no counts). So the "Accident years" card shows **paid vs incurred** on public data (one company: Benktander ultimate ± U4 SE for
  each, flag ⚑ when |difference| > √(SE² + SE²), errors taken as independent so the flag is a little quiet; paid's SE labelled "about 1.8× too
  narrow", S136) and, in the simulated world, a **counts × severity** column (`fitProduct`, earned part) beside Benktander with **no SE and no
  flag**: a product SE is new math (delta method of `fitProduct`), parked. A throwaway run over the 62 usable companies (558 company-years, not
  logged as an S-number): the flag fires in 19% of years, but incurred sits above paid in 71% of them, and incurred's 10-year value exceeds paid's
  in 98%; each source is projected to its *own* lag-10 value, so most of the gap is the open case reserve, not noise. Reading: the flag mainly
  detects a level gap, and paid-vs-incurred on this data needs a common target (e.g. paid scaled to the incurred level, or a tail) before a flag
  means "two sources disagree about the same quantity". Open: a product SE; a paid draw in the simulated world.
  *Follow-up, same day (first reading):* paid moved to the incurred level by the oldest year's ratio of lag-10 values (`levelRatio`, `rescale`;
  one noisy number taken as known): over the same 61 companies the flag falls from 20% to 11% of company-years and incurred above paid from
  72% to 54%, i.e. the gap was mostly level. Pooling two years (r01) gave 10% / 49%, not adopted (mixes lags). 11% is below the 32% an
  independent, calibrated pair would give, so the combined SE is wide (positively correlated errors would make it wider still); the flag is a floor on
  disagreement, not a test.
- [ ] **U7 Diagnostics** (Sonnet, *exploration*). Pattern stability by accident year,
  calendar-year (diagonal) effects, tail factor sensitivity, the share of an
  ultimate that is "not yet seen". Each as one small chart or a flag, only if U4's
  calibration shows where the SE fails.
  *First slice, study done 2026-12-07 (S142, `runs/diagnostics-diagonal.js`, Sonnet):* a diagonal-effect statistic `Q` and an accident-year
  drift statistic `Tr` from the cut triangle. On CAS wkcomp `Q` is far above its simulated null (median 1.3 vs 0.73, 44–46% of companies above the
  null's 95%), so the portfolio has a calendar effect, but `Q` does not rank companies by SE failure (Spearman −0.05…−0.10; incurred and paid have
  the same `Q`, only paid's SE is too narrow); `Tr` says nothing. No page change.
  *"Not yet seen" done 2026-12-07 (Sonnet):* `yearView` rows carry `seen` (latest diagonal) and `unseen = 1 − seen / CL ultimate`; column "Not yet seen" on the simulated Accident years card (earned part for the current year; tooltip shows the seen amount); test in `development.test.js`, 290 pass, tab checked in Playwright. Not on the public-data card (it shows paid vs incurred). Left open: tail-factor sensitivity (a tail factor scales every ultimate one for one: nothing to show); calendar/diagonal flag stays dropped (S142).
- [ ] **U8 Catch-up** (Sonnet). Handbook (ultimate formulas, with `\lean{}` where proved),
  paper, and the app's own "How it's computed" panel for what U1–U5 added; lines under
  "Pending" in `handbook/outline.md` and `paper/outline.md` as each step closes.
  *App part done 2026-12-07 (Sonnet):* every card U1–U7 added already carries its own explanation on the page (Estimated ultimates in Regions and Monthly, Target select, SE spread, paid vs incurred note, counts × severity note); the only gap was the "Not yet seen" column, now explained under "How the current year is built". Handbook and paper parts remain (their Pending lists).

## Pending (from literature)
- [x] *Gluck's Generalized Cape Cod against the BLUP* (**Done 2026-12-13, S162**, `studies/runs/gluck-gcc.js`; Taylor 2026, `studies/literature.md` §10bv). Yes, a one-line instance of the fixed-weight price: excess `= (d − d*)ᵀK(d − d*)` (`Core.predMse_eq_blup_add`, `d*` from `Models/KalmanMean`), matched by Monte Carlo within 3 points. Size: current year 2–7% (year 70% developed), 6–17% (50%), 23–56% (25%); two years before ≤ 10% (slow ≤ 40%). With homoscedastic noise ≤ 2%, so the cost is the `v/p` noise of the young years, not the kernel. **No Lean target** (the identity is proved, the size is a ranking in the worlds visited). *App card done 2026-12-13 (Sonnet, Default):* "Smoothed ultimates" in the Regions tab (`app/ultimates.js`: `smoothSeries`, `estimateDrift`, `smoothCompare`, `smoothOne`; no smoother existed to reuse, `monthly.js` has only the Kalman filter of φ̂ from the index). Regions got a drift option (`drawTriangles(…, {drift})`: level = μⱼ + random walk, drawn only when asked, old stream bit-identical); Monthly not done (its world has an AR(1) factor and a season, so a random-walk smoother there is a different model). Per region the series of CL ultimates is smoothed by the unknown-mean BLUP with K = q·(min(i,j)+1) + ĉR, R = the triangle's own noise (`Ultimates.estimatedData` now returns `noise`) plus the pattern covariance; no hand-set number: (q̂, ĉ) come from the lagged differences of the series (a variogram: drift grows with the lag, noise does not), pooled over regions, moments only. ĉ is needed: the triangle's fitted σ̂² is ≈ 1.5–1.9× too small for a fast pattern and the first-order delta covariance is rough at low volume (without ĉ, q̂ came out 0.07 at drift 0). First look (100 draws, drift 5%/yr, not a result), rms error of the level at the current year / year before / two before, raw → smoothed (reference with the true q): volume 5000: fast 10.6/9.3/10.0% → 6.3/5.4/5.2 (6.2/5.3/5.1), medium (current year 49% developed) 14.5/11.0/10.8 → 7.2/6.0/5.7 (6.9/5.8/5.4), slow (27%) 20.0/14.2/13.1 → 8.7/7.6/7.2 (8.1/7.1/6.7); q̂ = 5.3% a year against the true 5%; default volume 500: the noise of a year (≈30–100%) swamps the drift, q̂ 8–11% (too high), smoothed still 2–4× better than raw, almost the reference. The card compares only with the raw ultimate (Gluck's fixed weights are S162's, not in the card). Not done: pooling levels across regions (a region's own mean only), the market factor, estimator badge stays *not proved yet* (a candidate Lean item: unbiasedness of the lagged-difference moments, E(yₜ−yᵤ)² = (t−u)q + c·v). 5 tests in `app/ultimates.test.js`, 1 in `app/page.test.js`.

## Rules for every chat in this plan
- One step per chat; finish with the commit, the plan line ticked, and a next-chat prompt.
- A result that matters in general goes to `FINDINGS.md` (and Lean when it is a
  statement about every world), not only into the app.
- Fitted models never take hand-set hyperparameters (§1 principle 5).
- Depth check: after three chats on U4–U5 (and U3 if it runs) the prompt says what the thread has gained for
  a pricing actuary and asks whether to continue.
