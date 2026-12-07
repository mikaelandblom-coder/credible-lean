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
- Missing for the job above: real-data input; accident **years** with a partial current
  year; a spread on each ultimate; ultimates fed into the pricing worlds; `Ẑ` is told
  φ = 0.5 (breaks `PLAN.md` §1, principle 5); the pooled model cannot see this world's
  pattern-proportional level shock.
- The pooled-reserving thread (Findings 78–80, S132–S135) is **parked** by the owner
  (2026-12-06). This plan reopens only what the pricing use needs; do not resume
  the `Ẑ`-shrinkage / REML side-threads unless a step below says so.
- Structure: `index.html` (238 KB, ~1,780 script lines, all six worlds) and
  `engine.js` (195 KB) are the weak spots; modules are otherwise clean.

## Order and why
`R1` first (so features land in a small file, not the 238 KB one), then `U1 → U2` (the app
can hold your data and years), `U3` (remove the hand-set φ), `U4 → U5` (error, then the
bridge to pricing), `U6–U7` as exploration. Refactors `R2–R5` can run any time, one file
per chat, never in the same chat as a feature.

## Track R: structure (all Sonnet; `node --test app/*.test.js` green after each step)
- [ ] **R1 Development UI out of `index.html`** into `app/ui-development.js` (the
  `// ---------- development` block from line ~2204, plus the slice panel wiring). Page
  keeps markup; script gets the module's state through one init function. Move the
  tests that regex `index.html` for this world to import the module or read its file.
  Done when: `index.html` loses ≥ 600 script lines, all 232 tests pass, the tab works
  (check with the `run` skill / a Playwright screenshot).
- [ ] **R2–R5 The other worlds** the same way, one per chat, in this order: Layers,
  Monthly, Table (crossed), Trend lines; Regions and the shared helpers stay in `index.html`
  (or `ui-common.js`). Rule of three: shared helpers (sliders, tables, charts) move to
  `ui-common.js` when the third world needs them.
- [ ] **R6 Split `engine.js`** (2,742 lines) along its own sections (BS core, ragged,
  noise, fits, balance: the test files already mirror this). Needs a one-page plan first
  (what goes where, public API unchanged, the browser load order in `index.html` and
  `sw.js`). Only after R1–R5.
- [ ] **R7 Housekeeping**: clear the 3 "*Done*" notes in `studies/PLAN.md` Pending
  (hook says so); add a `notes/layout.md` line for the new `ui-*.js` files.

## Track U: features (the order matters)
Each step answers: who uses it · how common · does it generalize · model.

- [ ] **U1 Your own triangle** (Sonnet). A "Your data" mode in the Development tab: paste
  or upload a CSV (accident period × development period, cumulative or incremental, paid
  or incurred, optional exposure per period; `toCSV` already exports the simulated one),
  validate it, run the existing `estimate` on it, show ultimates for CL / BF /
  Benktander. No truth to compare with, so the Accuracy panel is hidden and the page
  says so; the fit never sees anything but the pasted data (principle 1).
  *Who:* anyone with a triangle. *Common:* always. *Generalizes:* n/a (tooling).
  Done when: a pasted triangle gives the same numbers as the simulated one with the same
  cells (a test), bad input gives a readable message.
- [ ] **U2 Accident years and the current year** (Sonnet). Aggregate months into accident
  **years** (or quarters); the current year enters with its **earned exposure to date**
  (months earned, or an earned-premium column), and the page shows its ultimate as
  *earned part so far + unexpired part at the expected rate*, labelled as an expectation
  not a development. Uses `DV.aggregate`-style views; BF is the natural default for the
  immature year (a-priori rate from the older years, credibility-weighted).
  *Who:* pricing and planning. *Common:* every portfolio has a part-earned year.
  *Generalizes:* a recipe. Open question to settle first in the chat: how the unexpired
  exposure's pattern is treated (assume uniform writing, say so on the page).
- [ ] **U3 No hand-set φ** (**Opus**). The fit is told persistence φ = 0.5 (S132's value).
  Either estimate φ from the triangle (pooled MINQUE moment, check it is identified on
  short triangles) or change the fit so it does not need it; the same step lets the fit see
  a pattern-proportional level shock (what the simulated world has). Study first
  (`studies/runs/`), then the app. Literature check before deriving (credibility for
  chain ladder: Gisler–Wüthrich, Gisler's Bayesian CL estimation error; small-area /
  EBLUP; log in `studies/literature.md`). Edge cases get a Finding line, not a thread.
  Done when: `Dv.estimate` takes no φ; accuracy on the simulated world is not worse
  than with φ told, or the loss is stated as a number.
- [ ] **U4 A spread on every ultimate** (Opus to derive, then Sonnet to show). Per accident
  year: ultimate ± standard error from the triangle alone (Mack-type process + parameter
  error for CL; the BF / Benktander variance from Finding 81's delta method), plus the
  correlation between years' errors. Check calibration on the simulated world (coverage of
  ±1 SE / ±2 SE over many draws) before it is shown: a spread that is wrong is worse than
  none. Order of work: calibrate the SE in a study, then display. Also the first thing
  U5 needs.
  *Who:* anyone who must say how sure an ultimate is. *Common:* always.
  *Generalizes:* a ranking in the worlds visited until a Lean statement exists; look
  for one (variance of `x/p̂` and of Benktander as a Core corollary).
- [ ] **U5 Ultimates into pricing** (**Opus**, the main prize). Treat a young year's
  ultimate as a **noisy observation** of its cohort mean: extra noise variance (U4's SE²)
  on top of `s²/w`, correlated across years. This is the existing credibility core with
  unequal, correlated noise; ask first which Lean result it instantiates (CLAUDE.md
  "Architecture") and prove only what is new: the cohort covariance `K` with an
  estimation-error block, and its positive definiteness. App step: in the Regions /
  Monthly worlds a switch "cohorts' ultimates are estimated" that takes the Development
  tab's ultimates and SEs as inputs instead of true losses. Study: how much pricing
  accuracy is lost by treating estimated ultimates as exact (hypothesis, not a result).
  *Who:* pricing actuary using developing years. *Common:* every year but the oldest.
  *Generalizes:* aim for a statement for every world; the simulation only illustrates.
- [ ] **U6 Paid, incurred, counts** (Sonnet, *exploration*). Show ultimates from paid and
  incurred side by side, and from claim counts × severity (the coupled draw and
  `fitProduct` already exist); flag when they disagree by more than their SEs. Needs U4.
- [ ] **U7 Diagnostics** (Sonnet, *exploration*). Pattern stability by accident year,
  calendar-year (diagonal) effects, tail factor sensitivity, the share of an
  ultimate that is "not yet seen". Each as one small chart or a flag, only if U4's
  calibration shows where the SE fails.
- [ ] **U8 Catch-up** (Sonnet). Handbook (ultimate formulas, with `\lean{}` where proved),
  paper, and the app's own "How it's computed" panel for what U1–U5 added; lines under
  "Pending" in `handbook/outline.md` and `paper/outline.md` as each step closes.

## Rules for every chat in this plan
- One step per chat; finish with the commit, the plan line ticked, and a next-chat prompt.
- A result that matters in general goes to `FINDINGS.md` (and Lean when it is a
  statement about every world), not only into the app.
- Fitted models never take hand-set hyperparameters (§1 principle 5).
- Depth check: after three chats on U3–U5 the prompt says what the thread has gained for
  a pricing actuary and asks whether to continue.
