# Plan: one engine for studies, real data and the app

Owner's goal (2026-12-23): one simulation and fitting library that studies, real data sets and the app share,
documented, fast, with short study references (a call and a seed). Refactoring old code is fine. No branch:
work on `main` in small green commits.

## 1. What was measured (2026-12-23, engine at `968798e`)

- 168 scripts `studies/runs/*.js` (about 19,000 lines) and 33 `*.py`. 116 load `app/engine.js`; 36 load `runs/lib.js`.
  35 define their own matrix routines; 17 split `cas-wkcomp-lags.csv` themselves instead of using `DataSets.casParse`.
- **Rerun of the JS studies**, each with its default arguments, 15 or 60 s limit (165 of 167 were reached):
  45 identical to the saved output, 18 different, 10 failed, 89 over the limit (**untested**, not "fine"), 3 with no output to compare.
  - Different: balance-cost, balance-volumes, blup-price, clip-heldout, clip-insample, common-rho-misspec, hachemeister,
    pattern-shock, pattern-shock-mult, rho-level, tilt-sigma, vc-balance, vc-few-years, vc-joint, vcw-corr,
    workerscomp-signif, workerscomp-varW, workerscomp-varfn. In five the saved run used another number of draws
    (clip-heldout, pattern-shock, pattern-shock-mult, tilt-sigma, vc-joint), so the comparison says nothing yet.
  - Failed: seven `rma-*` (data not in the repo), lgpif-coverage and lgpif-volume (Python package `pyreadr` missing),
    price-formula (its own check: "re-implementation differs from the engine").
- **Cause of the drift.** Run on the engine of the commit that last changed their output, five of six tried give the saved
  output exactly: balance-cost `35b07ef`, clip-insample `fd748a9`, blup-price `d385f22`, vcw-corr `e8502f7`, balance-volumes `d592035`.
  The sixth, common-rho-misspec, does not at `7943961`: that commit only moved the files into `studies/runs/`, so its numbers are older;
  the right engine was not looked for. Lesson: follow renames, and call a commit verified only after a rerun. The engine has changed since the output was saved for 107 of 110 engine studies
  (any change; many are harmless). One known change: `fitVC`'s default variance weight (`opts.vcW`, 'own' → 'kappa',
  2026-11-29). Restoring that default alone does not bring the old numbers back.
- **S80 to recheck** (cited in the paper): saved run, corrected against raw `Wⱼ`: mean +4.1 points, 4 wins and 19 losses of 36;
  today −0.1, 12 and 11. Probably because "raw" now runs a different default; not verified.
- **Bug.** A cohort with one observed year makes `fitVC` return NaN rates for *every* cohort without a warning, and `fitCorr` throw a misleading
  "K̂ not positive definite". Reproduce: `studies/data/workerscomp.csv`, first two years (1 of 121 classes has one).
  Likely the division by `Tⱼ − 1` in `vcEstimate`; not traced. The page's shortest history is 3 years.
- **Speed.** `fitBS` 37 µs at J = 8, T = 10; the bare arithmetic 4 µs (same rates to 4e-16). `fitVC` 480 µs, `fitBLUP` 520 µs;
  at J = 40, 8 and 17 ms. What the heavy fits can gain is not measured.
- **Generator.** S155–S157 had a faulty hand-written generator (S163's log entry); fixed there. `shared-term-price.js` (S195) still
  has it, with a cycle of 10,466; it only draws random inputs for identity checks.

## 2. Decisions

- **JavaScript**, no dependencies: the app computes on the phone. Python stays for one-off numerical work.
- **One library, shared by page and Node.** Parts: random numbers and linear algebra; worlds; data loaders; fits; scores; runner.
  Simulated and real data have the same shape (`{ X, w }` or the triangle the app uses), so any fit runs on either.
- **A fit's name fixes its meaning.** A changed default gets a new name or version; old calls keep their numbers.
- **A reference is study + seed + engine commit**, e.g. `S230, seed 2026, engine 968798e`. The runner writes these, the arguments and the data
  file's hash into every output. A call and a seed alone are not enough (section 1).
- **Old studies are not converted wholesale.** Each gets its engine commit recorded. Convert only what is reused.
- **Independent checks stay independent**: article1-sim.js, article2-price.py, price-formula.js and any script whose header says
  it does not share code.
- **No configuration language.** A study is a short script: header with purpose or PROTOCOL, worlds or data, fits, scores, then the runner.

## 3. Steps, each with its gate

**Step 1. Make the past reproducible.**
- A manifest: per study its script, arguments, seed where known, engine commit, output file. The commit comes from git history (needs
  `git fetch --unshallow`; follow renames); mark entries as *verified* (reran identical) or *inferred*.
- A rerun command: checks out the recorded engine in a temporary folder, runs, compares.
- Try all studies, long ones included, and record identical / different / cannot run, with the reason.
- Fix the one-year-cohort bug, with a test. Trace price-formula's failure.
- Recheck S80 with both comparators named explicitly. Then the other studies with a changed output that a document cites: does the *conclusion* still
  hold under today's engine? Correct `LOG.md` and every place that uses it where it does not. Keep the old output and record.
- *Gate:* every study has a manifest line; every conclusion that changed is listed and corrected in words.

**Step 2. The library.**
- Bring `lib.js`, the loaders and the copied helpers together. Held-out years, bootstrap over units, paired errors and parallel runs belong
  in the runner. Empty cells and empty cohorts are handled in one place, with a stated rule.
- Convert three studies of different kinds: a simulation grid (`blup-verdict.js`), held-out real data (`nfip-zone.js`), a company bootstrap on the CAS triangle
  (`article3-sizecurve.js`). Fix S195's generator.
- *Gate:* the three print what the unconverted script prints on the same engine, line for line; any difference is explained, not accepted.
  Lines of code before and after are reported. If the converted studies are not clearly shorter or clearer, say so and stop here.

**Step 3. Split numbers from explanations, then speed.**
- Fits compute numbers; the app's steps, formulas and Lean links are built only when asked for. Profile, then speed up the heavy fits.
- *Gate:* all fits agree with the old engine on a wide set of worlds and data (bit for bit, or a stated tolerance with the reason); app tests pass; page
  looks and reads the same; before/after timings in this file.

**Step 4. Documentation and guard.**
- `studies/ENGINE.md`: what the library offers, one example for simulated and one for real data, how to add a world, data set, fit and score, how to cite a run.
- CI: a few quick reference runs with saved numbers, so a changed fit cannot pass unnoticed. Under a minute in total.
- `CLAUDE.md` (Studies) and `studies/PLAN.md` (Study conventions): new studies use the library; short text, pointing to `ENGINE.md`.
- *Gate:* a new small study written from the guide alone works.

## 4. Things that must not break

- A push to `main` publishes the app. A new file the page loads must be in `app/index.html` and in the offline list in `app/sw.js`.
- App tests load `ultimate-se.js`, `variance-credibility.js`, `msep.js` and `exact-balance.js` from `studies/runs/`.
- `scripts/paper_figures.py` parses three outputs (blup-verdict, balance-cost, crossed-fit); `FINDINGS.md` and the concordances link to scripts by path. Don't move or rename scripts.
- Article 1 is posted: never edit `paper/journal/article.tex` or move `concordance.md`.
- Saved outputs are the record: never overwrite one to make a check pass.

## 5. Results

Done 2026-12-23 in one chat. *Order:* the reruns of Step 1 take hours, so Steps 2 to 4 were written while they ran; the last corrections of
Step 1 came after Step 4's code. Each step was attacked by an agent that had not written it.

### Step 1. The past reproducible

**Done.** `studies/manifest.json`: 233 rows (script, arguments, seeds, engine commit, basis, last rerun); `scripts/studies.py show | rerun | save | ci | --check`
(CI fails on a script or saved output without a row). One-year regions: one rule in `app/engine.js` (no own variance, `σ̃ⱼ² = σ̂²`, never in ρ̂), with tests.
price-formula's failure: its own copy of the fit had the old defaults; it runs with them named. S80 rechecked with every fit named: S227, holds.

**Reruns on today's engine** (saved outputs, both machines; the later ones on the faster engine 4a6da76): 152 identical, 58 different. "Different" is the two changes of default, S92 and S167, unless the log says otherwise.
**Recorded commit:** 50 rows are verified by a rerun on it; for the rest `inferred` means the commit that last changed the output (most of them are identical today, which says the same).
Of the studies that differ today, nearly all rerun on their recorded commit gave the saved output exactly. Exceptions: `variance-credibility` (one column, 12 of 48 lines, made from a working copy
before its commit) and two `rma-corn-*-w10` runs (3 cells by 0.1). `blup-verdict`, `group-choice`, `taper-signal`, `volume-default` differ today and were not verified there (timeout or not tried).
Three rows had wrong arguments (`struct-k-totals`, `-J80`, `lgpif-volume`); with the right ones they are identical.

**Conclusions that changed** (each corrected in words in `studies/LOG.md` and where it was used; old text and outputs kept):
- *S57, S58 (reversed):* the choice by gain against price ("corrBS g/p") was 1.2 points better than corrBS; it is now 3.4 ± 0.4 worse, up to 18.9 (S228, protocol first).
- *S126 (reversed):* corrBS's gain for small companies on CAS other liability is gone (−6.8 ± 1.8 → +1.4 ± 3.3).
- *S100 (reversed advice):* the Fay–Herriot variances are worse than today's default in 32 of 48 worlds.
- *S50 (one part false now):* the full damped fit is no longer "never better": with the thesis's own variance spread it beats today's corrBS in 6 of 8 worlds, by 6.6 points on average (S229, protocol first).
- *S6 (wrong reason, not drift):* the loss at ρ = 0 does not come from the estimated correlations. *S4:* 116 → 104 (misprint).
- *S72 (reversed):* a wide spread of σⱼ no longer makes the BLUP lose to corrBS (at most 0.5 points); recommending the BLUP holds more strongly.
- *S144 (much worse):* on raw crop data with a common year effect and five years, corrBS's absolute deviance is 897 ± 214 (pool 100; was 278), the BLUP's 1106.
  The MINQUE step does it. With the year index divided out first it is 102, so: divide it out first.
- *S76, S84 (weaker):* the balance rule's mean / largest regret is 1.4 / 8.4 points (was 0.5 / 6.9); never balancing is better on average (0.3) but worse at worst (13.2).
- *S86 (weaker):* the small-class gain is 3 %, not 9 %. *S64:* "7 to 14 times" is 5 to 15 and 2 to 5. *Balance* costs up to about 40 % more error, not 30.
- *S77 (weaker):* choosing groups on held-out years is no longer clearly the least-regret rule: 1.3 / 4.8 points against 1.4 / 5.6 for always using groups.
- *S84 (holds):* volumes that vary by year stay the default; the skew bias itself is smaller today (T = 4: −0.64 %, was −2.15).
- *Numbers only:* S28 to S32, S46 to S49, S51, S52, S70, S71, S73 to S75, S79, S82, S83, S85, S88 to S91, S101, S103, S106, S127, S128, S149.
- Two figures of the paper are redrawn from new saved runs (`blup-verdict-today`, `crossed-fit-today`); the old outputs stay.

**Gate:** every script and output has a row: yes. Every conclusion found to have changed is corrected: yes; every saved output that can be made here was rerun or checked in parts.

**Not tested.** `rho-channel.js` (no saved output) did not finish in its time limit. `skew-bias` was checked in parts, not as one run: its worlds give the same picture as before with a smaller bias (σⱼ spread −0.78 %, Lomax −0.06 %).
Cannot run here, inputs missing: the data preparation scripts (`cas-schedulep-data.py`, `nfip-prep.py`, `eumtpl-data.py`, `pg15-data.py`) and `hospitals.py`.

### Step 2. The library

**Done.** `studies/runs/lib.js`: named fits (`corrBS/1`, `/2`, `/3`, …), worlds, loaders with one rule for empty cells, scores with paired errors, held-out years, bootstrap over units, parallel runs,
the reference line. S195's generator fixed.
**Gate, line for line on the same engine:** nfip-zone: all three saved outputs identical. article3-sizecurve: full length (B = 1000), identical. blup-verdict at full length (400 draws, 56 worlds): identical
except one printed share, 56 % against 57 %: all 400 decisions agree, 226 of 400 is 56.5 %, and the two formulas round it differently.
**Lines:** blup-verdict 109 → 75, nfip-zone 247 → 170, sizecurve 153 → 83; together 509 → 328 (−36 %). `lib.js` itself 95 → 217, so the three alone do not repay it (−181 against +122 is close to even); the gain is for the next studies
and for naming the fits. Judged worth it.

### Step 3. Numbers apart from explanations, speed

**Done.** The app's steps are built when read; one elimination serves all right-hand sides. No new file on the page.
**Gate, old engine against new.** 60,480 calls (96 worlds, 6 draws, complete and with missing years; every page fit and option), 16.5 million values: identical, except `loyoLoss` with two years, now NaN
instead of a number that meant nothing (the refit would have one year). (Two halves: old → rewrite on 10,080 calls, rewrite → today on all.) Real data: workers' compensation (121 classes), NFIP (67), Hachemeister identical; CAS (107 companies):
322 of 67,977 values differ, all from NaN to a number (jackknife and cross-fitting when a company leaves one year). Page: text and charts of 24 states identical, no script errors. App tests 323 pass.
**Intended differences, only with missing data:** regions with one observed year; a share for a region with no volume next year; a clear message instead of a crash for a region left out of the fit.

| ms, J = 8 / 40 / 120 | before | after |
|---|---|---|
| fitVC (corrBS) | 0.135 / 5.99 / 384 | 0.088 / 1.35 / 9.09 |
| fitBLUP | 0.124 / 13.0 / 712 | 0.084 / 1.00 / 14.9 |
| fitCorr | 0.169 / 3.91 / 115 | 0.156 / 5 / 83.5 |
| leave one year out, BLUP (J = 8 / 40) | 1.40 / 157 | 0.615 / 17.0 |
| all fits on workers' compensation / NFIP / CAS | 10,530 / 7,162 / 3,695 | 903 / 948 / 316 |

One machine, single runs, noisy to some 20 %; fitCorr at J = 40 did not get faster.

**Small portfolios, a second pass** (asked for by the owner during the reruns; 4a6da76): fewer temporary arrays, warning texts built only when their flag is set, the
volume coefficients of the variance step remembered between draws. Warm median in µs at J = 8, T = 10, two runs each, other work paused: fitBS 12.8, 12.5, 14.5 → 5.9, 6.3; fitVC 48, 47, 52 → 32, 32;
fitBLUP 60, 61, 64 → 44, 43; fitCorr and leave-one-year-out within noise of 10 to 25 % faster. (The table above times a short run that includes compiling, so its J = 8 figures are higher.)
Checked against the engine before it: 40,320 calls, 11.0 million values, and CAS and Hachemeister: identical. App tests and the CI runs pass. A fresh reviewer (about 17,500 calls with odd inputs, 34 million sums) found one
defect, fixed: volumes in an integer typed array could change a later fit on the same volumes. Two differences remain for inputs nothing here uses: rows with holes (`[1,,3]`) now give NaN, and Float32Array rates move in the 8th digit.

### Step 4. Guide and guard

**Done.** `studies/ENGINE.md`; `studies.py ci` in the app job (four runs, about 2 s): three real-data outputs and `reference.js`, every named fit on eight small data sets, 10 digits. Short texts in `CLAUDE.md` and `studies/PLAN.md`.
**Gate:** S228 was written by an agent given only the guide; it ran, and the gaps it met were filled in the guide. The first guard missed three of the deliberate changes tried (start value of
MINQUE, cap on ρ̂, default of the variance step), and later a second reviewer's (ρ̂ above 1); three data sets were added and it catches these. CI was red for three pushes (ee87409 to cca4887): on another machine the draw with ρ̂ capped at 1 − 1e-9 differs in the 9th digit (`K̂` nearly singular), so it is printed to 6 digits (reference-4); no fit had changed.
**Not guarded:** changes below 10 digits or that touch none of the eight data sets; balance, jackknife and the triangle fits (app tests only).

### What the reviewers found and what is left
- Fixed: a one-year region put rounding noise into ρ̂; a NaN score with two years was reported as a number; the reference line's "+" missed changed files other than the engine; `compare` ignored the reference line; wrong draw counts in manifest rows; corrections of S4, S52 and S100 that were themselves wrong; comparators and units left out (S46, S72, S74, S76, S144).
- **For the owner:** (1) should the app warn or guard when raw data carry a common year effect (S144)? (2) "corrBS g/p" stays in the app's menu, now with a sentence that it does not beat corrBS; removing it changes what the app offers.
- **Open:** a rule from the data for when to shrink variances (S229); a price for shrunken variances (S228).
- **Lean work found:** none.
