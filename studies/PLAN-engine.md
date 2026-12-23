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

(Filled in by the chat that does the work, step by step.)
