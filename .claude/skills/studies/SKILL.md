---
name: studies
description: Load before writing, running or logging a simulation or real-data study (studies/runs, studies/LOG.md), or changing the simulation package. Read "Truth first" in CLAUDE.md with it.
---

# Studies

Moved from `CLAUDE.md` 2026-12-25, wording unchanged; `CLAUDE.md` still applies in full.

## Studies
Simulation scripts `studies/runs/*.js`, outputs `studies/runs/*.out.txt`. Numbered observations
S1, S2, … are logged in `studies/LOG.md` (index at its top; add a row
for each new one). `studies/PLAN.md` is the app plan and its open Pending list (the app page is frozen: errors and package work only);
finished items move to `studies/PLAN-done.md`.
- New studies use the library `studies/runs/lib.js`; guide `studies/ENGINE.md` (data shape, worlds, real data,
  named fits, scores). Name a fit with its version (`L.fit('corrBS/3')`); a changed default gets a new name.
- After the protocol commit is pushed, `scripts/studies.py save <script> [args]` runs the committed script and saves
  output and manifest row; cite the output's reference line (`S230, seed 2026, engine 968798e`). `studies.py rerun S230` repeats any
  study where it ran (`--at HEAD`: today's engine); CI repeats a few (`studies.py ci`). Saved outputs are never edited or overwritten.
