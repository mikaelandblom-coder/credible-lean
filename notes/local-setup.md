# Running everything locally

For someone with the repo as a clone or the Zenodo zip (a release snapshot, no `.git`).
Pick the part you need; they are independent. Commands run from the repo root.

## 1. The app (no install)
Plain static HTML and JS, no build step, no modules.
- Open `app/index.html` in a browser. If `file://` is blocked, run
  `python3 -m http.server` inside `app/` and open `http://localhost:8000`.
- Tests: `node --test app/*.test.js` (any recent Node; no `package.json`, nothing to install).

## 2. The simulation studies (Node only)
- `node studies/runs/<name>.js` (about 100 scripts). The header comment of each
  names its study (S-number), options (`draws`, `--jobs=k`) and how to run it.
- Compare with the saved `studies/runs/<name>.out.txt`. Observations are indexed in `studies/LOG.md`.

## 3. The Lean proofs
1. Install elan (the Lean version manager):
   `curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none`
   then `export PATH="$HOME/.elan/bin:$PATH"`.
2. `lake exe cache get` downloads the prebuilt Mathlib (needs network; a few GB).
   The toolchain in `lean-toolchain` (v4.36.0-rc2) installs itself on the first `lake` call.
3. `lake build` compiles the project (minutes with the cache, hours without it).
   Measured 2026-12-07 on a cloud container (fresh clone, warm Mathlib cache, 18482
   jobs, project compiled from scratch): 7 min 48 s; `lake exe cache get` took
   2 min 8 s there (it first clones the Lake packages and builds the cache tool;
   a cold download of the Mathlib cache takes longer, depending on bandwidth).
4. Check what is proved. The audit needs the list of proved theorems as input:
   `python3 scripts/progress.py --proved > proved.txt`
   `lake env lean --run scripts/CheckAxioms.lean proved.txt`
   (about 15 s; open `sorry`s in unproved theorems are fine, proved theorems must
   use only `propext`, `Classical.choice`, `Quot.sound`). Expected last line:
   `3570 declarations audited, 1856 proved theorems sorry-free, 0 declarations still depend on sorry`
   (counts grow with the project). Without the `proved.txt` argument it only prints a usage line.

`scripts/fetch_mathlib.sh` does steps 1–2 in one go (`--build` adds step 3).

## 4. Ledger scripts (Python 3, standard library only)
`python3 scripts/progress.py` (regenerates `PROGRESS.md`), `python3 scripts/blueprint_check.py`,
`python3 scripts/handbook_check.py`, `python3 scripts/paper_check.py`. They read the
sources; the last three are CI checks and expect a built Lean project.

## 5. The PDFs (heavy; usually skip)
Blueprint, handbook and paper need xelatex and graphviz; the blueprint also
`pip install leanblueprint` (`cd blueprint && leanblueprint pdf && leanblueprint web`).
The built copies are on GitHub Pages: https://mikaelandblom-coder.github.io/credible-lean/
(PDFs via `/latest/`, always the newest).

## Not in the zip
The Zenodo archive has no git history, so the commit-based workflow in `CLAUDE.md`
(branches, `git pull --rebase`, `pending_status.py`) needs a clone:
`git clone https://github.com/mikaelandblom-coder/credible-lean`.
