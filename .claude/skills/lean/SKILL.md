---
name: lean
description: Load before any Lean work in this repo (editing or planning a .lean file, closing a sorry, a refactor, bumping the Mathlib pin) and, in any chat, before logging a finding in FINDINGS.md. Architecture, workflow, and the checklist for a closed sorry or a logged finding.
---

# Lean work and findings

Moved from `CLAUDE.md` 2026-12-25, wording unchanged; `CLAUDE.md` still applies in full.

## Architecture (avoiding proof bloat)
Agreed 2026-11-08. Prove each fact once, at the most general level that still
reads like the thesis; special cases are corollaries.
- Three layers: **Core** (results that only need a positive definite `K` and
  τ²: optimal weights, `bestZ`, GLS, MSE of the blend, balance); **models**
  (`Model`, `Unequal`, extensions: build `K`, prove `K.PosDef`, take the Core
  results as one-line corollaries); **moments** (one generic covariance lemma
  for linear combinations; each model supplies only its weight vectors).
- `Model` is `Unequal` with `obs j = univ`: `Model` results with an `Unequal`
  twin are proved from it.
- Health over compatibility (owner, 2026-12-12): the *claim* is frozen, the *Lean
  form* is not. Frozen: the mathematical content of each thesis result (equation
  number in its docstring) and each Finding's claim and number; no weakening, no
  distributional assumption in the core. Free to change: which predicate or index
  type states a result, names, namespaces, files, helper lemmas, extension
  theorems. A refactor states a claim once, in its general form, and deletes the
  old form (no twins); blueprint `\lean{}`/`\uses{}`, handbook links, paper
  concordance and app comments follow the new name (the check scripts find broken
  links). A thesis result keeps its own declaration only where the general
  statement does not read as that equation. A refactor commit reports Lean lines,
  theorem count and the `PROGRESS.md` backlog line; a step that grows them says why.
- Rule of three: generalize when a third instance of a pattern appears, not
  before. Don't go more abstract than the `K` level (e.g. L² projections): the
  blueprint must stay readable as actuarial math.
- New extension: first name its part (A–G, `notes/unification.md` §2), then ask which
  existing general result it instantiates. Prove
  only what is genuinely new: its `K`, its positive definiteness, its moments.
- `PROGRESS.md` ends with the refactoring backlog (theorem names in several
  namespaces; `progress.py --dupes` prints the open ones; accepted
  non-duplicates go in its `EXEMPT` with a reason). Refactors are done in a
  dedicated chat, one file at a time, with `lake build` passing after each.

## Before a new proof (owner, 2026-12-28)
A statement we would call new needs its row in the record of `notes/prior-art-gate.md` before any Lean is written: three fields searched, the
closest paper read in full. No row: stop, say so, and give a prompt for a Default chat that does the search. Not needed for thesis
results, corollaries and lemmas of what is here, refactors, or a known result formalized with its credit.

## Lean workflow
- One chat per file or batch of `sorry`s; one `sorry` at a time,
  `bash scripts/build.sh` after each step (also with targets; never a bare `lake build`). `lake` is in `~/.elan/bin` (add it to `PATH`).
- Lean, Mathlib and a project build come from the environment's saved snapshot
  (setup script `scripts/fetch_mathlib.sh --build`, not rerun per chat). The
  SessionStart hook starts `lake build` in the background (log:
  `.lake/session-build.log`); `scripts/build.sh` waits for it and then only
  compiles what changed. A bare `lake build` does not wait, and then both can fail with "no such file
  or directory" (corrected 2026-12-31; this text said that it waits). "`lake build`" elsewhere in our rules means the script.
- Prefer existing Mathlib lemmas: `exact?`, `apply?`, or grep in
  `.lake/packages/mathlib`.
- Versions: Lean v4.37.0-rc2, Mathlib master 7a77fffb (pinned 2026-12-12; tag v4.36.0 fc4f59e5 was the previous pin).
- Bumping the pin: after the bump is pushed, update the `# mathlib pin:` line of the
  lean environment's setup script (`update_environment`, the owner approves on a card)
  and of `setup-script.sh`. The changed script makes the next fresh container rebuild
  the snapshot; until then every chat re-downloads the cache and recompiles.
  Check in the next chat: SessionStart prints "No files to download" and "Already
  decompressed N file(s)" and the first `lake build` only replays (seconds). If it
  downloads the cache, the snapshot was not rebuilt. First verified 2026-12-12 for
  7a77fffb (9197 files decompressed, `lake build` about 4 s).

## When you close a `sorry` or log a finding
Commit each closed `sorry` separately, with a short message, after:
1. `python3 scripts/progress.py` (keeps `PROGRESS.md` current).
2. Blueprint (ledger only; its prose is frozen, `CLAUDE.md`, "Book only"): `\leanok` on that proof in its chapter; new
   theorems need a short entry, because CI asks for one; update `\uses{}` when a proof changes (`scripts/CheckUses.lean`
   checks each edge is a direct reference). `scripts/blueprint_check.py` must
   pass.
3. A finding: entry in `FINDINGS.md`, its index row with an **Evidence** cell (Lean link to
   the main proved declaration, `Sn` link to the study script, or a note/test file;
   `scripts/findings_check.py` must pass), in the same commit. No blueprint remark and no handbook line (2026-12-30); if the
   finding shows a claim in a frozen document to be wrong, correct it or queue it there (`CLAUDE.md`, "Book only").
   Its **credit line** (owner, 2026-12-27), on its own line in the entry before "Lean:", says who was first:
   `*Credit:* known (Author 1984).`, `short step (Author 1984).`, `not found; closest Author (2013).` (needs its row in
   `studies/novelty.md`) or `not assessed.` Look first with `scripts/lit_refs.py --find <words>`. "Not assessed" is an honest
   answer: never guess, and never name a source from memory as if it had been read. `scripts/credit_check.py` (CI) fails without the line.
4. Ask whether the book or the simulation package (with `studies/ENGINE.md`) needs this. Book: a line in
   `notes/book-results.md` (a docs chat may edit `book/` directly). Package: a line under "Pending" in `studies/PLAN.md`.
   The paper, handbook, app and thesis proposal get nothing unless one of their claims is now wrong.
5. After pushing a `.tex` change, check the Blueprint run on `main` (`gh api
   "repos/mikaelandblom-coder/credible-lean/actions/runs?head_sha=<sha>"`, then `.../runs/<id>/jobs`;
   TeX isn't installed in sessions) and fix it if it fails. Its
   jobs `lean`, `docs` and `app` take about 2 minutes; don't wait for `deploy`.

CI also runs `scripts/CheckAxioms.lean`: open `sorry`s are fine, but a theorem
counted as proved must not depend on one (even through a lemma), and no axioms
beyond `propext`, `Classical.choice`, `Quot.sound`.
