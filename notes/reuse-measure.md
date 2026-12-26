# Do the Lean theorems build on each other? (2026-12-26)

Owner's question: how good are we at reusing statements instead of writing duplicates? Measure: `scripts/reuse.py` (text
matching, not Lean). *Exploration*: no protocol, and the measure was changed after a first result (below).

| Library at end of | Theorems | Build on a theorem of another file |
|---|---|---|
| 2026-12-08 | 1,959 | 24.0 % |
| 2026-12-14 | 2,396 | 25.6 % |
| 2026-12-20 | 2,465 | 25.5 % |
| 2026-12-26 | 3,665 | 27.9 % |

Of the 1,200 theorems new since 2026-12-20 (`a96601b861c5214d563129ee7330b2eb95ae5e3e`), 34 % do.
Near-copies (proofs of 60+ tokens sharing 60 % of their 6-token runs): 24 pairs in the library, 8 across files; 7 pairs, 1 across
files, involve a theorem new since 2026-12-20.

**Correction.** A first scratch script gave 31 %, 30 %, 28 % for the last three dates and 24 % for the new theorems, and the owner was
told that reuse had slipped. That is wrong: it matched names by their last part only, so Mathlib names (`sum_mul`) counted as ours
while only one of our theorems had that name. The version here resolves namespaces and `open`. A search rule for Lean chats was proposed
on the wrong numbers, with the bar "at least 30 % of new theorems"; the new theorems already pass it, so it could not have shown
whether the rule helps. The rule was not added.

**Limits.** `simp` sets, instances and ambiguous dot notation are not seen. Splitting a file raises the share without any new reuse
(133 files on 2026-12-20, 229 now), so part of the rise may be that. Near-copies in different words are not found: `Core.dampedCov` and
`shrinkOffDiag` (`notes/bridges.md`) were found by reading. A high share is not a goal in itself.

**Candidates for a cleanup** (Lean chat; read, not tried): `Model.aggMat_transpose_mul_cellCov_mul_aggMat` and
`Shock.cohortAgg_transpose_mul_cellCov_mul_cohortAgg` have the same proof; so do `VarianceBlend.errVar_bestZ_fin_two` and
`errVar_bestZ_fin_two_zero` (entry 1 or 0). The other pairs were not judged one by one.
