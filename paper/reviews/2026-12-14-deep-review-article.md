# External review of the journal article, 2026-12-14 (Google Deep Review, review 2 of 2)

A review of `paper/journal/article.tex` (draft of 14 Dec 2026), pasted by the owner and
triaged in a Default chat on 2026-12-14 (step 8 of `paper/journal/PLAN.md`). The reviewer
recomputed the §9 example (agrees) and verified the proofs of §§2–8. No error in a numbered
result; wording, edge cases and one scope gap. All points below were checked against the source.

## Applied (2026-12-14)

1. **Two-stage restriction (scope).** With cross-cohort noise correlation and non-proportional
   volume shares, the cohort means are not sufficient; GLS/BLUP/best factor are optimal only
   among linear functions of `(μ̂_1..μ̂_J)`. The paper already has the cell-level BLUP and the exact
   price of aggregating (paper §3 "Restricted rules have an exact price", Finding 92: free for
   stable shares or uncorrelated cohorts, < 1% for realistic drift). **Fixed:** paragraph after
   Lemma 3.1 states the restriction and points to the companion paper.
2. **Remark 4.9 direction.** Prop 4.8(b) bounds the true error by λ_min, λ_max times the stated;
   the remark had it reversed. **Fixed** (true in [0.5, 1.5]× stated; stated in [2/3, 2]× true);
   "33%" → "a third".
3. **Prop 8.2 overstated `ẑ_j` defined.** Counterexample checked: `N̂ = [[1,4],[4,17]]`, θ = ½,
   τ̂² = 1 give `K̂ = [[2,2],[2,18]]`, `K̂e_1 = 2·1`, `b̂ = e_1`. **Fixed:** `ẑ_j` defined iff `b̂ ≠ e_j`.
   Lean (`posDef_shrinkOffDiag`) unaffected.
4. **Conditioning vs factor singularity** (after Prop 8.2). **Fixed:** the two separated, with the
   example; truncating τ̂² to 0 makes every `ẑ_j = 0`.
5. **Small card example** (§1): `z > 1` goes to the *less noisy* cohort. **Fixed** ("a card";
   the factor exceeds one for a card less noisy than the others, a large card say).
6. **Remark 2.3(ii)** too broad. **Fixed:** scope Sections 4–7, levels' mean and variance named,
   `N ⪰ 0` flagged, shared group levels → `Le_j` (Remark 4.3).
7. **Eq. (2)** missing `b ≠ e_j`. **Fixed.**
8. **Lemma 4.1 proof** "At z = 0" → "At z = z*". **Fixed.**
9. **Thm 5.5 at `b = e_j`:** proof's opening now says the first claim is void, the second `0 ≤ 0`.
   Statement left as is (Lean `abs_bestZ_mul_norm_le` holds with Lean's division; the article's
   `z_j` is undefined there). *Owner may prefer to add "if b ≠ e_j" to the first inequality.*
10. **§10 takeaways 1, 3, 4** compressed wrongly. **Fixed** (clipping an estimated factor; excess
    over the best balanced correction; repair indefinite table before damping).
11. **Lean claim vs AI statement.** The gaps the AI passes found were closed on 13–14 Dec
    (`statement-check.md`, "Closed"); the AI statement and Appendix A text were stale. **Fixed**
    (both now say the gaps were added and are listed).
12. **Minor:** `n_ij` is not "volume-weighted"; `T_j` nonempty; Bühlmann–Straub (1970) pages
    111–133 (from memory: *owner, please check against a copy*).

## Not applied

- **"Future-dated" dates:** wrong; the draft is of 14 Dec 2026.
- **Human check of statements:** second reviewer to ask. Owner's decision of 2026-12-14
  (PLAN step 8): hand-check groups 5, 8, 10, 11, 12 before publishing. Still open.

No TeX in the session: the article build is checked by CI.
