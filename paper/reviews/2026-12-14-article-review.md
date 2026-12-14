# Review of the journal article, 2026-12-14 (Claude, Default chat)

Full read of `paper/journal/article.tex` (draft of 13 Dec 2026, 1674 lines). Every proof checked
by hand. Every number in the examples recomputed with numpy (Remarks 4.5, 5.2, 6.3, 7.6, 7.8,
Example 5.6, the §10 table and bullets): all agree to the digits printed.
No mathematical error found. What follows: one inconsistency, readability, simplifications,
small fixes, and the owner's two questions (BF in pricing; removing weaker Lean forms).

**Status (2026-12-14):** §§1–6 applied to `paper/journal/article.tex` (§5: the four statements are now in Lean, Appendix A updated; §6: Finding 113, Corollary 9.3, `cor:bfult`; the abstract, introduction and conclusion now say that a year's own ultimate is best predicted by BF with the credibility prior). Where applied differently:
Thm 5.5 keeps both inequalities in its statement (the first is in Lean as `abs_bestZ_mul_norm_le`; a statement is
not weakened), only the proof was shortened. The Prop 4.8 Wielandt step is proved inline as an unnumbered
claim, so no theorem numbers shift. Letters renamed within each section: `w(z)`→`ω(z)`, imbalance `w_i`→`β_i`,
generic weights `c`→`d`, equal covariance `c`→`γ` (and `d_j`→`f_j`), Prop 4.6 `λ,p,q,r`→`ξ,ξ_ik`, Prop 4.8 `A,a`→`M,m`,
Prop 6.5 `z_j`→`ζ_j`, `a,g`→`x,x̄`, §9 `A`→`Γ`, `c`→`a`, `ρ_t`→`f_t`, `U_jt`→`X_jt`.

## 1. Inconsistency (fix before arXiv)

- **The own-data weight jumps at the singularity.** Definition 5.4 sets `c_j = 1` when `b = e_j`,
  but Prop 5.3 shows that the two-cohort `c_1` tends to `1 + τ²/D` at `ρ*` (the BLUP weight),
  not to 1. Saying `c_j` "does not blow up" (bounded) is right; "`c_1` varies smoothly"
  (after Prop 5.3) is not, at `ρ*` itself. Suggest: say `c_1` extends continuously
  through `ρ*` to the BLUP weight, while the blend family degenerates there (every `z` gives
  `μ̂_1`), and drop or reword "smoothly". For `J ≥ 3` the limit of `c_j − b_j = (1−b_j)²τ²/g_j`
  as `b → e_j` may depend on the direction; so keep the convention, but call it a convention.

## 2. Small fixes

- Appendix A, last paragraph: "marked in the table (`paper only' there means …)", but the
  table has no "paper only" entries. Either mark the cells or drop the parenthesis.
- Remark 4.9 ends "with estimated ones the comparison can turn (Section 8)"; §8 does not
  discuss that. Point to the companion paper instead.
- §9 setting, "Immaturity only adds the independent cell noise `ν_u/(w_u p_u)`": the *added*
  noise is `ν_u(1−p_u)/(w_u p_u)` (as said correctly after Prop 9.1). Reword.
- Prop 9.2: "`Û` … with mean `μ_j`" reads as a constant mean; write `Û = μ_j + e`, `e` of
  mean 0 and variance `v`, uncorrelated with `μ_j`.
- Thm 8.1 proof: the first display lacks its full stop.
- Intro: "exactly and for every covariance structure": the factor formula assumes
  uncorrelated levels (`L = τ²I`); Remark 4.3 gives general `L`. Say "every noise covariance".

## 3. Notation clashes (the main readability cost)

The proofs are short, but letters are reused across sections, sometimes inside one proof:
- `w`: volumes `w_jt`, blend weights `w(z)`, and the imbalance weights `w_i` of §7. The
  proof of Thm 7.7 uses both `w(z_j)` (renamed `ω`) and `w_i` — the worst clash. Rename the
  imbalance weights (e.g. `η` or `a`).
- `c`: equal covariance (Cor 4.4), own-data weight `c_j`, generic weights `c` (Lemma 3.1,
  Thm 3.2, Prop 9.1). Use another letter for the covariance, or `d` for weights.
- `A`: `A_j` (two cohorts), `A = λ_max` (Prop 4.8 proof), the matrix `A` (Prop 9.1), `A, B, Y`
  (Lemma 4.1). `D`: two-cohort denominator and `D_ij` (§8). `Q`, `S`: Prop 4.8, Prop 6.5, §8.
- `δ`: Kronecker, the bound in Prop 4.8, `δ_i` in Prop 6.5, and `δ = γ − γ*` (Thm 7.4 proof).
- `λ`: eigenvalues and the multiplier in Thm 7.4 and Prop 4.6. `κ`: `σ²/τ²` and `A/a`.
- `ρ`: the noise correlation matrix and `ρ_t`, the pattern error of §9. `g`: `g_j` and `g = a/S`
  (Prop 6.5 proof). `r`: two-cohort correlation (Prop 4.8(c)) and loss ratios `r_i` (§9).
- `u`: volumes (§7) and rows (§9); `U`: total volume, number of rows (`ℝ^U`) and `Û`.

## 4. Are the proofs as simple as they can be?

Mostly yes: most are 2–6 lines and follow one idea (Pythagoras for `K`, the vertex form,
the constant-residual lemma). Three can be made easier to follow:

- **Prop 4.8(a)** (cost of ignoring correlation). The `(s, u)` choice `s = A−a, u = A+a` is
  correct but looks like a trick. Split it: a named classical lemma (Wielandt's inequality:
  if `aQ̃ ≤ Q ≤ AQ̃` and `x, y` are `Q̃`-orthogonal, then
  `Q(x,y)² ≤ ((A−a)/(A+a))² Q(x)Q(y)`), proved once, then two lines: `x = (d̃, 1)`,
  `y = (h, 0)` give `q² ≤ ((A−a)/(A+a))² P q`. The Lean proof already has `Core.wielandt_aux`.
- **Thm 5.5** (own-data weight). The first inequality `|z_j|‖e_j − b‖ ≤ τ²/λ_min` is not
  used later; dropping it leaves a two-line proof:
  `c_j − b_j = (1−b_j)²τ²/g_j` and `g_j ≥ λ_min‖e_j − b‖² ≥ λ_min(1−b_j)²`.
- **Thm 8.1** (unbiased estimators). "Writing out the four terms" hides the only real
  computation; show the four covariances in one display. The `N`-part identity
  `Σ_j w_j* Σ_ik (δ_ij−q_i)(δ_kj−q_k)N_ik = Σ_j w_j* h_j` also deserves its one-line expansion.

Minor: Prop 5.3's proof uses Thm 6.2 (forward reference); either move the limit sentence to
§6 or say "(proved in §6)".

## 5. Stronger article forms vs weaker Lean forms

Checked each pair the appendix lists. There is nothing to delete:
- The apparently weaker declarations are the building blocks of the stronger ones or are
  used elsewhere: `BlendMoments.errVar_clipZ_le` (used by `errVar_clipZ_le_iff` and
  `Selection/ClipHeldOut.lean`), `Core.commonShift_optimal` (the "if" half inside
  `commonShift_optimal_iff`, also used in `Moments/CoreMoments.lean`), `Core.commonShift_le_add`
  (first step of `commonShift_le_add_blendPrice`), `Core.linMse_ignoreCorr_le` (the
  `1/(1−δ²)` corollary of the two-sided form, stated in the article as well).
- `Core.abs_bestZ_mul_one_sub_le` (any Rayleigh bound `m`) is *more* general than its
  eigenvalue form. `Benktander.cov_bfErr_level` and `cov_bf_sub_level` have different targets
  (ultimate vs level). `Unequal.dampedK_posDef` is the model instance of `posDef_shrinkOffDiag`.
- `progress.py --dupes` lists two unrelated name clashes only (`cellCov_posDef`, `s2_eq`).

The gap runs the other way: four statements are in the article but not in Lean
(`c_j ≥ b_j` in Thm 5.5, Prop 4.8(c), the last sentence of Prop 5.7, Prop 9.2(ii)). Each is a
few lines on existing declarations: a routine Lean chat (Sonnet) can add them and shrink the
appendix's "beyond the ledger" list.

## 6. Bornhuetter–Ferguson in pricing (owner's question)

The article (§9) uses BF only as *pricing data* and shows that feeding it in as an
independent observation shrinks twice; it leaves "reserving proper" out. But BF has a clean
pricing use: **the running year's own ultimate**, for display or monitoring.

Claim (exact, from Prop 9.1's setting; not yet in the article or Lean as such): let the target
be row `u`'s ultimate loss ratio `Y_u = Σ_{i∈u, all cells} y_i r_i`. Its observed part
`Σ_{obs} y_i r_i = p_u Û_u` is known; the unobserved part is `(1−p_u)L_u` plus future cell noise,
which is uncorrelated with all data. Hence the BLUP is

`Ŷ_u = p_u Û_u + (1 − p_u) L̂_u`,

with `L̂_u` the BLUP of the row level from all cells, i.e. the credibility rate computed with
this year entered as its chain-ladder ultimate at volume `w_u p_u` (Prop 9.1). This *is* BF
with the credibility rate as prior. The circularity is harmless: the year's reported claims
enter the target once as a known amount, and the level estimate once as evidence, with the
small weight of volume `w p`. In the simplest case (one year, the portfolio mean `μ` known as prior) `L̂_u` puts weight `Z = w p/(w p + κ)` on
`Û_u`, so `Ŷ_u = (p + (1−p)Z)Û_u + (1−p)(1−Z)μ`: Mack's (2000) credible claims reserve,
which the repo has (`Benktander.bestZ_noise`, blueprint 22-reserving, `cor:bf_noise`).

The owner's variant (estimate the rate from developed years only, then BF for the running
year) is the case `Z = 0`, plain BF. It loses the running year's own evidence about its level;
in the simplest setting (one cohort, a prior of error variance `V_m` relative to the level and
no year effect) the loss is `(1−p)² V_m²/(V_m + ν/(wp))`, small at both ends (`p` near 0 or 1).
With a year effect shared across cohorts, other cohorts' immature cells of the same year also
inform `L_u`, which only the full BLUP (Prop 9.1) uses. The handbook's monthly version is
`res:ultCurrent` (130).

Suggestion: one corollary after Prop 9.2 ("Where Bornhuetter–Ferguson belongs"), with the
two-line proof above; Lean as a corollary of `Core.predMse_aggregate_eq_blup_add` /
`UltimatesPricing`. Not verified in Lean yet; the loss formula above is a hand computation.

*§6 checked (2026-12-14):* the claim holds for every `R` and is now Finding 113 (Lean `UltimatesPricing.blup_trueRatio_eq_bf`,
`blup_trueRatio_eq_mack`, `predMse_bf_sub_blup`; Core `Core.blup_known_add`, `Core.blup_eq_update`), article Corollary `cor:bfult`.
The loss formula is right with `V_m` the error of the best prior from *all* other rows; a prior from developed years only
loses its distance to that one in addition. The relation to Mack (2000) is exact (his `t = (ν/w)/V`), not only a special case.
