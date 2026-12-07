# External review of the paper, 2026-12-07 (Google Deep Review)

An automated review of `paper/paper.tex` (the PDF of 2026-12-07), pasted by the owner and triaged
in a Default chat. Page numbers are the reviewer's; line numbers are `paper/paper.tex` on that date.
Each item: what to do, and whether it was checked. Tick items off (delete them) as a catch-up chat fixes them.

## A. Fixes (checked, or plainly right): paper catch-up

1. **Line 155, "one at a time, because no choice changes what the others are optimizing".** False
   under correlation: the year weights `a_jt` change `K`, hence `b` and `z`. Say the three choices
   are solved in sequence, each taking the earlier ones as given.
2. **Line 778, "sign flip is mostly a two-cohort affair".** Wrong for `J ≥ 3`: `z_j` blows up only
   at `b = e_j`, but `z_j < 0` whenever `b_j > 1`, smoothly. Checked: `τ² = 1`, noise sd
   `(1, 4, 10)`, `ρ₁₂ = 0.75`, cohort 3 independent gives `b ≈ (1.17, −0.18, 0.01)`, denominator
   `0.37`, `z₁ ≈ −0.47` (the reviewer's own numbers, `b ≈ (1.057, −0.075, 0.019)`, `z₁ ≈ −0.503`,
   did not reproduce; the point stands). Say: the singularity needs `b = e_j`; a negative `z_j` needs
   only `b_j > 1`.
3. **Line 1051, "Going part way helps less than one might expect".** Inverted: `(1−θ)²` left means
   halfway removes three quarters, i.e. part way helps *more* than linear.
4. **Line 1278, balance counterexample `(0.177, 0.121, 0.227)` vs `1/6`.** `D` silently changes from
   the per-unit imbalance `T − r̄` to the total imbalance, and the volumes `(3, 2, 1)` are not
   stated. Keep one `D`, state the volumes.
5. **Line 2269, merge rule `1/d > 1/V + 1/τ²`.** `V` must be the *noise* variance of the difference
   of the two estimates (the prose two lines on already uses it so). Fix the definition; check
   against `res:merge` (Handbook (65)) and its Lean statement.
6. **Line 2140, "What is not yet: a fit that pools the pair estimates…".** Stale: that fit and its
   simulation exist (Handbook (58), (68); S69, S77). Keep only "more than one level of grouping".
7. **Line 3771 (§12), "A tested fit for crossed levels and for the group model … are open".** Stale
   (S69–S71, S77; §11 already says so). Keep the open theory (guarantees for REML on cell means,
   cost of data-chosen cohorts).
8. **Lines 1535 and 1896, "under normal noise the cross term vanishes".** §7 itself says this needs
   *joint* normality of levels and noise. Say so in both places.
9. **Line 3745 (§12 workflow, step 7), "use the best linear predictor on the same `K̂`".** Add "when
   rates are not shifted afterwards", as in the table at line 1489; otherwise steps 7–8 contradict
   Figure 1 and S30, S72, S74.
10. **Regularity conditions the prose drops:** line 548 (`K̂` positive definite with `τ̂² = 0` also
    needs `θ ≥ 0` and every `v̂_j > 0`); §1 "a parabola with exactly one lowest point" needs
    `Var(μ̂_j − μ̂) > 0`; the general BLUP formula needs `X` of full column rank; `u_j ∝ b_j/(1−z_j)`
    assumes no `z_j = 1`. Check each against its Lean hypotheses; add a clause, not a paragraph.
11. **Line 2560, known trend "multiplies `K` by a constant".** Holds when the trend scales level and
    noise sd alike (inflation, Tweedie `p = 2`). State that.
12. **§3.2, clipping "safe on average exactly when the best `z_j` lies in [0, 1]".** Say "never hurts,
    for every held-out `ẑ_j`, exactly when"; Appendix A (reviewer p. 63) has the right wording but
    drops "held out".
13. **§1–§5 small text:** forward reference to the three-cohort example of Finding 16 before its
    parameters (reviewer pp. 13–14); `s_j` for a noise sd on p. 15 vs `s²` elsewhere; `φ` (App. C) vs
    `ϕ` (§8.2); undefined `W_j` (p. 22), `n_T` (p. 33), `a` in the break-even rule (p. 42); "Cape Cod"
    undefined (p. 44); "the `T − 2` in the denominator" (note the positive volume term); "clipping ρ̂
    at 0 removes it" → "removes the loss in simulation (S101)"; table line 1487 "at no cost" →
    "at negligible cost in simulation (ρ̂ clipped at 0)"; §11 "Findings Finding 70" (fix in the
    `\finding` usage); §8.1 per-pair count: mention the positive cross-volume term of Handbook (53).
14. **See-lines** of §8.2, §8.5, §8.6 miss items cited in their bodies, or list items the body never
    cites (Findings 84, 86, 87 in §8.6: say in the body what they are, with S-numbers). Finding 88:
    name the dataset (CAS Schedule P, S136).
15. **Appendix A:** Lean names run off the right margin (allow breaks at `.` and `_`, e.g. a
    `\seqsplit`-style macro or `\path`/`url` breaking in the concordance).
16. **Appendix D (`scripts/paper_studies.py`, `studies/LOG.md`):**
    - Real-data studies filed as Numerical: S106, S107, S108, S113, S129, S130, S131 → "real";
      S136, S137, S139 mix simulation and CAS hold-outs (pick one label or say "exact+"-style mixed).
    - Truncated *General:* lines, truncated in `studies/LOG.md` itself: S108 (line 1841), S118
      (2054), S119 (2069), S121 (2113). Complete them from the study outputs.
    - Raw `*…*` in S139; internal notes ("Not added to PLAN.md Pending", "Lean target T4", "Target T7
      … PLAN-ultimates.md U5") in S130–S137: the generator should strip or the log should rephrase.
    - S106 "(a)" with no "(b)" and "proved:" twice.
    - Cross-references to studies not in Appendix D (S3, S50, S128, S138): either list them or
      drop the reference.
17. **§10 novelty table** stops at Finding 20; add rows for the later claims the paper calls new
    (Findings 35, 38–40, 55, 63, 65, 71–73, 76–80, 91), each only after a literature check.

## B. Check before changing

1. **Exposure- vs precision-weighted loss, §8.3 (lines 2315, 2353, 2381).** The "one unit per
   cohort" noise cost needs `v_i = σ²/w_i` with a common `σ²` (or precision weights `w_i/σ_i²`).
   Read the hypotheses of `res:pool_intervals` (Handbook (66)) in Lean. If the prose "for any noise
   levels" overstates them, fix the prose; if Lean has the same gap, it is a Finding.
2. **Cross-fitted portfolio level, "bias zero when the weights come from residuals alone"
   (Handbook (37), §5 reviewer p. 25).** Two channels the claim may miss: a level-dependent
   variance (Tweedie: residual size tracks `μ_j`), and `τ̂²` (from cohort means) inside `b`.
   Check the Lean hypotheses; if real, a Finding with a counterexample, and a study with skewed
   *levels* (the app skews only the noise).
3. **Pooled cumulant estimator, §7 (reviewer p. 29).** Scaling by `√w` equalizes variances, not
   higher cumulants (compound Poisson: skewness `∝ w^{-1/2}`, excess kurtosis `∝ w^{-1}`); and
   `√(6/N)`, `√(24/N)` are i.i.d.-normal reference values. Probably a clause each.
4. **References the reviewer suggests:** Wen & Liu (2026), "A new credibility estimation of process
   variance with applications"; Riegel (2026), "A chain ladder method using prior information on
   calendar year effects". Unverified (automated reviewers can invent references). Look them up
   (SciSpace, open access only) and log in `studies/literature.md` before citing.

## C. Research leads (owner decides; ranked by use to a pricing actuary)

1. **Crop breakdown test (study, Default).** §9.4: on raw 5-year crop data the one-ρ fit breaks
   down (deviance about 3× the pool's), read as "a year effect loading by year index, not by σ̂_j;
   not tested". Run the constant-loading shock model `C` (§8.4) on the same data.
2. **Cost of aggregating to cohort means (Lean, Opus).** With volume shares `w_jt/w_*t` moving
   over time, the cell-level BLUP over all `J·T` cells can hedge period shocks better than the
   cohort-mean BLUP. Closed-form excess via Handbook (24); lossless under proportional volumes
   `w_jt = u_j p_t` or no cross-cohort correlation (conjecture).
3. **Price `b_j ≥ 0` (study, then maybe Lean).** Constraining the portfolio weights removes
   `z_j < 0` for every `J`; compare against correlation damping on `K̂` in short, near-singular
   histories.
4. **H4 (S13), in-sample shock cancellation (Opus).** The only "Hypothesis" in Appendix D; not in
   §11. First step: sign of the cross term `E[AB]` as a function of the damping θ in `J`
   equicorrelated cohorts with a common period shock.
5. **Multiplicative blend on the Wisconsin fund.** Run Handbook (30) with volumes `w m^{2−p}` on
   LGPIF (§9.3 says not run); state how S98–S99 combined γ_Q with the multiplicative GLM.
6. Lower value, not proposed: Jewell (1974) in Lean; positioning the Lean work against Mathlib;
   generic perturbation bounds for `c_j`, `d*_jj`; Fisher-z / rank variance proxies for ρ̂ under
   infinite kurtosis (S42) unless S42 matters in practice.
7. §11 omits several open items from Appendix D (H4/S13; S19, S23, S25, S42, S59, S80, S83, S101;
   reserving: T7/S137, counts × severity SE, pattern pooling S143). Add a short list.
