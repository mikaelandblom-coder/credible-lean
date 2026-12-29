# Always fit or test first, when the noise variances come from the same skewed claims

2026-12-29. Exploration by hand; not in Lean; nothing here is claimed as new. Continues `notes/switch-skewed.md` (Finding 207, known noise variances). Simulation: `studies/runs/switch-estimated-noise.py`.
*State: derivations written before the run.*

**Which estimate has an actuary?** Bühlmann–Straub: one `σ²` per unit of volume, pooled from the year-to-year residuals of all cohorts, a handful of years `T`, tens to hundreds of cohorts `J`. A variance per cohort is used when lines differ in severity or limits; with `T` years it rests on `T − 1` degrees of freedom, however many cohorts there are. So the limit to take is `J → ∞` with `T` fixed. The two cases have different answers.

## 1. One common scale: the theorem survives
*Setting.* As in 207, but `Var(e_jt) = σ²/w_jt`, cells independent, standardized eighth moments at most `C₈`, `2 ≤ Tⱼ ≤ T_max`, `σ̂² = Σⱼ Rⱼ/n`, `Rⱼ = Σₜ w_jt(y_jt − ȳⱼ)²`, `n = Σ(Tⱼ − 1) ≥ J`. Put `σ² = 1`, `πⱼ = wⱼ`, `α = σ̂²/σ²`, `τ̂² = ȳᵀQȳ − α tr(QD)`, `D = diag(1/wⱼ)`. No cohort has nearly all its volume in one year: `Σₜ(w_jt/wⱼ)² ≤ 1 − δ`.

**Claim 1.** As `κ → 0`, uniformly for `h ≤ H`: the volume-weighted price is `S₂(E(A/α − τ²)² + o(s²))` for every random `A`, `0 ≤ A ≤ τ̂²₊`. So always fitting, the average and a test at `c` (if `ŝ/s → 1`) have the limits `ρ(h)`, `h²`, `ρ_c(h)`, and the border is 0.84.

*Derivation from 207 (its proof, not its statement).*
(i) The best rule sees the variances only through `t/σ²`. So the fitted rule with `A` and `σ̂²` **is** `f(A/α)`, `f` the rule with the true `σ²`: the estimated scale only changes the random number that is put in.
(ii) The proof of 207 uses of that number only that it is `≥ 0` and that its distance to `τ²` is at most an `M` with `‖M‖₄ ≤ Cs`. It may depend on the data in any way, so also on the residuals that are linked to `ȳ` by skewness and kurtosis.
(iii) `‖α − 1‖₄ ≤ Cn^{-1/2}`, and where `α ≥ ½`, `|A/α − τ²| ≤ 2|τ̂² − τ²| + 2τ²|α − 1| + 2τ²`. The event `α < ½` has probability at most `Cn^{-2}`, and there the summed squared move is at most `ȳᵀPȳ`, of mean `O(J)` and sd `O(√J)`: its share is `O(J·n^{-2} + √J·n^{-1})`, against `s²S₂ ≥ c`. (`α = 0` counts as own experience.)
(iv) `s` is still of the order `S₂^{-1/2}`: the scale term is `c = tr P/(n tr P²)` per degree of freedom, and `(tr P)² ≤ J tr P²` gives a variance at most `CJ/(n S₂)`. From below: cohort `j` puts the matrix `(πⱼ²/πⱼ)gg' − c'(I − gg')` (times `1/tr P²`, `g_t = √(w_jt/wⱼ)`) on its standardized cells; the off-diagonal part alone gives variance at least `2πⱼ²(1 − Σg_t⁴) ≥ 2δπⱼ²`. So 207's assumption `Var(πⱼεⱼ²) ≥ c₀` is not needed; `δ` replaces it. The sum of independent cohort terms is normal in the limit.
Then `(A/α − τ²)/s` has the limit of `(A − τ²)/s`, as `τ²(α − 1)/s = h·O(n^{-1/2})`. ∎

**What changes: `s`, and for the better.** On the diagonal of cohort `j`'s matrix stands `πⱼg_t² − c'(1 − g_t²)`. With equal volumes and even years `c' = π/(T − 1)`, and it is zero: `τ̂²` is then a sum of products of *different* years. At small `τ²` neither the claims' kurtosis nor their skewness enters `s`, and `τ̂²` is uncorrelated with every average of the claims. So in a balanced portfolio the normal formula for `ŝ` is right in the limit for skewed claims, unlike with known variances. (Known in essence: the `F` test with many groups is robust to non-normality in a balanced design.) With unequal volumes part of the kurtosis comes back.

*Where it fails.* Pooled `σ̂²`, true `σⱼ²` that differ and go with volume. The bias of `τ̂²` is `Σwⱼ(σⱼ² − σ̄²)/Σwⱼ²`, of order `1/w`, against `s` of order `1/(w√J)`: with many cohorts the bias decides. If large cohorts are the noisier per unit, `τ̂²` tends to a positive number however small `τ²` is, and the fit loses at every fixed `h`; if small ones are, `τ̂²₊ = 0` and the fit is the average.
*Repair:* take off each cohort's own `σ̂ⱼ²` in `τ̂²` only, and keep the pooled one in the factors. This `τ̂²` is unbiased for any `σⱼ²`. Per unit `S₂s²`, the loss against the average is `r E Ĥ₊² − 2h E Ĥ₊`, `r = Σwⱼ²σⱼ²/(σ̄²Σwⱼ²)`, `Ĥ = h + Z`. For `r = 1` the border is 0.84; it rises with `r` and is infinite from `r = 2`, because `E Ĥ₊² > h E Ĥ₊`.

## 2. One variance per cohort: it fails
Equal volumes, `v = σ²/w = 1`, `d = T − 1` fixed, `J → ∞`, `h` fixed, `v̂ⱼ = Rⱼ/(dw)`, `φⱼ = 1/v̂ⱼ`. The step of cohort `j` is about `τ̂²₊φⱼ(ȳⱼ − m)`; `φⱼ` does not settle down as `J` grows.

**Claim 2a (normal data, own factors, average weighted by volume).** For `d > 4` the loss against the average, in units `s²` per cohort, tends to `βE Ĥ₊² − 2αhE Ĥ₊` with `α = E φ = d/(d − 2)`, `β = E φ² = d²/((d − 2)(d − 4))`; for `d ≤ 4` it grows without bound. As `β/α = d/(d − 4)` and `E Ĥ₊² > hE Ĥ₊` for all `h`, **with `d ≤ 8`, nine years or fewer, the fitted rate is worse than the average for every fixed `h`.** Above that the border is finite and higher than 0.84.
*Why:* `E(τ̂²₊φȳ)²` against `2τ²E(τ̂²₊φ)`; one cohort's part in `τ̂²` is `O(1/J)`, so `τ̂²₊` and `φⱼ` separate. The truth is then that `τ²` must be of the order of the noise itself, not of `s`, for the fit to pay.

**Claim 2b (skewed claims, the fit's own average, weights `1/(v̂ⱼ + τ̂²₊)`).** If `E[εφ] ≠ 0` the fit's average tends to `μ + E[εφ]/E[φ]`, a fixed error that no number of cohorts removes, while the average weighted by volume has the error `1/J` and the gain is `O(1/J)`. So price over gain grows like `J` at every fixed `h`. With right-skewed claims of the usual kind the error is downwards (Findings 35, 198).
*Always fitting against testing.* A test that falls back on the volume average avoids the error when it does not reject, so here it is better than always fitting at every fixed `h`, and the average better than both: article 2's advice turns round.
*Keeping the total* (shift all rates so that they add up to the claims) removes the fixed error, not the loss of 2a.

## 3. One very small cohort
Remark 4.2 of article 2 (S263) had known variances. With a pooled scale the link between `τ̂²` and the portfolio mean vanishes in a balanced portfolio, by section 1, but not with unequal volumes. Whether the border fails there is left to the simulation.
