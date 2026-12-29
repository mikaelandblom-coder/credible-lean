# Always fit or test first, when the noise variances come from the same skewed claims

2026-12-29. Exploration by hand; not in Lean; nothing here is claimed as new. Continues `notes/switch-skewed.md` (Finding 207, known noise variances). Simulation: `studies/runs/switch-estimated-noise.py`.
*State: derivations written and committed before the run; results and one correction added after it (section 4).*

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

## 4. What the simulation showed (S266; protocol committed first)
Gamma claims, skewness 2.8 per cohort and year; gamma levels, 5 years unless said. Standard errors in the output.
- **Common scale: as derived.** Price of always fitting at `h = 1`, equal volumes, 30, 100, 1,000, 10,000 cohorts: 0.03, 0.32, 0.63, 0.74 (0.02), limit 0.76; the average 0.61, 0.83, 0.95, 0.99, limit 1; a 5 % test 0.38, 0.71, 1.07, 1.20, limit 1.21. The same picture with volumes 1:10 and uneven years.
  At 0.84 price over gain is 0.16, 0.58, 0.91, 0.97 (0.03): 0.84 is approached from the safe side. At `h` = 0.5 it is 0.99, 1.69, 2.21, 2.36. The test is better at `h` = 0.25 in every portfolio, worse at 0.84 and above.
  Normal-formula and robust test agree for equal volumes and even years at 1,000 cohorts and more; with uneven years the normal formula tests too mildly (`h` = 1.5: 1.26 against 1.61).
- *Empty cells.* With 30 cohorts and `h` = 1 (unequal volumes) or 1.5 (all) the printed zeros mean that no such world exists: skewed levels make `s` grow with `τ²`, and `h` has a ceiling. They are not results. Just below the ceiling (`h` = 0.84, volumes 1:10, 30 cohorts) `τ²` is large and the fit wins for that reason.
- **Own variance per cohort: fails.** Price over gain at `h` = 1, 100, 1,000, 10,000 cohorts. Normal data, own factors: 1.67, 4.70, 9.56 with 5 years; 1.02, 1.89, 2.62 with 9 (limit 3.24); 0.70, 1.06, 1.21 with 20 (limit 1.30). Skewed claims, 5 years, the fit's own average: 13, 259, 3,475; with the total kept 0.22, 3.9, 17. One common variance in the same worlds: 0.38, 0.67, 0.73.
  With 100 cohorts and `h` = 2 the own variances still beat the average in every world. The failure is one of many cohorts, or small differences.
- **Unequal true scales** (3 to 1), `h` = 1, 100, 1,000, 10,000 cohorts. Unrelated to volume: 0.24, 0.64, 0.77, as in section 1. Large cohorts noisier, pooled: 0.50, 10, 111; repaired 0.30, 1.23, 1.74 (0.05). Small ones noisier: pooled 0.49, 1.00, 1.00 (the fit has become the average), repaired 0.09, 0.24, 0.26.
  **Error of mine in the protocol:** the printed "LIMIT repaired" divides by `h²`, but with the pooled rule the gain is `(2 − r)h²`. Right limits: 0.27 for noisier small cohorts, 1.92 for noisier large ones (printed: −0.03 and 1.55), 0.76 when unrelated. The formula for the loss against the average in section 1 is unchanged. Corrected after seeing the numbers; the saved output keeps the wrong ones.
- **One very small cohort, S263's world, pooled scale:** price over gain 0.62 (0.06), 2.17 (0.37), 3.86 (0.92) at 100, 1,000, 3,000 cohorts; normal data 0.77 (0.06), 0.42 (0.40), 1.24 (0.98). So Remark 4.2's warning stays, and not with 100 cohorts here.

**In terms of the credibility factor** (exploration, one scratch run of 10⁶ cohorts, `τ²` known, equal volumes, cell skewness 2.8): with own variances the border does not go to zero as the portfolio grows. The factor must be above about 0.27 (own factors, 5 years) or 0.32 (own average too); at 20 years 0.20 and 0.30. Normal data: 0.27 with 3 years, 0.15 with 5, zero from about 9. With one common variance it goes to zero like `0.84s`.
