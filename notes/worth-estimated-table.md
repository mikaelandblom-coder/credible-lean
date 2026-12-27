# Is the fitted factor worth it when the whole covariance table is estimated? (Finding 131)

2026-12-22. Closes the "open" line of [`worth-any-k.md`](worth-any-k.md) (Finding 129) for normal data. By hand, not in Lean.
Numbers: S207 (`studies/runs/worth-table.py`). Literature: `studies/literature.md` §10cp.

**In words.** The correction the fitted rate makes to the average uses the *inverse* of the noise table. The inverse of an estimated table is too
large, and its square is larger still, so the correction overshoots. With as many periods as real portfolios have, the overshoot
costs more than the correction gains unless the cohorts really differ. More cohorts do not help: each brings a new row to estimate.

## Setting

`J` cohorts, cohort means `y ~ N(μ1, K)`, `K = Σ + τ²I`. Table `Σ̂` unstructured, `nΣ̂ ~ Wishart(n, Σ)`, independent of `y`: normal cells, all cohorts seen in the same `T`
periods with proportional volumes, `n = T − 1`. `P̂` is the contrast matrix `P` of Finding 129 with `Σ̂` for `Σ`, `v₀ = 1/(1ᵀΣ⁻¹1)`, `γ = J/n`.
`X = ΣP²y` is the correction per unit of `τ²` (small `τ²`), `X̂ = Σ̂P̂²y` the fitted one; `vⱼ² = Var Xⱼ` at `Cov y = Σ`.

## Theorem 1 (exact, every `Σ ≻ 0`, every cohort)

(a) *The average with estimated weights.* For `n > J`: `Var(μ̂_Σ̂) = v₀(1 + (J − 1)/(n − J))`. (Known: Kempf & Memmel 2006, as quoted by Frahm & Memmel 2008; `literature.md` §10ea.)
(b) *The slope is too steep.* For `n > J`: `E[X̂ⱼXⱼ] = α·E[Xⱼ²]`, `α = n/(n − J)`, for any `Cov y`.
(c) *The square is worse.* For `n > J + 2`, `Cov y = Σ`: `E[X̂ⱼ²] = βvⱼ² + r`, `β = n²(n − 1)/((n − J + 1)(n − J)(n − J − 2))`, `r ≥ 0` the same number for all cohorts.
(d) *Never weight the spread by the inverse of the estimated table.* At `τ² = 0`, `E[yᵀP̂²y]/E[tr P̂] = β/α > 1`, although `yᵀP²y` and `tr P` have equal means for the true table.
So REML-type and locally best estimates of `τ²` that take `Σ̂` for the truth find differences that do not exist.
(e) `τ̂² = yᵀAy − tr(AΣ̂)` with `A` fixed in advance (volume weights) stays unbiased.

*Proof.* `Σ̂ = Σ^{1/2}WΣ^{1/2}`, `a = Σ^{−1/2}1`, `U` an orthonormal basis of the complement of `a`, `V = UᵀWU`, `nV ~ Wishart_{J−1}(n, I)`. Then `P̂ = Σ^{−1/2}UV⁻¹UᵀΣ^{−1/2}`, and with `M = UᵀΣ⁻¹U`, `â = a/|a|`,
`Σ̂P̂² = Σ^{1/2}(U + âξᵀ)MV⁻¹UᵀΣ^{−1/2}`, `ξ = V⁻¹UᵀWâ`, where `ξ | V ~ N(0, V⁻¹/n)` (regression of one Wishart block on the other). Terms linear in `ξ` have mean zero.
With `p = J − 1`: `E V⁻¹ = n/(n − p − 1) I`, `E V⁻² = n²(n − 1)/((n − p)(n − p − 1)(n − p − 3)) I`. This gives (b), (c) with `r = v₀E tr(V⁻¹MV⁻²M)/n` (the `j`-th entry of `Σ^{1/2}â` is `√v₀` for every `j`), and
(d) from `tr(ΣP̂²) = tr(V⁻¹MV⁻¹)`, `tr P̂ = tr(MV⁻¹)`. (a): `μ̂_Σ̂ − μ̂_Σ = −√v₀ ξᵀUᵀΣ^{−1/2}y`, variance `v₀E|ξ|² = v₀E tr V⁻¹/n`. ∎

*Prior art for the number* `1 − 1/√2` (2026-12-27, `literature.md` §10ea): a short step from classical inverse-Wishart moments; in finance words, plug-in weights with a known mean against no position.

## Claim 2 (many cohorts, differences of the order of the standard error)

`τ² = hs`, `s = sd(τ̂²)`, `A` fixed, `J/n → γ < 1`, noise shared so little that `r` and the drift of the average are negligible. Against the average with the same table:

`(excess of the fit)/(τ⁴vⱼ²) → [E(h+Z)₊²/(1 − γ)³ − 2h E(h+Z)₊/(1 − γ)]/h²`.

So the fit wins iff `E(h+Z)₊²/E(h+Z)₊ < 2h(1 − γ)²`: threshold 0.84 at `γ = 0`, 1.16 at 0.1, 1.85 at 0.2, 2.82 at 0.25, and
**none at all from `γ = 1 − 1/√2 = 0.293`**, i.e. with fewer than about 3.4 periods per cohort. Shrinking the correction by `(1 − γ)²` gives back the threshold 0.84 and keeps the share `1 − γ` of the gain.
*Status:* Theorem 1 plus the steps of Finding 129; the concentration steps are not written out, so a derivation, not a full proof.
The limit is very slow (at `γ = 0.2`, `h = 0.84` the excess is 0.34 at `J = 200`, 1.29 at 10 000, limit 1.59): do not use these thresholds for a real portfolio. Claim 3 is the one to read.

## Claim 3 (many cohorts, differences of any size, equal independent cohorts)

Noise variance 1, `τ²` fixed, `J/n → γ` (any `γ > 0`, also a singular table), `J → ∞`. Then `τ̂² → τ²`, the average costs nothing, and all that is left is the table:

`(excess of the fit)/τ⁴ → (1 + τ²)m₂ − 2m₁`, `m₁ = lim tr(Σ̂ + τ²I)⁻¹/J`, `m₂ = lim tr(Σ̂ + τ²I)⁻²/J` (Marchenko–Pastur: `γτ²m₁² + (τ² + 1 − γ)m₁ = 1`, `m₂ = −dm₁/dτ²`).

*Proof.* The fit is, up to the average, `τ²(Σ̂ + τ²I)⁻¹y`, the best rule `zy`; `y` is independent of `Σ̂` with covariance `(1 + τ²)I`; take the mean of the squares. ∎ (Resolvent convergence: standard.)
The border solves `(1 + τ²)m₂ = 2m₁`, that is `(t + 1 − 2γ)[t(t + 1 − 2γ) + (t + 1 − γ)(1 − 3t)] = γ(1 − 3t)²`, `t = τ²`; at `t = 0` it gives `γ = 1 − 1/√2` again.

| periods per cohort `n/J` | 3.4 or more | 2.5 | 2 | 1.33 | 1 | 0.5 | 0.25 | → 0 |
|---|---|---|---|---|---|---|---|---|
| true `z` must exceed | 0 | 0.11 | 0.18 | 0.28 | 1/3 | 0.43 | 0.48 | 1/2 |
| `z` found by a weighted fit (Theorem 1(d)) when the truth is 0 | ≤ 0.27 | 0.31 | 1/3 | 0.38 | 0.41 | 0.46 | 0.49 | 1/2 |

This is the border with **infinitely many cohorts**; few cohorts add the price of estimating `τ²`.

## Shared noise

By Theorem 1(a) every rule that takes its average from the table pays about `v₀(J − 1)/(n − J)`, the same amount for all cohorts. For independent cohorts `v₀ ~ 1/J` and this is small.
With shared noise `v₀` does not fall with `J`, and the average from the table can be far worse than the volume-weighted one, although the table was estimated *because of* the correlation. (The fit's `τ̂²` on the diagonal then also repairs its average, so it may beat the table average and still lose to the volume average.)

## Typical portfolios (S207: volumes 1:10, normal; 6, 10, 30 cohorts; 5–60 periods; `z` = 0.1, 0.3, 0.6; independent, `ρ` = 0.3, one factor)

- Whole table against the volume-weighted average: at `z ≤ 0.3` it wins only with 60 periods (8 of 18 cases); at `z = 0.6` always, except when the periods match the cohorts (`T = J = 10`).
- **Periods ≈ cohorts is the worst place** (errors 10 to 150 times the best): the table is just invertible. With 10 cohorts, 5 periods were far safer than 10.
- Halfway to the diagonal beats the whole table in 103 of 108 cases; the five exceptions are the factor world at 60 periods.
- With 5–10 periods, halfway and diagonal (ordinary Bühlmann–Straub) are close: diagonal at small `z` or no correlation, halfway for a strong factor or `z = 0.6`.
These are rankings in the worlds visited, not theorems.

**Rule for an actuary.** Never plug in a full estimated covariance table. Use a structure with few parameters, or damp the table towards its diagonal; estimate `τ²` with volume weights, not weights from the table.

**Open.** (i) Claim 3 for general `Σ` and with shared noise: a formula in [`worth-damped-table.md`](worth-damped-table.md), Claim 4, limit not proved. (ii) A *damped* table: answered there (Finding 132). (iii) Skewed claims: `Σ̂` and `y` are then dependent.
