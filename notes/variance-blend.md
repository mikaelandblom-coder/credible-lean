# The variance blend's root issue: blend the variance with the mean

Derivation notes (2026-12-03, docs chat, Default environment: on paper, not yet in Lean). PLAN "Parked",
the 2026-11-29 entry; S85–S92; `VcW`, `VcKappa`, `Cumulants.covariance_resVar_mean`; literature §10an.
Finding 68 states the results; the Lean targets of §7 are proved in `Credibility/HigherMoments/VarianceBlend.lean`.

## 0. The root issue in one paragraph

A cohort's own variance estimate `σ̂ⱼ²` has relative noise at least `2/(Tⱼ − 1)` whatever its volume
(Finding 51: `Aⱼ = 2/(Tⱼ − 1)` for any volumes). With `T` years it has `T − 1` degrees of freedom, and more
claims per year do not add any. So a blend that looks at `σ̂ⱼ²` alone cannot let volume buy precision. That
is the owner's intuition (i), and it fails for `σ̂ⱼ²` alone. The volume's information about `σⱼ²` is in the
*mean*. `X̄ⱼ` has noise `σ²/wⱼ•`, which falls with volume, and cohorts with higher means have higher variances
(same severity, more claims). So the variance must be blended **jointly with the mean**: a two-dimensional
credibility of `(μⱼ, σⱼ²)` from `(X̄ⱼ, σ̂ⱼ²)`. This is B&G ch. 7 (`CoreVector`), with the noise matrix
from the moment layer. It gives intuition (ii) as an output, not a rule: as far as variances track means,
the variance's credibility tracks `Zⱼ`. It needs no floors (iii). The own-data `Wⱼ` failed for a second,
separate reason: it uses the cohort's own noise. Bühlmann's noise term is the collective expectation
`E Var(·|Θ)` (B&G (4.23); Gisler & Reinhard 1993, eq. (41.1), average the robust noise over risks
in the same way). `VcKappa` already fixed that.

## 1. Moments (compound-Poisson profile, any volumes)

Cohort `j`, years `t`, volumes `wₜ`, `W = Σwₜ`, `aₜ = wₜ/W`. Given the cohort's parameters, cells are
independent over years with cumulants per unit of volume `μ, σ², κ₃, κ₄` scaled as for an average over
`wₜ` units: `Var = σ²/w`, `κ₃/w²`, `κ₄/w³` (compound Poisson: `κₙ = λ E Yⁿ`). (The prompt's "fourth
cumulant ∝ 1/w²" is the cumulant of `√w·X`'s square scale; for the cell mean it is `1/w³`, as in `VcKappa`.)
Statistics: `X̄ = Σ aₜXₜ` and `σ̂² = Σ wₜrₜ²/(T − 1)`. Noise given the parameters:

| | |
|---|---|
| `Var X̄` | `σ²/W` |
| `Cov(X̄, σ̂²)` | `κ₃/W`, **any volumes** |
| `Var σ̂²` | `2σ⁴/(T − 1) + C κ₄`, `C = Σₜ (1 − aₜ)²/wₜ /(T − 1)² ≥ 1/W` |

* `Cov`: `Cumulants.covariance_resVar_mean` with `cₜ = wₜ/(T − 1)`, `kₛ = κ₃/wₛ²` gives
  `Σₛ aₛkₛ Σₜ cₜ(δₜₛ − aₛ)² = Σₛ κ₃/(W(T − 1))·[(1 − aₛ)² + aₛ(1 − aₛ)] = κ₃/W`.
* `C ≥ 1/W`: Cauchy–Schwarz, `Σ(1 − aₜ)²/wₜ ≥ (Σ(1 − aₜ))²/Σwₜ = (T − 1)²/W`. Equality holds iff
  `(1 − aₜ)/wₜ` is constant, i.e. with equal volumes. Unequal volumes make `σ̂²` noisier than its total
  volume suggests.
* Checked by Monte Carlo (gamma severity, volumes 0.5, 2, 1, 4, 1.5M draws, 3 seeds): Cov 6.01 vs 6.00,
  Var 152–153 vs 152.6.

## 2. One notion of informativeness: frequency-only heterogeneity

Cohorts differ only in claim rate `λⱼ`, with a common severity law (moments `m₁, m₂, m₃, m₄`). Then
`μⱼ = m₁λⱼ`, `σⱼ² = m₂λⱼ`, `κ₄ⱼ = m₄λⱼ`, so `τ² = m₁²Vλ`, `β² = m₂²Vλ`, `σ̄² = m₂Eλ`, `κ̄₄ = m₄Eλ`.
Write `n = Eλ·W` (expected claims), `c² = Vλ/(Eλ)²`, `r₂ = m₂/m₁²`, `r₄ = m₄/m₂²`. Then:

* mean: `Zⱼ = n/(n + r₂/c²)`;
* variance, alone (`VcKappa.zeta_eq`, equal volumes): `ζⱼ = n/(n(1 + A(1 + c⁻²)) + r₄/c²)`.

**Claim A.** `ζⱼ < Zⱼ` for every cohort, any volumes and any `T ≥ 2`, whenever `Vλ > 0`. Proof:
`r₄ ≥ r₂` is Lyapunov's inequality for `Y ≥ 0` (`log E Yᵖ` is convex, so `m₂³ ≤ m₁²m₄`); also `Cⱼ ≥ 1/W` and
`A > 0`. Both credibilities rise with the same `n`, so they rank the cohorts the same way. The variance needs
`r₄/r₂` times as many claims (exponential severity: 3; gamma shape 0.1: 5.4) and is capped by the years
(`ζ < 1/(1 + A(1 + c⁻²))`). This is S89's informal "both driven by the claim count", now with a sign.

## 3. The joint blend

Parameters `θⱼ = (μⱼ, σⱼ²)` with `Λ = [[τ², γ], [γ, β²]]`, `γ = Cov(μⱼ, σⱼ²)`. The statistic is
`Sⱼ = (X̄ⱼ, σ̂ⱼ²)` with `E[Sⱼ|θⱼ] = θⱼ` and averaged noise
`Nⱼ = [[σ̄²/Wⱼ, κ̄₃/Wⱼ], [κ̄₃/Wⱼ, Aⱼ(σ̄⁴ + β²) + Cⱼκ̄₄]]`.
The best linear predictor is `θ̃ⱼ = θ̄ + Λ(Λ + Nⱼ)⁻¹(Sⱼ − θ̄)` (`CoreVector.bestZ_optimal`, with GLS
collective). Consequences:

* **B1 (never worse).** Its MSE for `σⱼ²` is at most the scalar `ζⱼ` blend's. The scalar blend is the joint
  blend with the `X̄ⱼ` coefficient set to 0.
* **B2 (rank one).** In §2's world, `Λ = Vλ·ℓℓᵀ` with `ℓ = (m₁, m₂)`. Then `σ̃ⱼ² − σ̄² = (m₂/m₁)(μ̃ⱼ − μ̄)`,
  with `μ̃ⱼ` the joint blend's first coordinate. The variance moves exactly with the mean's credibility.
  A loss-free cohort gets `σ̃ⱼ² = (m₂/m₁)μ̃ⱼ > 0`, with no rule needed.
* **B3 (large volume).** As `Wⱼ → ∞` with `T` fixed, `MSE(σⱼ²) → β²(1 − ρ²)W∞/(β²(1 − ρ²) + W∞)`, where
  `ρ = γ/(τβ)` and `W∞ = A(σ̄⁴ + β²)`. Volume resolves the share `ρ²` of the variances' spread fully, and the
  rest only as the years allow. Numerically: `τ² = 1, β² = 4, ρ = 0.6, T = 3` gives 2.1388 at `W = 10⁶`
  against the formula's 2.1388.
* Size of the gain (§2's world, exponential severity, `c = 0.3`, `T = 3`; MSE/β², scalar vs joint):
  `n = 10`: 0.95 vs 0.68; `n = 100`: 0.93 vs 0.18; `n = 1000`: 0.92 vs 0.02. The scalar `ζ` never exceeds
  0.076 here.
* With `ρ = 0` (variances unrelated to means) the joint blend is the scalar `ζⱼ` blend plus a `κ̄₃` term.

## 4. Estimation (moment equations, no hand-set parameters)

`τ², σ̄²` as BS. `β², κ̄₄` as S89. New: `γ` from `E[(X̄ⱼ − μ̄)(σ̂ⱼ² − σ̄²)] = γ + κ̄₃/Wⱼ`, which is linear in
`(γ, κ̄₃)` across cohorts, like S89's regression. It is a third-moment equation, so its noise is of sixth
order, not eighth. `κ̄₃ ≥ 0` for positive claims. The joint blend leans on `σ̂ⱼ²` only through the share
`1 − ρ²`, so S89's unstable `κ̄₄` matters less as `ρ` grows. `γ̂` is not stable (S114): median 0.4–0.8 of `γ` in frequency worlds, spurious in S89's worlds (`τ²` small against the volume noise), and 12–246 across fit windows on workers' comp.

**Trimming bounds (Gisler 1980).** Cap the claims at `M` (a policy limit or a chosen cut, Finding 66).
Then, per unit of volume, `κ₃ ≤ Mσ²` and `κ₄ ≤ M²σ²` for the capped cell: `λE(Y∧M)⁴ ≤ M²λE(Y∧M)²`.
These are upper bounds from second moments and a known `M`, which give a conservative `Nⱼ` with no
fourth-moment estimate. Whether that is too conservative (`M²` is large) is open.

## 5. Edge cases (logged, not chased)

* Severity differs across cohorts with equal means (`τ² ≈ 0 < β²`): then `ζⱼ > Zⱼ` is possible, and Claim
  A needs the common severity. The joint blend covers this case (`ρ` small).
* Tail index `α ≤ 4`: `κ₄ = ∞`, the `σ̂ⱼ²` weight is 0, and the joint blend predicts `σⱼ²` from `X̄ⱼ` alone
  (needs `α > 3` for `κ₃`). It degrades gracefully. Practically, cap first (§4).
* `Cov(X̄ⱼ, σ̂ⱼ²) = κ₃/W` biases the plug-in (Finding 35 (c)'s channel). The joint blend models it rather
  than suffering it.

## 6. Relation to what failed

* Own-data `Wⱼ` (S86–S88): uses the cohort's own noise (§0).
* Model `Wⱼ` (S88) and the κ form (S89, S92): the scalar blend with the collective noise. These are correct
  as far as they go, but capped by `T` (Finding 51).
* "κ rel" target and the variance function (S89, S91): impose `ρ = 1` (a fixed variance–mean law), like
  survey GVFs. They fail where `ρ < 1`. The joint blend estimates `ρ` rather than imposing it.

## 7. Next targets

* **Lean: done** (2026-12-03, `Credibility/HigherMoments/VarianceBlend.lean`): (a) `covariance_sigHat_mean`; (b) `coefC_ge`;
  (c) `zeta_lt_bestZ`, `zeta_lt_bestZ_of_severity` with Lyapunov
  (`MeasureTheory.integral_sq_pow_three_le_of_nonneg`, two Cauchy–Schwarz steps, no real powers); (d) B2
  `bestZ_mulVec_rankOne`, B3 `tendsto_mse_var`, `tendsto_mse_var_volume` (known collective). Not formalized:
  the converse of `C = 1/W` (equality only for equal volumes), B1 as its own statement, B3 with a GLS collective.
* **Study: done** (S114, `runs/vc-joint.js`): `jointFit` estimates `γ, κ̄₃` by the linear moment equation. Result: better
  `σⱼ²` where variances follow means (MSE 63–98% of the κ form), no gain in rates, no gain on workers' comp
  (`γ̂` unstable across fit windows), and the linear predictor leaves the positive cone (scalar fallback needed). Open:
  a log or power-`p` form of the joint blend, and a consumer of `σ̃ⱼ²` other than corrBS (Finding 35's channel).
* **Study 2: done** (S115, `runs/vc-varfn.js`): a fitted variance function σⱼ² = φ̂rⱼᵖ̂ as the target of the κ form loses to BS by
  7–48 points where σⱼ² depends on the level (p ≥ 1), even with the true p or the true σⱼ² as input to corrBS; σ̃ⱼ² itself improves.
  The consumer is the dead end (a noise weight cannot use information that is about the level; the best linear weights need only
  E σⱼ²; proved: Finding 69, `VarianceBlend.bsZ_mse_optimal_of_levelNoise`). Open: the information bound ½p²(T − 1)·CV²(X̄ⱼ) (hypothesis) and a log-scale joint blend as the consumer.

## 8. The variance as a signal about the mean (Finding 70, 2026-12-04)

Target of §7's "nonlinear use": does the joint blend beat BS for `μⱼ` when `σⱼ² = φμⱼᵖ`?
* **Gain formula (Lean, `errVar_bestZ_fin_two_zero_eq_bs_sub`).** MSE(joint, μ) = BS − `(γs − τ²k)²/((τ² + s)D)`. Zero iff
  `γ/τ² = κ̄₃/σ̄²`. Across classes `σ²` rises with `μ` at slope `γ/τ²`; within a class `σ̂²` co-moves with `X̄` at slope
  `κ₃/σ²`. Equal slopes: `σ̂²` cannot tell level from noise.
* **Tweedie (EDF, φ known): counterexample.** `ΣwₜXₜ` is sufficient for μ, so `σ̂²` adds nothing for any prior; the
  conjugate prior makes BS exact Bayes (Ohlsson & Johansson 2006). Moments check: `γ = φCov(μ, μᵖ)`, `σ̄² = φEμᵖ`,
  `κ̄₃ = φ²pEμ^(2p−1)`; zero gain iff `Cov(μ, μᵖ)Eμᵖ = p Var μ Eμ^(2p−1)`: identity for `p = 1` (any prior) and for
  `p = 2` with an inverse-gamma prior; for `p = 2` with a gamma prior shape `a` the gap is `−2s⁵a²(a + 1)`, relative order
  CV², so the gain is small. Even then `(X̄, X̄²)` beats `(X̄, σ̂²)` (Rao–Blackwell). The hypothesis of S115 (`½p²(T − 1)CV²`)
  double-counts: in an EDF that information is in X̄.
* **Frequency-only world: the real but small case.** The count, not the total, is sufficient; `γs − τ²k ∝ m₂² − m₁m₃`.
  Gain 0.3–5% of BS's MSE (exp. severity, CV(λ) 0.3–0.6, T 3–5, n 3–100), frequency credibility on counts 11–49%.
* **Counts against totals (Lean, `VarianceBlend.bs_counts_lt_totals`, any volumes).** BS on counts × m₁ has noise `m₁²Eλ/Wⱼ` against
  `m₂Eλ/Wⱼ` for totals: the noise divided by `r₂`; `Z` strictly higher, MSE smaller by a factor in `(1, r₂]` (`shrinkMse_div_lt_le`).
* Scripts: scratch only (gain formula + 2M-class Monte Carlo); numbers in Finding 70. Parked: the log-scale joint blend
  (the EDF argument covers any function of `σ̂²`, so it cannot help there either).
