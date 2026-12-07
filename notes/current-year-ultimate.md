# The current year's ultimate in the Monthly world (PLAN-ultimates U5, Monthly)

2026-12-07. Derivation for the current-year target in `app/monthly-ultimates.js` (`drawCurrentYear`, `yearMoments`, `yearBlup`,
`unconditionalWeights`, `currentYearExact`); tests `app/monthly-current-year.test.js`; study S140 (`studies/runs/current-year-ultimate.js`).
Builds on `notes/ultimates-pricing.md` §3 (a CL ratio is an observation with volume `w·p`, error uncorrelated with the true ratio) and
the Monthly table (`app/monthly.js` header, Lean `Factor.shapeTable`). Moments only, no distribution. Not in scope: seasonal development
patterns, the market factor of Finding 90.

## 0. In words

The data end `k` months into the year (`k = 1..11`). A cohort's current-year loss ratio is the volume-weighted mean of its 12 months:
`k` earned months, known only through their (young) chain-ladder ultimates, and `12 − k` unearned months, not seen at all. Both
predictors below are linear in the observed cells and unbiased under the cohort season, so the Core gives each one's exact MSE
`dᵀKd − 2dᵀℓ + v`, and the gap between them is `(d_U − d*)ᵀK(d_U − d*) ≥ 0` (`Blup.predMse_eq_blup_add`). The only new pieces are the
target's weights and the two terms an earned month adds to `ℓ`.

## 1. Setting

Cells `(j, t)`, cohort `j`, month `t = 0 … T + k − 1` observed, `T = 12Y`; the current year is `t = T + u`, `u = 0 … 11`.
True ratios (the Monthly table, τ² dropped as in the fit; it cancels below):

`cov(X_{it}, X_{js}) = A_{ij} φ^|t−s| + δ_{ts}(C_{ij} + δ_{ij} s²_i / w_{it})`, mean `μ_{j, t mod 12}` (cohort season).

Observation: the chain-ladder ratio `X̂_{jt} = X_{jt} + δ_{jt}` of accident month `t` at maturity `p_{jt}`. Under the additive model with
variance proportional to the pattern (`notes/ultimates-pricing.md` §3; the bridge of `drawMonthlyTriangles`), with the pattern known:

- `δ` is uncorrelated with every true ratio `X` (own month included: the CL error is what the unseen increments add beyond their mean);
- `Var δ_{jt} = s²_j (1 − p)/(w p)`, so `Var X̂_{jt}` has the noise `s²_j/(w p)`: volume `w·p`;
- with an estimated pattern, add the pattern error `Σ_j` (T × T block per cohort, `Ultimates.estimatedData`, first order: not proved).

So `K = cov(X̂, X̂)` is the Monthly table with volume `w·p̂` plus `Σ` (`Monthly.targetMoments` with `tab.extra`), unchanged.

## 2. Target weights

`Y_j = Σᵤ b_{j,u} X_{j,T+u}`, `b_{j,u} = w_{j,T+u} / Σ_{u'} w_{j,T+u'}` (the year's volume shares, `world.wFuture`): the year's loss ratio,
i.e. (earned ultimates + unearned months' losses) / year's volume. Over the cells, the target weight vector has `b_{j,u}` on
the observed cells `t = T + u < T + k` and on the 12 − k future months `t ≥ T + k` (not cells of the data).

Unbiasedness (cohort season, columns = cohort × calendar month): `Xᵀd = x₀(j)`, `x₀(j)` = `b_{j,u}` on column `(j, (T + u) mod 12) = (j, u)`.

## 3. Moments (`yearMoments`)

For the target of cohort `j₀` and an observed cell `p = (i, s)`:

`ℓ_p = Σᵤ b_{j₀,u} A_{i j₀} φ^|s − T − u|` (the factor, every month)
`    + [s = T + u observed] · b_{j₀,u} (C_{i j₀} + δ_{i j₀} s²_{j₀} / w_{j₀,T+u})` (**the extra terms of an earned month**).

The second line is the own-cell covariance: the month's shock (shared with the other cohorts' same month through `C_{i j₀}`) and,
for the cohort's own cell, the **full** process noise `s²/w` of the true ratio, with the month's true volume `w`, not `w·p`: since `δ` is
uncorrelated with `X`, `cov(X̂_{j₀s}, X_{j₀s}) = Var X_{j₀s}`. The undeveloped part `s²(1 − p)/(w p)` is in `K` only, never in `ℓ`.
The pattern error `Σ` is in `K` only as well. (Next-12-month target of `Monthly.targetMoments`: no observed month, `b = 1/12`: only the first line.)

`v = Var Y_{j₀} = Σᵤ Σᵤ' b b' A_{j₀j₀} φ^|u − u'| + Σᵤ b²_{j₀,u} (C_{j₀j₀} + s²_{j₀} / w_{j₀,T+u})`: the same whether a month is earned or not
(the target is the true ratio).

## 4. The two predictors

**BLUP (conditional).** `d* = K⁻¹(ℓ + Xg)`, `XᵀK⁻¹X g = x₀ − XᵀK⁻¹ℓ` (`Blup.blup`), `yearBlup`; uses every observed cell of every cohort and
φ: the factor seen in the earned months moves the unearned ones (`φ^h`), the other cohorts' months inform through `A` and `C`, and the
young CL ratios are shrunk by their volume `w·p̂`.

**Unconditional (restricted).** `d_U`: weight `b_{j₀,u}` on the earned cell `(j₀, T + u)`, and for an unearned month `u`, `b_{j₀,u}/n_u` on each
of the `n_u` earlier months of the same calendar month (`t < T`, `t ≡ u mod 12`; `n_u = Y`): the season mean from the earlier years,
"unconditional expected loss cost × the month's volume". Fixed weights, no table and no φ. Unbiased: column `(j₀, u)` gets `b_{j₀,u}`
(earned: its own cell; unearned: `n_u · b/n_u`), other cohorts 0. τ² cancels in both predictors (cohort-`j₀` weights sum to 1).

**Exact MSE.** `MSE(d) = dᵀKd − 2dᵀℓ + v` (`Blup.predMse`, `Monthly.predMse`) for either. For `d_U`:
`Y − d_Uᵀ X̂ = −Σ_{u<k} b_u δ_{T+u} + Σ_{u≥k} b_u (X_{T+u} − m̂_u)`: the earned months' CL errors (undeveloped noise and pattern error,
which correlates with the earlier years' `δ` through `Σ`) plus the unearned months' deviation from the season mean (the whole factor
variance of those months, because `d_U` ignores where the factor is now). **Gap** `MSE(d_U) − MSE(d*) = (d_U − d*)ᵀK(d_U − d*)`
(`Blup.predMse_eq_blup_add`): exact under the true tables, ≥ 0 in every world.

`currentYearExact` evaluates both under the true tables twice: on fully developed data (the floor) and on CL ratios with the pattern
known (volume `w·P`, Σ = 0). The test checks these against simulation (500 draws within 12%; 4000 draws: 1.01, 1.00, 1.02).

## 5. What the study shows (S140; numbers in `studies/runs/current-year-ultimate.out.txt`)

Default Monthly world (J = 4, Y = 2, φ = 0.6), k = 1, 4, 8, 11, pattern θ = 3, 6, 12 months, 200 draws.

- **Exact (true tables):** conditioning gains little on fully developed data (BLUP below the unconditional by 2% at k = 1, 5% at
  k = 4, 11–12% at k = 8–11) and more on CL data with the pattern known (2–8% at k = 1 to 18–43% at k = 11, growing as the pattern slows):
  most of the gain is shrinking the young earned months, not the factor.
- **Fitted:** with φ̂ by profiling (two years), the BLUP **loses** to the unconditional predictor at k ≤ 4 (estimated treatment +14…+44%,
  as exact +21…+91%), about ties at k = 8–11 (estimated −4…+6%, within its s.e.). The cost is φ̂: with φ given (A, C, s² still fitted) the
  estimated BLUP is within −3…+3% of the unconditional at k ≤ 4 and beats it by 5–13% at k = 8–11. φ̂ from 25 months ranges widely
  (quartiles 0.31 / 0.64 / 0.96 at k = 1 on fully developed data, 100 draws; true 0.6).
- Estimated (volume `w·p̂`, Σ) beats as exact in every row, as in the next-12-month stream.

Reading for practice: with two years of monthly data, price the unearned months at the earlier years' season mean and use the
earned months' CL ultimates; condition (BLUP) only when φ is pinned by something else (an external index, a longer history), or late
in the year. Not a statement for every world: the exact gap is ≥ 0 always; the ranking with a fitted φ̂ is this world's.

## 5b. S141: φ from the index, the middle predictor, Y = 3 (numbers in `studies/runs/current-year-index-middle-Y{2,3}.out.txt`)

Same grid with a 5-year external index (noise γ, ending with the last full data year). `estimatedIndex`: the estimated BLUP with φ̂ from
the index. `middle` (`middleWeights`): unearned months at the plain season mean; earned months by the BLUP over the cells of the earned
calendar months under the working covariance `B + δ s²/(w p̂) + Σ̂` (`B = Â + Ĉ`, months uncorrelated): shrinks each young earned ratio
towards its season mean by volume, borrows the same month of the other cohorts, ignores where the factor is. Unbiased for any working
covariance (`Xᵀd = x₀`); exact MSE = `M.predMse` under the true tables; ≥ BLUP, = unconditional on fully developed data.

- **Exact (known pattern, Y = 2):** the middle predictor takes about 33% / 57% / 85–90% of the BLUP's gain at k = 1 / 4 / 11.
- **Y = 2 fitted (gap to unconditional):** profile BLUP loses 11–37% at k ≤ 4, ties at k = 8, wins 2–8% at k = 11; index BLUP ties at
  k ≤ 4 and wins 4–11% at k = 8–11; middle never loses beyond noise, +0…+14%.
- **Y = 3:** profile loses 11–14% only at k = 1, ties k = 4–8, wins late; index wins from k = 4 (5–13%); middle +0…+18%, most late with a slow pattern.
- The middle predictor's MSE barely changes when its tables are fitted at the true φ: it does not depend on φ̂.
- Individual gaps have paired s.e. of 1–4% of the MSE: the pattern across rows is the result.

Practice: index or three years of data → BLUP; otherwise the middle predictor rather than the plain unconditional. This world only
(J = 4, φ = 0.6, index noise γ).

## 6. Open

- Index quality: a shorter or noisier index, φ near 1; whether φ̂ from the index plus Y = 3 beats either alone.
- A middle predictor that also uses the factor through a φ-free shrinkage of the unearned months (the BLUP's remaining gain at k ≥ 8).
- The MINQUE offset with `Σ` and the first-order `Σ` remain not proved (as in the next-12-month stream).
