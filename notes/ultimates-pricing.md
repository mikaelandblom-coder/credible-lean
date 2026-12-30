# Estimated ultimates as pricing data (PLAN-ultimates U5)

2026-12-07. Derivation for U5; literature in `studies/literature.md` §10bb; Finding 89. Builds on
`notes/ultimate-se.md` (the ultimate's error, Finding 88). Moments only, no distribution. The
numbers in §6 are closed-form evaluations of the formulas below, not a simulation study.

## 0. The answer in words

A pricing step that weights accident years' ultimates is a linear predictor from the triangle's
cells, so the Core (`Credibility/Core/Blup.lean`) already covers it: the right second moments of the
ultimates are those of the cells pushed through the estimator, `G K_D Gᵀ`, not "true loss
ratios + an independent SE²". Under the additive model with variance proportional to the pattern:

1. **Chain ladder needs no new theory.** A CL loss ratio at maturity `p` is a credibility
   observation of the year's level with **volume `w·p`**. Its error is uncorrelated with the
   level and with the true ultimate, so "noise `s²/w` plus SE²" is exact and equals `s²/(w p)`.
   Reducing the year's cells to its CL ultimate loses nothing.
2. **BF and Benktander ultimates carry the same information as CL, recoded.** With an external
   prior `ρ`, `BF = p·CL + (1 − p)ρ`, a CL value already pulled towards the prior. Feeding it with
   its SE as if it were an independent observation shrinks twice: the data get weight about
   `Z·p`, not `Z`. With the Cape Cod prior from the same triangle, BF is an
   invertible recode of the CL vector that keeps the mean. So the "data used twice" problem is
   harmless when the pricing step gets the right covariance, and nearly harmless here even with
   the naive diagonal one.
3. **Treating ultimates as exact is the costly mistake.** Giving young years their full volume
   overstates credibility. In the cases of §6, the price is up to about twice the best MSE on
   paid data.

## 1. Setting

Accident years `s = 1..J` of one portfolio, volume `w_s`, triangle cells `X_{s,k}` (increments,
ages `k ≤ a_s`). Additive model with a random level (`notes/ultimate-se.md` §1):
`E[X_{s,k} | U] = U_s y_k`, `Var[X_{s,k} | U] = w_s s_k²`, cells conditionally uncorrelated. The
levels `U_s/w_s = Θ + δ_s` hold the portfolio's own level `Θ` (what pricing estimates; a
cohort in the thesis's sense, mean `β`, `Var Θ = τ²`) and year effects `δ_s` (any covariance,
e.g. the thesis's correlated `K`). Pricing target `Y` = next year's expected loss ratio or `Θ`;
`ℓ_D = Cov(D, Y)`. On year `s`'s cells `ℓ_D` is `Cov(U_s, Y)·y`, which is proportional to `y`.

A pricing step on ultimates uses data `x = G D` (`D` the cells, `G` the estimator, linear for a
known pattern, first order otherwise) and a predictor `cᵀx = (Gᵀc)ᵀD`.

## 2. What the Core already says (no new theorem)

- **The two-step is a predictor from aggregated data.** `Core.predMse_mulVec`,
  `predMse_blup_le_aggregate` and `predMse_aggregate_eq_blup_add` (blueprint
  `thm:Blup_aggregate`), with `A = Gᵀ`: every unbiased predictor from the ultimates has the
  error of the weights `Gᵀc` on the cells. It loses exactly `(Gᵀc − d*)ᵀK_D(Gᵀc − d*)` against
  the BLUP from the cells. The moments it must use are `K_x = G K_D Gᵀ`, `ℓ_x = G ℓ_D` and
  `X_x = G X_D`. These contain every cross term, including `Cov(level, error)`.
- **A recode changes nothing.** `Core.blup_congr` / `predMse_congr`: an invertible linear map of
  the data with the moments mapped along gives the same predictor and the same error.
- **Wrong moments cost at most a computable amount.** `Core.predMse_sub_blup_le_of_misspec`
  bounds the loss of weights fitted under `(K', ℓ')`, e.g. "level + independent SE²", when the
  truth is `(K_x, ℓ_x)`.

So the content of U5 is in the moments: which `G`, and what `G K_D Gᵀ` looks like.

## 3. Known pattern: the year reduces to its CL ultimate

**Claim (lossless reduction).** If `s_k² = s²·y_k` (variance proportional to the pattern, the
model S136 fits), then the BLUP of `Y` from all cells puts equal weight on the cells of each
year, so it depends on the triangle only through `x_s = Σ_{k≤a_s} X_{s,k}`.

*Why.* Let `A` sum each year's cells (`Aᵀ D = x`), and let `B` be "proportional to `y` within
each year" (column `t` is `y_k` on year `t`'s cells and `0` elsewhere). Then:

- `Cov(X_{s,k}, x_t) = y_k (p_t Cov(U_s, U_t) + [s = t] w_s s² )`, so `K_D A = B M`;
- `ℓ_D = B l`;
- `X_D = B N` (mean `w_s y_k β`);
- `AᵀB = diag(p)` is invertible.

Lift the aggregated BLUP `c*` to `A c*`. Its first-order condition on `x` reads
`AᵀB(Mc* − l − Nγ) = 0`. This gives `Mc* − l = Nγ`, hence `K_D(Ac*) − ℓ_D = X_D γ`: the
first-order condition on the cells. Unbiasedness also carries over, since `X_Dᵀ A c* = X_xᵀ c*`.
By `Core.eq_blup_of_normal`, `A c* = d*`. A general Core lemma ("if `KA`, `ℓ` and `X` lie in
`range B` and `AᵀB` is invertible, the aggregated BLUP lifts to the BLUP") is **Lean target
T5**. Without proportional variance, `K_D A` leaves `range B`, and the cells' shape inside a
year carries information. The reduction then has a price: `(Ac* − d*)ᵀK_D(Ac* − d*)`.

**CL loss ratio = observation with volume `w p`.** Write `L̂_s = x_s/(p_s w_s)`. Then
`L̂_s = U_s/w_s + ε_s/(p_s w_s)` with `Var ε_s = w_s s² p_s`, so the noise variance is
`s²/(w_s p_s)`. The noise is uncorrelated with every level, hence with `Θ`, the `δ`'s and the
level part of `Y`. In the thesis's terms the year is a cell with volume `w_s p_s`.

**The CL error against the true ultimate.** Let `T = x + V`, `V = (1 − p)U + η`,
`σ² = Var ε`, `σ_V² = Var η`, and `e_CL = x/p − T = ((1 − p)/p)ε − η`. Then
`Cov(e_CL, U) = 0` and `Cov(e_CL, T) = ((1 − p)/p)σ² − σ_V²`. Under proportional variance
`σ_V² = ((1 − p)/p)σ²`, so this is `0`. Hence the "add SE² to the process noise" rule is exact
for CL:

`s²/w + SE²_CL = s²/w + s²(1 − p)/(w p) = s²/(w p)`.

Here `SE²_CL = ((1 − p)²/p + (1 − p)) s²/w`, process part, from `notes/ultimate-se.md` §2.
**Lean target T6** (moment layer, a `ring` corollary next to `Benktander.errVar_noise_add`):
`Cov(e_CL, U) = 0`, `Cov(e_CL, T) = ((1 − p)/p)σ² − σ_V²`, `Cov(e_BF, U) = −(1 − p)τ²`.

## 4. BF and Benktander are recodes of CL

- **External prior `ρ`** (e.g. the collective mean `m`):
  `L̂_BF = x/w + (1 − p)ρ = p·L̂_CL + (1 − p)ρ`. It is affine in `L̂_CL`, but its mean is
  `pβ + (1 − p)ρ`, and its error `−(1 − p)(U/w − ρ) − η/w` is correlated with the level
  (`Cov = −(1 − p)Var(U/w)`). The right use: subtract the offset and divide by `p`, which gives
  back CL with volume `w p`.

  The naive use treats `L̂_BF` as an unbiased observation with variance
  `s²/w + MSE_BF`, where `MSE_BF = s²(1 − p)/w + (1 − p)²τ²`. This pulls towards the prior
  twice. The pricing estimate becomes `m + Z_naive Σ_s v_s p_s (L̂_CL,s − m)/Σ v`, so the
  weight on the data is `Z_naive · (Σ v p/Σ v)`. (An earlier line here
  said NCCI's plan has the same factor `Z·D`. Wrong: Su, Stein & Robertson's `D` is the primary share of expected
  losses, not a reported share; corrected 2026-12-30, `studies/literature.md` §10fi.)
- **Cape Cod prior** `ρ̂ = Σ x_s/Σ p_s w_s` (as in `Development.estimate`): `ρ̂ = πᵀL̂_CL` with
  `π_s = p_s w_s/Σ pw`. So `L̂_BF = M L̂_CL` with `M = diag(p) + (1 − p)πᵀ`.
  - `det M = Π p_s · (1 + Σ_s π_s (1 − p_s)/p_s) > 0` (matrix determinant lemma), and
    `M 1 = 1` (the mean is kept).
  - `blup_congr` with `A = Mᵀ`: the BLUP from the BF loss ratios with
    `K = M K_CL Mᵀ, ℓ = M ℓ_CL` is the BLUP from the CL loss ratios. Using the data twice costs
    nothing when `K` is right.
  - Also: the volume-weighted mean of the BF loss ratios is exactly `ρ̂`, since
    `Σ w L̂_BF = Σ x + ρ̂ Σ(1 − p)w = ρ̂ Σ w`.
- **Benktander** (`Z = p`): `L̂_Bk = (1 − (1 − p)²) L̂_CL + (1 − p)² ρ`, the same as BF with `p`
  replaced by `1 − (1 − p)²`.
- **The current year** (U2): earned months developed + unexpired months × `ρ̂`. The unexpired
  part is a copy of the other years' rate, so the year enters with volume
  (earned volume) × `p`, and the unexpired part adds nothing.

## 5. Estimated pattern (first order, not proved)

With `f̂_k = Σ_s C_{s,k+1}/Σ_s C_{s,k}`, the numerator of `f̂_k − f_k` is
`Σ_s (C_{s,k+1} − f_k C_{s,k})`. Its level part `U_s(Y_{k+1} − f_k Y_k)` vanishes, so it is
noise only. To first order the CL errors therefore stay uncorrelated with every level, but the
shared `p̂` correlates them across years (S136's covariance, Finding 88). Then

`K_x = K_level + Cov(ξ)`, where `ξ = L̂ − U/w`.

`Cov(ξ)` is the delta-method covariance of `notes/ultimate-se.md` §3 with the target `U_t`
instead of `T_t`: `c_t = Cov(D, U_t) = ν²w_t² y` on year `t`'s cells, and `Var U_t` in place of
`Var T_t`. This is the matrix the app should hand to a pricing world (§7). For BF and Benktander
with `ρ̂`, `ρ̂` carries levels, so their `ξ` is not level-free: use the CL vector, or `G K_D Gᵀ`
in full.

## 6. Illustration (closed form; one portfolio, `w_s = 1`, no year effects, known pattern, collective mean `m` known)

`κ = s²/τ²` is the Bühlmann–Straub constant. "Z" is the exact credibility `Σwp/(Σwp + κ)`.
The last three columns are each naive treatment's MSE divided by the best MSE:

- **as exact**: CL ultimates treated as true loss ratios, volume `w`;
- **BF, external prior**: prior `m`, variance `s²/w + MSE_BF`, mean `β`;
- **BF, Cape Cod**: diagonal `s²/w + MSE_BF` with the parameter error `(1 − p)²s²/Σwp`.

Patterns (oldest year first): 10 years incurred
`p = 1, .99, .97, .95, .92, .87, .8, .7, .55, .3`; 10 years paid
`1, .95, .88, .8, .7, .58, .45, .32, .2, .08`; 3 years incurred `.85, .7, .45`; 3 years paid
`.5, .3, .1`. Script: the formulas above (not kept in the repo).

| pattern | Σp | κ | Z (volume w·p) | as exact | BF, external prior | BF, Cape Cod |
|---|---|---|---|---|---|---|
| 10 years incurred | 8.05 | 1 | 0.89 | 1.13 | 1.19 | 1.01 |
| 10 years incurred | 8.05 | 3 | 0.73 | 1.12 | 1.07 | 1.01 |
| 10 years incurred | 8.05 | 10 | 0.45 | 1.09 | 1.02 | 1.01 |
| 10 years paid | 5.96 | 1 | 0.86 | 1.81 | 1.54 | 1.02 |
| 10 years paid | 5.96 | 3 | 0.67 | 1.77 | 1.17 | 1.02 |
| 10 years paid | 5.96 | 10 | 0.37 | 1.61 | 1.04 | 1.02 |
| 3 years incurred | 2.00 | 1 | 0.67 | 1.09 | 1.18 | 1.01 |
| 3 years incurred | 2.00 | 3 | 0.40 | 1.09 | 1.05 | 1.01 |
| 3 years incurred | 2.00 | 10 | 0.17 | 1.05 | 1.01 | 1.00 |
| 3 years paid | 0.90 | 1 | 0.47 | 1.94 | 1.32 | 1.04 |
| 3 years paid | 0.90 | 3 | 0.23 | 1.99 | 1.08 | 1.04 |
| 3 years paid | 0.90 | 10 | 0.08 | 1.63 | 1.02 | 1.02 |

**Simulation (S137, `studies/runs/ultimates-pricing.js`).** With true parameters the Monte Carlo reproduces the "as exact" and "BF, external prior" columns to
0.01 (R = 20 portfolios, 2000 draws); my reading of the Cape Cod column gives 1.00–1.03 against the 1.00–1.04 above (3 years paid, κ = 1: 1.02 against 1.04; the
script of this table was not kept, so the difference is not resolved). Estimating the pattern (pooled, anchored at the known tail) is harmless; estimating κ is not:
at ten years CL `w·p` is 1.03–1.30 of the oracle MSE, at three years 1.4–2.1 (τ̂² = 0 in 25–77% of draws), and the order of the table survives only at ten years
and κ ≤ 3. On CAS paid data (cuts of 6–9 accident years, price the next year) BF is 17–21% worse than `w·p`, but "as exact" is 1–2% *better*. §7's open
point (a factor common to accident years) is the likely reason: with AR(1) year effects (φ = 0.9) "as exact" beats `w·p` in 7 of 9 closed-form cases.

Read: ignoring development error costs most on paid data and short experience periods, at every
`κ`. The BF double shrink costs most when credibility is high (small `κ`). The naive Cape Cod BF
is within 4%: its overcounting of the old years and its inflated SE nearly cancel. That is an
observation in these cases, not a general statement.

## 7. What is not covered, and next steps

- **A factor common to accident years** (CAS paid: the realized correlation of neighbouring
  years' errors is about twice the model's, Finding 88). If it is a calendar or trend effect, it
  also moves next year's loss, so `Cov(error, Y) ≠ 0`. Then even the CL error is not
  "level-free" for pricing. The Core handles it once the covariance is modelled (it is `ℓ_x`);
  this repo has no model of it (Braun 2004; Bühlmann & Moriconi 2015's diagonal effects, §10bb).
- **A pattern pooled over cohorts** (Finding 91, S143). In a pricing step across cohorts (regions) whose CL ratios use one
  pattern fitted on all of them, the pattern error is, to first order, a factor common to the cohorts: loadings their
  levels `m_j`, `Γ_{ts} = v_{min(t,s)}` with `v_t = Σ_{k≥a_t}(S_k/M_k²)(1/Y_k − 1/Y_{k+1})` (zero for developed years, largest
  for the newest), uncorrelated with the CL ratios' own noise under proportional variance. A shock fit reads part of it as
  `Ĉ > 0` (`Factor.crossHat_factor_unbiased`); with equal levels and volume profiles it is `c·11ᵀ` on the cohort means and
  leaves the BLUP unchanged but adds `c` to every cohort's MSE. Per-cohort patterns have no cross term *when the cells are independent across cohorts*
  (with a market shock the per-cohort factor errors are correlated too: Merz & Wüthrich 2007, their `ρ_l^{(n,m)}`).
  **Known mechanism, new use.** Merz & Wüthrich (2007, eq. 3.8/4.32) already give the cross-accident-year covariance of CL estimation errors through the shared `f̂`:
  relative `Π(1 + σ_l²/(f_l²S_l)) − 1` over the factors both years lack, which is Finding 91's `Γ_{ts} = v_{min(t,s)}` at first order (Finding 91, cross-check). What Finding 91 adds is the
  use: a *pricing* fit's `Ĉ`/`ρ̂` reads it as correlation (`Factor.crossHat_factor_unbiased`), it leaves the BLUP unchanged under equal loadings and weights but adds `c` to the MSE,
  and the in-sample and independent-pattern exact versions. Their MSEP is of a reserve (one-year-free, total view), not of a credibility fit.
  **Exact** (Finding 91 (iv), `PatternMoments.lean`) when the pattern is fitted on data outside the pricing cells: `Cov(Uρ) = Cov U ∘ R + (EU)(EU)ᵀ ∘ Γ`,
  `R = E[ρρᵀ]`; in the credibility moments the loadings are the prior means (equal under one collective mean), so the weights stay those of the
  known-pattern model when the period weights agree across cohorts and the pattern is unbiased for `1/p`.
- **Lean:** T5 (the lifting lemma, Core level, `Blup.lean`) and T6 (the CL/BF error covariances,
  moment layer, `BenktanderMoments.lean`). Both are for a chat in the lean environment.
- **App** (PLAN-ultimates U5, app step): in the Regions / Monthly worlds, a switch "cohorts'
  ultimates are estimated" that feeds CL loss ratios with volume `w·p̂` plus the pattern-error
  covariance of §5. Show the naive "as exact" next to it.
- **Study (done, S137):** the table of §6 by simulation with estimated pattern, `κ̂`, the Development world's level shock and a CAS hold-out. The order of §6 holds
  with known parameters only; fitted, at short histories, or with persistent year effects it does not (see the end of §6). **Next, T7:** a fitted year-persistence
  `φ̂` in the pricing `K` (`studies/PLAN-ultimates.md` U5): **done, S138** (wins only in a corner of the simulated worlds; on CAS its gain is a common market movement, φ̂ at the ceiling).
