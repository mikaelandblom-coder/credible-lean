# A standard error for every ultimate (PLAN-ultimates U4)

2026-12-07. Derivation behind study S136 (`studies/runs/ultimate-se.js`); literature in
`studies/literature.md` §10ba. Moments only, no distribution. Display done 2026-12-07 (`app/development.js`: `ultimateSE`, `ultimateSESlice`, `yearSE`; `app/ui-development.js`: `dvSE`).

## 1. Two models of a triangle

Accident period `s` (month or year), development age `k`, volume `w_s`, increments `X_{s,k}`,
latest age seen `a_s = S − 1 − s`, `x_s = C_{s,a_s}` the latest cumulative, `p_s` the share reached
(fitted CL pattern), target `T_s = C_{s,S−1}` (the cumulative at the last age; on CAS the lag-10 value).

- **Mack (1993), for chain ladder.** `E[C_{s,k+1} | C_{s,k}] = f_k C_{s,k}`,
  `Var[C_{s,k+1} | C_{s,k}] = σ_k² C_{s,k}`, years independent. Estimates `f̂_k` (volume-weighted),
  `σ̂_k² = Σ_s C_{s,k}(C_{s,k+1}/C_{s,k} − f̂_k)² / (n_k − 1)`, tail rule for `n_k = 1`. Then
  `MSE(Ĉ_s) = Ĉ_s² Σ_{k ≥ a_s} (σ̂_k²/f̂_k²)(1/Ĉ_{s,k} + 1/Σ_j C_{j,k})` (process + parameter) and,
  for years `s ≠ t`, over the factors both still need, `k ≥ max(a_s, a_t)`:
  `Cov(e_s, e_t) = Ĉ_s Ĉ_t Σ_{k ≥ max(a_s,a_t)} (σ̂_k²/f̂_k²) / Σ_j C_{j,k}` (Mack's total-reserve
  formula, read as a covariance: only parameter error is shared).
- **Additive model with a random level (Mack 2008's BF model, plus the level).**
  `E[X_{s,k} | U_s] = U_s y_k`, `Var[X_{s,k} | U_s] = w_s s_k²`, `E U_s = ρ w_s`,
  `Var U_s = ν² w_s²`, all years and cells otherwise uncorrelated. This is the cell model behind
  `Benktander.lean` (`R = pU + ε`) with the future part `V = (1 − p)U + η` added to the target.

## 2. Process and prior error of the whole Benktander family, exactly

In the additive model with known `p` and `ρ` (no parameter error), write `σ² = Var ε = w Σ_{k≤a} s_k²`
(seen noise), `σ_V² = Var η = w Σ_{k>a} s_k²` (unseen noise), `τ² = ν² w²`. For the blend
`Z·x/p + (1 − Z)(x + (1 − p)ρw)` the error against `T = x + V` is

  `e_Z = −(1 − Z)(1 − p)(U − ρw) + Z·(1 − p)/p·ε − η`,

so

  `MSE(Z) = (1 − Z)²(1 − p)² τ²  +  Z² ((1 − p)/p)² σ²  +  σ_V²`.

Read: BF (`Z = 0`) pays the prior error `(1 − p)²τ²` (the level of the year it does not look at);
CL (`Z = 1`) pays the seen noise blown up by `(1 − p)/p`; both pay the unseen noise; Benktander
(`Z = p`) pays `(1 − p)⁴τ² + p(1 − p)²·σ²/p + σ_V²`. In `Benktander.moments p r c v` this is
`r = p²τ² + σ²`, `c = p(1 − p)τ²`, `v = (1 − p)²τ² + σ_V²` (note `c` has no `−σ²`: here the noise adds
to the ultimate, unlike `bestZ_noise`, where `U` is fixed and `V = U − R`). **Lean target T4**
(done: `Benktander.errVar_noise_add`, and `errVar_noise_add_benktander` for `Z = p`):
`(moments p (p²τ² + σ²) (p(1−p)τ²) ((1−p)²τ² + σV²)).errVar z = (1−z)²(1−p)²τ² + z²(1−p)²σ²/p² + σV²`.

## 3. Parameter error and the correlation between years: one delta method

Every estimator of `Development.estimate` (CL, BF with the Cape Cod `ρ̂`, Benktander) is a smooth
function `g_s(D)` of the observed increments `D`. To first order (Finding 81 used the same step for
`V̂(Ẑ)`; Röhr 2016 shows that error propagation reproduces Mack and Merz–Wüthrich for CL):

  `Cov(e_s, e_t) = g_sᵀ Σ g_t − g_sᵀ c_t − g_tᵀ c_s + [s = t] Var T_s`,

with `Σ = Cov(D)` (block-diagonal by year: `ν² w² y_k y_j + [k = j] w s_k²`), `c_t = Cov(D, T_t)`
(nonzero on year `t`'s own cells: `ν² w_t² y_k + w_t s_k²`), `Var T_t = ν² w_t² + w_t Σ_k s_k²`, and
`g = ∇g_s` by finite differences at the observed triangle. For a linear `g` this is exact: it is the
covariance of a linear combination (moment layer, `lem:cov_affine`). The year's own seen cells enter
twice (in `g` and in `c`) and cancel to the conditional process variance, as in Mack. Process, prior
and parameter error and the correlation between years come from the one formula; the
correlation between years is parameter error only (shared `p̂`, shared `ρ̂`).

Parameters, from the triangle alone (no hand-set number):
- `y_k` the CL pattern increments, `ρ̂` the Cape Cod rate (as in `estimate`).
- `s_k² = σ² |y_k|` (one scale; the GVF form of Finding 87, our choice:
  Mack (2008) keeps `s_k²` free per development year and rejects proportionality to the pattern; corrected 2026-12-30). `σ̂²` from the residuals `X_{s,k} − Û_s y_k` around each year's own CL level
  `Û_s = x_s/p_s`, weighted `1/(w_s|y_k|)`, leverage-corrected (`Σ(1 − |y_k|/p_s)`: CL is the GLS
  level when the variance is proportional to `y`). A per-column `s_k²` (Mack's tail rule) was tried
  first and failed in the tail, like Mack's own `σ_k²` (S136).
- `ν̂²` the weighted moment estimator of the between-year variance of the CL loss ratios
  `L_s = Û_s/w_s` (weights `w_s p_s`, the sampling part `Σ_{k≤a} s_k²/(w_s p_s²)` subtracted,
  exact degrees-of-freedom term for the weighted mean), clipped at 0: the Bühlmann–Straub step.

## 4. What the calibration says (S136; numbers in `studies/LOG.md`)

- Simulated world, one cover (or cover × layer): the delta SE is calibrated for CL, BF and
  Benktander at every age and for accident years (±1 SE 64–69%, ±2 SE 93–95%), and the model's
  correlation between neighbouring periods matches the realized one within about 0.05. Mack is
  calibrated up to age 9 and fails in the tail (σ_k² from one or two pairs); smoothing σ_k²
  log-linearly does not fix it.
- A slice that adds parts with different patterns and independent level shocks (the total of
  three covers): CL-type SEs undercover (±1 SE 41–49%), because the mix of the parts makes
  successive link ratios of a year correlated (Mack's model and the one-level model both assume
  them uncorrelated); BF stays close (60–67%). Fitting each part and adding ultimates and
  covariances restores calibration (66–69% / 94–95%). Finding 88.
- CAS workers' comp, against the lag-10 value: incurred young lags fine (73–74% / 92–94%), mature
  lags too wide; paid too narrow everywhere (54–56% / 82–85%, rms z 1.7–1.9; company totals
  23–39% / 61–65%), and the realized correlation of neighbouring years' errors (0.47–0.61) is about
  twice the model's (0.18–0.32): a common factor across accident years that neither model has.
