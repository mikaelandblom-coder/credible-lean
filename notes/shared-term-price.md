# The price of ignoring a shared term: where else it applies

Exploration, 2026-12-21 (Default environment, no Lean). Question: does the Core identity proved for
Finding 91 (vii) apply elsewhere in the framework? Outcome: Finding 124, study S195
(`studies/runs/shared-term-price.js`), refit S196 (`studies/runs/shared-term-refit.js`, §5), literature `studies/literature.md` §10cj.

## 1. The result, in words

A working covariance `K` misses a term that the cells share through a few columns: the truth is
`K' = K + AGAᵀ`, `A` (cells × columns) of full column rank, `G` any square matrix with `K' ≻ 0`. The
columns can be periods, calendar years, the columns of a crossed table or groups. Then:

- any weights pay the term only through their column totals: `MSE_{K'}(d) = MSE_K(d) + aᵀGa`,
  `a = Aᵀd` (`Core.predMse_add_sandwich`);
- if the design lies in the range of `A` (`X = AB`), keeping the `K`-weights `d*` costs exactly
  `max over Bᵀα = 0 of 2αᵀGa* − αᵀ(G + (AᵀK⁻¹A)⁻¹)α`, `a* = Aᵀd*`, attained at `α = Aᵀ(d* − d'*)`
  (`Core.isGreatest_predMse_sub_blup_add_sandwich`; blueprint `thm:Blup_shared_price`);
- with `G = BG₀Bᵀ` (a term along the design itself) the weights do not move (`Core.blup_add_of_mem_range`).

So the price is a problem in the number of columns, not of cells. It is never negative and it
depends on `d*` only through the column totals `a*` *after the design's constraint*: with one
common mean (`B = 1`) only the contrasts of `a*` matter. If `d*` spreads its weight evenly over the
columns (`Ga*` constant on contrasts, e.g. `G = cI` and `a*` flat), the price is `0`.

## 2. Two extensions (derived here, checked on 329 random worlds in S195 Part A to 10⁻¹¹, proved since: §6)

**(A1) Any design.** If `X` is not in the range of `A`, augment: `A' = [A X]`, `G' = diag(G, 0)`,
`B' = [0; I]`. Then `A'G'A'ᵀ = AGAᵀ`, `X = A'B'`, and the Lean statement applies whenever `[A X]` has
full column rank. The constraint `B'ᵀα' = 0` kills the `X` block, and by the Schur complement the
top-left block of `(A'ᵀK⁻¹A')⁻¹` is `(AᵀPA)⁻¹`, `P = K⁻¹ − K⁻¹X(XᵀK⁻¹X)⁻¹XᵀK⁻¹` (the REML
projection). So

  price `= max over α of 2αᵀGa* − αᵀ(G + (AᵀPA)⁻¹)α`  (unconstrained).

The two forms cover the two ends: `range(X) ⊆ range(A)` (Lean form) and `range(X) ∩ range(A) = 0`
(A1). A mixed design is reduced to one of them by splitting `X` into the part in `range(A)` and a
complement. So "design in the range of `A`" is no real restriction; it only picks the form.

**(A2) A target that loads the term.** If the target also shares the term, `Cov(x, Y) = ℓ + AGg` and
`Var Y = v + gᵀGg` for some column loading `g` (a cell's own column; the factor's forecast at a
future month). Then `K'd* − ℓ' = Xλ + AG(a* − g)`, and the same proof gives

  price `= max over Bᵀα = 0 of 2αᵀG(a* − g) − αᵀ(G + (AᵀK⁻¹A)⁻¹)α`:

replace the totals `a*` by the gap `a* − g` between the predictor's totals and the target's own
loading. The Lean form is the case `g = 0`. (A1) and (A2) combine (checked).

## 3. The candidates

| Candidate | `A` (columns) | `G` | Design in range? | Target loads it? | Instance |
|---|---|---|---|---|---|
| (a) period shock ignored, cell level (`ShockCells.cellCov`, `Shock`; Finding 23) | cell → period, times the loading `λⱼ` | per-period shock variance (`I` for iid) | `X = 1`: iff all loadings equal (`1 = A(1/λ)`); else A1 | cohort level: no (`g = 0`); a cell in an observed period: yes | **yes** |
| (a') the same at the cohort-mean level (`Shock.K`) | `Aⱼₜ = λaⱼₜ` (J × T) | `cI_T` | `X = 1`: yes when loadings are equal (`Σₜaⱼₜ = 1`) | no | yes, but needs `T ≤ J` and rank `T`; else use the cells |
| (b) demand factor ignored (`Factor.obsCov`, `obsCovL`) | cell → observed month, times `L j t` | `Γ_oo` (observed months) | `1` or a season design: only with equal loadings (season `X = A·S`, `S` month → month of year); else A1 | **yes**: a future month loads the factor, `g = Γ_oo⁻¹Γ_of b λ_{j₀}` | yes, with A2 (needs `Γ_oo ≻ 0`, e.g. AR(1) with `|φ| < 1`) |
| (c) one-way model when levels are crossed (`Crossed.K`) | cell → column | `β²I` | `X = 1 = A1`: yes | row level: no; cell level `μⱼ`: yes, `g = e_col(j)` | **yes** (row target: Lean form; cell target: A2) |
| (d) level common to all (Finding 91 (iii), `Hierarchical.Kφ_one`) | `1` (one column) | `c` | `X = 1`: yes, `B = 1` | no | yes, the range case: `α = 0`, price `0`, MSE `+ c x₀²` (`Core.blup_add_rankOne_one`) |
| (e) group levels ignored (`Hierarchical.KG_eq`, Bridge 4) | cohort → group | `φτ²I` | `X = 1`: yes | cohort level `μⱼ`: yes, `g = e_grp(j)` | yes, with A2 |
| (f) pooled pattern (Finding 91 (vii), `PooledPattern`) | cell → period | `m²Γ` | yes | no (company level) | the original |
| (g) a level dynamic ignored in the ultimates model (`UltimatesPricing.cellCov`, Finding 89) | `loadMat` (cell → accident year, `w y`) | the omitted part `ΔG` of the years' level covariance (AR(1), a market level) | yes: design rows `loadMat·N`, `B = N` | yes when the target is a level (`lL = G·g`): `ℓ` gains `loadMat·ΔG·g`, `g` the target's weights on the years' levels | yes, with A2 when the target is a level; dimension = years |
| per-cohort dynamics (`Factor.KG_eq_add`, `cohortPart`) | cell → (cohort, month) | the per-cohort `Gⱼ` | only if each `Gⱼ` is low rank | yes | formally; no reduction in general |
| Finding 123's year part (per company-year) | `I` | — | — | — | formally yes with `A = I`, but no reduction: not useful |

Where the condition fails:
- **Full column rank** of `A` (not needed by the general form `…_residK`) needs every column to be seen: a period with no cell (or only cells of
  loading `0`), a crossed column or a group with no data. Drop such columns: they do not enter `K'`.
- **A general shock matrix `C`** (Shock with `C` of rank `r`) gives `A` cell → (period, factor), of
  dimension `T·r`; it needs, per period, the observed cohorts' rows of `Λ` (`C = ΛΛᵀ`) to have rank
  `r`. A full-rank `C` on a full grid gives `A = I`: true but no reduction.
- **The Lean form needs `ℓ` unchanged.** Factor (future months), Crossed (cell targets) and
  Hierarchical (cohort targets) need A2. Shock and the pooled pattern with a cohort-level target
  do not.

## 4. What the price means in each

- **(a) Period shock, one common mean.** Dimension `T`; driven by the *contrasts* of the predictor's
  period totals `a*ₜ = Σⱼ d*ⱼₜ`. Flat totals cost nothing; a predictor that leans on a few periods
  (unequal volumes over time, young years down-weighted) pays. **With a mean per period**
  (`X = perMat`, `B = I`), `Bᵀα = 0` forces `α = 0`: the price is `0` for *every* `G`, any
  autocorrelation included; the term then raises the error by `x₀ᵀGx₀`, the target's own exposure,
  which no weighting removes. The catch: with a free mean per period, the target's mean must be a
  combination of observed periods (`x₀` in their span); a future period's mean needs a trend.
- **(b) Factor.** Dimension = observed months. With A2 the price is driven by the gap between the
  predictor's month totals and the factor's own forecast weights `Γ_oo⁻¹Γ_of b λ_{j₀}`: ignoring the
  factor loses exactly what the factor forecast would have added. Unequal loadings need A1 too.
  Today the repo has only the bound `Factor.predMseL_naive_sub_le` (Finding 75, ignoring the loadings,
  not the factor).
- **(c) Crossed.** Dimension = columns. **Balanced table, row target: price `0`** (the one-way
  weights are `z/n_T` on the row plus `(1−z)/N` on every cell, so the column totals are flat).
  Unbalanced: a quadratic in the column imbalance of the weights (S195 Part C: 7 % of the MSE in a
  4 × 3 table with volumes in (0.2, 5)). Cell targets pay `g = e_col` whatever the balance (24 %
  balanced): the one-way model simply does not see the cell's column.
- **(d)** Range case; nothing new.
- **(e)** Dimension = groups; like (c) with cohort targets: the price contains the group's own
  level, which the ungrouped model treats as noise.

## 5. The instance with a practitioner answer: a common accident-year effect on CAS paid (S195 Part B)

Same 83 companies, 746 cells, fitted `ν`, `τ²`, `m` as S181/S194; target the company level; design 1.
- **The effect is there.** A moment estimate from cross-company residual products (unbiased for any
  law under a common accident-year term) gives `ĉ = 6.6 × 10⁻³` (sd 0.08), above `τ² = 5.7 × 10⁻³`;
  stable over subsets (top 20 companies 7.9 × 10⁻³, the rest 6.1 × 10⁻³). The volume-weighted mean
  residual by accident year is +0.08 to +0.12 in 1988–91 and −0.09 to −0.11 in 1993–95: the workers'
  compensation underwriting cycle, so autocorrelated, not iid. It also contains the pooled-pattern
  error (Finding 91), which is far smaller (S193).
- **Ignoring it (iid `G = ĉI`) costs** median 1.3 % of the MSE, up to 20 % (largest companies);
  `a*'Ga*` itself is 17 % (median) to 81 % of the MSE. At sd 0.01 / 0.02 / 0.05 / 0.10 the median price is
  0.004 / 0.04 / 0.5 / 1.8 %.
- **A calendar-year inflation shock** (multiplicative on paid increments; loadings = the share of an
  accident year's paid-to-date that fell in each calendar year; sd assumed, not estimated): median
  0.2 %, max 3.4 % at sd 0.05; 1.0 % / 11 % at sd 0.10. Smaller than the accident-year effect at the
  same sd, because the young years, where the predictor's totals are uneven, load only the latest
  calendar years and the old ones spread over many.
- **The remedy is the range case**: a mean per accident year (or a trend fitted across them) makes
  the weights immune to any common accident-year term, whatever its covariance. The sizes above use
  `ν`, `τ²` fitted without the effect; the refit follows.

### Refitted (S196, `studies/runs/shared-term-refit.js`)

`Var ε = δ + ν/w`, `Cov a = c·AR(1)(φ)`; moments (any law) or Gaussian REML as a quasi-likelihood.
Price of ignoring the effect, share of the MSE, target the company's long-run level `m + θ_k`:

| Fit | `c` (×10⁻³) | `φ` | `ν` | median | max |
|---|---|---|---|---|---|
| moments, iid | 8.2 | 0 | 0.26 | 2.3 % | 23.5 % |
| REML, iid | 8.8 | 0 | 0.23 | 2.7 % | 24.0 % |
| moments, AR(1) | 35 | 0.88 | 0.19 | 10.2 % | 18.4 % |
| REML, AR(1) | 26 | 0.95 | 0.23 | 5.8 % | 9.6 % |
| REML + `δ`, iid | 7.7 | 0 | 0.048 | 0.9 % | 10.8 % |
| REML + `δ`, AR(1) | 71 | 0.98 | 0.048 | 1.8 % | 2.8 % |

- `δ` (a company-year part that does not shrink with volume, Finding 123) fits far better, and with it
  the largest company pays at most 1.6 %. With `δ`, about 40 % of that part turns out to be common
  to all companies.
- **A mean per accident year**: with no effect present it costs median 0.1 % (max 0.7 % with `δ`, 8 %
  without). For the level over the observed years, `θ_k` + the ten years' average effect, it is within
  0.3 % of the best rule that knows the effect, in all six fits. For `m + θ_k` under AR(1) it is 1.5–7 %
  off (median): equal year weights are not the best ones for an autocorrelated effect.
- **Ten years are few**: a normal parametric bootstrap gives `φ̂` anywhere from −0.8 to 0.8 when the
  truth is iid, and near `φ = 1` the variance is confounded with the common level. The cycle shows
  (`φ̂` = 0.88 is above the iid 95 % point); its size does not.
- **Not done**: next year's level (the target loads `a₁₁`), size-dependent noise (S184), another line.

## 6. Lean targets (goals, not proofs)

1. **Any design** (A1): *proved* (2026-12-21), `Core.isGreatest_predMse_sub_blup_add_sandwich_fromCols`
   (`P` is `Core.residK K X`).
2. **A target that loads the term** (A2): *proved*; every price theorem now carries the loading `g`
   (`g = 0`: the target does not load the term). Both follow from
   `Core.isGreatest_predMse_sub_blup_add_sandwich_residK`, which has no rank condition on `A` and any
   design, so it also covers the mixed designs of §2 and columns without cells.
3. **Per-period means make any shared period term harmless**: *proved*, `PooledPattern.blup_add_perMat`
   (any cells, any `K`), `Shock.blup_cellCov_add_perDesign`.
4. **Crossed, balanced, row target**: the one-way BLUP is the crossed BLUP (price 0), from target 1 of
   this list or the Lean form with flat column totals.
5. **Factor ignored**: `Factor`'s exact price via target 2, replacing the bound
   `predMseL_naive_sub_le` where the whole factor (not only its loadings) is dropped.

Lower priority: (e) Hierarchical with groups ignored (target 2 with `A` = group indicator).
