# Goal: when is a fitted credibility rate safe? (chosen by the owner, 2026-12-22)

**Goal in one sentence.** One general theorem, for every model in the repo, that says when a rate built on *wrong or estimated*
second moments is still no worse than the tariff or the portfolio average, and how far its stated error can be off.

Extends Finding 132 (a), which is the equal-weight sum over cohorts, one shared level variance. Part of the spine: E
(`unification.md` §2). Points 1, 2 and 3 are in Lean (`Credibility/Price/SafeFit.lean`, Finding 133), by model (S2 below, Finding 134), and 4 (`SafeFitFitted.lean`, Finding 135). The two hard points are settled for given working moments (S4 below, Findings 136, 137).

**The sentence for an actuary (2 below).** If your `k` is within a factor two of the right one, credibility is never worse than the tariff
and never worse than own experience, for any cohort, any total and any correlations. The same against the volume-weighted average (Finding 134).
Proviso: the *pattern* of the noise (volumes, correlations) and of the levels is right, and `k` is not fitted from the same data; if it is, without the cohort itself, the border is in 4.

## Setting
Data `y`, `Cov y = K ≻ 0`, target `θ` with `Cov(y, θ) = ℓ`, `E y = Xβ`. The rule is the BLUP on working moments `K̂ ≻ 0`, `ℓ̂`, first taken
independent of `y`. Its own-data part is `cᵀy`, `c = P̂ℓ̂` (`P̂` as in Finding 132, for a general `X`; `c = K̂⁻¹ℓ̂` with known mean).
So `Xᵀc = 0` and `cᵀK̂c = cᵀℓ̂`. Reference: the rule without the own-data part.

## What is within reach
1. **Factor two, for every target.** Fixed part known (a tariff), or taken with the true GLS weights: `MSE(fit) − MSE(reference) = cᵀKc − 2cᵀℓ`, exactly.
   If `ℓ̂ = λℓ` and `Var(aᵀy) ≤ (2/λ)·aᵀK̂a` for all `a` with `Xᵀa = 0`, the fit is no worse, for *every* target at once (each cohort,
   each total, any volume weights, any `X`). With `K = (2/λ)(1 + ε)K̂` it loses for every target with `c ≠ 0`: 2 is sharp.
   *Proof:* `cᵀKc ≤ (2/λ)cᵀK̂c = (2/λ)cᵀℓ̂ = 2cᵀℓ`. ∎
   Reading: `τ²` overstated up to twofold and noise not understated is always safe on top of a tariff.
2. **`k` within a factor two, both benchmarks.** `K = L + V`, `L̂ = λL`, `V̂ = νV`; only `r = ν/λ = k̂/k` matters.
   - *Not worse than the tariff* (known fixed part) if `r ≥ 1/2`: 1, since `K ⪯ (2/λ)K̂` follows from `λ ≤ 2ν`.
   - *Not worse than own experience* if `r ≤ 2`: the rule is `y − V̂P̂y`, so its own-experience error is 1 with the *noise* as target.
     The average drops out, so this holds for every cohort also when the average is estimated with `K̂`'s weights.
   Both bounds are sharp over portfolios (one cohort: `z → 0`, `z → 1`). So over all portfolios, `r ∈ [1/2, 2]` is exactly the safe range.
   Known for the first half, one insured with a known mean: Meyers (1985), `Z < 2Z_m` (`literature.md` §10cy; found 2026-12-23, after S0–S5 had called it not found). For the second half: ridge regression's penalty below `2σ²/β'β` (Theobald 1974). **Both halves for a portfolio** (average with the noise weights, any correlation) are two lines from Farebrother (1984), (12) and (18), averaged over the levels (`literature.md` §10da; read 2026-12-23). Mahler (1986) has the cost against the *best* rule, at most 1/8 at a factor two (`literature.md` §10cs).
   <!-- novelty: N16 2026-12-23b -->
3. **The stated error, any shape.** If no combination of data and target has more than `κ` times its working variance (among combinations
   free of `β`), the true MSE is at most `κ` times the stated one. Covers a wrong `ℓ̂`, an estimated average, any model.
   *Proof:* the prediction error is such a combination. ∎ Known with known means (Stein 1999, §3.2 (4); `literature.md` §10ae); ours to state: with an estimated `β`.
4. **`τ̂²` from the same portfolio** (in Lean, Finding 135). `ẑⱼ` computed without cohort `j`, independent cohorts, any claims law: the excess over a known tariff is exactly
   `E[ẑⱼ²](τ² + vⱼ) − 2E[ẑⱼ]τ²`, so the rule is safe iff the root mean square error of `ẑⱼ` about the right `zⱼ` is at most `zⱼ`. Not "always safe": with `J = 20`,
   volumes over a factor 7, every cohort lost at `τ² = 0.05`, none (normal) or 16 (skewed) at `τ² = 0.3` (S212). Details: "S3, result".

## Where it stops being easy (the ambitious part)
- **Estimated average, one cohort, against that average.** 1 and 2 fail for a single cohort when the average uses `K̂`'s weights: `τ² = 1`, `v = (39.8, 11.1)`, `v̂ = (20, 31.6)`
  has `K ⪯ 2K̂`, yet one cohort loses 0.73 (the other gains 0.77). With only `k` wrong, two cohorts are enough: `v = (6, 2)`, `r = 0.5`, cohort 1 has 5/2 against 22/9 (in Lean, `lt_predMse_blup_fitted_average`); by hand, for two cohorts at `r = 0.5`, `τ² = 1`, cohort 1 loses iff `v₁ − v₂ > 2`. Three: `v = (18.7, 6.9, 0.16)`, two of three lose (S210). True in the sum (132 (a)). **Settled for the average weighted by the noise alone** (volume weights): safe for every single cohort (S2, Finding 134 (c)). **Settled against `K̂`'s weights** (S4, Finding 136): independent cohorts, `k̂ ≥ ¾k` is exactly enough; an exact formula but no border with correlated noise.
- **Wrong shape of the levels.** With `L̂` not a multiple of `L`, `L̂ ⪯ L ⪯ 2L̂` and the right noise do not make the fit safe, not even for one cohort. **Settled against a known tariff** (S4, Finding 137): the level variances may be off by a factor two
  *relative to each other*. Only the tariff half is affected: own experience allows any shape of `L̂` (S2). Left: an estimated average.
- **Same data, correlated cohorts, any claims law.** **Settled** (S3): no condition on second moments is enough (counterexample with one common shock); leaving out cohorts *and* fitting on combinations in which the shocks cancel is. Left: shocks with unknown loadings, and `ẑ` fitted with the cohort itself included.
- **A check on real data.** `K ⪯ 2K̂` is about the unknown `K`. Can the data support it, or does it only give a direction in which to err?

## Steps (each one chat)
| | Step | Where | Done when |
|---|---|---|---|
| S0 | Prior art | Default | **done 2026-12-22**, `literature.md` §10cs. The own-experience half is known (Swindel 1976; Tamaschke, Trenkler and Wei 1997; both read, §10cv) |
| S1 | 1, 2 and 3 at the level of `Core.blup`; Finding 132 (a) next to it, shared lemmas stated once | lean | **done 2026-12-22**, `Price/SafeFit.lean`, Finding 133 |
| S2 | Instances: tariff, groups, crossed, Kalman, shock, matrix credibility, BF against chain ladder. Corollaries only where `ℓ̂ = λℓ` holds, else 3 | lean | **done 2026-12-22**, table below, `Price/SafeFitModels.lean`, Finding 134 |
| S3 | 4, then correlated cohorts | lean | **done 2026-12-22**, `Price/SafeFitFitted.lean`, `Moments/IndependentWeights.lean`, Finding 135 |
| S4 | The two hard points: per-cohort condition, wrong shape | lean | **done 2026-12-22**, `Price/SafeFitAverage.lean`, `Price/SafeFitLayers.lean`, Findings 136, 137 |
| S5 | One rule for the actuary: handbook, paper, app; whether article 2 builds on it | Default | published |

### S2, result: which model gets what (Finding 134, S211)
**The rule.** What is part of the target goes into `L`, everything else into `V`. Then each benchmark needs *one* pattern:
- **T, the tariff** (known), and **A, the average weighted by the noise alone** (volume weights; the rule's own average may be fitted with `K̂`):
  `L̂ = λL`, noise of any shape with `λV ⪯ 2V̂`. In short: *level pattern right, noise not understated by more than two*. For A the reference must also be
  the noise-weighted average under `V̂`, which holds for `V̂ = νV`.
- **O, own experience** `wᵀy`: `V̂ = νV`, levels of any shape with `νL ⪯ 2L̂`. *Noise pattern right, no level understated by more than two.*

Both hold when `k` is within a factor two and both patterns are right. The stated error (point 3) holds for every row, with `κ` from the patterns.

| Model | `L` (in the target) | `V` | T and A | O | Lean, or why it fails |
|---|---|---|---|---|---|
| Tariff `Fβ` known or fitted, then `zⱼ` | `τ²I` | noise | `k̂ ≥ k/2`, noise correlations free (T) | `k̂ ≤ 2k` | `Core.predMse_tariff_le`, `predMse_blup_le_noise_gls`, `predMse_blup_le_own_of_level`, any design |
| Ridge tariff (`TariffBlend`) | `XΓXᵀ + τ²I` | noise | only with `Γ/τ²` right | `Γ̂`, `τ̂²` each at least half | two level variances, as for groups |
| Groups | `(1−φ)τ²I + φτ²·[same group]` | noise | T only: the two variances within two of each other (S4) | `(1−φ̂)τ̂²`, `φ̂τ̂²` each at least half | O: `Model.predMse_blup_groups_le_own`. T fails: a cohort without data beside one neighbour is safe iff `φ̂ ≤ 2φ` (`Model.predMse_neighbour_le_iff`) |
| Crossed | `α²`, `β²`, `γ²` parts | noise | T only: within two of each other, one cell (S4); balanced table: each within two | each at least half | O: `Crossed.predMse_blup_crossed_le_own`. Balanced: by hand, below |
| Kalman (AR(1), random walk) | start and drift variance, `φₜ` | yearly noise | start and drift within two of each other (S4) | each at least half; `φₜ` and noise pattern right | `Kalman.predMse_le_mean`, `Kalman.predMse_le_last_year`. Own experience is *last year's* value `φ_N x_N`. Against the volume-weighted mean of the years (unknown mean): `predMse_blup_le_noise_gls`; it loses with the drift overstated tenfold |
| Common shock, target the level or a future period | `τ²I` (cells: same cohort) | shock `C` + process noise | shock may be misjudged while `λV ⪯ 2V̂`; ignored: safe for all totals only if `λ(C + D) ⪯ 2D`, `D` the process noise | only with the shock's share right | a future shock is uncorrelated with the data and adds the same to every rule's error. General lemmas on `Shock.K_eq_errCov`, no corollary |
| Common shock, target a year already seen | `τ²I + C` | process noise | only with `C/τ²` right | `τ̂²`, `Ĉ` each at least half | the shock changes side with the target |
| Persistent factor (`Factor`) | level + factor part, `Γ` with its future months | shock + process noise | one common factor on `τ²` and `Γ` | loses its meaning unless the target is `wᵀθ` on seen months | T needs only `ℓ̂ = λℓ`, so future months are covered (`Factor.ell_apply_of_future`) |
| Matrix credibility | level matrix `L` | noise matrix `V` | `L̂ = λL` | `νL ⪯ 2L̂`, any shape | `CoreVector.linMse_blupW_le_own`; T through `CoreVector.blupW_mulVec_eq_blup`: every premium `aᵀμⱼ` is a scalar target |
| Layers, one `z` each (split) | per layer | per layer | per layer yes; the *total* no | the same | not the best rule for the total: with level correlation −1 it loses to the tariff at the right `k` (S211) |
| BF against chain ladder | see right | | BF is the tariff: `t̂ ≥ t/2` | chain ladder is own experience: `t̂ ≤ 2t` | `Benktander.mack_factorTwo`, `t = s²/(τ² − s²)` the `k` of Mack's `p/(p + t)`. With `σ²/τ²` instead it fails against BF: `Cov(seen, unseen) ≤ 0` makes every `Z > 0` lose (`Benktander.errVar_bf_lt`) |

**Balanced crossed table, by hand** (S211 agrees; not in Lean). `L`, `V = σ²I` and `L̂` share the four layers (mean, rows, columns, rest), and the average is the same for
every `K`. For a target `w` with parts `wₖ`, the excess over the tariff or the average is `Σₖ |wₖ|²(ẑₖ²(λₖ + σ²) − 2ẑₖλₖ)`, and each term is `≤ 0` iff `ẑₖ ≤ 2zₖ`.
`λₖ` is a sum of the three variances with weights `≥ 0`, so if each variance over noise is within two, so is each layer. ∎ This works whenever the matrices commute.

**One cohort's exact condition** for a blend around *any* given average: `z ≤ 2z*`, `z*` the best factor against that average; against own experience `z ≥ 2z* − 1` (`BlendMoments.errVar_le_zero_iff`, `errVar_le_one_iff`).

**The T column with several level variances** is sharpened by S4: `(1−φ)τ²` and `φτ²`, the crossed variances, or start and drift, true over working, need only lie within a factor two of each other (cohorts and totals with weights `≥ 0`; crossed: single cells; working noise independent).

### S3, result: `ẑⱼ` fitted on the same portfolio (Finding 135, S212)
One identity (`Core.integral_sq_add_lin_sub`): for a rule `S + Cᵀy` with `(S, C)` independent of `(y, θ)`, the error is the fixed-weight error averaged over `C`, plus `E S²`. `S` and `C` may depend on each other, so
everything `ẑ` may depend on goes into `S`. The readings:

| Question of S3 | Answer |
|---|---|
| Is the identity true, and for which `ẑⱼ`? | Yes, square integrable is enough; `[0, 1]` is needed only against an average |
| Cleanest border | tariff: `E(ẑ − z*)² ≤ z*²`, i.e. `E ẑ + Var ẑ/E ẑ ≤ 2z*`; right on average: safe iff `sd(ẑ) ≤ E ẑ`. Own experience: `E(ẑ − z*)² ≤ (1 − z*)²` |
| Against an average | of the *other* cohorts, any weights: the tariff's condition is enough. With own weight `b` in the average: `E(c − z*)² ≤ E(b − z*)²`, `c` the rule's total own weight |
| Correlated noise | excess = formula `+ cov(ẑ², ε²)`, at most `M² Var ε`; the sign can be wrong both ways, for any `τ²`, `v` |
| Repair | fit `ẑ` where the shocks cancel (differences between the others): independent again. By hand: a shock shared equally then adds its variance to both sides against the average of the others |
| Leaving out periods | excess = formula `− cov(ẑ(2 − ẑ), θ²)`: usually helps |
| Is uncorrelated enough? | Yes, but with the *products*: `ẑ²` with `y²` and `ẑ` with `yθ`. Second moments of `y` do not give that |

By hand, normal data, one other cohort: `E[ε₁² | y₂]` grows with `y₂²`, so a `ẑ₁` that grows with `|y₂|` always costs more than the formula says.

### S4, result: the two hard points (Findings 136, 137, S213)
| Question of S4 | Answer |
|---|---|
| (i) Which cohorts lose to the average with `K̂`'s weights? | Independent: exactly those with `vⱼ(1 − 2r + 2(1−r)H) > τ² + ρ`, `r = k̂/k`, `H` the concentration of the others' average, `ρ` its variance. So "only cohorts with more noise than …", and none if `r ≥ 3/4` |
| (i) Correlated cohorts: one condition per cohort? | Yes, for any target: `(1−2r)cᵀℓ ≤ (1−r)(dᵀLd − aᵀLa)`, `a`, `d` the weights of average and rule, `c = d − a`. But no safe range: `r = 2` can lose |
| (ii) What replaces `ℓ̂ = λℓ`? | One target: `cᵀℓ ≥ σcᵀℓ̂` and `K ⪯ 2σK̂`. In models: level variances, true over working, in `[σ, 2σ]`. Every target: `V ⪯ L + 2 sym(L L̂⁻¹V̂)` |
| (ii) Each level variance within two, independent noise: safe in the sum? | No: 101 cohorts, one large. Relative to each other the errors can then be four |
| (ii) Each right or overstated by at most two: no single cohort loses? | Yes against the tariff (groups, crossed, Kalman). With an *estimated* average it can, S213 |

**Dead end:** the layer argument does not carry over to an estimated average. The weights `c` are then a contrast, some layers of `cᵀℓ̂` are negative, and S213 has losses.

### Next: S5 (Default; Sonnet)
**Done 2026-12-23:** step 1 (`literature.md` §10cv; Findings' prior-art lines and paper §5 corrected) and step 5: article 2 does not build on this (one remark at most, as in `paper/journal/SERIES.md`). Own experience is classical (ridge with prior information); the rest was not found. Step 2 done 2026-12-23 (handbook, “The safe-k rules in one table”). Step 3 done 2026-12-23 (paper §5, figure of the safe ranges). Left: the app (4).
**Goal.** One rule an actuary can use, stated the same way in handbook, paper and app, from Findings 133 to 137; and a decision on whether article 2 builds on it.
**Open questions.**
- Which benchmark leads? The tariff and the volume-weighted average have the widest safe range (`k̂ ≥ k/2`), own experience `k̂ ≤ 2k`, the model's own average `k̂ ≥ ¾k` (independent cohorts only).
- How to say "relative to each other" for group, row, column and drift variances without matrices?
- The user does not know `k`. The rules say in which direction to err: up against a tariff or an average, down against own experience. Is that the message, with the border for a fitted factor (135) as the check?
- Is it new enough for article 2? Partly answered (§10cv): own experience (Swindel 1976; Tamaschke, Trenkler and Wei 1997) and the criterion for an independent fitted factor (Brown and Cohen 1974) are known; the rest was not found, mostly in abstracts. *Corrected 2026-12-23:* the tariff half is in Meyers (1985) for one insured with a known mean (§10cy).
**Suggested approach** (not tried).
1. Literature first: a proper search for 134 to 137, logged in `studies/literature.md`. It decides the wording ("new", "known in kind") everywhere else.
2. Handbook: one subsection with one table, a row per benchmark (tariff, volume-weighted average, model's own average, own experience) and columns: safe range of `k̂/k`, what must be right (level or noise pattern), several level variances, fitted on the same data. Watch-outs are the counterexamples. This clears the Pending lines of 133 to 137 together.
3. Paper: the same table in words, one picture: safe ranges of `k̂/k` as bars on a line, with 1/2, 3/4, 1, 2 marked.
4. App: only the ranges, in the world-against-fit view; no "safe" text for a factor fitted with the cohort itself included (135 does not cover it).
5. Article 2: decide after 1. A possible core: "how wrong may `k` be?", 133 with 134 (c), 136 (c) and the border of 135.
**Left for Lean, only if S5 or data ask for it:** several level variances with an estimated average; totals in crossed tables; `ẑ` fitted with the cohort itself included.

**Stop rule.** The Lean part is done with S4; the open cases above are parked.

## Why this and not the alternatives
- *Another unification:* U0–U6 are done (`unification.md` §3). What is left (roadmap 2g (b)) consolidates one proof and gives no new claim.
- *A cleanup:* four open name clashes in the `PROGRESS.md` backlog, no `sorry`. S1–S2 bring the cleanup that pays, by stating Part E's comparisons once.
