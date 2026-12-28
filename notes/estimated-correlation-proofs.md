# Estimated correlation: statements and derivations by hand

2026-12-28, for the goal in [`estimated-correlation.md`](estimated-correlation.md). **By hand, except 1a and 4a, which are in Lean** (`Credibility/Price/IgnoredCorr.lean`, `Credibility/Price/TotalSpread.lean`). Numbers were checked by two agents with their own code, from the statements alone (S256), and the claims by two `sceptic` reviews; their corrections are in the text. Study: S255. Literature: `studies/literature.md` §10ed.

## 0. Setting

Cohort `j = 1…J`, year `t = 1…T`, `n = T − 1`. `X_jt = θ_j + noise`. Levels: mean `m`, variance `τ²`, uncorrelated with each other and the noise. Noise: mean 0, uncorrelated between years, one law for all years.
`Y_j` = mean over the years; `V = D + E` its noise covariance, `D = diag(v_j)`, `E` the part between cohorts, `r_ij` the correlation. `a_j = τ² + v_j`, `z_j = τ²/a_j`, `A = diag(a_j)`, `K = A + E`.
Error = mean squared error of the **level** `θ_j`. Next year's outcome adds a year's noise that no rate can remove.

## 1. Rates, few or many cohorts, weak correlation (second moments; `m`, `τ²`, `v_j` known)

**1a. What ignoring costs (exact).** `m + z_j(Y_j − m)` has error `z_jv_j` whatever `E` is. The best linear rule is better by exactly `z_j²·E_jᵀK⁻¹E_j`.
*Proof.* Best error `τ² − τ⁴(K⁻¹)_jj`; `K⁻¹ = A⁻¹ − A⁻¹EA⁻¹ + A⁻¹EK⁻¹EA⁻¹` and `E_jj = 0`. ∎
If the noise correlation matrix has eigenvalues in `[1 − d, 1 + D]`, then `(1 − d)A ⪯ K ⪯ (1 + D)A`, so as a share of `z_jv_j` the cost lies between `z_jS_j/(1 + D)` and `z_jS_j/(1 − d)`, **`S_j = Σ_{i≠j}(1 − z_i)r_ij²`**.
This compares the true levels with the best *linear* rule that knows the correlation, `m` and `τ²`; *fitted* Bühlmann–Straub does change with `E` (Finding 49).
In words: own credibility, times the sum of squared correlations, each weighted by how little the other cohort's own data are believed. It is second order in the correlation, and zero at both ends of credibility.

**1b. What estimating costs (exact for this rule).** Let `Ê` be symmetric with zero diagonal, `E[Ê] = E`, independent of `Y`, `Ω_j` the covariance matrix of its column `j`. Rule: `m + z_j[(Y_j − m) − Σ_i Ê_ji(Y_i − m)/a_i]` (first step of the inverse). Its error minus `z_jv_j` is
`z_j²{tr[(A⁻¹ + A⁻¹EA⁻¹)Ω_j] − E_jᵀ(A⁻¹ − A⁻¹EA⁻¹)E_j}`.
*Proof.* Weights `z_j(e_j − A⁻¹ê_j)`; expand `τ² − 2τ²d_j + dᵀKd` with `ê_jj = E_jj = 0`; take the mean. ∎
**No border in the average correlation and `T` alone.** For all pairs from `T` years of normal data `Cov(Ê_ji, Ê_jk) = (v_jE_ik + E_jiE_jk)/n` (`E_ii` read as `v_i`). Up to third-order terms the table pays for cohort `j` iff
`(1 − 1/n)·Σ_i(1 − z_i)r_ij² > (1/n)·[Σ_i(1 − z_i) + Σ_{i≠k}(1 − z_i)(1 − z_k)r_ik²]`, sums over cohorts other than `j`.
*Corrected 2026-12-28.* The first version left out the last sum and said: iff the weighted average of `r_ij²` is above `1/(T − 2)`. **That is false.** The sum is of second order too and grows like `J²`, the others like `J`. In 8,685 random worlds (3 to 10 cohorts, at most 20 years) where the first version said "pays", the table lost in 4,266.
With all correlations 0.4, `J = 5`, `T = 10`, `z = ½` the average is 1.28 times `1/(T − 2)` and the table still loses. What is left: *below* `1/(T − 2)` the table lost in all but 17 of 20,000 random worlds (a count, not a theorem).
**One pattern, one strength** (`E = kS`, `S` known, e.g. by distance): to first order it pays iff `k² > Var(k̂)`. The same caution: with 10 cohorts, all correlations 0.2 and `k²/Var(k̂) = 4` this rule loses.
**Rule or model?** With one strong shock and many cohorts the first step of the inverse overshoots, and loses **even with the true table** (`J = 200`, `r = 0.05`). The full inverse with an independent `k̂ > 0` won in every common-shock case tried with `k² > Var(k̂)`. So these borders belong to the one-step rule; for the full inverse nothing is proved here. Computed with a whole normal table, all correlations 0.3, `T = 20`: at `J = 2` it gains 0.0045 ± 0.0011, at `J = 10` it loses 0.153 ± 0.044 (sceptic).
**Skewed claims.** The formula needs `Ê` independent of the means. A 2 % catastrophe year (4 cohorts, `r = 0.4`, 10 years): excess error +2.29 with the table from the same data, +0.80 from other data. A symmetric rare shock does the same. Without correlation `Var(Ê_ji) = v_iv_j/n` for every law, and the average squared sample correlation of independent cohorts is `1/(T − 1)`
for every law with exchangeable years (Pitman's permutation argument; one cohort's exchangeability is enough; it must vary). Years that are noisier for all, or volumes that move together, push it up without any correlation.

**1c. Some correlations no test can find; those cost little on average (large `J`, normal, equal volumes).** By 1a the cost averaged over cohorts is at most `z(1 − z)‖R − I‖²_F/(J(1 − d))` times `zv`. Cai & Ma (2013, Theorem 1): for `J/T` bounded, no test surely tells *every* `R` with
`‖R − I‖²_F ≥ b²J/T` from no correlation, for some `b < 1`: **some** `R` of that size stay hidden (one shock of equal size, unknown signs). For those the average cost is at most `b²z(1 − z)/(T(1 − d))`, below `1/(4T)` if `b² ≤ 1 − d`.
*Corrected 2026-12-28 (sceptic).* A first version said that all correlations of that size are hidden and that any stronger one "shows itself". The source, as far as read, says neither. *Not shown:* the constant `b`; a single cohort (the bound is an average); few years with many cohorts (`J/T` must stay bounded); skewed claims.

## 2. Rates, a shock that is equal for all (equal volumes)

Such a shock moves all rates alike and leaves the *best* rule's differences alone (Finding 124), but fitted Bühlmann–Straub books it as own noise and gives too little credibility (Finding 49). Taking a year effect out first (`BSy/1`, Finding 143) repairs it. **Exact border:**
levels and own noise normal, the shock any law with four moments, `J ≥ 4`, `τ̂²` not cut at zero, errors of the differences added over cohorts, `ρ` = the shock's yearly variance over own yearly variance. With a normal shock the year effect pays iff
`(J − 1)(T + 1)ρ² + 4ρ(T − 1/J) > 2/J`. For every law of the shock `ρ ≥ 1/(2(JT − 1))` is enough: 1 % at 10 cohorts and 5 years.
*Proof.* `ẑ = 1 − (J − 1)v̂/SS`, `SS/(τ² + v) ~ χ²_{J−1}` independent of `v̂` for both choices of `v̂`. Excess over the best factor, times `(τ² + v)/(J − 1)`: `E(v̂ − v)² + 2E v̂²/(J − 3)`. Year effect: `v̂` has mean `v`, variance `2v²/((J − 1)(T − 1))`.
Without: `((J − 1)v̂₂ + M)/J`, `v̂₂` the former, `M` the between-years mean square over `T`, independent, mean `v + Jc`, `c = φ/T`; normal shock `Var M = 2(v + Jc)²/(T − 1)`, any law `Var M ≥ (2v² + 4Jvc)/(T − 1)`. Subtract. ∎
So without the cut the year effect costs one cohort's degrees of freedom out of `J`, and the border is practically at zero.
**It turns round with the cut at zero, the version in use, when the levels are close** (check, 8 cohorts, 3 years, `σ² = 1`, normal): at `τ² = 0.02` and `0.1` cut Bühlmann–Straub beats the cut year-effect fit at *every* shock tried (`ρ` 0.05 to 3); at `τ² = 0.3` the year effect wins from about `ρ = 0.1`, at `τ² = 1` at every one.
*Reading (not proved):* with levels that close, no credibility is the better answer (Finding 129), and booking the shock as noise gives no credibility. So the border depends on `τ²`, which few cohorts cannot show. *Against, on data:* on the one real data set tried it gained nothing (S245).

## 3. Rates, a shock that hits cohorts differently, many cohorts, few years

Equal volumes, `T ≥ 3` fixed, `J → ∞`. Loadings `λ_j` drawn independently from one law, mean `λ̄`, variance `s² > 0`, four moments, **independent of the levels**; own noise with one variance `σ²` in all years. Shocks `f_1…f_T` given, `f̄` their mean, `G = Σ(f_t − f̄)² > 0`.
**Claim.** Some rule computed from the data has error per cohort tending to `τ²W/(τ² + W)`, `W = σ²/T + f̄²s²/(1 + s²G/σ²)`. Bühlmann–Straub cannot come below `τ²W₀/(τ² + W₀) + λ̄²f̄²`, `W₀ = σ²/T + f̄²s²`.
For independent normal shocks and `T ≥ 4`: `E W ≤ (σ²/T)(1 + 1/(T − 3))`, **however strong the shock**.
*Proof.* The cross-products of the within-cohort residuals over years, averaged over cohorts, tend to `(λ̄² + s²)gg′ + σ²(I − 11′/T)`, `g = f − f̄`; so `g`'s direction, `σ²` and the size become known. Residuals along `g` give `λ_j` plus noise of variance `σ²/G`, uncorrelated with the noise of `Y_j` because `Σg_t = 0`.
Across cohorts `Cov(Y, λ̂) = f̄s²` (levels do not follow loadings), so `f̄`, and with it `m`, become known. What is left of the shock in `Y_j` is `f̄(λ_j − best guess of λ_j)`, variance `f̄²s²/(1 + s²G/σ²)`. For the mean: `f̄² ⊥ G`, `E f̄² = φ/T`, `E 1/G = 1/(φ(T − 3))`. ∎ (The idea is Shanken's, for the realised return of a factor, §10ed.)
This is an existence statement in the limit. It is not about the shock fit in S255, which is another rule and lost to the year-effect fit in many worlds. At `T = 3` there is no bound: `E W/(σ²/T)` = 1.5, 3.4, 5.7, 7.9 at shock variance 1, 10², 10⁴, 10⁶ times own (sceptic).
**Assumed, and needed:** one shock only; own noise independent between cohorts, with the *same* variance in all years. One year with own noise sd 3 instead of 1 breaks it (0.080 for the rule against 0.067 for Bühlmann–Straub, differences between cohorts; sceptic).
**Limits, found by the check.** (i) *A shock that did not vary in the window* (`G = 0`, e.g. a rare bad year that did not come) cannot be told from the levels: the rule then learns nothing. (ii) Not uniform: a small spread of loadings needs very many cohorts (`s² = 0.02`: about a million); skewed own noise slows it as much. (iii) Serial correlation breaks the bound on `E W` (AR(1) 0.7 at `T = 4`: 6.7 against 2).
(iv) If levels follow loadings, `θ_j = m + hλ_j + own part`, only `h + f̄` is visible.

## 4. The total

`w_jt` volumes, `s_j` = cohort share of all volume, total `Σ s_jθ_j`.
**4a. Honest on average (any claims law with a variance, any correlation *between cohorts*, any `J`; years independent, levels constant).** Volumes in proportion, `a_t` = year `t`'s share, `R_t` the portfolio's yearly rate, years independent with *any* variances. Own experience's total `R̄ = Σa_tR_t` has squared error estimated without bias by
`Ŝ = [Σ a_t²Q_t/(1 − 2a_t)]/[1 + Σ a_t²/(1 − 2a_t)]`, `Q_t = (R_t − R̄)²`, never negative if every `a_t < 1/2`. Equal years with one variance: `s²/T`, from two years on (two unequal years have no such formula).
*Proof.* `E Q_t = (1 − 2a_t)V_t + S`, `S = Σa_t²V_t`; solve for `S`. ∎ Rates shifted so that their total is own experience's inherit this, **whatever fit made them**. If cohorts change share, `R_t` also moves with the mix, which adds to `Ŝ` on average when all `a_t < 1/2`.
**Dependence between years breaks it, on the dangerous side:** AR(1) noise, 5 years: the stated error is 66, 31, 10 % of the true one at correlation 0.2, 0.5, 0.8 (sceptic). A trend makes it too large.
**4b. What it costs to use own experience's total.** Uncorrelated cohorts, *one* `σ²`, noise `σ²/w_j`: the best linear total has at least `z̄` times its error, `z̄` the volume-weighted credibility.
*Proof.* Known mean: `Σs_j²v_jz_j` against `Σs_j²v_j`, and `s_j²v_j ∝ w_j`. An unknown mean only adds. ∎ With own noise levels `z̄` must be weighted by `s_j²v_j`: equal volumes, own variances alternating 0.01 and 10, `τ² = 1` cost a factor 5.9, where the volume-weighted `1/z̄` is 1.85 (sceptic).
**4c. For a shock equal for all no unbiased estimate does better.** Equal volumes, all normal, equal loadings, `m` unknown: the sample variance of the `T` yearly totals is the minimum-variance unbiased estimate of a year's noise variance of the total (complete sufficient statistics). Relative standard deviation `√(2/(T − 1))`, for any law with independent years `√(2/(T − 1) + κ/T)`, `κ` the total's excess kurtosis: 71 % at 5 normal years.
Biased estimates can: the larger of `s²` and own noise over `J` has relative root mean square error 0.585 against 0.707 without a shock, 0.659 at a shock of 1 % of own noise, no gain from half of own noise on (5 years, 100 cohorts; sceptic).
**4d. Right on average is not a kept probability.** Normal data: the `t` limit with `T − 1` degrees of freedom is exact, any correlation. Skewed: section 5.
**4e. Next year's outcome.** With equal, exchangeable years: `P(next total > largest of T) ≤ 1/(T + 1)` for any law. So 95 % needs 19 years; no other finite limit does better for every law (a law on ever wider spaced values makes the next year the largest with probability near `1/(T + 1)`).

## 5. What `T` years cannot show

**5a. No limit without an assumption.** Years independent with one law for the whole vector of cohorts. `U` an upper limit (possibly infinite) for the variance, or the mean, of a year's total, right with probability `≥ 1 − α` under every law with a finite variance. Then **under every law, `P(U = ∞) ≥ 1 − α`, for every `J` and `T`.**
If only laws whose total has kurtosis at most `κ > 1` (normal = 3) are allowed: `P(U = ∞) ≥ 1 − α/(1 − p)^T`, `p(1 − p) = 1/(κ + 3)`, `p < 1/2`. A limit that is always finite needs `(1 − p)^T ≤ α`: 13 years at `κ = 3`, 32 at 9, about `3(κ + 1.5)`. Necessary, not shown to be enough for the variance.
*Proof.* Let every year be, with probability `q`, a bad one: all cohorts up by `M`. The `T` years contain none with probability `(1 − q)^T`, and then look exactly like the original law. So `α ≥ (1 − q)^T·P(U < true value)`; the true value grows with `M` without bound, the kurtosis tends to `1/(q(1 − q)) − 3`. Let `M → ∞`, then `q → 0` or `q ↓ p`. ∎
He (2026) has this for a mean; the vector of cohorts and the variance change nothing in the argument. A **known cap** on the total changes it: then finite limits exist.
**5b. The floor.** Equal loadings `λ`, mean unknown, *normal* shock: every estimate of the total's level has worst-case error at least `λ²φ/T`, for every `J`. *Proof.* Tell the statistician everything but `m` and `f̄`; what is left is one normal observation. ∎ For another *known* law less is possible (exponential shock, 5 years: 0.04 against 0.20), so this is no law-free limit.
**5c. When more cohorts help.** One shock, equal volumes: if loadings differ and do not follow the levels, section 3 makes the error of the average level tend to zero with fixed `T ≥ 3` (given `G > 0`). Slowly: with a loading spread of 0.14 a simple version still had a larger median error than own experience at 1000 cohorts (sceptic). A cohort that keeps a fixed share of the volume keeps its part of the shock.
If levels may follow loadings by an unknown slope `h`, the floor is back for a normal shock: `λ̄²φ/T` (zero if loadings average zero). *Corrected after the review:* a first version said that the data cannot tell which of the two holds. They can when `h` is large: the slope of means on loadings is `h + f̄`, and `f̄` has the yardstick `√(G/(T(T − 1)))`, a `t` test in the limit.
At 5 years and shock sd 1 it finds `h` = 0.5, 1, 2 with probability 0.14, 0.40, 0.91. An `h` of the order of the shock's sd over `√T` stays hidden, and that is the size that matters.
