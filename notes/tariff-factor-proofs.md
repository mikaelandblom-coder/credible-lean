# How far off is the loop's tariff? Proofs by hand (2026-12-28)

For Finding 206; numbers in S260 (`studies/runs/tariff-factor.py`). Nothing here is in Lean; goals for a *lean* chat are in §7.

**Setting.** Row `i`: claims rate `yᵢ`, volume `wᵢ`, true tariff `mᵢ = exp(xᵢ'β*)`, first column of `x` is 1. `Rᵢ = yᵢ/mᵢ ≥ 0`, `E Rᵢ = 1`, `Var Rᵢ = vᵢ`. A fitted tariff is `cᵢmᵢ`, `cᵢ = exp(xᵢ'δ)`.
`Vᵢ(c) = wᵢ(cᵢmᵢ)^(2−p)`, `z = V/(V + κ)`, `κ > 0` fixed (right or wrong), `Û = 1 + z(R/c − 1)`. One row per entity unless said. "Limit" = the root of the mean equation, many entities.
By Finding 139 (a), `y − mÛ = (1 − z)(y − m)`, and `V(1 − z) = κz`, so
- loop: `Σ xᵢ zᵢ Ûᵢ^(1−p)(Rᵢ/cᵢ − 1) = 0`;
- refit without offset in the weights `w(1 − z)`: `Σ xᵢ zᵢ (Rᵢ/cᵢ − 1) = 0`.

They differ by the factor `Û^(1−p)` only.

## 1. The refit has the right limit: any tariff, any law, any `κ`, `p`, `τ²` by class
The mean of the refit's equation is `F(δ) = Σ ωᵢxᵢzᵢ(cᵢ)(1/cᵢ − 1)`. `F(0) = 0`. And `δ'F(δ) = Σ ωᵢzᵢ(1/cᵢ − 1) log cᵢ`, every term negative unless `cᵢ = 1`. So with full rank `δ = 0` is the **only** root. Needed: `E(y | x, w) = m` for some `β` (volumes not informative), `w > 0`, `z ∈ (0, 1]`. Not needed: right `κ`, right `p`, equal `τ²`, the claims law.
*Rows of one entity in several classes:* the same with `Vₜ(1 − zⱼ)` in place of `z`.
*Sample:* by the sign of `δ'F` on a small sphere and Brouwer, with probability tending to one there is a root in any given ball round `β*` (bounded `x`, finite variances).
*One root at most (one row per entity, `1 ≤ p ≤ 2`):* in `s = log c` the part `z(R/c − 1)` has `z/c` falling (`(2 − p)(1 − z) < 1`) and `z` not falling, so it falls: the equation is the gradient of a concave function. (Strictly for `p < 2`; for `p = 2` a row without claims contributes a constant, so the rows with claims must have full rank.)
*No iteration in principle:* it is the quasi-likelihood GLM with variance `τ²m² + σ²mᵖ/w` (`(y − m)m/(τ²m² + σ²mᵖ/w) = z(R − 1)/τ²`); for `p = 1` the negative binomial of 139.
**Known:** this is the optimal estimating function of Ma & Jørgensen (2007), read through Holst & Jørgensen (2010, (6), (13)): the score with the level replaced by its best linear predictor. For an entity in several classes theirs is `Σ xₜwₜmₜ^(1−p)(yₜ − mₜÛⱼ)`, that is **the loop with the GLM weights multiplied by `Û^(p−1)`**; its mean is zero at the truth for the same reason.

## 2. The loop's limit is wrong, for every tariff with a constant (`1 < p ≤ 2`)
At the truth the constant's equation has mean `Σ ωᵢzᵢE[Ûᵢ^(1−p)(Rᵢ − 1)]`. `Û` rises with `R` and `u^(1−p)` falls, so every term is `≤ 0`, and `< 0` if `0 < z < 1` and `R` is not constant. So the truth does not solve it, whatever `κ`, classes or law. (Rows in several classes: the constant's sum over an entity is `V(1 − z)Û^(1−p)(R̄ − 1)`, the same.)
*Each part falls in `s = log c`:* with `D = Û − 1 = z(R/c − 1) ≥ −z` the part is `g = DÛ^(1−p)`, `g' = Û^(−p)D'(1 + (2 − p)D)`, `D' = −D(1 − (2 − p)(1 − z)) − z ≤ −(2 − p)z(1 − z) ≤ 0`, and `1 + (2 − p)D > 0`.
*A limit need not exist for `p = 2`:* one class, one `z`: as `c → 0` the mean equation tends to `P(R > 0) − P(R = 0)z/(1 − z)`, so there is a root only if `P(R = 0) < 1 − z`. With `z = 0.5` and 60 % of the entities without claims the loop's tariff runs to 0.
So at the limit, **if there is one, some cell is too low** (if all `cᵢ ≥ 1`, the constant's equation is negative). With one parameter per class every class is. In a crossed tariff a cell can be too **high**: §5.

## 3. One class, one size: an exact bound for any law
`1 < p ≤ 2`, `0 < z < 1` at the true tariff, `R ≥ 0` with mean 1 and variance `v`. If `v((1 − z)^(1−p) − 1) < 1`, there is exactly one limit and

`1 − v((1 − z)^(1−p) − 1) ≤ c < 1` (`v > 0`).

With the right `κ`, `v = τ²/z`: `1 − c ≤ τ²·((1 − z)^(1−p) − 1)/z`; for `p = 2`: `1 − c ≤ τ²/(1 − z)`. For `p = 2` it is attained by `R ∈ {0, 1 + v}`.
*Proof.* (i) Let `c ≤ 1`. The part `g` as a function of `R` is `F(Û)`, `F(u) = u^(2−p) − u^(1−p)`, `Û` linear increasing in `R`; `F''' = p(p − 1)[(2 − p)u^(−p−1) + (p + 1)u^(−p−2)] > 0`. Take the quadratic `q` with `q = g` at `R = 0` and `q = g`, `q' = g'` at `b = 1 + v`. Then `g − q = g'''(ξ)R(R − b)²/6 ≥ 0`, so `E g ≥ E q`, and `E q` depends on mean and variance only: it is the value for the law `{0, b}`, which has probability `v/(1 + v)` at 0.
(ii) At a fixed `c`, `(R/c − 1)Û^(1−p)` falls in `z`, and `z(c) ≤ z` for `c ≤ 1`; so `z` may be kept at its value at the truth.
(iii) Put `q₀ = (1 − z)^(1−p)`, `c = 1 − v(q₀ − 1)`. For the law `{0, b}`, `E ≥ 0` iff `Û_b^(1−p)(b/c − 1) ≥ vq₀`. Here `b/c − 1 = vq₀/c` and `Û_b = 1 + zvq₀/c`, so it says `Û_b^(1−p) ≥ c`, or `c^(1−k) ≥ c + zvq₀ = 1 + v(1 − (1 − z)q₀)`, `k = 1/(p − 1) ≥ 1`. By Bernoulli the left side is `≥ 1 + (k − 1)v(q₀ − 1)`. With `s = p − 1`, `y = 1 − z` it remains that `((1 − s)/s)(y^(−s) − 1) ≥ 1 − y^(1−s)`: left `≥ −(1 − s)log y ≥` right. For `p = 2` all are equalities.
(iv) At this `c` the mean of `g` is `≥ 0`, at 1 it is `< 0`, and it falls in between (§2).
*Several sizes and `τ²` in one class:* the limit is between the smallest and largest single factor, so the worst bound over the sizes holds (not the bound at the average `z`: with `z` = 0.05 and 0.95, `τ² = 0.04`, `p = 2` the limit can be 0.295, reviewer's example). The condition is sufficient, not necessary. *Crossed tariff:* only "some cell at least that high", not every cell.
**No bound from the other side:** with a rare enough large value, `c` is as near 1 as one likes at the same `z` and `τ²`. So the *size* is not a second-moment fact.

## 4. The factor `1 − (p − 1)τ²`
*Exact* for gamma levels as `z → 1`: `c = E U^(2−p)/E U^(1−p) = 1 − (p − 1)τ²` (`(p − 1)τ² < 1`).
*First order in general:* `E g ≈ −z[(p − 1)zv + log c]`, with an error of the order `z³E|R − 1|³`, which must be small against `zτ²`. **Small `τ²` alone is not enough:** for `R ∈ {0, 1 + v}`, `p = 2`, the loss is `τ²/(1 − z)` however small `τ²` is, five times `τ²` at `z = 0.8`. Many entities without claims raise the loss, rare very large claims lower it. So with the right `κ` (`zv = τ²`), one `τ²`, and a tariff with a constant, all cells get the factor `1 − (p − 1)τ²`, crossed or not; for entities in several classes too (`E[Û^(1−p)(Rₜ − Û)] ≈ −(p − 1)τ²(1 − z)`, and a common shift changes it by `−(1 − z) log c`).
*In general* `log c ≈ −(p − 1)·`(the tariff's own fit to `zᵢvᵢ` by least squares in the credibility weights `ωᵢzᵢ`). `zv = τ²` with the right `κ`. So **the relativities are wrong as soon as `zv` differs between cells**: unequal `τ²`, a wrong `κ`, a wrong `p` (in general).
*Size of entity:* S260's bar, set beforehand (a spread over `z` of more than a third of the first-order loss counts against "about one factor"), was passed at `τ² = 0.5` for `p` = 1.2, 1.5 and 2, not at `τ² ≤ 0.25` (gamma laws).

## 5. What it costs, one class, `κ` right
Price `m(z'R + (1 − z')c)`, `z'` the factor at the fitted tariff. Against the best linear rule at the true tariff the extra squared error is exactly `m²[(z − z')²v + (1 − z')²(1 − c)²]` (the best rule's error is uncorrelated with `R`). The best error is `(1 − z)τ²m²`. Both terms grow as `c` falls, so §3 gives an upper bound; for `p = 2`, `z' = z`:
extra/best `= (1 − z)(1 − c)²/τ² ≤ τ²/(1 − z)` (also when `τ² ≥ 1 − z`, since `c > 0`). No positive lower bound without more than second moments (§3). First order: `(1 − z)(p − 1)²τ²`.
The class premium is `1 − (1 − z')(1 − c)` of the claims: with one `c` the gap between classes comes from `z'` alone.
**Counterexamples (S260, exact up to sampled laws).** `p = 2`, `z = 0.5`, 2 × 2, `τ² = 0.4` in one cell, 0.02 elsewhere: loop 0.778, 0.908, 0.908, **1.059**; the tariff scaled before the credibility step 0.862, 1.006, 1.006, 1.174; refit 1, 1, 1, 1. So scaling the tariff repairs the loop only where the factor is common.

## 6. `κ` estimated in each round
Bühlmann–Straub on the ratios `R/c` around **their own mean**, one common `c`: `σ²` and `τ²` become `σ²c^(−p)` and `τ²c^(−2)`, the volumes `Vc^(2−p)`. So `κ' = κc^(2−p)` and `z' = z`: the credibility is right, the level is not, and §3 holds as it stands (its step (ii) not needed). Around the known mean 1, `τ̂²` gains `(1 − c)²/c²`, a second-order term. The refit's limit does not depend on `κ` (§1).

*Reviewed* by the agent `sceptic` the same day: §§1–3 and 5 rederived, 40,000 near-worst laws for §3 and 20,000 designs for §1 without a violation; its corrections are worked in.

## 7. Goals for a *lean* chat (statements, not proof routes)
1. `refit_population_root_unique`: finite sum over rows, `zᵢ : ℝ → (0, 1]`, `Σ ωᵢzᵢ(xᵢ'δ)(exp(−xᵢ'δ) − 1)xᵢ = 0` iff `δ = 0`, full rank, `ω > 0`.
2. `loop_population_truth_not_root`: `1 < p ≤ 2`, `0 < z < 1`, `R ≥ 0` integrable with mean 1, not a.s. constant: `E[Û^(1−p)(R − 1)] < 0`.
3. `loop_oneClass_factor_bounds`: §3, any probability law with a second moment; attained for `p = 2`.
4. `loop_price_excess`: §5's identity, and `≤ τ²/(1 − z)` for `p = 2`.
5. `loop_gamma_factor`: distribution layer, `E U^(2−p)/E U^(1−p) = 1 − (p − 1)τ²`.
