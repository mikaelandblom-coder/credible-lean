# A damped estimated covariance table: when it beats the average, and how much to damp (Finding 132)

2026-12-22. Closes "Open" (ii) of [`worth-estimated-table.md`](worth-estimated-table.md) (Finding 131), and (i) in part. Theorem 1 and Corollary 2 are in Lean (`Credibility/Price/DampedTable.lean`); the rest by hand.
Numbers: S208 (`studies/runs/worth-damped.py`). Literature: `studies/literature.md` §10cq.

**In words.** The fitted rate moves the average towards the cohorts' own means. The move helps as long as the working table does not state the
variance of any *difference* between cohorts at less than half its true value. Damping keeps a floor under those variances, so damping halfway is
enough for independent cohorts with known variances, however few the periods. How much damping is *best* depends on the shape of the correlations, not only on their size, so no
formula in `J/n` and the average correlation can find it. Leaving out one period at a time can.

## Setting

`y` the `J` cohort means, `Cov y = K = Σ + tI`, `t = τ²`. Working covariance `K̂ = V̂ + t̂I ≻ 0`, `V̂` any table independent of `y`; `P̂` its contrast matrix
(`P̂ = K̂⁻¹ − K̂⁻¹11ᵀK̂⁻¹/(1ᵀK̂⁻¹1)`, so `P̂1 = 0`, `P̂K̂P̂ = P̂`). Average `m = aᵀy`, `Σaⱼ = 1`, `a` any weights (they may depend on `K̂`). Fit: `f = m1 + t̂P̂y`; with the GLS weights of `K̂` this is the BLUP on `K̂`.
MSE is summed over the cohorts with equal weight. Not covered here: volume-weighted MSE, and the blend with one `zⱼ` per cohort (the app's rate; see "The blend" at the end).

## Theorem 1 (any table, any noise covariance; first and second moments only)

(a) `MSE(f) − MSE(m) = t̂² tr(P̂KP̂) − 2t̂t tr P̂`, given `K̂`. The choice of the average and the choice of the table are separate problems.
(b) If `Var(cᵀy) ≤ 2(t/t̂)·cᵀK̂c` for every contrast `c` (`Σcⱼ = 0`), the fit is no worse than the average. If `>` for every contrast `c ≠ 0`, it is worse.
With the right `t`: **no difference may have more than twice the variance the table gives it.** Noise shared equally by all cohorts drops out.

*Proof.* `f − θ = (m1 − θ) + t̂P̂y`. `Cov(P̂y, θ) = tP̂`, `Cov(P̂y, m) = P̂Ka`, and `Σⱼ(P̂Ka)ⱼ = 1ᵀP̂Ka = 0`: the cross term with the average vanishes in the sum. This is (a).
The rows of `P̂` are contrasts, so (b)'s condition gives `tr(P̂KP̂) ≤ 2(t/t̂) tr(P̂K̂P̂) = 2(t/t̂) tr P̂`. ∎

For a single cohort the cross term `2t̂(P̂Ka)ⱼ` stays; it is zero when the level is known, and then (b) holds for every cohort.

## Corollary 2 (damping; `t` known, `K̂ = θΣ̂ + (1 − θ)D + tI`, `Σ̂ ⪰ 0` any estimate, `D = diag Σ` known)

`K̂ ⪰ (1 − θ)D + tI` whatever `Σ̂` is. So for every `J`, `T`, volume profile and claims law (`Σ̂` independent of `y`):

- *Independent cohorts:* the fit wins if `t ≥ (2θ − 1)·maxⱼvⱼ`, that is if the noisiest cohort has `z ≥ 1 − 1/(2θ)`. **For `θ ≤ 1/2` it never loses.**
- *Equal variances and correlation `ρ`:* it wins if `z ≥ 1 − 1/(2θ − ρ)`; always for `θ ≤ (1 + ρ)/2`.
- *Any `Σ`:* it wins if `cᵀΣc ≤ 2(1 − θ)cᵀDc + t|c|²` for all contrasts. A strong factor with unequal loadings can break this even at `θ = 1/2`.

The bounds cannot be improved for all `Σ̂`: with `Σ̂ = v11ᵀ` (right variances, all correlations 1) the fit loses as soon as `z` is below them, for every `J ≥ 2` (Lean, `lt_sumMse_damped_equicorr`).
The first is also the exact border for an estimated table when `J/n → ∞` (below). For fixed `J/n → γ`, equal independent cohorts, noise variance 1, the border solves `(1 + t)m₂(s) = 2θm₁(s)`, `s = (1 − θ + t)/θ`, with Finding 131's `m₁`, `m₂`.

| border in `z` | `J/n` = 0.2 | 0.5 | 1 | 2 | 4 | bound, any `J/n` |
|---|---|---|---|---|---|---|
| `θ` = 1 | 0 | 0.18 | 0.33 | 0.43 | 0.48 | 0.50 |
| 0.8 | 0 | 0 | 0.17 | 0.29 | 0.34 | 0.38 |
| 0.6 | 0 | 0 | 0 | 0.05 | 0.13 | 0.17 |
| 0.5 | 0 | 0 | 0 | 0 | 0 | 0 |

## Claim 3 (few periods: each cohort's variance is estimated too)

Damping does not repair the diagonal. Normal data, equal variances and correlation `ρ`, `n = T − 1` fixed, `J → ∞`, `t` known. The sample part has rank at most `n` and is lost in the limit, so with `d ~ χ²_n/n`:

`(excess per cohort)/t² → (1 − ρ + t)E((1 − θ)d + t)⁻² − 2E((1 − θ)d + t)⁻¹`.

For small `z` (`n > 4`; `E d⁻¹ = n/(n − 2)`, `E d⁻² = n²/((n − 2)(n − 4))`): the fit wins iff **`1 − θ > (1 − ρ)n/(2(n − 4))`**, and the best damping is `1 − θ = (1 − ρ)n/(n − 4)`, at most 1.
So for independent cohorts even the diagonal table (`θ = 0`) needs `n > 8`, ten periods; with `T = 5` it needs `z > 0.15`. Few periods call for variances pooled over cohorts, not only for damping.

*Proof.* On contrasts `K` is `(1 − ρ + t)I`; `K̂` differs from its diagonal part by rank at most `n` and `K̂ ⪰ tI`, so both traces change by `O(n/t²)` out of `J`; law of large numbers. ∎ (`t → 0` is taken after `J → ∞`.)

## Claim 4 (the best `θ`)

By Theorem 1(a) with `t̂ = t` the best table is the one whose inverse is closest to that of `K` in the loss `tr((P̂ − P)K(P̂ − P))`, `P` that of `K`. It depends on `z` and on the whole `Σ`:

- *Large portfolios, any `Σ`* (deterministic equivalent for sample covariance matrices; with known variances): with `S`, `A`, `K_c` the matrices `Σ`, `(1 − θ)D + tI`, `K` on the contrasts, `δ = tr(SG)/n`, `G = (aS + A)⁻¹`, `a = θ/(1 + θδ)`,
  `excess/t² ≈ tr(GK_cG) + b·tr(GSG) − 2 tr G`, `b = a²q₁/(n − a²q₂)`, `q₁ = tr(SGK_cG)`, `q₂ = tr(SGSG)`. This also answers Finding 131's open point (i), Claim 3 for general `Σ` with shared noise. Standard method, the limit not proved here; within 0.08 (`T = 20`) and 0.02 (`T = 60`) of simulation at `J = 30`, on a scale where the best possible is −1.
- *Very many cohorts, `n` fixed, known equal variances, `Σ` bounded on contrasts:* best `θ → ρ̄`, the average correlation (if `ρ̄ ≥ 0`), whatever `z` and `n` (same rank argument: `1 − θ + t` should be the average of `K` over the contrasts, `1 − ρ̄ + t`). The approach is slow.
- *`J/n`, `z` and the average squared correlation do not determine it* (counterexample, `J = 30`, `T = 20`, `z = 0.3`, average square 0.09): best `θ` = 0.22 for equal correlations, 0.29 for one factor with mixed signs, 0.53 for three blocks, 0.92 for correlations without structure.
- *It depends on `z`*, usually mildly (0.23, 0.17, 0.10 at `z` = 0.1, 0.3, 0.6 for equal correlations, `J = 30`, `T = 10`).
- *The curve is flat near the best and steep towards 1:* in these worlds `θ = 1/2` keeps 76–100 % of the best gain (known variances).

## The app's rule (`dampRule`)

`θ̂ = r̄²/(r̄² + (1 − r̄²)²/(T − 1))`, `r̄` the average correlation *with sign*. It is the best shrinkage of the correlation **table** (`Damping.bestTheta_optimal`), not of its inverse. Against the best `θ`:

- It ignores `J` and goes to 1 with `T`: at `ρ = 0.3`, `J = 30`, `T = 60` it gives 0.87, the best is 0.36.
- Correlations of mixed sign cancel in `r̄`: it then drops them all (`θ̂ ≈ 0`) although the best is 0.2 to 0.5 for one factor and 0.6 to 0.99 without structure.
- In fitted portfolios the cost is small when all correlations are positive and larger with mixed signs (table below).

## A rule without a formula: leave out one period

For each period `s`: `P̂₋ₛ(θ)` from the other periods, and `xₛ = √((T − 1)/T)·(Yₛ − Ȳ₋ₛ)`, scaled so that `Cov xₛ = Σ`. Choose the `θ` that minimises

`C(θ) = (1/T)Σₛ [|P̂₋ₛxₛ|² + t̂ tr P̂₋ₛ²] − 2(1/T)Σₛ tr P̂₋ₛ`.

*For normal data `C(θ)` with `t̂ = t` is exactly unbiased for the excess (divided by `t²`) of a table made from one period less*, for every `Σ`: `xₛ` is independent of `P̂₋ₛ`, so `E|P̂₋ₛxₛ|² = E tr(P̂₋ₛΣP̂₋ₛ)`; use Theorem 1(a). No tuning constant.
(Known idea: cross-validated shrinkage of a covariance matrix; here the loss is the rate's own.) It needs proportional volumes; for skewed claims `xₛ` and `P̂₋ₛ` are only approximately independent.

S208, 36 fitted portfolios per row (6, 10, 30 cohorts; 5–60 periods; `z` = 0.1, 0.3, 0.6; volumes 1:10; normal; `τ̂²` estimated; volume-weighted average): MSE above that of the best fixed `θ`, mean / largest, in %.

| noise | whole table | halfway | diagonal | app's rule | leave one period out |
|---|---|---|---|---|---|
| independent | 44 / 306 | 4.3 / 22 | 0.0 / 1 | 0.0 / 1 | 0.3 / 4 |
| equal 0.3 | 25 / 144 | 1.9 / 7 | 0.1 / 2 | 2.3 / 6 | 0.7 / 3 |
| one factor, positive | 21 / 121 | 1.5 / 9 | 0.5 / 3 | 1.5 / 5 | 0.7 / 3 |
| one factor, mixed signs | 25 / 171 | 1.4 / 14 | 7.1 / 21 | 6.0 / 20 | 0.7 / 4 |

At `z = 0.1` hardly any rule beat the volume average (1 case of 48 at most): there the price is that of `τ̂²` (Findings 128, 129), which damping does not touch. At `z ≥ 0.3` every damped rule beat it in at least 95 of 96 cases.
These are rankings in the worlds visited, simulated with 80 to 400 portfolios per case; differences of a percent or two are noise.

**Rule for an actuary.** Never use the table undamped. Without computation: halfway is a good default (with five periods it still cost up to 22 % against the best), and the plain diagonal was as good when all cohorts rise and fall together. With computation: choose the damping by leaving out one period at a time. With fewer than ten periods also pool the variances.

**The blend** (one `zⱼ` per cohort, what the app shows; Finding 196, `Credibility/Price/DampedBlend.lean`, S241). Theorem 1(b) does not carry over as it stands. The sum keeps a term `2wᵀKa`, `w = z − (Σzᵢ)a`: the covariance of the average with the differences.
It is zero for every `K` exactly when the average is weighted by credibility, `a ∝ z`; then the factor-two condition, and "halfway never loses" for independent cohorts, hold for the blend too. For any other average no condition on differences is enough.
The app's GLS average can therefore lose where the fitted rate cannot; the losses found are small (1.7 % in an example made for it, under 1 % in S241). The protected average is often the dearer one with correlated cohorts, so this is no reason to switch.

**Open.** (i) Skewed claims. (ii) Volume-weighted MSE of the fitted rate (for the blend: 196 covers any weights).
