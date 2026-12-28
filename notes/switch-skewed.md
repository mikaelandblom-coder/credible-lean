# Always fit or test first, for skewed claims: the sum over independent cohorts

2026-12-28. By hand; simulation S262. Finding 207; prior-art gate passed the same day; article 2, Theorem 5.2 (its proof in Appendix A is the current one, with a shorter step 4 and the condition in `κ`). Answers article 2's open question 1 for independent cohorts, in the limit. Extends Finding 129 (b), which had the fitted rate only, and by a sketch.

**In words.** With skewed claims the error of a cohort's best rate and the error of the fitted `τ̂²` can be linked, so the price has a cross term that normal data lack. Weighted by volume and summed, it is a sum of many small terms that partly cancel, and it is small against the price when no cohort dominates, whatever decides between fitting and the average. So for many independent cohorts with known noise variances, skewed claims change the summed prices only through the standard error `s` of `τ̂²`.

*Reviewed* by the `sceptic` agent, 2026-12-28: no counterexample. It found one wrong statement (I had written that the cross term is `√κ` times the price for any rule; proved is `κ^{1/4}`, and a rule built to exploit it, `A = τ̂²₊·1{D > 0}`, did follow `κ^{1/4}` in its simulation up to 40,000 cohorts, while always fitting looked like `√κ`) and gaps in steps 2, 5 and for the shock `b`. All repaired below, and the repairs rederived by hand.

## Statement
`μ̂ⱼ = μ + b + Lⱼ + εⱼ`; the `Lⱼ` (variance `τ²`), `εⱼ` (known variance `1/wⱼ`) and `b` (a shock alike for all, may be 0) independent, mean 0. `Lⱼ/τ` and `εⱼ√wⱼ` have eighth moments at most `C₈`, and `Var(wⱼεⱼ²) ≥ c₀ > 0`. `W = Σwⱼ`, `S₂ = Σwⱼ²`, `S₃ = Σwⱼ³`, `ω = max wⱼ`, `a = ω/√S₂` (`a² ≈ κ`). `τ̂²` article 2's estimator with `Q = P²/tr P²`, `s` its actual sd, `h = τ²/s ≤ H`. `f(t)` the best rule computed as if `τ² = t`.
A *rule* is `f(A)` with any random `A`, `0 ≤ A ≤ τ̂²₊`, using the data in any way: always fitting `A = τ̂²₊`; the average `A = 0`; any test `A = τ̂²₊·1{passed}`.

**Theorem.** Uniformly over such portfolios and rules, as `a → 0`:
`Σⱼ wⱼ(mse fⱼ(A) − mse fⱼ(τ²)) = S₂·(E(A − τ²)² + o(s²))`.
*Consequences.* (1) Always fitting: `ρ(h)`; the average: `h²`; in units of `s²S₂`. The border is 0.84 as for normal data. (2) A test `τ̂²/ŝ > c` with `ŝ/s → 1` in probability: `ρ_c(h)`; so article 2's Theorem 5.1 (b), (c) hold: it beats always fitting only for `h` below `h_c < c/2`. If `ŝ/s → r`, the same with `rc` for `c`. (3) The robust `ŝ² = Σ Qⱼⱼ²(dⱼ² − 1/wⱼ − τ̂²₊)²`, `dⱼ = μ̂ⱼ − f(0)`, has `ŝ/s → 1`.

## Proof
`Δ = diag(1/wⱼ)`, `x = L + ε`, `P` the GLS contrast matrix of `Δ` (the same as with the shock), `P_t = P(I + tP)⁻¹`; `PΔP = P`, `f(t) = μ̂ − ΔP_tμ̂`, `‖P‖ ≤ ω`. `‖v‖_w² = Σwⱼvⱼ²`. `C` depends on `H, C₈, c₀`.
1. *Sizes.* `S₂ ≤ ωW`, so `ω/W ≤ a²`, and `tr P² = S₂(1 + O(a))`. `s ≤ C(1 + τ²ω)/√S₂` and `τ² ≤ Hs` give `sω ≤ Ca` and `τ²ω ≤ Ca` for small `a`; then `s ≥ c/√S₂`, because `Σwⱼ²(xⱼ − x̄)²` differs from `Σwⱼ²xⱼ²` by at most `Ca√S₂` in `L⁴`. `(τ̂² − τ²)/s` has a bounded `L⁴` norm (Rosenthal) and tends to a standard normal (Lyapunov: `Σw^{2+δ}/S₂^{1+δ/2} ≤ a^δ`).
2. *The shock and the level cancel for every `A`:* `Σwⱼ(fⱼ(t) − fⱼ(0)) = 1ᵀ(P − P_t)μ̂ = 0` for every data set. So `μ + b` drops out of the summed price, even if `A` depends on it. (This needs the volume weights.)
3. *The move.* With `X = ΔP²x` and `V = ‖X‖_w² = xᵀP³x`: for every data set and `A`, `‖f(A) − f(τ²) − (A − τ²)X‖_w ≤ |A − τ²|·min(1, 2ω·max(A, τ²))·√V`, since `P` commutes with `P_t` and `|1/((1 + τ²p)(1 + Ap)) − 1| ≤ min(1, (A + τ²)p)`. As `0 ≤ A ≤ τ̂²₊`, `|A − τ²| ≤ |τ̂² − τ²| + τ²` is `O(s)` in `L⁴`.
4. *Squared part.* `E V = tr P² + τ²tr P³ = S₂(1 + O(a))`, sd of `V` at most `CaS₂`. By Cauchy–Schwarz the summed squared move is `S₂(E(A − τ²)² + O(a)s²)`; no independence of `A` is used.
5. *Cross part, linear in the step.* `D_u = xᵀP_u²(−L + τ²P_τ₂x)`, `P_τ₂` for `P_t` at `t = τ²`. `E D_u = 0`: the best rule's error is uncorrelated with contrasts. The main form in `D₀` has squared Frobenius norm at most `τ²tr(P³ + τ²P⁴) ≤ Cτ²ω·tr P²`, so `sd(D₀) ≤ C√(τ²ω)√S₂ ≤ C√a·sS₂`, and `|E(A − τ²)D₀| ≤ C√a·s²S₂`.
6. *Cross part, the rest.* The whole cross part is `E∫D_u du` from `τ²` to `A`. With `M = max(τ̂²₊, τ²)` it differs from `E(A − τ²)D₀` by at most `∫₀^∞ ‖(M − u)₊‖₂‖D′_u‖₂du`. Here `‖D′_u‖₂ ≤ C·min(ω, 1/u)·√a·sS₂` as in step 5, and `‖(M − u)₊‖₂ ≤ C·min(s, s²/u)`. The integral is at most `C·sω·log(1/(sω))·√a·s²S₂`, smaller still.
7. *Consequence (2):* `A/s = ĥ·1{ĥ > c}` up to an event of vanishing probability, and squares are uniformly integrable. *(3):* `Σwⱼ⁴(xⱼ² − 1/wⱼ)²` has mean of order `S₂` and relative deviation `O(a)`, as `Σwⱼ⁴ ≤ a²S₂²`; replacing `dⱼ` by `xⱼ` and `τ̂²₊` by 0 costs `O(a)`. ∎

## Limits
- *Summed and weighted by volume.* A single cohort: plausible for fitting and tests among independent cohorts of similar size, but not proved nor simulated, and not for arbitrary `A`; a very small cohort does fail in an example (S263: price over gain 1.6 to 2.4 at `h` = 1), since its correction is mostly the common term `Σw²x/W`, which skewed claims link to `τ̂²`. With other weights than volumes, many tiny cohorts can break it.
- *Independent cohorts* (or one shock alike for all). Other correlation is open.
- *Known noise variances.* Estimated ones are open.
- *A limit, and slow:* with skewness 2.8 the prices at 100 cohorts are far below their limits (S262), and with volumes 1:1000 still at 10,000 cohorts (0.62 against 0.89 at `h` = 1.5), and the order-`J^{-1/2}` cross term is only one of several corrections of that order.
- *Bounded eighth moments relative to the variance:* excludes rare huge claims in small cohorts, where a cohort's mean is itself very skewed (article 2, open question 4).
