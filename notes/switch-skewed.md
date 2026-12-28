# Always fit or test first, for skewed claims: the sum over independent cohorts

2026-12-28. By hand; simulation S262. **Exploration** until the gate of `notes/prior-art-gate.md` is passed. Answers article 2's open question 1 for independent cohorts, in the limit. Extends Finding 129 (b), which had the fitted rate only, and by a sketch.

**In words.** With skewed claims the error of a cohort's best rate and the error of the fitted `τ̂²` can be linked, so the price has a cross term that normal data lack. Weighted by volume and summed, it is a sum of many small independent terms, about `√κ` times smaller than the price. That holds whatever decides between fitting and the average. So for many cohorts skewed claims change the standard error `s` of `τ̂²`, and nothing else.

## Statement
`μ̂ⱼ = μ + b + Lⱼ + εⱼ`; the `Lⱼ` (variance `τ²`), `εⱼ` (known variance `1/wⱼ`) and `b` (a shock alike for all, may be 0) independent, mean 0. `Lⱼ/τ` and `εⱼ√wⱼ` have eighth moments at most `C₈`, and `Var(wⱼεⱼ²) ≥ c₀ > 0`. `W = Σwⱼ`, `S₂ = Σwⱼ²`, `S₃ = Σwⱼ³`, `ω = max wⱼ`, `a = ω/√S₂` (`a² ≈ κ`). `τ̂²` article 2's estimator with `Q = P²/tr P²`, `s` its actual sd, `h = τ²/s ≤ H`. `f(t)` the best rule computed as if `τ² = t`.
A *rule* is `f(A)` with any random `A`, `0 ≤ A ≤ τ̂²₊`, using the data in any way: always fitting `A = τ̂²₊`; the average `A = 0`; any test `A = τ̂²₊·1{passed}`.

**Theorem.** Uniformly over such portfolios and rules, as `a → 0`:
`Σⱼ wⱼ(mse fⱼ(A) − mse fⱼ(τ²)) = S₂·(E(A − τ²)² + o(s²))`.
*Consequences.* (1) Always fitting: `ρ(h)`; the average: `h²`; in units of `s²S₂`. The border is 0.84 as for normal data. (2) A test `τ̂²/ŝ > c` with `ŝ/s → 1` in probability: `ρ_c(h)`; so article 2's Theorem 5.1 (b), (c) hold: it beats always fitting only for `h` below `h_c < c/2`. If `ŝ/s → r`, the same with `rc` for `c`. (3) The robust `ŝ² = Σ Qⱼⱼ²(dⱼ² − 1/wⱼ − τ̂²₊)²`, `dⱼ = μ̂ⱼ − f(0)`, has `ŝ/s → 1`.

## Proof
Put `xⱼ = Lⱼ + εⱼ`, `x̄ = Σwx/W`; `b` drops out of every contrast and is independent of them, so it adds nothing to the price. `C` depends on `H, C₈, c₀`.
1. *Sizes.* `Σwⱼ²(xⱼ − x̄)²` differs from `Σwⱼ²xⱼ²` by terms with `L⁴` norm at most `C√(ω/W)√S₂`, and `ω/W ≤ a²`, as `S₂ ≤ ωW`; `tr P² = S₂(1 + O(a))`. So `s` is between `c/√S₂` and `C(1 + τ²ω)/√S₂`; with `τ² ≤ Hs` this gives `sω ≤ Ca`, `τ²ω ≤ Ca`. `(τ̂² − τ²)/s` has bounded `L⁴` norm (Rosenthal) and tends to a standard normal (Lyapunov: `Σw^{2+δ}/S₂^{1+δ/2} ≤ a^δ`).
2. *The move.* `fⱼ(t) = m_t + zⱼ(t)(xⱼ − m_t)` up to the constant and `b`, `zⱼ(t) = twⱼ/(1 + twⱼ)`, `m_t` the mean of `x` with weights `wⱼ/(1 + twⱼ)`. As in step 2 of Theorem 4.1, `fⱼ(A) − fⱼ(τ²) = (A − τ²)Xⱼ + rest`, `Xⱼ = wⱼ(xⱼ − x̄) − Σᵢwᵢ²(xᵢ − x̄)/W`, the rest smaller by a factor `O(sω)`; here `|A − τ²| ≤ |τ̂²₊ − τ²| + τ²`, so its size is `O(s)` in `L⁴`.
3. *Squared part.* `V = ΣwⱼXⱼ²` has mean `S₂(1 + O(a))` and sd at most `C(√(Σwⱼ⁴) + aS₂) ≤ CaS₂`. So `E(A − τ²)²V = S₂(E(A − τ²)² + O(a)s²)`: only Cauchy–Schwarz, no independence of `A`.
4. *Cross part.* `D = ΣwⱼXⱼ(fⱼ(τ²) − μⱼ)` has mean 0 (the best rule's error is uncorrelated with contrasts), so `|E(A − τ²)D| ≤ Cs·sd(D)`. With `fⱼ(τ²) − μⱼ = −Lⱼ + zⱼxⱼ + (1 − zⱼ)m` the terms of `D` have sd at most: `Σwⱼ²xⱼLⱼ`: `Cτ√S₃`; `Σwⱼ²zⱼxⱼ²`: `Cτ²√(Σwⱼ⁴)`; those with `m`, `x̄` or `Σw²x/W`: `C√(S₃/W)` and `Cτ√S₃`. Against `sS₂ ≥ c√S₂`: `τ√(S₃/S₂) ≤ √(τ²ω) ≤ C√a`; `τ²ω ≤ Ca`; `√(S₃/(WS₂)) ≤ √(ω/W) ≤ a`. So the cross part is `O(√a)s²S₂`.
5. *The rest in the cross part.* Write it as `∫` from `τ²` to `A` of `ΣⱼwⱼXⱼ′(t)(fⱼ(τ²) − μⱼ)dt` twice over: every derivative in `t` brings a further factor at most `wⱼ ≤ ω`, so step 4's bounds hold with a further `ω` and the length of the interval is `O(s)`: smaller by `sω ≤ Ca`. (For `t > 0`, `wⱼ/(1 + twⱼ) ≤ wⱼ`; large `τ̂²` by its `L⁴` norm.)
6. *Consequence (2)*: `A/s = ĥ·1{ĥ > c}` up to an event of vanishing probability; squares are uniformly integrable. *(3)*: `Σwⱼ⁴(xⱼ² − 1/wⱼ)²` has mean of order `S₂` and its deviation is small in `L¹` as `Σwⱼ⁴/S₂² ≤ a²`; replacing `dⱼ` by `xⱼ` and `τ̂²₊` by 0 costs `O(a)`. ∎

## Limits
- *Summed and weighted by volume.* A single cohort: for independent cohorts of similar size it should hold too (S262 sums do not test it); a very small cohort can fail, since its correction is mostly the common term `Σw²x/W`, which skewed claims link to `τ̂²`. With other weights than volumes, many tiny cohorts can break it.
- *Independent cohorts* (or one shock alike for all). Other correlation is open.
- *Known noise variances.* Estimated ones are open.
- *A limit, and slow:* with skewness 2.8 the prices at 100 cohorts are far below their limits (S262), and the order-`J^{-1/2}` cross term is only one of several corrections of that order.
- *Bounded eighth moments relative to the variance:* excludes rare huge claims in small cohorts, where a cohort's mean is itself very skewed (article 2, open question 4).
