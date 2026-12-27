# When is the fitted factor worth it, for any noise covariance (Finding 129)

2026-12-22, steps 1–3 of `paper/journal/SERIES.md`, "Article 2: a more ambitious lead". Proved by hand; in Lean only Theorem C and the number 0.8399 (`Credibility/Distribution/SwitchNormal.lean`, 2026-12-27), not the limits.
Numbers: S203 (`studies/runs/worth-limit.py`); first evidence S202. Literature: `studies/literature.md` §10co.

**In words.** When the variance between cohorts is small, the correction the fitted rate makes to the portfolio average is
proportional to `τ²`: the data give its direction, the fit only its size. Losing or gaining is then the question how well one number, `τ²`,
is estimated. With enough cohorts everything depends on `h = τ²/sd(τ̂²)`, and the fit (truncated at 0) wins when `h > 0.84`.
An actuary does not know `h`. Testing for it and switching to the average is not better than always fitting, which can
lose at most half a squared standard error of `τ̂²`.

## Setting

`y = μ1 + u + e`, `Cov u = τ²I`, `Cov e = Σ ≻ 0`, `K = Σ + τ²I`, levels `θ = μ1 + u`.
`P = Σ⁻¹ − Σ⁻¹11ᵀΣ⁻¹/(1ᵀΣ⁻¹1)`, so `P1 = 0`, `PΣP = P`. Rule with factor parameter `t`: `f(t)`, the BLUP of `θ` with `τ² = t`;
`f(0) = μ̂₀1` is the **portfolio average**, with weights `∝ Σ⁻¹1` (not the volumes when cohorts are correlated).
`τ̂² = yᵀAy − tr(AΣ)`, `A` symmetric, `A1 = 0`, `tr A = 1` (unbiased); `s² = Var τ̂²`; `h = τ²/s`; the fit uses `τ̂²₊ = max(τ̂², 0)`.
For cohort `j`: `priceⱼ = MSEⱼ(f(τ̂²₊)) − MSEⱼ(f(τ²))`, `gainⱼ = MSEⱼ(f(0)) − MSEⱼ(f(τ²))`.

`Z ~ N(0,1)`, `ρ(h) = E(max(h + Z, 0) − h)² = h²Φ(−h) + Φ(h) − hφ(h)`, `R(h) = ρ(h)/h²`.
`ρ' = 2hΦ(−h) > 0`, so `ρ` rises from `1/2` to `1`; `ρ(h) − h²` falls from `1/2`, and is zero at `h* = 0.8399` only.

**Exact identity.** `P_t = P(I + tP)⁻¹`, hence `f(t) − f(0) = t·g(t)`, `g(t) = ΣP²(I + tP)⁻¹y`. Put `X = g(0) = ΣP²y`, `vⱼ² = E Xⱼ²`.

## Theorem A (normal data; every cohort, every `Σ`)

Let `u`, `e` be normal and `ε = max(s‖P‖, ‖B‖/‖B‖_F)`, `B = K^{1/2}AK^{1/2}`. For every `H`, uniformly over `J`, `Σ`, `A`, all cohorts `j` with `vⱼ > 0` and `0 ≤ h ≤ H`,
as `ε → 0`:

`priceⱼ = (ρ(h) + o(1))·s²vⱼ²`,  `gainⱼ = (h² + o(1))·s²vⱼ²`.

So `priceⱼ/gainⱼ → R(h)` (uniformly on `[h₀, H]`, `h₀ > 0`), and the same for any non-negative weighting of the cohorts.
For the estimator `A = P²/tr P²` (locally best at `τ² = 0`; classical weights for independent cohorts at `τ² = 0`) both parts of `ε → 0` follow from the single condition

`κ = ‖P‖²/tr P² → 0`.

For many independent cohorts `1/κ ≈ Σw²/max w²`: an **effective number of cohorts**. One cohort that dominates the volume breaks it; correlation enters only through `P`.

*Proof.*
1. *Only squared distances.* `f(t) − f(0)` and `τ̂²` are functions of the contrasts of `y`; the BLUP's error is uncorrelated with them, hence independent.
   So `priceⱼ = E(f(τ̂²₊) − f(τ²))ⱼ²`, `gainⱼ = E(f(0) − f(τ²))ⱼ²` (Finding 128 (a)).
2. *Linear part, uniformly in `j`.* `Xⱼ = bᵀPy` with `b = PΣeⱼ`, and `gⱼ'(t) = −bᵀP²(I + tP)⁻²y`. `Cov(Py) = P + τ²P²` commutes with `P`, so
   `‖gⱼ'(t)‖₂ ≤ ‖P(I + tP)⁻²‖·vⱼ ≤ ‖P‖vⱼ`. Normal variables have all `L^p` norms bounded by the `L²` norm, so `‖sup_{t≤T}|gⱼ(t) − Xⱼ|‖_p ≤ C_p T‖P‖vⱼ`.
   `(τ̂² − τ²)/s` is a normalised quadratic form in normals, with exponential tails free of `Σ`. Summing over `2^{k−1}s < τ̂²₊ ≤ 2^k s` gives
   `f(τ̂²₊)ⱼ − f(τ²)ⱼ = (τ̂²₊ − τ²)Xⱼ + O_{L²}(s vⱼ·s‖P‖)` and `(f(τ²) − f(0))ⱼ = τ²Xⱼ + O_{L²}(s vⱼ·s‖P‖)`, constants depending on `H` only.
3. *Independence, also for a cohort with much volume.* Write `τ̂² − τ² = zᵀBz − tr B`, `z ~ N(0, I)`, `Xⱼ/vⱼ = gᵀz`, `|g| = 1`. Removing the direction `g` from the form changes it by at most
   `C‖B‖ ≤ Cε‖B‖_F` in `L²`, and what is left is independent of `Xⱼ`. So `E(τ̂²₊ − τ²)²Xⱼ² = vⱼ²(E(τ̂²₊ − τ²)² + O(ε)s²)`. No condition on the cohort's share is needed beyond `ε → 0`.
4. *Limit.* `s² = 2‖B‖_F²` and `‖B‖/‖B‖_F → 0` give `(τ̂² − τ²)/s → N(0, 1)` (Lindeberg on the eigenvalues), with bounded moments, so `E(τ̂²₊ − τ²)²/s² → ρ(h)`.
5. *One condition.* For `A = P²/tr P²`: `‖B‖` is the top eigenvalue of `P(I + τ²P)/tr P²`, and `2/tr P² ≤ s² ≤ 2(1 + τ²‖P‖)²/tr P²`. With `x = s‖P‖`, `x ≤ √(2κ)(1 + Hx)`, so `x = O(√κ)`; and
   `‖B‖/‖B‖_F ≤ (1 + Hx)√κ`. ∎

**Estimated noise scale.** If `Σ = σ²D` with `D` known and `σ̂²` independent of `y`, `nσ̂²/σ² ~ χ²_n`, the theorem holds with `s` the sd including `σ̂²`, if also `n → ∞` and `s‖P‖ → 0` (follows from `(J − 1)κ/n → 0`; `σ̂²` must be independent of the levels too; written out in article 2, Appendix A): the weights of the average do not depend on `σ̂²`, and the
relative error `O(n^{−1/2})` of `σ̂²` in `X` is of lower order. This covers Theorem 7.2 of article 2: there the truncated border in units of the actual sd is about `h = 0.45, 0.64, 0.71` for `J = 6, 30, 100` (from its rounded table), below `0.84`.
**A whole estimated covariance table** is not covered here: see [`worth-estimated-table.md`](worth-estimated-table.md) (Finding 131).

## Theorem B (any claims law)

`y − μ1 = Gζ` with `GGᵀ = K` and `ζ` independent, standardised, moments up to a high enough order (18 suffices for the bounds used) bounded by `M`; `s` the **actual** sd of `τ̂²`, `s ≥ c‖B‖_F`, `B = GᵀAG`.

- *Portfolio, any `Σ`, squared distances.* For weights `qⱼ ≥ 0`: `Σqⱼ E(f(τ̂²₊) − f(τ²))ⱼ² / Σqⱼ E(f(0) − f(τ²))ⱼ² → R(h)` if `ε → 0` and `‖M_q‖/tr M_q → 0`, `M_q` the covariance of `(√qⱼ Xⱼ)`.
  *Proof:* step 2 with Rosenthal bounds in place of normal ones; the central limit theorem for `ζᵀBζ − tr B`, diagonal and off-diagonal part *together* (added in the check of 2026-12-22; the earlier text cited de Jong 1987, which covers the off-diagonal part only):
  replace the pairs `(ζᵢ, ζᵢ² − 1)` one by one by normal pairs with the same covariance. The form is linear in each pair, so each step changes a smooth test function by at most `C(Σₖbᵢₖ²/s²)^{3/2}`, in all `≤ C‖B‖/s → 0` (`Σₖbᵢₖ² ≤ ‖B‖²`).
  What is left is a normal quadratic form with the zero-diagonal matrix `B°`, plus a linear form `dᵀg`, plus an independent normal variable; its cumulants of order `r ≥ 3` are at most `C_r‖B°‖^{r−2}(‖B°‖_F² + |d|²) ≪ s^r`, so it is normal in the limit. And
  `Y = ΣqⱼXⱼ²/EY`-normalised has `Var Y ≤ C‖M_q‖/tr M_q → 0`, so it can be replaced by 1. No independence of `Xⱼ` and `τ̂²` is needed.
- *Independent cohorts, true MSE.* With volumes within a fixed ratio and `A = P²/tr P²`, also `priceⱼ/gainⱼ → R(h)` for every cohort as `J → ∞`. The cross term `2E(f(τ̂²₊) − f(τ²))ⱼ(f(τ²) − θ)ⱼ`, zero for normal data, is `O(s^{5/2})vⱼ²` against `s²vⱼ²`:
  leave out the one or two cohorts in each product; `τ̂²` moves by `O(1/J) = O(s²)`, and the kink at 0 is met with probability `O(s)`.
- *Not proved:* that the cross term vanishes for skewed **correlated** data (in S202 the MSE ratios behaved as for normal data).

**Counterexample: "every cohort, any correlation, any law" is false.** If `corr(τ̂², Xⱼ) → r ≠ 0`, the limit for cohort `j` is `R(h) + r²E[(max(h+Z,0) − h)²(Z² − 1)]/h²`. That needs skewed claims and a cohort whose correction is spread over many cohorts:
`y₀ = ζ₀`; `yᵢ = ζᵢ − cζ₀`, `ζᵢ` skewed for half of the others; `yᵢ = ζᵢ` normal for the rest; `c²J = 12`, so `κ → 0`. Gamma errors with skewness 2.8 give `r = 0.42` and limit 1.28 instead of 1 at `h = 0.84`. (**Corrected 2026-12-26:** these are the values at `J = 100 000`; the limits are 0.43 and 1.30.)
It is an asymptotic corner: simulated ratio 0.68 (`J = 2500`), 0.94 (`20 000`), 1.10 (`100 000`); normal errors 0.74, 0.92, 0.95. Logged, not chased.

## The usable version: what a rule with an estimated `h` promises

**Prior art (2026-12-26):** Hjort (1994, §§3–4) has this one-dimensional problem, with 0.8399 as the border and the risk of a rule that tests first (`studies/literature.md` §10dw).

By Theorem A the choice is, in the limit, a known one-dimensional problem: `T = τ̂²/ŝ ~ N(h, 1)`, `h ≥ 0`; a rule replaces `h` by `a(T)`; its price in units of `s²vⱼ²` is `E(a(T) − h)²`. Average `a = 0`, fit `a = max(T, 0)`,
switch at `c`: `a = T·1{T > c}`, a pre-test (hard threshold) estimator. For normal data `ŝ² = 2tr(AK̂AK̂)`, `K̂ = Σ + τ̂²₊I`, has `ŝ/s → 1` (relative error at most `τ̂²‖P‖`), so estimating the standard error does not change the limit.

**Theorem C.** (i) *Always fit:* in the limit it costs at most `1/2` more than the average (at `h = 0`), and its price never exceeds 1. The average costs `h²`, without bound. (ii) *Every switch:* for each `c > 0` there is one `h_c < c/2` such that switching beats always fitting for `h < h_c` and loses for `h > h_c`. So no cut-off dominates always fitting.

*Proof.* (i) is the monotonicity of `ρ` and `ρ − h²`. (ii) They differ when `0 < T < c`: switch minus fit is `E[T(2h − T)1{0<T<c}]`, with the sign of `2h − m(h)`, `m(h)` the mean of the density `∝ tφ(t)e^{ht}` on `(0, c)`.
`m'` is its variance, at most 1 since the log-density has second derivative `≤ −1` (Brascamp–Lieb); so `2h − m(h)` increases strictly, is negative at 0 and positive at `c/2`. ∎
*Shorter (the Lean proof):* the difference is `φ(h)F(h)`, `F(h) = ∫₀ᶜ x(2h − x)e^{hx − x²/2}dx`, and `F′(h) = c²e^{hc − c²/2} + h∫₀ᶜ x²e^{hx − x²/2}dx > 0` for `h ≥ 0`, since `d/dx(x²e^{hx − x²/2}) = (2x + hx² − x³)e^{hx − x²/2}`. No variance bound needed.

| switch at `c` | better than always fitting only for `h <` | largest price (always fit: 1.00) | largest loss against the better of fit and average (always fit: 0.50) |
|---|---|---|---|
| 0.84 | 0.28 | 1.14 | 0.46 |
| 1.28 | 0.41 | 1.50 | 0.56 |
| 1.645 (a 5 % test of `τ² = 0`) | 0.51 | 1.95 | 0.99 |
| 2.48 (95 % sure that `h > 0.84`) | 0.70 | 3.59 | 2.60 |

The best cut-off by the last column is 1.12, with 0.42: hardly better than 0.50. (All numerical, from the closed form.)

**With few cohorts** (S203, independent, volumes 1:10): always fitting cost at most 0.46 more than the average, at `h = 0`, for `J = 30, 100, 300`, normal and skewed. From `h = 0.5` up switching at 0.84 was no better than always fitting in any row. (**Corrected 2026-12-26:** three skewed rows show nothing. With gamma levels `h` cannot exceed 0.99 in the portfolio of 30 and 1.72 in that of 100, so the rows "30, `h = 1`", "30, `h = 2`" and "100, `h = 2`" ran at another `h`; `worth-limit.py` does not check this.)
**The standard error is the weak point for skewed claims.** With skewness 2.8 the robust one (independent cohorts: the squared cohort contributions) had median 0.3–0.6, 0.6 and 0.8 times the real sd at `J = 30, 100, 300`. For correlated skewed data there is no standard error here at all. "Always fit" does not need one.

## Independent check (2026-12-22, by another session of the same AI)

Theorems A and C and the counterexample's limit formula: every step re-derived, no error. `studies/runs/worth-proof-check.py` (separate code): the identities and the inequalities of steps 2 and 5 in 400 random worlds, and Theorem C's table, reproduced.
Theorem B, portfolio part: the central limit step was incomplete, repaired above. Theorem B, independent cohorts, true MSE: the proof is a sketch and was **not** verified in detail; do not cite it as proved.

**Rule for an actuary.** Fit, truncate at zero, and do not test first. Report `τ̂²/ŝ` as information about how much the factor may be worth, not as a switch.
