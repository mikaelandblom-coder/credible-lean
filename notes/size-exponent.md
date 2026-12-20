# Size in the noise: where it belongs, and what a wrong exponent costs

Exploration, 2026-12-20 (thread S184 → S189; part **B/E**, `notes/unification.md` §2). Question from S186's
*General* line: the bias–variance trade-off of a misspecified noise exponent as a function of company size.
Evidence: `studies/runs/article3-sizecurve.js` (S188, CAS data) and `studies/runs/sizeexp-theory.js` (S189,
synthetic worlds). Literature: `studies/literature.md` §10cf.

## 1. The answer in words

Size can enter the noise in two different places:

- **between companies**: a big company's year is less noisy than a small one's, but less than its premium
  ratio says (`σⱼ²` grows with company size `cⱼ`);
- **within a company**: across its own years, a year with more premium is less noisy.

The fitted rule `w^κ p` (S184) puts one exponent on both. The CAS data say they differ. Fitted separately
(S188), the within-company exponent is `κ_W ≈ 0.87–1.05` (bootstrap intervals contain 1) and the
between-company exponent is `κ_B ≈ 0.29–0.44`. So within a company the classical weights `w p` are right, and
size belongs only in `z`.

This explains the size pattern of S185–S187 exactly, through a three-term split of each company's error (§2):

- fixing `z` helps most for companies with moderate `z` (small and middle companies);
- wrong within-company weights hurt in proportion to `z²`, so the largest companies pay them in full;
- `w^κ p` gets `z` right and the within-company weights wrong: it wins for small companies and loses for large
  ones;
- `w p` does the opposite;
- the rule with both right (R6: weights `c_j^{κ_B − 1} w_js p_s`) loses nowhere in the synthetic check. On the
  data it never loses for large companies; see §4 for where it does lose.

Under a correct model with known moments, no rule beats the best one for any company (Finding 69's portfolio
version), so there is no crossover size. A crossover in held-out data is evidence of misspecification or of
fitting noise. §3 shows that fitting noise in the exponent cannot produce a sign change by size.

## 2. Exact statement (any law with these moments)

**Model.** Company `j`, years `t`, premiums `w_jt` (with `p_t` folded in), `X_jt = μ_j + e_jt` with
`E[e_jt | μ_j] = 0`, `Cov(e_jt, e_js | μ) = δ_ts σ_j²/w_jt`. The `σ_j²` are given numbers, e.g. a function of the
company's size: `σ_j² = σ² (c_j/c*)^{1−κ_B}`. Levels are uncorrelated, `Var μ_j = τ²`, and the collective mean `μ`
is known (§2.3 covers an estimated one). Write `W_j = Σ_t w_jt`, `N*_j = σ_j²/W_j`, `z*_j = τ²/(τ² + N*_j)`.
This is Finding 69's portfolio model with `σ̄_j² = σ_j²`: `K = diag(τ² + N*_j)`, `L = τ²I`.

**A rule.** Within-company weights `v_jt > 0`, `x̄_j^v = Σ v x / Σ v`, a factor `z_j`, prediction
`μ + z_j (x̄_j^v − μ)`. Its noise is `N_j^v = σ_j² Σ_t (v_jt²/w_jt) / (Σ_t v_jt)² ≥ N*_j`, with equality iff
`v ∝ w` (Cauchy–Schwarz).

**Three-term split.**

```
MSE_j(z, v) = τ² N*_j/(τ² + N*_j)  +  (τ² + N*_j)(z_j − z*_j)²  +  z_j² (N_j^v − N*_j)
                best (BLUP)           wrong z                       wrong within weights
```

Proof: `MSE = z²N^v + (1 − z)²τ²`; write `N^v = N* + (N^v − N*)` and complete the square in `z`. The second term is
`Blend.errVar = errVar bestZ + gap·(z − bestZ)²` (`Credibility/Core/Blend.lean:61`). The third is
`E[cellResid²]` in `VarianceBlend.mse_cellLin` (`Credibility/HigherMoments/VarianceBlend.lean:1071`), multiplied
by `z²`. Checked: S189 Part 3, a fixed rule in world E against Monte Carlo, worst gap 2.1 % over 75 companies.
That gap is Monte Carlo noise: 40 000 draws give 0.7 % standard error per company.

### 2.1 Which term matters where (second order)

Let `k = N*/τ²` be the noise-to-signal ratio and `Δ_j = log k̃_j − log k_j` the error of the rule's working ratio.
Then:

- wrong `z`: `(τ² + N*)(z − z*)² ≈ τ² z*(1 − z*)² Δ_j²`. Largest at `z* = 1/3`; it vanishes as `z* → 1` (and as
  `z* → 0`).
- wrong weights: `z²(N^v − N*) = z² N* (ρ_j − 1)`, with `ρ_j = N^v/N*`. Relative to the best MSE `z*N*` it is
  `≈ z (ρ_j − 1)`, so it grows with `z`. With a single exponent `κ` and lognormal premiums within the company
  (log-sd `s_j`), `ρ_j = exp((1 − κ)² s_j²)`; in general `ρ_j = E[w^{2κ−1}] E[w] / E[w^κ]²` over the company's
  years.

S189 world A (exponent 0.5 against true 0.4): the second-order form is within 0.99–1.35 of the exact excess.
For gross errors such as `κ = 1` against 0.4 it is only qualitative (off by up to ×5), so use the exact form.

### 2.2 The crossover

Compare R2 (`w^κ p`: `z` about right, weights `w^κ`) with R1 (`w p`: weights right, `z` from a common `σ²`). R2
beats R1 for company `j` exactly when

```
(τ² + N*_j)[(z1_j − z*_j)² − (z2_j − z*_j)²]  >  z2_j² (N_j^v − N*_j),
```

and to second order when `(1 − z_j)(Δ1_j² − Δ2_j²) > ρ_j − 1`. With R1's error `Δ1 ≈ (1 − κ_B) ℓ_j` (`ℓ_j` = log
distance of the company's size from where R1 is calibrated) and `Δ2 ≈ 0`, this reads roughly
`(1 − z_j)(1 − κ_B)² ℓ_j² > ρ_j − 1`. So:

- R2 wins where companies are far from R1's calibration point and not highly credible (small companies);
- R1 wins where `z → 1` and premiums move over the years (large companies).

There is no single crossover size. It depends on `z_j`, `ℓ_j` and the company's premium swings `s_j`. The rule
that removes both terms is R6.

### 2.3 Scores and the estimated collective mean

Any score that is a weighted sum of company errors (per company, premium-weighted) is a weighted sum of the three
terms. Premium weighting stresses the large companies, where the weighting term lives; that is why `w^κ p` loses
premium-weighted (S185–S186). With `μ` estimated by GLS, Finding 69's `bs_blend_optimal_of_levelNoise` keeps R6's
version optimal. The split above then gains `O(1/J)` cross terms, not written out here.

## 3. Is the fitted exponent worth its estimation variance? (question 2)

Under a correct power law, the exponent error `κ̂ − κ` gives `Δ_j ≈ ℓ_j (κ̂ − κ)` plus an intercept error. To
second order, company `j` pays `τ² z*(1 − z*)² ℓ_j² E(κ̂ − κ)²` with the fitted exponent and
`τ² z*(1 − z*)² ℓ_j² (κ0 − κ)²` with a fixed `κ0`. The size factor is the same in both, so:

**The fitted exponent beats a fixed one at every size, or loses at every size, according to whether
`E(κ̂ − κ)² < (κ0 − κ)²`.** So, to second order, estimation noise cannot produce a sign change by size.

The variance of S184's quasi-Poisson exponent is close to `(2 + γ₂)/(J (n − 1) s_ℓ²)`: `γ₂` the excess kurtosis of
the noise, `J` companies with `n` years, `s_ℓ²` the variance of log size over companies. S189:

| world | true κ | sd of κ̂, normal noise (formula) | sd, gamma(2) noise (formula) | fitted vs `w`, per company |
|---|---|---|---|---|
| A | 0.40 | 0.051 (0.051) | 0.077 (0.081) | −16 % |
| C | 0.90 | 0.051 (0.051) | 0.074 (0.081) | −0.4 to −0.7 % |
| D | 0.97 | 0.053 (0.051) | 0.074 (0.081) | −0.1 to +0.1 % (tie, as predicted) |

In worlds A and C the fitted exponent wins in all three terciles. In D (`|1 − κ| < sd`) it ties, and both rules
are within 0.2 %.

On the CAS data, `|1 − κ̂_B| ≈ 0.6` against `sd ≈ 0.05–0.10`: fitting pays by a factor of 40 or more. The open
risk is model form, not variance.

**Curvature alone does not reproduce the data.** In S189 world B, S187's two-class rule is the truth (exponent
0.34 below the median, 1 above) and premiums are constant within each company. There the single fitted exponent
still beats `w` in every tercile (−12 / −0.2 / −0.1 %). This is why the large-company loss has to come from the
within-company weights.

## 4. On the CAS triangle (S188)

| train → score | κ̂ (one) | κ_B / κ_W (joint) | R6 vs R1 per company | R6 vs R1 premium-weighted | R2 vs R1 premium-weighted | R6 vs R1 by tercile |
|---|---|---|---|---|---|---|
| 88–92 → 93–97 | 0.49 | 0.44 / 1.05 [0.66, 1.67] | −7.0 % (93 % better) | −0.2 % (55 %) | +1.7 % | −14 / −1 / −1 % |
| 88–90 → 91–97 | 0.37 | 0.33 / 0.87 [−0.79, 1.73] | −1.1 % (56 %) | +1.6 % (31 %) | +6.1 % | −17 / +10 / −1 % |
| 88–94 → 95–97 | 0.34 | 0.29 / 0.95 [0.59, 1.47] | −21.5 % (100 %) | −0.6 % (60 %) | +8.3 % | −34 / −8 / −0 % |

Swapping the two parts between R1 and R2 shows the split at work:

- smallest tercile: the gain is all in `z`. R1's means with R2's `z` gain −12 / −18 / −29 %; R2's means with R1's
  `z` move by −1 / +1 / −0 %.
- largest tercile: the loss is all in the within-company weights. R2's means with R1's `z` lose +4.4 / +7.3 /
  +6.8 %; R1's means with R2's `z` move by −0.5 / −0.8 / +0.1 %.

**What is not explained.**

1. The predicted weighting cost in the largest tercile (`z (ρ − 1)` with the data's premium swings: about 2, 1.6
   and 8 % of the level error) is smaller than the observed +4 to +7 % in two of the three splits. One triangle,
   25 companies per tercile.
2. Both rules over-credit large companies on held-out years: the held-out scale of `z` is c = 0.3–0.8 in the
   largest tercile. A level that drifts between the training and the scored years (`Cov(x̄, T) < τ²`) would do
   this, and the BS model has no such term. Morris (2026, §10cf) reports a size gradient in temporal decay on
   commercial auto data. Not chased here.
3. R6's middle tercile loses +10 % in 88–90, the split with three training years.
   **Explained by S190 (Finding 122), together with item 2:** a level that moves between the fitted and the scored years
   (`Cov(Y_j, μ_j) = ρτ²`) leaves the split of §2 intact except that the factor's vertex moves from `z*` to `ρz*`. The
   right factor then loses against a smaller `z₁` iff `z₁ > (2ρ − 1)z*`, which happens first where `z₁` is moderately
   close to `z*`: the middle tercile. In 88–90 the held-out scale of R6's `z` is 0.40 over all companies (0.92, 1.57 in
   the longer windows) and about 0 in the middle tercile (1992–95 reverse the 1988–90 deviations); the loss is spread
   over 16 of 24 companies. Without drift the +10 % is a 5 % event under the fitted model; with `ρ = 0.40` it is a 26 %
   event (median +4.9 %). Drift plus tercile noise, not a fault of size in `z`.

## 5. Fit to the existing framework (question 3)

Nothing new at the `K` level:

- Finding 69 (portfolio version) already proves that with class noise `σ̄_j²`, the premium-weighted mean with
  `z_j = τ²/(τ² + σ̄_j²/W_j)` is the BLUP among all cell-linear rules. It holds whatever `σ̄_j²` does, including
  depending on size.
- The split in §2 combines `Blend.errVar` (the `z` term) and `mse_cellLin` (the within-company contrast).

What is new:

- **model (part A):** `σ_j² = σ²(c_j/c*)^{1−κ_B}`, an affine form of the class noise in log size. Its fit
  (`κ_B` by quasi-Poisson on squared deviations, `κ_W` fixed at 1) is a moment fit, distribution-free.
- **price (part B):** the three-term closed form and its reading by size (§2.1, §2.2).
- **selection (part F, approximate):** §3's rule for when the fitted exponent pays.

## 6. Finding plan (not logged yet)

**Finding (B), "Size belongs in z, not in the within-company weights".** In BS with company noise `σ_j²/w_jt`
(any given `σ_j²`, e.g. growing with company size), a rule with within-company weights `v` and factor `z` has
error `MSE* + (τ² + N*)(z − z*)² + z²(N^v − N*)`, with `N^v ≥ N*` and equality iff `v ∝ w`. The first excess
peaks at moderate credibility and vanishes as `z → 1`; the second grows like `z²`. A single noise exponent on
the cell's premium (`w^κ p`) fixes the first and pays the second. That is why it wins for small companies and
loses for large ones on held-out CAS data (S185, S186). Weights `c_j^{κ_B−1} w_jt p_t` remove both (S188, S189).

- Evidence: Lean, a corollary of `Blend.errVar` and `VarianceBlend.mse_cellLin` (Sonnet: plumbing on existing
  lemmas).
- Not part of the Finding: §3's selection rule is second order with an approximate variance. It stays as a
  remark citing S189.
- Open (log as an edge or a new thread): the level drift that over-credits large companies (§4, item 2).

## 7. Practitioner reading

Keep the year weights `w p` inside each company, and let the noise level depend on company size only through `z`
(one extra parameter, fitted from within-company deviations). With few years per company the exponent is still
well determined, because it pools all companies (sd ≈ 0.05–0.1 at J ≈ 75, n = 3–7). The gain sits in the small
companies (−12 to −34 % of their level error). Premium-weighted it ties `w p`.
