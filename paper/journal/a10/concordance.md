# Article 10: statement concordance

Each numbered result of `article.tex` with its Lean declaration (names in `Credibility.`) or the script that checks it. The PDF links to this file on `main`, so it must never move.
Numbers are those LaTeX assigns (one counter per section). "By hand" means the proof is in the article and not in Lean.

| Article | Lean | Note |
|---------|------|------|
| Lemma 2.1 the family | `Core.blup_eq_own_sub` | the Lean form of `f = own estimate - predicted noise`; the limits `k̂ → 0, ∞` by hand |
| Theorem 3.1 one cohort is enough | — | Finding 141; by hand. Proof redone without sight of ours; 24 000 random designs, `a10/claims.md` |
| Theorem 3.2 (a)–(d) the price of a wrong `k` | — | Finding 141; by hand, same checks. One cohort, (c): Mahler (1986) |
| §3 canonical factors lie between the cohorts' factors; formula at the cohort's own factor | — | by hand (Cauchy interlacing); S224 (`studies/runs/article10-numbers.py`) |
| Table 2 | — | S224 |
| Corollary 3.3 a factor of two | `Core.forall_predMse_tariff_le_iff`, `Core.forall_predMse_blup_le_own_iff`, `Core.predMse_blup_le_noise_gls` | Finding 133 (b), 134 (c). The first declaration's reference is a known tariff or the average with the true weights; the average weighted by volume (noise) is the third, for `k̂ ≥ k/2` only. That this border cannot be lowered for the volume-weighted average is by hand, from Theorem 3.2(b) |
| Corollary 3.4 only a range is known | — | Finding 141; by hand; S224 |
| Proposition 3.5 any wrong covariance | — | Finding 141; by hand. Its case `γ = 1` is `Core.predMse_tariff_le`, `Core.predMse_blup_le_own_of_level` (for these only "at most twice" is needed, not "at least zero") |
| §3 example, three cohorts with a wrong pattern | — | S224 |
| Theorem 4.1 fitted `k` | — | Finding 142; by hand; S222 (`studies/runs/article10-same-data.py`), 54 comparisons |
| §4 which estimators | — | by hand |
| Table 3, the rule of thumb, 146 cohorts | — | S224 |
| §4 lower bound `2/Σz²` | — | known (Fisher information); a direct proof: `a10/claims.md`, Refutation |
| Table 4, §5 | — | S220 (`article10-fitted-k.py`), S221 (`article10-k-error.py`, last two columns, thought of after S220), S223 (`article10-heldout-loss.py`) |
| §6 company size | — | S218 (`studies/runs/article8-safe.js`), Finding 121 |
| §6 levels that move | `VarianceBlend.LevelNoisePortfolio.mse_vRule_drift` | the best factor `ρz`; `k_ρ` is that factor solved for `k` |
| §6 skewed claims | — | S222 |

## Findings in scope

| Finding | Where used, or why not |
|---------|------------------------|
| 141, 142 | Sections 3 and 4 |
| 133, 134 | Corollary 3.3, Proposition 3.5. 134's model-by-model table and its counterexamples stay in the companion paper |
| 135 | not used: a factor fitted without the cohort. Theorem 4.1 is the case with the cohort included |
| 136 | not used: the average with the rule's own weights as benchmark; the article's average is weighted by volume |
| 137 | not used: several level variances (one `k` here) |
| 121, 122 | Section 6. The split with a price for wrong year weights (121) is not stated: it does not bear on `k` |
| 123 | not used (immature years) |
| 129 | article 2; cited for the balanced case and in Table 1 |
| 138 | not used, and a limit: with a tariff estimated on the same data the classical `τ̂²` is biased |
