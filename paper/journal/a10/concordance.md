# Article 10: statement concordance

*The article is retired (2026-12-23); this file stays as the record. Theorem 4.1 is also article 2's Theorem 6.3.*

Each numbered result of `article.tex` with its Lean declaration (names in `Credibility.`) or the script that checks it. The PDF links to this file on `main`, so it must never move.
Numbers are those LaTeX assigns (one counter per section). "By hand" means the proof is in the article and not in Lean.

| Article | Lean | Note |
|---------|------|------|
| Lemma 2.1 the family | `Core.blup_eq_own_sub` | the Lean form of `f = own estimate - predicted noise`; the form with `N`, the special case (2) and the limits `k̂ → 0, ∞` by hand |
| Theorem 3.1 one cohort is enough | — | Finding 141; by hand. Proof redone twice without sight of ours; 20 000 random designs of ours, 4 000 each of the two checkers', `a10/claims.md` |
| Theorem 3.2 (a)–(d) the price of a wrong `k` | — | Finding 141; by hand, same checks. One cohort: the excess `(ẑ − z)²/z` is article 1's Lemma 4.1, in Lean as `BlendMoments.errVar_eq`; (c): Mahler (1986) |
| §3 canonical factors lie between the cohorts' factors; formula at the cohort's own factor | — | by hand (Cauchy interlacing); S224 (`studies/runs/article10-numbers.py`) |
| Table 2 | — | S224 |
| Corollary 3.3 a factor of two | `Core.forall_predMse_tariff_le_iff`, `Core.forall_predMse_blup_le_own_iff`, `Core.predMse_blup_le_noise_gls` | Finding 133 (b), 134 (c). In the first declaration the reference and the rule's own average are both a known mean, or both use the true weights; so it is the article's rate for a known mean only. The average weighted by the noise alone (by volume for independent cohorts) is the third, for `k̂ ≥ k/2` only. That this border cannot be lowered for that average is by hand, from Theorem 3.2(b) |
| §3 the plain volume-weighted average with shared noise: no wrong `k` safe for all targets, error at most `(r+1)²/(4r)` times its own | — | Finding 141 (e); by hand; S224 (storm example) |
| Corollary 3.4 only a range is known | — | Finding 141; by hand; S224 |
| Proposition 3.5 any wrong covariance | — | Finding 141; by hand. "No worse" (`γ = 1`) is `Core.predMse_blup_le_own` for (a) and `Core.forall_predMse_add_residK_le_iff` for (b), known mean. The share `γ²` and that it is attained: by hand |
| §3 worked example (Table 3), few cohorts, a shared storm, three cohorts with a wrong pattern | — | S224 |
| Theorem 4.1 fitted `k` | — | Finding 142; by hand; S222 (`studies/runs/article10-same-data.py`), 54 comparisons |
| §4 which estimators | — | by hand |
| Table 4, the rule of thumb, 146 cohorts | — | S224 |
| §4 lower bound `2/Σz²` | — | known (Fisher information); a direct proof: `a10/claims.md`, Refutation |
| Tables 5 and 6, §5 | — | S220 (`article10-fitted-k.py`), S221 (`article10-k-error.py`, Table 5's last two columns, thought of after S220), S223 (`article10-heldout-loss.py`, Table 6), S226 (`article10-gain-refit.py`, the intervals for the gains) |
| §6 company size | — | S218 (`studies/runs/article8-safe.js`), Finding 121; exponents within a company: `studies/runs/article3-sizecurve.out.txt` |
| §6 levels that move | `VarianceBlend.LevelNoisePortfolio.mse_vRule_drift` | the best factor `φz` (`ρ` in Lean); `k_φ` is that factor solved for `k`, by hand |
| §6 skewed claims | — | S222; the volume-weighted sum: S225 |
| §5 single draws; §7 random halves, how often a bootstrap range contains `k` | — | S225 (`studies/runs/article10-range.py`) |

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
