# Article 10: inventory before it was folded (2026-12-23)

Every result, example, table, data result, limit and piece of advice in `article.tex` (draft of fce2039), with its home. Owner's rule: lose no good work; the paper need not state only new results.
Homes: **HB** `handbook/handbook.tex` (formulas), **P** `paper/paper.tex` (explanation), **A2** `paper/journal/a2/article.tex`, **F** `FINDINGS.md`, **S** `studies/LOG.md`, **a10** this folder (kept; the proofs stay here).
*Before* = where it already was. *Goes to* = the new home. *State*: `[ ]` open, `[x]` checked in the text of the new home, `[=]` needs no new home (reason given).

**Proofs.** By hand, not in Lean. Their home is `article.tex` in this folder: `FINDINGS.md` 141, 142 and the blueprint remark `rem:Safe_shareLost` point here. Theorem 4.1's proof also goes to A2.

**Theorem 4.1: moved to article 2, as its Theorem 6.3** (decided 2026-12-23). Article 2 asks when the fitted rate beats the average, and said it had no theorem for few cohorts of unequal size. This is that theorem, so the single question stays. Only the comparison with the average is in the theorem; own experience is one sentence. The share lost for a given `k`, the range for `k` and the seven portfolios answer another question and stayed out of article 2.

**How the `[x]` were set** (2026-12-23): for every line a phrase or number that carries the item was looked up in the text of each home by a script, and each text was written from the item. Printed numbers were copied from `article.tex`; Table 2 and part of Table 4, the counterexample (24) and the 167 % (49) were also recomputed. No second reader has compared the texts. Result: 54 items with a home, 6 that need none, 0 open.

## Sections 1 and 2

| # | Item | Before | Goes to | State |
|---|---|---|---|---|
| 1 | Example: 82 commercial auto companies, `k̂` 15.3 M$, range 8.4–30, the median company loses 12/10 % or 3/26 % | S224 | P §5, opening example | [x] |
| 2 | "Within a factor of two is usually sufficient" (Mahler and Dean 2001) and the three things it leaves open | `literature.md` §10cz | P §5 | [x] |
| 3 | Share lost: definition, two simple rates, over 100 % means the simple rate was better | F 141 | HB (formula), P (words) | [x] |
| 4 | Table 1, related work, row by row | F 133, 141; `literature.md` §10cz, §10da | P §5, credits next to the results; the table itself stays in a10 | [x] |
| 5 | Lemma 2.1, the family from own experience to the average, and its limits | Lean `Core.blup_eq_own_sub`; F 133 (c), 141 (a) | HB, inside the share-lost result; Farebrother credited in P | [x] |

## Section 3, a given wrong `k`

| # | Item | Before | Goes to | State |
|---|---|---|---|---|
| 6 | Theorem 3.1, one cohort is enough (mixture) | F 141 (a), blueprint remark | HB, P in one sentence | [x] |
| 7 | Canonical factors lie between the cohorts' own factors (interlacing) | S224 | HB | [x] |
| 8 | Which inequalities carry over from one cohort to all targets (sum of coefficients nonnegative) | `claims.md` (corrected there) | HB, "watch out" | [x] |
| 9 | Theorem 3.2 (a), (b): the squares and the best possible bounds | F 141 (b) | HB, P | [x] |
| 10 | Theorem 3.2 (c): at most `(r − 1)²/(4r)` above the best, every target | F 141 (b); P has it for one risk (Mahler) | HB, P (extend) | [x] |
| 11 | Theorem 3.2 (d): the error falls up to `k` and rises after | F 141 (b) | HB | [x] |
| 12 | Table 2, share lost by `z` and `k̂/k` | S224 | HB (table); P quotes three values | [x] |
| 13 | "Large shares stand against a simple rate that is already nearly right" | F 141 | P | [x] |
| 14 | Table 3, shares and points: `k̂ = 10`, range 4 to 30 | S224 | P (table) | [x] |
| 15 | Which factor to insert: errors of the formula at a cohort's own factor, by number of cohorts | F 141, S224 | HB "watch out", P in one sentence | [x] |
| 16 | Exact error of any rate `b` and of cohort `j`'s rate, for few cohorts | general form in HB (error of fixed weights) | HB, the version with `k̂` and `k` | [x] |
| 17 | Correlated example: a storm shared by five of ten | S224, F 141 (e) | P in one sentence; the numbers stay in S224 | [x] |
| 18 | Corollary 3.3, factor of two, and that it is two lines from Farebrother | P §5, HB `res:safeK`, F 133, Lean | — | [=] already home, credit included |
| 19 | The plain volume-weighted average under shared noise: no wrong `k` safe for every target; error at most `(r + 1)²/(4r)` times its own | F 141 (e) | HB "watch out", P | [x] |
| 20 | Corollary 3.4: arithmetic, harmonic, geometric mean; `k₂ ≤ 4k₁`; factors at most ½ apart; `k₂ ≤ 9k₁` | F 141 (c) | HB (own result), P | [x] |
| 21 | Infinite upper end: `k̂ ≤ 2k₁` protects own experience, nothing protects the average | a10 only | HB, P | [x] |
| 22 | The criterion is a choice: Eldar and Merhav's other mean, Neuhaus's balanced `k` | `literature.md` §10da | P in one sentence | [x] |
| 23 | Proposition 3.5, any wrong covariance: share lost at most `γ²`; 20 % costs 4 % | F 141 (d); "no worse" in Lean | HB, P in one sentence | [x] |
| 24 | Counterexample: estimated average, wrong noise pattern (noise 1, 2, 3 worked as 3, 1, 1) | F 141 (d), S224 | HB "watch out" | [x] |

## Section 4, `k` fitted on the same data

| # | Item | Before | Goes to | State |
|---|---|---|---|---|
| 25 | Theorem 4.1, the exact price, with proof | F 142, blueprint remark | **A2 §6** (against the average, own experience in one sentence) with proof; HB formula; P explanation | [x] |
| 26 | `E[ζ²g(ζ²)] = E[g(χ²₃)]` | a10 only | A2, HB | [x] |
| 27 | Which estimators qualify, which do not | F 142 | A2, HB | [x] |
| 28 | Balanced case as an integral over two chi-squares (Peixoto and Harville), James–Stein `2/J` | A2 Theorem 6.1, Table 3 have price and border; HB `res:fitWorth` | HB, with item 29 | [x] |
| 29 | Table 4, share lost by fitting, 6 to 100 cohorts, both simple rates | S224 | HB (table); P quotes 12 % and 27 % | [x] |
| 30 | 146 cohorts for 25 % at `z = 0.2` | S224 | P | [x] |
| 31 | Unequal volumes: 54 of 54 comparisons with simulation | S222 | A2 | [x] |
| 32 | Rule of thumb `(1 − z)²R`, `z²R`, and where it stops | F 142 | HB | [x] |
| 33 | `2/Σz²`, what the data can tell about `k` | F 142 | HB, P | [x] |
| 34 | The bound `(1 + 4s)` on the share lost, `σ²` known (`claims.md`, A.4; not in the article) | `claims.md` | F 142, one line | [x] |

## Section 5, seven portfolios

| # | Item | Before | Goes to | State |
|---|---|---|---|---|
| 35 | The data and how they were prepared | S220 | P §9, new subsection | [x] |
| 36 | Table 5 | S220, S221 (numbers spread) | P §9 (table) | [x] |
| 37 | Often not within a factor two with 20 units; 40 classes worse than 20; range at most 4 in three of seven | S220 | P §9 | [x] |
| 38 | Cost at most 13 % in four, more than 25 % in three; single draws worse; values of a formula, not losses | S220, S225 | P §9 | [x] |
| 39 | **Against us:** five of seven fail the limits set beforehand | S220 | P §9 | [x] |
| 40 | Not on level: similar, with the exceptions | S220 | P §9 in one sentence | [x] |
| 41 | Normal theory too optimistic (0.6–10, median 4), one unit can carry it; the jackknife is rough | S221, S220 | P §9 | [x] |
| 42 | Table 6, later years, predicted against realised | S223, S226 | the table stays in S223's output and a10; P §9 has the result | [x] |
| 43 | **Against us:** later years neither confirm nor refute; both misses are workers' compensation companies; gain 0.08 and 0.16 of the promise in two of six | S223, S226 | P §9 | [x] |
| 44 | `k̂/2`, `k̂`, `2k̂` beat both simple rates in five of six; own experience wins in the sixth | S223 | P §9 | [x] |

## Section 6, where the formula stops

| # | Item | Before | Goes to | State |
|---|---|---|---|---|
| 45 | One `k` for all sizes: right at 48 M$, within two from 18 to 128, more than twice too large for 59 of 83; smallest third 79 % and over 100 % lost | S218, S224; P §8 has the principle | P §8 "Size belongs in the factor" | [x] |
| 46 | **Limit:** 38 of 83 has interval 0 to 71; one held-out split of three is clear | S218 | P §8, same place | [x] |
| 47 | Size in `k_j`, not in the year weights (exponents within a company near 1) | P §8, HB `res:sizeInZ`, F 121 | — | [=] already home |
| 48 | Moving levels: best factor `φz` | P §8, HB `res:sizeInZ`, F 122, Lean | — | [=] already home |
| 49 | Moving levels as a constant: `k_φ = k/φ + w(1 − φ)/φ`; `k̂ = k/2` can lose 167 % | S224 | HB at `res:sizeInZ`, P §8 | [x] |
| 50 | Skewed claims: the portfolio mostly loses less than the formula, single cohorts can lose more (101 against 67 %) | S222, F 142 | P §5, **with Finding 39's limit** (S222 had even years only) | [x] |
| 51 | A shock left out of the pattern: no bound with an estimated average | F 134 (the shock against a tariff), P §5 | — | [=] already home in P §5, "Which pattern, for which benchmark" |

## Section 7, advice and what is not settled

| # | Item | Before | Goes to | State |
|---|---|---|---|---|
| 52 | Say what the alternative is | P §5 | P §5, routine step 1 | [x] |
| 53 | Check size first, and compare with random halves (more than a factor two apart in at least 37 % of splits in five of seven) | S225 | P §5, routine | [x] |
| 54 | Get a range: resample, too narrow with few units (87 and 81 %), misses with `k` below, upper end often infinite; leave one out | S225, F 141 | P §5, routine | [x] |
| 55 | Translate into factors and points | a10 only | P §5, routine | [x] |
| 56 | Protect the fallback; test one `k̂` for one cohort at the ends; safe factors between `2z(k₁) − 1` and `2z(k₂)` | F 141 (c) | HB (with 20), P §5, routine | [x] |
| 57 | Score on later years | P §9 | P §5, routine | [x] |
| 58 | Not settled: skewed claims, correlated cohorts in data, a fitted pattern, more data, movement of levels | F 141, 142; `SERIES.md` | P §5 (one paragraph); leads stay in `SERIES.md` | [x] |
| 59 | Statement on AI, checks made | `STATUS.md`, `claims.md` | — | [=] about this article only |
| 60 | Leads: skewed claims to first order, exact interval for `k` (Wald; Harville and Fenech), how many cohorts are needed | `SERIES.md` | stays there | [=] leads, not results |
