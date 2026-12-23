# Article 10: claim sheets (stage 2, 2026-12-23)

Question of the article: **how precisely must `k` be known?** Words: *cohort* = rated unit; `k` = noise variance over level variance (per unit of volume); `k̂` the working or fitted one, `r = k̂/k`; `z` the right factor of a cohort; *simple rates* = the
portfolio average (weighted by the noise alone: volume weights when cohorts are independent; or a known tariff) and the cohort's own experience; *best* = the rule with the right `k`. **Share lost** = (error of the rule − error of the best) / (error of a simple rate − error of the best):
the part of what credibility is worth over that rate which a wrong `k` throws away. Below 100 % = still better than the simple rate. "Any correlation" = level covariance `L ≻ 0` and noise covariance `V ≻ 0` arbitrary, both known up to `k`; data `y`, mean `Xβ`, any design `X`, `β` estimated by the rule's own weights (or known).
Status marks: [Lean] proved in Lean; [hand] proved by hand, checked numerically (20 000 random worlds, or simulation), not independently checked yet; [data].

## Shared prior art (all leads; `studies/literature.md` §10cs, §10cv, §10cy, §10cz)
- One cohort, known mean: everything is in print or two lines from it. Mahler (1986): a wrong `k` costs at most `(r−1)²/(4r)` of the best error. Meyers (1985): efficiency `2Z − Z²/Z_m`. Morris and Lysy (2012); Schaible (1978): a weight beats both components iff in `(2w−1, 2w)`. Textbook advice (Mahler and Dean 2001): "Estimating K within a factor of two is usually sufficient".
- Own-experience side, any design: ridge with prior information (Swindel 1976; Farebrother 1984; Tamaschke, Trenkler and Wei 1997): safe iff the level is not understated more than twofold.
- Factor free of the data: Brown and Cohen (1974), normal. Balanced normal fitted case: relative savings loss, `2/(J−1)` (Efron and Morris 1973, unread; Peixoto and Harville 1986).
- Ratio bounds against the *best* error with a wrong covariance: Cleveland (1971), Stein (1999). Minimax regret over an interval of covariances, other criterion: Eldar and Merhav (2004, abstract).
- Bühlmann and Bühlmann (1999): exact error for any fixed weights, independent risks, no bound.
- Second-order cost of fitting: Prasad and Rao (1990). Not found anywhere: a resampling error of Bühlmann–Straub's `k` across public insurance portfolios.

## Our own articles (count as prior art)
1 (posted): the best factor, error of the blend with any `z` for one cohort, the price of a wrong `z`, any `K`. 2 (draft): fitted against average, normal data, limit of many cohorts: the fit wins iff `τ²` exceeds 0.84 standard errors of `τ̂²` (share lost there tends to the relative mean squared error of the truncated `τ̂²`); do not test first. 3 (draft): aggregation. 9 (planned): an estimated noise *table*.

**Corrected 2026-12-23 (round 2):** "weighted by volume" holds for uncorrelated noise only. With shared noise the average in all leads is the one with weights `∝ D⁻¹1`; against the plain volume-weighted average no wrong `k` is safe for every target (Finding 141 (e)).

---

## Lead A. The share of the gain you lose is at most the squared relative error of `k`
1. *Any wrong covariance* [hand]. If the pattern of the benchmark is right and the working variance of every contrast is right up to a relative error `ε`, the share lost is at most `ε²`: every cohort, every total, any correlation, average estimated; the largest share over all targets is exactly the squared top relative error. `ε ≤ 1` (true at most twice the working variance) is the factor two.
2. *Only `k` wrong* [hand; the borders 1/2 and 2 in Lean, Findings 133, 134 (c), except that 1/2 is necessary against an *estimated* average: by hand]. Own experience (`k̂ = 0`) and the average (`k̂ = ∞`) are the ends of one path of rules, and for every target the errors along the whole path are one mixture, with weights `≥ 0` free of `k̂`, of the errors of *single* cohorts. So every linear inequality for one cohort holds for every cohort, total, design and correlation, with estimated average (**corrected 2026-12-23, round 1:** only if its coefficients have a nonnegative sum, because of the constant `ρ`; `4e(1) ≤ e(0) + e(∞)` holds for one cohort and fails when all errors are near `ρ`; everything below is about differences of errors and stands):
   share lost `((1−z)δ/(1+zδ))²` against the average, `(zδ/(1+zδ))²` against own experience, averaged over the factors `z` of the mixture (`δ = k/k̂ − 1`); at most `(k/k̂ − 1)²` and `(k̂/k − 1)²`; Mahler's `(r−1)²/(4r)` against the best; the error falls all the way to `k̂ = k` and rises after it. All sharp over portfolios.
   Reading: 20 % off in `k` costs at most about 4–6 % of what credibility is worth. At `z = 1/2` a factor two costs 11 %, a factor four 36 %; the bounds bite only against the simple rate that is already nearly right.
3. *A bracket* [hand]. If all that is known is `k₁ ≤ k ≤ k₂`: against both simple rates the best single choice is the geometric mean, safe iff `k₂ ≤ 4k₁`; against the average or a tariff alone the arithmetic mean, against own experience alone the harmonic mean, always safe, share lost at most `((k₂−k₁)/(k₂+k₁))²`.
4. *`k` fitted on the same data, the cohort itself included* [hand, simulation agrees]. Normal data, any volumes and correlation pattern, estimated average, any estimator that sees the canonical contrasts only through their squares (Bühlmann–Straub, ML, REML, the iterative estimator, the unweighted one): exactly, the share lost is a weighted average over canonical directions of `E[ζ²(1 − ẑ/z)²]`, `ζ²` the direction's own chi-square: no cross terms. With `σ²` known it is at most `(1 + 4s)` times the relative variance of `τ̂²`, `s ≤ 1` the largest share of one direction in that variance. The smallest relative variance the data allow is `2/Σz²`: the sum of squared credibility factors is the yardstick.
   Answers an open question (Finding 135 needs a factor fitted without the cohort). Finite sample, where article 2 has the limit. Small samples, balanced, five periods, `z = 1/2`: 27 % lost with 6 cohorts, 12 % with 20.
5. *Evidence* [data, protocol first, S220; S221 exploration]. Seven public insurance portfolios. `k` fitted on 20 units is within a factor two of the `k` of the rest in 31–62 % of draws, below half in four of seven: the textbook condition is usually *not* met. Yet by 2 the share lost is below 25 % against both simple rates in four of seven; the exceptions are Schedule P workers' compensation (32 % against the average), and two where a simple rate is already nearly best (NFIP counties, factor 0.06; pricing game, 0.86).
   The jackknife variance of `1/k̂` is a median 4 times normal theory (0.6 to 10); in two portfolios one unit carries it. So `2/Σz²` is a floor and the jackknife is the check; it is itself rough (factor 0.4–1.7 on average).
6. *Company size* (article 8's material, one paragraph and one example): one `k` for all sizes is a wrong `k` for each; the law gives what each company loses.
*Against it:* 1 is three lines of algebra; 2's tool (diagonalise two matrices) is textbook; 4 needs normal data and the right noise pattern, and claims are skewed; 5 has no standard error across portfolios; no evidence that following the advice improves held-out rates.

## Lead B. A wide safe range for a given `k`, and what breaks it is how `k` was fitted
1. A given `k̂` within a factor two is safe against both simple rates [Lean, 133, 134]. 2. A factor fitted without the cohort itself, independent cohorts, any claims law: safe iff its root mean square error about `z` is at most `z` (tariff) or `1 − z` (own) [Lean, 135 (a)].
3. With one common shock no condition on second moments is enough: the sign of the excess can go either way for any two variances [Lean, 135 (c)]. 4. A repair: fit the factor on differences between the *other* cohorts, where the shock cancels; then 2 holds exactly [Lean, 135 (e)].
5. The same-data theorem of Lead A.4 as the case with the cohort included [hand].
*Against it:* 2 is Brown and Cohen for normal data; the counterexample is a constructed law; no data show the harm; leaving out the cohort is not practice.

## Lead C. The safe ranges, one table per benchmark
Against a tariff or the volume-weighted average `k̂ ≥ k/2`; against own experience `k̂ ≤ 2k`; against the average with the rule's *own* fitted weights `k̂ ≥ ¾k`, exact, independent cohorts only, with the cohorts that lose below it (136); several level variances: right up to a factor two *of each other* against a tariff (groups, crossed, state space), each understated by at most two against own experience (134, 137); counterexamples for each condition left out. All [Lean].
*Against it:* a list; safe or not, not how much; the two main ranges are known for one cohort.

## Lead D. Which way to err: choosing `k` when only a range is known
Lead A.3 as the headline (arithmetic, geometric, harmonic mean; four as the largest usable range), for every portfolio by A.2, with S220's bootstrap ranges for `k` (high over low: 2.0 to 23, at most 4 in three of seven) as evidence that one safe choice against both simple rates often does not exist, and A.2's cost formula for what is then lost.
*Against it:* the criterion (worst share lost) is a choice; with the error itself as criterion the answer is another mean (Eldar and Merhav's line).

---

## Scores (stage 2, 2026-12-23)
Two fresh Opus agents, each given only this file and the criteria, net of prior art and of our own articles. N/P/G/S/F.

| Lead | Scorer 1 | Scorer 2 |
|---|---|---|
| **A** share of the gain lost | 3/4/5/3/3 = **18** | 3/4/5/3/3 = **18** |
| B fitted factor and common shock | 3/3/4/3/3 = 16 | 3/2/3/2/3 = 13 |
| C safe ranges, one table | 3/3/4/3/2 = 15 | 2/3/4/3/3 = 15 |
| D which way to err | 3/3/4/3/4 = 17 | 3/3/4/3/4 = 17 |

**The draft, after three rounds (2026-12-23), fresh scorer: 3/4/5/3/3 = 18.**
**After prior art was read in full (2026-12-23, `literature.md` §10da): 2/4/5/3/3 = 17, below the gate**; the condition for N 2 stated below is met in substance (author session, not a fresh scorer).

**Picked: A**, at the gate with no margin. Both warn: N is 2 (total 17) if the reduction to one cohort, or the bound against an *estimated* average for a general design, is found in the ridge or mixed-model literature.
Instructions from the scorers, followed in the draft: spine A.2 → A.4 → A.5; A.1 a remark; A.3 a corollary, also for the volumes at hand; A.6 one example. Lead with the formula in `z`, not the bound. Credit Kackar and Harville for the vanishing cross term.
Say that "the rest's `k`" is itself noisy and that S220's losses are model formulas, not outcomes. No generalizing from four of seven.

## Refutation of the hand results (Opus, saw only the statements, proved them anew, 2026-12-23)
No statement false in substance; 4000 random designs, no violation. Corrections taken into the draft:
- A.2: the strict inequalities need `0 < r < ∞`; the constants `(1/r − 1)²` and `(r − 1)²` are suprema, `(r − 1)²/(4r)` is attained (one cohort, `d = 1/r`).
- A.1 against a known tariff: the working covariance must be symmetric and positive definite. With an *estimated* mean the statement against the average fails for a wrong noise pattern (`n = 3`, `V = diag(1,2,3)`, working `diag(3,1,1)`: the average is the best rule, the credibility rate is not).
- A.4: the sum of squares qualifies when its weight matrix is diagonal in the canonical directions: the volume-weighted one always, the *unweighted* one only if the levels are uncorrelated (`L ∝ I`); "the unweighted one" above without that condition was wrong. Unweighted cross validation and robust fits do not qualify.
- A.4's bound `(1 + 4s)`: normal data, unbiased quadratic estimate, truncated; the constant is best possible and not attained.
- `2/Σz²`: for estimators *unbiased* and *made from contrasts*; one that uses all data can beat it locally (`n = 2`, 3.66 against 3.92).
- A.3, scorer 2: "a safe choice exists iff `k₂ ≤ 4k₁`" is for all volumes at once; for one cohort of known volume it exists iff its two extreme factors differ by at most 1/2, which holds for every volume iff `k₂ ≤ 9k₁`.
