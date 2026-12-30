# Goal: when is an estimated correlation worth modelling, for the rates and for the total?

Chosen by the owner 2026-12-27 as the next main goal. Rough plan, expected to change; it is not expected to work at the first try.

**Parked by the owner 2026-12-28, after all stages.** What was done, what came out and when to return: "Parked" at the end.

**Question in one sentence.** Cohorts share noise within a year. The correlation is not known but estimated from a few years of skewed claims, with unequal volumes.
When does modelling it beat plain Bühlmann–Straub for the rates, and what can honestly be stated about the error of the portfolio total?

**Who needs it.** A pricing actuary choosing between Bühlmann–Straub and a correlated fit, and whoever states the uncertainty of a book, a treaty or a fund.

## What the repo already has

| Piece | Where | What is missing |
|---|---|---|
| Ignoring a *known* correlation: sharp bound on the cost | Findings 19, 20 | the correlation is estimated |
| Equal volumes, a common shock: no cost to relativities; a *truly zero* parameter never pays, to first order | Findings 57, 94, 148 | unequal volumes, second order, a small but nonzero correlation |
| A whole estimated or a damped table against the *average* | Findings 131, 132 | the comparison with *Bühlmann–Straub*; skewed claims |
| Bühlmann–Straub on correlated cohorts against the best rule | Findings 49, 194, 195 | the same for the correlated fit |
| Exact extra error of a total from a wrong table | Finding 102, `Credibility/Price/CoreTotal.lean` | its mean when the table is estimated |
| Correlation adds up in a total | Finding 67, `Credibility/Models/TotalRisk.lean` | the error of the *estimated* correlation in that variance |
| Common shock with loadings, unbiased estimators | `Credibility/Models/Shock.lean` | how far the estimates can be off |

**Evidence so far, also against the guess "rates rarely, total nearly always".**
- S113 (crops, real): shared noise triples the squared error of a total over neighbouring counties (3.0–3.1); the fit said 2.5. The total's prediction did not improve significantly (96.8 ± 4.0).
- S107 (same data): a distance correlation ties with Bühlmann–Straub for county rates.
- S158 (simulated, exploration): with a shock of one sign and unequal loadings and `T = 10`, a one-parameter distance fit lowered the *level* error of the rates by 17.5 % and of the total by 33 %. So "rarely for
  rates" is **false as a general statement**. That gain is hidden in next year's error, where the year's own noise dominates. A whole table lost in most worlds; the stated variance of the total's noise
  was 3 to 7 times too low without correlation in the worlds with one strong same-sign factor.

**So keep apart** (i) the level and next year's outcome, (ii) a rate and the total, (iii) a better point estimate and an honest stated error.

## Questions

**Q1. Rates.** With a fit of few correlation parameters, is there a border in years, cohorts, volumes, credibility and strength of the correlation, beyond which it beats Bühlmann–Straub, both fitted on the same data?
For which claims laws? Can an actuary see from the data which side they are on, or at least which error is the cheaper one?

**Q2. Total.** Is there a stated error for the total (its level, and next year's outcome) that is not too small, on average or with a stated probability, when variances and correlation are estimated and claims
are skewed? What does it need: years, a kurtosis bound, a known largest claim?

**Q3. The limit.** A shock shared by all gives one draw a year, however many cohorts there are. What must *every* method fail at with `T` years? When do more cohorts help (local or mixed-sign correlation), and when not?

*By hand, simplest case only (normal shock with unknown mean, seen directly):* a one-sided 95 % upper limit for its standard deviation is 2.4 times the estimate at 5 years, 1.6 at 10, 1.4 at 20. No number of cohorts
improves this. For any law with only a finite variance we expect no honest upper limit at all; not proved here, probably known in kind (Bahadur and Savage 1956; read since, `literature.md` §10fj).

## Stages, each with a bar

0. **Literature.** Small-area estimation with correlated sampling errors, prediction error of aggregates, common-shock reserving and capital, portfolio choice with an estimated covariance, few-cluster inference, design effects.
   *Bar:* each of Q1 to Q3 marked known, short step or not found, with how each source was read. What is in print is used and credited, not derived again.
1. **The smallest case that is not trivial.** Common shock with *unequal* loadings or volumes, `T` years, few cohorts; second moments first, then a claims law.
   *Bar:* an exact or first-order formula for each of: cost of ignoring, cost of estimating, error of the stated variance of the total. Checked numerically with separate code.
2. **General statements.** Q1 as a border or a counterexample to any border; Q2 as a guarantee or an impossibility; Q3 as a floor.
   *Bar:* true for a named class of portfolios, not a ranking in simulated worlds.
3. **Attack.** Heavy tails, one very large cohort, two or three years, loadings of mixed sign, level and shock hard to tell apart. Each surviving claim goes to the `sceptic` agent.
4. **Lean** (environment *lean*, separate chats): only claims that survived stage 3, most useful first.
5. **Real data** (protocol first): crops and CAS have been used to form the guess and cannot confirm it. Needs data not used so far, or a prediction fixed beforehand.

## What would count against the goal

- The whole border, or the honest error of the total, is already in print.
- The border depends on numbers that the data cannot show, and no direction to err in can be given. (Then *that* is the result.)
- Bounds that speak only from thousands of cohorts, as in roadmap 2m–2p.
- Two rounds without a statement an actuary could use: then ask the owner whether to park it.

## Not part of it

The price of choosing `k` (roadmap 2m–2p) and the random `τ̂²` thread (2g (c)) are parked. Use their results; do not sharpen their constants. No new default in the package and no article from this without the owner.

## Log

- 2026-12-27: plan written. Nothing derived or searched yet, apart from the by-hand limit under Q3.
- 2026-12-28, **stage 0 done** (`studies/literature.md` §10ed). Q1: a border for the rates not found in print; for the error of the covariance table itself it is one line from Schäfer & Strimmer (2005). Q2: the pieces are elementary or known (yearly totals as the only independent observations).
  Q3: known in kind; He (arXiv:2612.40279, 24 Dec 2026) has the exact number of observations a kurtosis bound needs, for a mean. The guess "no honest upper limit with only a finite variance" stands and is a short step from it.
- 2026-12-28, **stage 5 done** (S257, protocol first; US county murders 1980–96, not used before, 38 states as portfolios). Is the total's stated error from the yearly totals better than the fit's own?
  *Against Bühlmann–Straub's own:* yes (log score −4.8 ± 2.0; 90 % interval held 86.5 % against 60.5 %, 70.6 % with the same quantile), but still too small, and over half of the score difference is two states.
  *Against the correlated fit:* no difference in score at 5 years, better at 10. Post hoc: county-specific noise variances without correlation give most of the gain over Bühlmann–Straub.
  *For Finding 204:* usable as a simple cross-check that needs no model of the cohorts; not a confirmation of (a), and not an honest error where years move together. One data set, crime counts, few independent years.
- 2026-12-28, **stages 1 to 3 done** (Findings 203, 204, 205, all by hand; derivations `estimated-correlation-proofs.md`; S255, S256; `sceptic` on each claim: stands if reworded).
  *Rates (Q1).* The cost of ignoring a known correlation is exact and simple. No usable border for an estimated one was found: the average squared correlation and `T` do not decide it, and the border for a shock equal for all depends on `τ²` once `τ̂²` is cut at zero.
  Always fitting a shock with a loading per cohort failed the bar set beforehand; fitting it when it shows did well, but over all worlds no better than the package's one-correlation fit (post hoc).
  *Total (Q2).* Own experience's total with the spread of the yearly totals: honest on average for any correlation between cohorts and any claims law; not with a kept probability. *Limit (Q3).* Firm: no law-free upper limit, whatever the number of cohorts.
  *Against the goal's own list:* "the border depends on numbers that the data cannot show" is **met for the rates**. A direction to err in is only simulated: one correlation instead of none.
  *Changed on the way:* stage 1 was done on the general formula at once, since it was no harder than the smallest case; the total is tied to own experience's instead of a fitted table, because then nothing about the correlation has to be estimated.
  *Dead ends:* a border `1/(T − 2)` in the average squared correlation (false); "what hurts can be seen" (a misreading); a better unbiased error of the total from the cohorts (there is none under a normal shock equal for all).

## Last steps (2026-12-28)

1. **Stage 4, Lean: done 2026-12-28.** Finding 203 (a) with its two bounds (`Price/IgnoredCorr.lean`) and Finding 204 (a) (`Price/TotalSpread.lean`), both as claimed, no extra hypothesis. The rest of Findings 203 to 205 is still by hand.
2. **Stage 5, real data: done 2026-12-28** (S257, see the log). Not done: insurance data with many portfolios and years that no study has used; a test of the level error `Ŝ` by itself (needs many later years).
3. **Rates: parked** (owner, 2026-12-28). Left open: a border for the full inverse; when the year effect pays with `τ̂²` cut at zero.

## Parked (owner, 2026-12-28)

**What we did.** Literature (`studies/literature.md` §10ed); derivations by hand, checked with separate code (S256) and by `sceptic`; a simulation with a protocol (S255, 360 worlds); Lean for the two parts that need second moments only; one real data set with a protocol (S257).

**What came out.**
- *Rates (Finding 203).* Proved: what ignoring a known correlation costs, exactly, with two bounds. Not found: a usable border for when an *estimated* correlation pays. The size of the correlations and the number of years do not decide it. Two borders of our own were false and are corrected there.
- *Total (Finding 204).* Proved: the spread of the yearly totals is on average exactly the squared error of own experience's total, for any correlation between cohorts, if years are uncorrelated, shares constant and levels constant.
  On US county murders it was less wrong than Bühlmann–Straub's own stated error but still too small, no better than the correlated fit at 5 years and better at 10; most of the gain over Bühlmann–Straub came from a noise variance per county (post hoc). A weak test of the theorem, and no confirmation.
- *Limit (Finding 205, by hand).* No upper limit for a total from the years alone without an assumption on the claims law, however many cohorts.

**For practice.** The spread of the yearly totals is a simple cross-check of a stated error, shown with its number of years; it is not a guarantee, and it is too small when years move together.

**Return when** there are insurance data with many portfolios and years that no study has used, or a new idea for the border of the full inverse. *Still by hand:* Findings 203 (b) to (e), 204 (b) to (e), 205.
**Not closed by parking:** `Ŝ` in the package as an option, not on the page (owner, 2026-12-28; `studies/PLAN.md`, Pending), and the Pending lines of the handbook, paper and thesis proposal.
