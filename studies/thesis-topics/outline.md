# Thesis proposal: status

`proposal.tex` is a master thesis proposal: model card data (`notes/card-data.md`, Step 8) with the
extensions of the 2023 thesis, for a student who knows neither the thesis nor this repository. Shape
(owner, 2026-12-03): data first; the student chooses extensions from checks on the data, re-derives
and verifies the results used (self-contained thesis), then applies them; new formulas are not
expected (open problems listed apart); a proposal the student may adjust. It
cites handbook results (`\hb{}`), so it goes stale when a direction it calls open is done here, or
when a result changes what a student should derive or check.

## Pending
(Results since the last proposal update that may change a topic, its references or its size.)
- [ ] (2026-12-25) Finding 191: possible topic: pooling noise variances when the level multiplies the claim count (skewed claims, fitted `τ̂²` and average): explored only: near the best without rare large claims, far off with them; a condition in the two skewnesses would be the topic.
- [ ] (2026-12-24) Finding 183: possible topic: the best constant of a guard without a known variance (between the floors by hand and 0.982).
- [ ] (2026-12-24) Finding 182: possible topic: the price of choosing `k` when year volumes change differently between cohorts and years share a shock (weighted two-way fit).
- [ ] (2026-12-24) Finding 181: possible topic: a new multiplying shock every year, with noise estimates from the same years (a year index fitted by volume): a bound for the price of `k`.
- [ ] (2026-12-24) Findings 178–180 answer "a `k` chosen on the same data" in the item below; left as topics: does independence of the cohorts bring the number of cohorts needed (190 to 280, `σ²` known) down towards the floor of about 50; the least condition on the volumes for the price of `k` without a fourth moment.
- [ ] (2026-12-24) Findings 173, 174: possible topics: a sharper bound than Cantelli's for the gain the data can show; the same for a `k` chosen on the same data; whether one common claims law makes the gain in one portfolio testable.
- [ ] (2026-12-24) Findings 167–171: possible topics: the constant in the price of choosing one `k` (between 0.35 and 1.4 times `√J`), and whether it is bounded for volumes within a factor four; the best rule on separate years for every claims law (176: 0.93 proved, 9/16 is a floor at two years); the score with own noise variances when year volumes are unequal or the estimates are shrunk (175 has the plain case).
- [ ] (2026-12-24) Findings 164, 165: possible topic: which estimators of `τ²` bound the price of credibility for all portfolios (REML, maximum likelihood, robust ones), and at what cost in ordinary portfolios; a bound sharper than `(√J + √ν)²` for any claims law (`J + ν + 2` is false: 172).
- [ ] (2026-12-24) Finding 155 answers part of the topic from Finding 150 (what is safe: a bounded pull); left: the border with a fitted pool, and a safe rule that still protects cohorts without claims. Finding 157: possible topic: a bound without the `wδ²` term.
- [ ] (2026-12-23) Finding 151 settles `p ≠ 1` in the topic from Findings 138, 139; Finding 160 settles crossed tariffs and convergence at a fixed variance ratio; left are re-estimated variances.
- [ ] (2026-12-23) Finding 150: possible topic: how much spread of the noise variances makes shrinking them wrong, as a rule a fit can check.
- [ ] (2026-12-23) Finding 143: possible topic: year effects with different year profiles of volume (size of the damage, price of a mean per year), and the immune Bühlmann–Straub on real portfolios.
- [ ] (2026-12-22) Finding 135: a possible topic or check: how far a factor fitted without the cohort is from the border on real data, and shocks with unknown loadings.
- [ ] (2026-12-22, updated 2026-12-24) Findings 136, 137, 161: the total in volume weights is settled for given variances, and so is one cohort (no common margin). Possible topic: the same with variances fitted on the same data, and how large one cohort's loss can be.
- [ ] (2026-12-23) Findings 138, 139: possible topic: credibility on top of a GLM fitted on the same data, `p ≠ 1` and re-estimated variances (Poisson at fixed `κ` is settled).
- Earlier catch-ups, none open (catch-up 2026-12-21: Finding 124 (E2, checks table, open problem, result to review); Findings 119, 120 (A5 bullet on cohort means: necessary and sharpened); Findings 121–123 (articles 3, 8, reserving/size: no proposal topic affected). Earlier, 2026-12-20: Finding 109 (U4c, cross term, Chen–Lahiri–Rao bridge); 2026-12-13: Findings 99, 101 (A3), 102 (A8), 103, 104 (E5, A4), 105 (A6), generic Henderson III (recipe), U2 restricted classes (E3, E10), T8 (E10), S162 (A4)).
