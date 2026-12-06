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
- Finding 83 (2026-12-06): multivariate credibility across slices of a triangle (per-cohort noise from maturity, block fits, break-even); open for the reserving topic: a Lean version of the price, correlated layer noise, REML instead of moments.
- Finding 79 (2026-12-06): pooled MINQUE on the triangle is nonsingular (`BenktanderMinque.lean`); open for the reserving topic: REML iteration, variance of `Ẑ`, MINQUE vs Finding 78's rank-one forms by simulation.
- Finding 78 (2026-12-06): a pooled plug-in BF/CL weight on a triangle (`BenktanderPooled.lean`); the reserving topic of Finding 76 now has an estimator; efficiency (MINQUE/REML on the triangle) is open.
- Finding 76 (2026-12-06): BF/CL weight from the cell model's fitted covariances (multi-cell `K`, joint estimator of `λ_a, τ², σ²`) as a reserving topic; compare Hürlimann 2009, Gisler & Wüthrich 2008.
- Finding 71 (2026-12-04): is `φ̂ψ̂` never worse than BS on totals? A ranking for a class of count laws (mixed Poisson) is a candidate topic.
- Finding 72 (2026-12-04): answered for Poisson–gamma (proved up to conjugacy); open: how large the loss can be for
  non-conjugate mixing, and a fitted (not known) collective.
