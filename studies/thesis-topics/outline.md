# Thesis proposal: status

`proposal.tex` is a master thesis proposal: extensions of the 2023 thesis, tested on card data
(`notes/card-data.md`, Step 8), for a student who knows neither the thesis nor this repository. It
cites handbook results (`\hb{}`), so it goes stale when a direction it calls open is done here, or
when a result changes what a student should derive or check.

## Pending
(Results since the last proposal update that may change a topic, its references or its size.)
- S97 (2026-11-30): on LGPIF an unregularized Tweedie GLM with covariates is no better than the pool held out; per-layer credibility on its relativities helps, experience credibility alone is best; MAE is unfit on zero-heavy data (use a deviance). Bears on §"Comparing models on data" and the A1 "covariates first" item. S98: shrinking the GLM by a held-out γ (Copas) makes it a fair baseline; then GLM + split credibility ties experience credibility alone.
- Finding 52 (2026-11-29): a possible topic, credibility by claim-size layers (matrix blend, layer moments from claims, where to cut), with the Wisconsin property data.
- S96 (2026-11-30): topic A3 (which cards to pool): cross-fitting does not rescue cuts of the sorted estimates (loses to one group unless clusters ≥ 3τ apart); the open question narrows to a correction for the winner's curse.
- (Cleared 2026-11-28: Findings 47–50 in §2 and E8.)
- S85 (Hachemeister, first real data): a common trend reads as cross-cohort correlation (ρ̂ 0.50 → 0.03
  after detrending). The proposal calls a known claim trend "not needed for the card data"; card data
  have demand trends, so detrending before ρ̂ may belong in E-topics or §"Comparing models on data".
  Hachemeister (S85) and workers' comp (S86, z across [0, 1]) as public warm-up data sets before the card data;
  S86: the gain is per-cohort variances on small cohorts, and loss-free cohorts need a guard.
