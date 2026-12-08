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
- 2026-12-08, Lean: E10's `res:ultSE` is exact for affine estimators (`UltimateSE`; tag stays D for the first order) and needs uncorrelated targets across years (Finding 97: add `cov(T_s, T_t)`); Finding 83's `σ̂ₖ²`, `Λ̂` proved unbiased (`SliceEstimation`): move them from "to prove or check" to proved; Finding 93's `b ≥ 0` statement proved (`NonnegWeights`).
