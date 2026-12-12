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
- Finding 103 / literature §10bs (2026-12-12): `proposal.tex:519` says Pinquet (2020) "restricts the weights to be nonnegative"; he gives sufficient conditions (nonnegative generalized partial autocorrelations) for nonnegative weights, for a stationary scalar effect with unequal exposures, and does not treat several cohorts or a vector state. Reword.
- Finding 101 (2026-12-09, S157): topic A3 "Which cards to pool": a candidate remedy, group credibility with the grouped fit's degrees of freedom (`E B* = signal + σ²(df − 1)`); proving its large-`n` excess and studying unequal volumes / estimated `σ²` would fit the topic.
- Finding 99 (2026-12-09, S155): topic A3 "Which cards to pool": its question "How large is the curse for many cohorts" is now answered at the null (a data-chosen cut gains at least the squared mean absolute deviation, about `(2/π)(n − 1)` noise units with no groups, any noise law; fitted group credibility near 1); what stays open is a uniform selection-adjusted risk away from the null and soft membership as the remedy.
