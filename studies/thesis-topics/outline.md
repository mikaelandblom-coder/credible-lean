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
- [ ] (2026-12-28) Findings 203 to 205: open and self-contained: a border for the full inverse with an estimated correlation; when the year effect pays with `τ̂²` cut at zero; the total's error when years are dependent; how many years are *enough* for a limit on the variance under a kurtosis bound.
- [ ] (2026-12-27) Finding 202: open and self-contained: the same with claim counts instead of a constructed noise law; how many cohorts the limit needs; weights in the `τ̂²` step that do not move with the means.
- [ ] (2026-12-26) Finding 200: open and self-contained: repaired tables fitted from the same unbalanced data; which of the two projections predicts better, and when; damping after projecting.
- [ ] (2026-12-26) Finding 201: open and self-contained: `w` against `w·p` for the whole rate when companies have different years or growing premiums; when a year part can be estimated well enough to use.
- [ ] (2026-12-26) Finding 198: open and self-contained: the sign with `τ̂²` from the same claims; how uneven yearly volumes may be before it turns (Poisson counts: not up to 3 to 1 in the cases computed).
- [ ] (2026-12-26) Finding 197: replaces "how skewed claims may be" in the line on 195. Open and self-contained: a kurtosis cap under which `max(own, 2·best)` holds (search: fails from 6, normal is 3); `σ̂²` from the same claims.
- [ ] (2026-12-25) Finding 196: open and self-contained: how much damping keeps the blend with a GLS average from ever losing (one pooled correlation, unequal volumes).
- [ ] (2026-12-25) Finding 195: the bound for the random `τ̂²` (below) is done for two cohorts and equal volumes. Open and self-contained: unequal volumes with `J ≥ 3`; how skewed claims may be before `max(own, 2·best)` fails.
- [ ] (2026-12-25) Finding 194: open and self-contained: the sharp constant for Bühlmann–Straub at the expected `τ̂²` with `J ≥ 3` equally correlated cohorts (found: 1.635 at `J = 3`, `r = 0.5`; proved: at most 4), and a bound for the random `τ̂²`.
- [ ] (2026-12-25) Finding 193: topic A9: the larger pull is answered in part; still open: opposite answers for Poisson claims as a proof, a usable threshold, the size of the gain.
- [ ] (2026-12-25) Finding 192: topic A9: the local border is done; open and within reach: the same question for a larger pull, and the size of the gain.
- Earlier catch-ups, none open (catch-up 2026-12-25: Findings 135–139, 143, 150, 151, 155, 157, 160, 161, 164, 165, 167–171, 173, 174, 178–183, 191 (new topic A9; E2, A1, open problems; the open shock topic of 181 is answered by 184; Finding 35 marked known); catch-up 2026-12-21: Finding 124 (E2, checks table, open problem, result to review); Findings 119, 120 (A5 bullet on cohort means: necessary and sharpened); Findings 121–123 (articles 3, 8, reserving/size: no proposal topic affected). Earlier, 2026-12-20: Finding 109 (U4c, cross term, Chen–Lahiri–Rao bridge); 2026-12-13: Findings 99, 101 (A3), 102 (A8), 103, 104 (E5, A4), 105 (A6), generic Henderson III (recipe), U2 restricted classes (E3, E10), T8 (E10), S162 (A4)).
