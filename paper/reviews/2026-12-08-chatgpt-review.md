# External review of the paper, 2026-12-08 (ChatGPT)

A review of `paper/paper.tex` (the PDF of about 2026-12-07, 85 pp.), pasted by the owner and
triaged in a Default chat on 2026-12-08. Page numbers are the reviewer's; line numbers are
`paper/paper.tex` at commit `2f05957`. The reviewer did not audit the Lean repository.
Each item: what to do, whether it was checked against the repo, and status. Tick items off
and delete done ones as in `2026-12-07-deep-review.md`.

**Verdict in one line:** publishable ideas (general `z`, `z ∉ [0,1]` with `c_j`, exact
blend-vs-BLUP price, balance); not submittable as is because of one wrong abstract claim,
scope/length, novelty wording and unverified references. Estimation is the main open problem.

## A. Fix in the paper (catch-up chat; Default, Sonnet)

1. **Abstract overclaims on balance (checked: reviewer is right).** l. 85–86 says "no positive
   volume measure balances the best blend". False in general: two equally noisy cohorts
   with noise correlation `ρ > 0` give `b = (½, ½)`, `z₁ = z₂ = τ²/(τ² + v(1−ρ)) ∈ (0,1)`,
   so equal volumes balance. §4 (l. 1161–1179) has it right: `u_j ∝ b_j/(1−z_j)`, negative
   only when some `b_j < 0` or some `z_j > 1`. Suggested wording: "…and the best blend need
   not be balanceable by any positive volumes". Also make l. 1178 "Either way" read
   conditionally ("In either case"). Add a `paper/CHANGELOG.md` line.
   Optional: "costs at most a known factor" (l. 85) is correct (Kantorovich, l. 875) but
   could say "a factor known from the eigenvalues of `K`".
2. **Novelty in the abstract.** The intro already credits Poon & Lu (2015) for the model,
   BLUP and pair estimators and lists what is new (l. 175–185). The abstract does not: add
   one clause naming the closest prior work and that the new part is the blend (`z` for any
   `K`, `c_j`, price of the blend form, balance).
3. **Bring the blend-vs-BLUP price forward.** Reviewer finds it the most interesting result.
   It is in the intro (l. 160–162) as a closing remark; consider making it one of the three
   headline results with `z ∉ [0,1]`/`c_j` and the totals-vs-rates message (item 5).
4. **"A fit with no tuning" (l. 1410) reads stronger than the evidence.** Say: no hand-set
   shrinkage parameter, but one common correlation is a modelling choice; the fit clips
   `ρ̂` at 0 (checked: `app/engine.js:1373`, `Math.max(0, rbar)`), while the theory allows
   negative `ρ`; credibility-weighted variances have no general unbiasedness result and
   `ρ̂` is biased (rates robust in simulation only). One or two sentences, in §5 and in the
   Conclusion's "what is not settled".
5. **Applied headline: correlation matters for the risk of totals more than for each rate.**
   Already in §9 crop (l. ~3257–3270, "Where it matters: the risk of a total"; "gains are
   small and often within chance"). Promote it to the intro and Conclusion (and possibly the
   abstract). Across the four data sets the gains came from a common trend (Hachemeister),
   unequal noise variances (WC), layer correlation (Wisconsin), not from cross-cohort `ρ`.
6. **Call §9 "diagnostic case studies", with its limits in one list:** short histories;
   WC's last year possibly immature; bootstrap resamples cohorts, not future years; crop is
   one line; no portfolio yet with strong cross-cohort noise correlation *and* a rate gain.
7. **Structural vs distributional assumptions.** "Distribution-free" is true, but the
   assumptions that matter are structural: common prior mean, independent levels (base
   model), no serial noise correlation, the contemporaneous `ρ` structure, variance ∝ 1/w.
   Put them in one list in §2 (the watch list near l. 457 is partial), plus
   `K = L + N` (level covariance + noise covariance; base model `L = τ²I`) with a sentence
   per extension in §8 saying which part it changes.
   Also state in §7 or the intro: second moments suffice for the best linear predictor
   under squared loss, not for quantile/asymmetric loss, tail risk or capital.
8. **Negative GLS weights: three questions.** One paragraph in §3.1: optimal under squared
   error / stable under estimated `K` / acceptable operationally (explainable premiums).
9. **One hand-checkable three-cohort example.** Check first whether the running example
   (l. ~759, "1.000, 1.038") already shows all of: non-diagonal `K`, `b` with a negative
   weight, `z ∉ [0,1]`, `c_j`, and blend-vs-BLUP MSE. If not, one table with numbers a
   reader can reproduce in a spreadsheet (and an app preset).
10. **Diagnostics for a fitted `K̂`.** Add to the Conclusion's "From data to a model"
    checklist: eigenvalues/condition number of `K̂` (§2.2 l. 564 says PD ≠ well conditioned
    but gives no check), spread of `b`, sensitivity of premiums to a plausible change in `ρ̂`.
    And one paragraph on effective information: with `T` periods, `ρ` is estimated from
    `T` cross-sections however many cohorts there are.
11. **Positioning of Huang & Wu (2015).** Read in full already (`studies/literature.md`
    §10q); check the paper distinguishes their dependence structure from ours in §10.

## B. References (catch-up chat; Default, Sonnet; Opus not needed)

12. **Unchecked entries.** `paper/references.tex` has entries whose titles/venues are
    marked unchecked; §10 says some works were read only in summary or from memory
    (l. 3546, 3579); Riegel (2026) is cited from its abstract (l. 2446). Before any
    submission: verify every entry (open-access copies only), read the remaining
    closest works in full (Poon & Lu 2015: only some pages read, §10q), and remove the
    "from memory" caveats. Riegel: a full comparison with §8.4/§8.6 if an open copy exists.

## C. Owner decisions (no chat until decided)

13. **Journal version vs project document.** Reviewer: 85 pp. is a theory article, handbook,
    project log, Lean report, simulation catalogue and reserving paper at once. Suggests a
    shorter core paper (model, blend, general `z`, BLUP price, balance, estimation, a few
    extensions; proofs stated conventionally, Lean as supplement) and a separate
    reserving/application paper, keeping `paper.tex` as the comprehensive document.
    "See" lines and navigation text would move out of the journal version.
    Fits the four-document design; the cost is a second LaTeX source to keep in sync.
14. **Extensions table (reviewer's view):** unequal histories and groups/crossed: keep;
    choosing cohorts: most interesting open area; monthly factor: needs data validation;
    several quantities (frequency/severity, layers) and reserving: each a paper of its own.

## D. Research leads (owner decides; ranked by the reviewer)

The repo already ranks the winner's curse first in §11 (l. 3598ff.), so leads 1–2 agree with it.

- **L1 Selection-aware segmentation** (reviewer's first choice). Choosing cohorts/groups
  from the same noisy data; hard vs soft membership (van Rijn, Weber & Merz 2026, cited
  l. 2324, 3489); selection-adjusted gain of a split; cross-fitting/sample splitting.
  Repo: §8.3, open direction "correction for the winner's curse of a data-chosen cut"
  (l. 3640). *Who uses it:* anyone segmenting a tariff. Opus (new derivation).
- **L2 Structured covariance for many cohorts.** `K = L + C + S`: distance decay, low-rank
  factor, sparse/tapered, REML/MINQUE; judged by premium error after estimation, not matrix
  error; separate value for rates vs totals. Crop data as testbed (distances available).
  Search `studies/literature.md` first (spatial line, §10q "for later").
- **L3 Dynamic credibility and reserving.** AR(1)/random-walk calendar effects, Kalman
  form (listed as "Evolutionary credibility", l. 3674), compare with Riegel (2026).
  Reviewer: a separate reserving paper.
- **L4 Cohort-level uncertainty and asymmetric loss.** Intervals for individual levels and
  their coverage under skewed claims (Reluga et al. 2026: naive 95% intervals at 2–4%
  coverage); one-sided underpricing risk. Needs a distribution layer beyond second moments
  (allowed in its own files, per CLAUDE.md).
- **L5 Tariff and credibility from the same data.** Cross-fitted tariff, then credibility on
  residuals with dependence. Repo: §8.6/§10 tariff-first result; already open.
- **Data wanted:** portfolios where shared shocks matter (cat-exposed property,
  reinsurance, commercial accounts with common industry drivers).

## Suggested order

1. A1 (abstract) now, with A2–A6: one paper catch-up chat (Default, Sonnet).
2. B12 references: one chat (Default, Sonnet).
3. A7–A11: a second paper chat (Default, Sonnet); A9 may need a study script.
4. Owner: decide C13 (split or not) before more paper growth.
5. Research: L1 or L2 (Opus; Lean if a statement comes out of it).
