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

Items 1–6 (abstract balance claim, novelty clause, headline results, "no tuning" caveat, totals-vs-rates, §9 as diagnostic case studies) are done and deleted (2026-12-08). Item numbers below are as first written.

Items 7–11 (assumption list and `K = L + N`, negative weights, three-cohort example, `K̂` diagnostics and effective information, Huang & Wu) are done and deleted (2026-12-08; 11 needed no edit, §10 already separates their dependence structure).

## B. References (catch-up chat; Default, Sonnet; Opus not needed)

Item 12 (unchecked references) is done and deleted (2026-12-08): all entries verified, see `studies/literature.md` §10bi. Left open, because no open-access copy exists: Poon & Lu (2015) pp. 294–295, 301–303, 306–310 (owner would have to supply them) (a full Riegel (2026) comparison is done 2026-12-09, author copy supplied by the owner, literature.md §10bi); Poon & Lu stays stated as partly read in the paper.

## C. Owner decisions (no chat until decided)

*Owner, 2026-12-09:* C13 is leaning yes (split off a shorter journal paper) but deferred: decide once all research leads (D) and the reference follow-ups (B) have been worked through, to see whether the framework is complete enough to publish. No split work until then.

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

1. ~~A1–A6~~ done 2026-12-08.
2. ~~B12 references~~ done 2026-12-08 (two sources not open-access, see B).
3. ~~A7–A11~~ done 2026-12-08.
4. Owner: decide C13 (split or not) before more paper growth.
5. Research: L1 or L2 (Opus; Lean if a statement comes out of it).
