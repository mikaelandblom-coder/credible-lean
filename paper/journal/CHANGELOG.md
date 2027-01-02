# Changelog of the journal article

What changed in `paper/journal/article.tex` (*Bühlmann–Straub credibility with correlated
cohorts: factor, efficiency and balance*), newest first. The article is **versioned**
(owner, 2026-12-14): each posted revision has a fixed version line on its title page (version
number, date, source commit; written by hand, not by CI) and an entry here. A posted version is **frozen** (owner, 2026-12-20): `scripts/journal_check.py` fails CI if `article.tex` changes
without a new version (`paper/journal/README.md`). Exact differences:
`git log -p -- paper/journal/article.tex`.

One line per change a reader would notice (a corrected claim, a new result, a changed
statement on checks); typo fixes are not listed.

## Version 2 (draft in `v2/article.tex`, not posted)
No theorem, proposition, lemma or corollary changed, except that Theorem 5.5 now names the factor and weights it is about; the numbering is the same.
- ChatGPT's review of the draft (2027-01-02): the conclusion repeated the two-cohort condition for a factor above one that the introduction had already corrected; Parodi and Bonche (2010), the thesis's starting point, was not cited; Theorem 5.5 did not say which `zⱼ` it means; both tables had floated to the last pages.
- **Corrected** (Deep Review of the draft, 2027-01-02; all three also in version 1): the example of a negative factor under `b ≥ 0` had a noise matrix that is not positive semidefinite (`K₃₃` 30 → 52, `z₃ = −3/43`); the sign statement there needs `b ≠ eⱼ`; clipping is harmless for a fixed factor with known weights, not for an estimated one. After Theorem 6.2: the price is measured against the BLUP from cohort means, and the loss against period data comes on top.
- Credit: benchmarking from the BLUP under any covariance matrices is in Bell, Datta and Ghosh (2013); balanced credibility estimators are in Neuhaus (1995, 1996); the own-data weight is in Röver and Friede (2021) for independent estimates.
- **Corrected:** Remark 4.10, the two-cohort bound `1/(1 − ρ²)` is for the estimate of `τ²` at its expected value, not for "the fitted rule" (short proof added; a three-cohort example above the bound of part (a)).
- **Corrected:** Section 3, cohort means lose nothing for constant volume shares or uncorrelated cohorts under (M2); under a common shock the volumes must be constant. Reason added.
- **Corrected:** Section 3, the loss is not "small for moderate drift" at strong correlation: 0.2, 0.9 and 6.9 % at correlation 0.3, 0.6, 0.9 in the example given.
- Section 5: the advice "damping is the better tool" than `b ≥ 0` rested on simulation; now stated as open. Section 6: the same for the fitted BLUP against the fitted blend.
- "On four public data sets the correlation matters more for a total" removed (measured on one). That the data show no gain for the rates stays.
- The conclusion says when estimation is sure to add error (normal data, against the best rule on the same data) and claims no more. Section 8 gives the probability of a negative `τ̂²` as a formula.
- **Corrected** after the sceptic's check of the draft (2026-12-27, 14 points, all applied): a factor above one does not need less own noise than shared noise with three or more cohorts; the exposures balance a blend in Bühlmann–Straub, not for all independent cohorts; the abstract of version 1 left out the conditions `K ⪰ τ²I` and `b ≠ eⱼ`.
- **Corrected** (second sceptic round, 2026-12-29): Remark 2.4 on unequal volumes under (M2); "settles for every positive definite K" (two cohorts only); the shift can be best under correlation. The article's own list now has them.
- Abstract and introduction rewritten (`WRITING.md`), Figure 1 new, practice claims without a source removed, and a section "Changes from version 1".

## Version 1, 19 December 2026 (source commit ff0f100, release v4.0.0; first posted on SSRN)
Changes since the draft of 14 December, which was not posted:
- AI statement (owner, 2026-12-19): the "Computation" check is now "Simulation" (simulation studies reproduce predicted values within Monte Carlo error; example numbers recomputed); the AI reviewers are named as three tools, ChatGPT (OpenAI), Gemini and Deep Review (Google), and they read the article as well as the paper.
- Gemini review of version 1 (2026-12-19): the remark after Proposition 5.7 gives the factor for weights `b ≥ 0`, `zⱼ = (τ²(1−bⱼ) − λⱼ)/Var(μ̂ⱼ − μ̂)`, with an example of a negative factor; Proposition 4.9's proof has a plan and Wielandt's inequality as a separate step; Proposition 6.5 says where its formula comes from; small steps written out in Theorem 3.2, Proposition 5.3 (no circularity), Theorem 6.2 and Theorem 8.1.
- Findings pass (2026-12-16): Remark 2.4 adds that equal covariances need nearly equal volumes under (M2); after Corollary 6.4, the plug-in BLUP can lose to the plug-in blend; errors are averages over cohorts; forcing `b ≥ 0` does not remove negative factors (after Proposition 5.7).
- Owner's read of 2026-12-16 (`paper/reviews/2026-12-16-owner-article-review.md`): new Remark 2.4 on
  fixed correlation (M2) against a common shock, so that a factor above one is no longer tied to a
  large cohort alone (intro example, §9, conclusion follow); Remark 4.10 adds what Bühlmann–Straub
  costs with its own estimators; §5.2 writes the rate as `cⱼ` against the rest of the portfolio;
  contributions rewritten in words with error, cost and price defined once; abstract without
  jargon; the conclusion names the best balanced correction and the shift as the simple
  alternative; the AI statement no longer promises a hand check; one repository link on the
  title page, comments via Discussions or Issues.
- Owner's decisions of 2026-12-15: new title (*Bühlmann–Straub credibility with correlated cohorts:
  factor, efficiency and balance*); abstract rewritten for a plain-text read (practical hook first,
  one formula, same three contributions); Appendix B (Lean declarations) moved to
  `paper/journal/concordance.md`, linked from the introduction; the formalization paragraph cut
  to two sentences; the AI statement keeps its disclosure and drops Lean detail; the conclusion
  names the planned companion articles. Not yet built in a session (no TeX); CI step "Build the
  journal article" checks it.
- New Proposition 4.4: the best factor for correlated levels, $z_j = (L_{jj} - (Lb)_j)/(K_{jj} - s^2)$,
  promoted from a remark so that later articles can cite it; Appendix A lists its Lean declarations.
- §8: a paragraph fixing the notation of the fitted model (raw and repaired $\hat K$, per-pair counts).

## Draft of 14 December 2026 (not posted)
- First draft, for posting on SSRN as a working paper ("comments welcome"; contact: the
  repository's issue tracker). Title page carries the working-paper label and version line.
- AI statement says plainly that no statement has yet been checked by hand, and names the five
  groups the author will check first (best factor, two cohorts, price of the blend form,
  balance, best correction and shift).
- Source commit: the one named on the title page.
