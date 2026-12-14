# Changelog of the journal article

What changed in `paper/journal/article.tex` (*Optimal credibility blending under correlated
cohort noise: factor, efficiency and balance*), newest first. The article is **versioned**
(owner, 2026-12-14): each posted revision has a fixed version line on its title page (version
number, date, source commit; written by hand, not by CI) and an entry here. Posted copies
(SSRN, later arXiv) are replaced or versioned from the same file; exact differences:
`git log -p -- paper/journal/article.tex`.

One line per change a reader would notice (a corrected claim, a new result, a changed
statement on checks); typo fixes are not listed.

## Unreleased (after version 1)
- New Proposition 4.4: the best factor for correlated levels, $z_j = (L_{jj} - (Lb)_j)/(K_{jj} - s^2)$,
  promoted from a remark so that later articles can cite it; Appendix A lists its Lean declarations.
- §8: a paragraph fixing the notation of the fitted model (raw and repaired $\hat K$, per-pair counts).

## Version 1, 14 December 2026
- First version, for posting on SSRN as a working paper ("comments welcome"; contact: the
  repository's issue tracker). Title page carries the working-paper label and version line.
- AI statement says plainly that no statement has yet been checked by hand, and names the five
  groups the author will check first (best factor, two cohorts, price of the blend form,
  balance, best correction and shift).
- Source commit: the one named on the title page.
