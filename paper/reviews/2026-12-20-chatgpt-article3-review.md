# External review of article 3, 2026-12-20 (ChatGPT)

A review of the PDF of `paper/journal/a3/article.tex` (draft of 20 Dec 2026, after Gemini's review was applied), pasted
by the owner into a Default chat and checked there the same day, with a follow-up in which ChatGPT corrected its
Neuhaus reference. Rated **6/10** in that chat, against Gemini's 7/10 (`2026-12-20-gemini-article3-review.md`):
a useful novelty grading and real reserving references, but no numbers recomputed, no error found, about half of its
requests already in the draft, and three references with wrong years or conflated in the first pass.

**Verdict in one line:** a worthwhile actuarial methods paper, not a new theory; narrow the novelty claims, add the
reserving literature, and centre Corollary 3.2, Proposition 5.1 and Proposition 5.2.

## Its novelty grading (kept as the owner's reference for framing)

| Result | Its judgement |
|---|---|
| Theorem 3.1 | Established BLUP geometry; keep as foundation |
| Corollary 3.2 | Strong model-specific characterization (M2 vs S); make central |
| Proposition 5.1 | Correlated-row extension of single-row IBNR sufficiency; make central |
| Proposition 5.2 | Exact analysis of double shrinkage; make central |
| Corollary 5.3 | Generalizes Mack's (2000) Benktander credibility; compare explicitly |
| Proposition 5.4 | Shared-pattern estimation effect; keep with tighter scope |
| Proposition 5.5 | Useful decomposition and empirical result; keep secondary |

## A. Checked and applied (2026-12-20)

1. **Reserving literature for §5.** Hesselager and Witting (1988, ASTIN Bull. 18(1)) verified in SciSpace (abstract):
   credibility IBNR model with random delay probabilities, which lower credibility, down to negative. Neuhaus (2019,
   Scand. Actuar. J.) verified (abstract truncated): credibility reserving when development follows Bühlmann–Straub
   models; ChatGPT gave it as an ASTIN 2016 colloquium paper, its earlier version. Hürlimann (2009, ASTIN Bull. 39(1),
   already in `studies/literature.md` §10ax): ChatGPT's "Hürlimann (2013)" matches it. **Applied:** a "What is known and
   what is added" sentence after Proposition 5.1, H&W after Proposition 5.4, Hürlimann next to Mack (2000) after
   Corollary 5.3; three references added; `studies/literature.md` §10ch.
2. **Relation to existing work per proposition.** **Applied** for §5 (Props 5.1, 5.2, Cor 5.3, Prop 5.4); Corollary 3.2
   already had its sufficiency paragraph (Gemini review), Corollary 5.3 its Mack (2000) line.
3. **Name of Proposition 5.2.** "BF shrinks twice" reads as a claim about BF itself. **Applied:** "A Bornhuetter–Ferguson
   ultimate used as independent data shrinks twice", plus a sentence that the proposition leaves BF as a reserve alone.
   Concordance row renamed.

4. **Neuhaus (2026)**, *The Benktander Golden Stairs and other parameter-free credibility methods in loss reserving*,
   Scand. Actuar. J. 2026(4), 392–411 (ChatGPT's second answer; first answer had conflated it with Neuhaus 2019). The owner
   supplied the open-access PDF (not stored); read in full 2026-12-20. One cohort, known prior and pattern; the factor has
   volume `pπ` (eq. 8); Benktander `z = π`, iterations `1 − (1 − π)^m`; parameter-free `z` judged by weighted relative
   efficiency; §7: a random (Hesselager–Witting) pattern lowers the optimal factor. No correlated years, no prior from other
   rows: Corollary 5.3 (any `R`) and Proposition 5.4 (shared pattern across cohorts) are not in it. **Applied:** cited after
   Propositions 5.1, 5.2 and 5.4.

## B. Already in the draft (no action)

- Isotalo and Puntanen (2006), Baksalary and Kala (1981): cited after Corollary 3.2.
- The link to Mack (2000) written out (his `t`), with the extension to any `R`.
- No calendar effect in Proposition 5.1 (stated after it); Proposition 5.4's independent pattern is in its statement, and
  the same-triangle case is said to be untreated.
- "Best" means best linear unbiased, costs at true moments: defined in the introduction ("What is meant by error, cost and price").

## C. Not applied

- **Mack (2015)** on BF prediction error: the repo has Mack (2008), same topic; probably a wrong year. Not cited (BF as a
  reserve is outside the article).
- **Frees (2003), Wen, Wu and Zhou (2009), Englund et al. (2008)** on correlated credibility in general: belong to article 1's
  scope; article 3 builds on it.
- **Title** ("correlated cohorts" while the levels are uncorrelated in §2–3): the series prefix is the owner's (SERIES.md); the
  abstract already says the noise is correlated. Owner's call.
- **Restructure around two questions; Proposition 5.5 secondary:** already bridged after Gemini's review; no further split.
- **Estimated-moment efficiency, rolling-origin tests with refitted patterns:** article 2 and the article's "What is not settled".
- **Independent human review of Lean statements:** by `paper/journal/SERIES.md`, reviews are of the PDF only.
