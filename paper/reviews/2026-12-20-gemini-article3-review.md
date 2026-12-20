# External review of article 3, 2026-12-20 (Gemini)

A review of the PDF of `paper/journal/a3/article.tex` (draft of 20 Dec 2026), shared by the owner as a
Gemini link (https://gemini.google.com/share/7eea9e4b34b4a81acba65961e860dc99) and checked in a Default chat
the same day. Rated 7/10 in that chat: the worked numbers were recomputed and there is one real wording catch,
but about a third of the review is advice on journals and packaging.

**Verdict in one line:** strong on practice, light on mathematical depth; stand-alone article if
§5.5 is bridged or split out, literature added and the factor-price sentence fixed.

## A. Checked and applied (2026-12-20)

1. **Numbers.** Recomputed Example 3.4 (rows 1 and 3, M2 and S, own shock `C = 0.3 I`), the Section 5.1 weights,
   error and price, the Proposition 5.2 example and the data yardstick `r/((1+r)z)`: all agree. No action.
2. **Factor price after Proposition 5.5.** "Vanishes as `z*→1` (and as `z*→0`)" is false for a fixed `z`
   (it tends to `τ²(1−z)²`). Valid. **Fixed:** the sentence now says so and gives the factor price of a rule
   that mis-scales the noise, `z = τ²/(τ²+aN*)`: `τ⁴N*²(1−a)²/((τ²+aN*)²(τ²+N*))`, which vanishes at both ends
   (checked numerically).
3. **Linear (prediction) sufficiency.** Corollary 3.2 is linear prediction sufficiency of the cohort means.
   Valid; not in the repo before. **Fixed:** paragraph after Corollary 3.2 citing Baksalary and Kala (1981) and
   Isotalo and Puntanen (2006) (both found with SciSpace, abstracts; `studies/literature.md` §10ca). Drygas (1983)
   and "Isotalo et al. (2017)" were not cited: the first was not found in SciSpace, the second matches
   Isotalo, Markiewicz and Puntanen (2018), a book chapter.
4. **Variance power in §5.5.** The within-company exponent near 1 is the chain-ladder assumption. Valid.
   **Fixed:** one clause citing Mack (1993) and Murphy (1994) (both already in `literature.md`). Bardis, Majidi
   and Murphy (2012) not cited: not in the repo, not checked.
5. **Hachemeister held-out quarters (Example 3.5).** The model price is 0.09–0.22 %, the realized excess
   2.2–6.0 %; the text called this "the same picture". Valid. **Fixed:** the sentence says the sign agrees and
   the size is 25–30 times the model's, which five states cannot separate from chance or misspecification.
6. **AI statement.** The "not yet reviewed" bullet is outdated. **Fixed:** names this review.

## B. Not applied

- **Split out or bridge §5.5**: bridged, not split (2026-12-20; see `paper/journal/a3/CHANGELOG.md`). A lead-in and contribution 4 say it is the compression question for one company, with correlation and the unknown mean dropped to isolate the factor price.
- **A simulation with estimated moments.** Belongs to article 2 (estimation) and the article's own
  "What is not settled".
- **Explain the +10 % middle-third loss** (three-year split). Studied in S190 (Finding 122): weak persistence of the 1988–90 deviations (level drift) plus tercile noise; suggested article sentence in `paper/journal/SERIES.md`, "Found while drafting article 3", awaiting the owner.
- **Human audit of the Lean statements; "no human has checked" sentence.** By the rule in
  `paper/journal/SERIES.md` (reviews are of the PDF only; the statement check is the owner's), no action;
  whether to keep the sentence at journal submission is the owner's call.
- **ASTIN submission details** (Gold OA from 31 July 2026, R/Python code preferred). Not verified.
- **"Run the cross-vendor AI review"**: this review is that pass.
