# External review of article 3, 2026-12-20 (Google Deep Review)

A "Deep Review Report" (12 pages) of the PDF of `paper/journal/a3/article.tex` (draft of 20 Dec 2026, after the Gemini and
ChatGPT reviews were applied), attached by the owner to a Default chat and checked there the same day. The report itself is
not committed (owner's upload). Rated **8/10** in that chat, against Gemini's 7/10 and ChatGPT's 6/10: the most careful
line-level read of the three, the only one that says it checked every section's derivations, and it found errors both others
missed; it added no wrong reference. Weak: the length/novelty point is repeated four times, and it took the 2026 dates for typos.

**Verdict in one line:** a useful applied synthesis, modest as theory for its length; tighten Sections 3–5, and either add a
finite-sample estimation comparison or separate the uncorrelated company-size study.

## A. Checked and applied (2026-12-20)

1. **Abstract (1) and contribution 1** said any restricted rule "is the best predictor of" the compressed data. Only the best
   rule on it is; the quadratic price holds for every unbiased one and then includes its own suboptimality. **Fixed** in both.
2. **Abstract, common shock:** "neither is enough" needs "with volume-weighted means" (Corollary 3.2(b): precision weights make
   uncorrelated cohorts lossless). **Fixed.** (Third time this qualifier was missing somewhere; see `SERIES.md` lessons.)
3. **Corollary 3.2 proof, spanning step:** garbled ("m unbiasedness constraints", a scalar treated as a vector). **Fixed** with the
   reviewer's repair, checked: summing Lemma 2.1 over the J targets gives `Σ c*_k = J K_A⁻¹1/(1ᵀK_A⁻¹1)`. Duplicated sentence removed.
4. **Year-weight price "grows like z²"** after Proposition 5.5: the absolute price vanishes with `N*_j`; what reaches its full value is
   the price relative to the best error, `(z²/z*)(Nᵛ/N* − 1)`. **Fixed** (same family as Gemini's factor-price point).
5. **Bornhuetter–Ferguson crossover** (Prop 5.2(ii)): "unless the data are very noisy" undersold it. With `v = ν/(wp)`, `pv = ν/w`, the
   condition is: mature credibility factor above `1/(3 − p)` (between 1/3 and 1/2). **Fixed:** condition left bare in the statement,
   the reading added after the proof.
6. **Sign convention** in the held-out size sentence flipped mid-sentence. **Fixed:** one convention, negative = better, as the
   script (`article3-sizeheldout.out.txt`) prints it.
7. **Held-out protocol** (target, aggregation): **fixed** in one parenthesis from the script's own header (premium-weighted mean
   chain-ladder ultimate over held-out cells; per company within a third or premium-weighted). The triangle prices on the CAS
   paragraph now say "premium-weighted over the 83 companies".
8. **"60×60 covariance"** (Example 3.5, Section 4 "Best versus simple"): under (M2) the cell model has the same seven parameters as
   `K`; the risk is the assumed within-period correlation, not the number of entries. **Fixed** in both places.
9. **Hachemeister's upward trend** as one known departure behind the 25–30× held-out gap. **Added** one sentence, worded as "can favour".
10. **"Answered here only to second order (not stated)"** in "What is not settled": contradictory. **Fixed:** "not answered here".
11. **No link to this article's concordance.** **Fixed:** URL of `paper/journal/a3/concordance.md` in the AI statement.
12. **Common-effect literature for (S).** Yeo and Valdez (2006) and Wen, Wu and Zhou (2009) (both in `studies/literature.md` §3, read)
    **cited** after the model definitions, with the boundary: their common effect is permanent (correlates levels); (S) is per period
    (correlates noise). Reverses ChatGPT review point C ("article 1 material"): (S) is introduced here.
13. **Minor:** `σ² > 0` stated; "rows 1 and 2"; "annual (volume-weighted) means" (key ratios, columns sum to one); "the best rule on
    each is the best predictor"; `ℓ_x` "indexed by rows"; Corollary 5.3 "with at least two rows"; `m` → `J` in "What is not settled";
    AI statement names this review.

## B. Open

- **0.19 vs 0.44, "mostly company size"** (CAS paragraph, Section 5). Under `ν₀/(wᵏp)`, rescaling by `wp` gives `ν₀w^{1−κ}`: `p` cancels, so
  size alone needs the lag-1 fit to weight companies differently from the all-years fit (or noise scaling with `p` other than `1/p`,
  which would bear on Proposition 5.1's constant `ν_u`). Not settled; needs a study (split the lag-1 and all-years fits by company tercile).
- **Reference pages**: Hesselager and Witting (1988), Hürlimann (2009), Neuhaus (2019) lack pages; Yeo and Valdez (2006) lacks pages
  and DOI. SciSpace gives no pages; Crossref is not on the Default allowlist. Add when verified, not from memory.

## C. Not applied

- **Length vs novelty; demote Proposition 5.4; move the company-size study out** (all three reviews): left to the owner (chat of 2026-12-20).
- **Finite-sample estimation comparison:** article 2 and "What is not settled" (as for Gemini and ChatGPT).
- **Human audit of the Lean statements:** reviews are of the PDF only (`paper/journal/SERIES.md`).
- **The 2026 dates "typos":** they are the real dates.
