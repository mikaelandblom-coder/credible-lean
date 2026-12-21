# External review of article 3, 2026-12-21 (Google Deep Review, second)

A second "Deep Review Report" (12 pages) of the PDF of `paper/journal/a3/article.tex`, after the restructuring of 2026-12-20
(company size moved to article 8). Attached by the owner to a Default chat and checked there the same day; the report itself is
not committed (owner's upload). As careful as the first Deep Review: it checked every proof and found no wrong result; its points
are headlines that claim more than their theorem, one proof typo and one missed bias.

## A. Checked and applied (2026-12-21)

1. **Conclusion 2** dropped "with volume-weighted means" on the common-shock claim. **Fixed.** (Fourth time this qualifier went
   missing; see the lesson in `paper/journal/SERIES.md`.)
2. **"Bornhuetter–Ferguson used as data shrinks twice"** (abstract, introduction, contribution 1, Conclusion 1, title of Prop 5.2):
   part (ii) shows double shrinkage only above the mature credibility factor `1/(3 − p)`. The reviewer's mature-noise comparison was
   checked: entered with noise `pv`, the weight on `Û` is `pτ²/(τ² + pv)` and `z* − pτ²/(τ² + pv) = τ⁴(1 − p)/((τ² + v)(τ² + pv)) > 0`,
   so with mature noise the shrinkage is always double. **Fixed:** headlines say "with the noise of a mature year"; Conclusion 1 adds the
   threshold for the exact variance; Prop 5.2 renamed "... is mis-weighted"; the mature-noise computation added after the proof.
3. **Scope of contribution 1 / abstract (1):** known pattern, positive increments, cell noise proportional to expected claims, no
   calendar-year effect. **Fixed** in both.
4. **Theorem 3.1(iv) proof:** missing denominator `1ᵀK̄⁻¹1`. **Fixed** (conclusion unaffected).
5. **Proposition 5.1(i):** the quadratic is the MSE only for `Σ aᵤ = 1`. **Fixed:** the condition moved into the first sentence.
6. **Remark 5.4:** a fitted pattern also biases young years (`E[p/p̂] > 1` by Jensen), breaking the common mean. **Added** after the remark.
7. **Notation and wording:** `L̂ⱼₜ` in Remark 5.4 renamed `Ĉⱼₜ` (clash with `L̂ᵤ`); Corollary 5.3 title "with the credibility estimate as
   prior"; Conclusion 3 says the prior is the full-data credibility estimate, pointing to Corollary 5.3(iii).
8. **References:** Benktander (1976) added (as cited by Mack 2000; not read here); article 2 gets a bibliography entry (in
   preparation); Frees, Young and Luo (1999) cited at model (S) (`studies/literature.md` §10f).

## B. Open (need a script run)

- [x] **Model (S) on Hachemeister** (Example 3.5): the 0.08–0.10 % price is computed under (M2) only; row 3 of Example 3.4 has a
  positive price under (S), and Hachemeister's upward trend makes (S) the natural comparison. **Done 2026-12-21:** 0.12–0.62 % under (S) at moment-fitted c, τ², σⱼ² (script Part 1b, S181); sentence in Example 3.5.
- [x] **Year effect, shared or company-specific** (CAS 5–9 %, 0–3 %): state which, and describe the four year-effect models in a few
  lines (now only in article 8, Section 4). **Done 2026-12-21:** company-specific, nothing shared across companies; four forms named in Section 5.
- [x] **Pattern estimation:** whether the `wp` rule survives a fitted pattern (Remark 5.4, the Jensen bias, pooled pattern error behind
  the CAS numbers). Not planned in any article (article 2 excludes immature years, `PLAN-2.md`, Finding 91 row). **Decided 2026-12-21:** the Jensen
  point is answered and the article sentence corrected (chain ladder is unbiased for `1/p` under Mack's model; Taylor 2003); the weights question is
  a general statement, not a simulation: Finding 91 (vii) (exact identity for the price, a bound, open steps), sizes on CAS in S193. Article 3 leaves it open.

## C. Not applied

- **Date "typo" (19 December 2026):** the real date.
- **Out-of-sample backtest on CAS Schedule P:** articles 2 and 5.
- **Novelty of Theorem 3.1(i)–(ii)** in Table 1, **lemma proofs inline**, **repetition of the CAS numbers**, **ill-conditioning sentence at
  ρ = 0.9**, **(M2) needs ρ > 0 wording**, **cohort-specific σⱼ²**, **ν > 0 placement**, **"cost" in the abstract**, **incurred-triangle
  restriction**, **Corollary 3.2(b): no weighting is lossless under a shared shock with varying volume**: editorial, left for the
  pre-posting polish.
- **AI statement ("not checked line by line"):** owner's decision before posting.
