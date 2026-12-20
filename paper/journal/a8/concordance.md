# Article 8: statement concordance

Companion to `paper/journal/a8/article.tex` (*Bühlmann–Straub credibility with correlated cohorts: company size belongs in the factor, not in the
year weights*), draft of 2026-12-20, split out of article 3 (`paper/journal/a3/`, where it was Proposition 5.5 and the last paragraph of Section 5).
The numbers are the article's own. Create-before-posting rule: the posted PDF links to this file on `main`, so it must never move.

- All names lie in the namespace `Credibility` (omitted), in <https://github.com/mikaelandblom-coder/credible-lean>.
- The CI build checks that every theorem listed is free of unfinished proofs and of axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
- Statement pass: the rows below were compared with the article's wording as part of article 3's second statement pass (Claude Opus, 2026-12-20; see
  `a3/concordance.md`); the statement and proof were moved unchanged, only the numbering and the setting paragraph differ. Lean's model is
  conditional moments given a σ-algebra containing the levels; the article's hypotheses were aligned to it. No `lake build` in the split (docs environment).
- Not in Lean: the evidence of Section 3 (data analysis, numbers recomputed by the scripts named), and the factor-price remarks after the proposition
  except as listed.

| Result | Lean or script |
|--------|----------------|
| Lemma 2.1 (vertex form; article 1, Lemma 4.1, cited without proof) | article 1's: `BlendMoments.variance_blend_sub`, `BlendMoments.errVar_eq` |
| Lemma 2.2 (inverse-variance weights; article 1, Lemma 3.1, cited without proof) | article 1's: `invVarWeight_optimal`, `invVarWeight_value`, `invVarWeight_unique` |
| Proposition 2.3 (was 5.5 in article 3; size belongs in the factor, not in the year weights) | `VarianceBlend.LevelNoisePortfolio.mse_vRule` (the three-term split), `VarianceBlend.factorPrice_misjudged` (the factor price of `z = τ²/(τ²+aN*)` in the text after it), `VarianceBlend.LevelNoisePortfolio.estVar_le_noiseV` (`Nᵛ ≥ N*`), `VarianceBlend.LevelNoisePortfolio.noiseV_eq_estVar_iff` (equality iff `v = (V/W)w`, i.e. `v ∝ w`). Model `LevelNoisePortfolio`: conditional moments given a σ-algebra containing the levels, `E[e|·] = 0`, `E[eₜeₛ|·] = δₜₛSⱼ/wⱼₜ`, `Sⱼ` any random variable, `σⱼ² = E Sⱼ`; the article's hypotheses were aligned to it on 2026-12-20 (they had been unconditional, which Lean did not cover). Lean allows any real year weights with `Σ v ≠ 0` and needs `σⱼ² > 0` only for the equality case. The article's proof uses article 1's Lemmas 4.1 and 3.1 in place of Lean's direct algebra |
| Section 3, paragraphs "Data, and the volume rule" to "In practice" (CAS, `w^κ p`, two exponents, held-out splits) | not in Lean: scripts `article3-bootstrap.js` (S183), `article3-sizenoise.js` (S184), `article3-sizeheldout.js` (S185, S186), `article3-sizecurve.js` (S188); Proposition 5.5 against Monte Carlo: `sizeexp-theory.js` (S189); note `notes/size-exponent.md` |
| Section 3, "A level that drifts" ("moves the best factor from `z*_j` to `ρz*_j`"; the middle-third loss) | `VarianceBlend.LevelNoisePortfolio.mse_vRule_drift` (Proposition 5.5's split scored against a level `Y` of other years with `Cov(Y, μ_j) = ρτ²`, `Cov(Y, e_jt) = 0`: the factor term becomes `(τ²+N*)(z − ρz*)²`, the year-weight term is unchanged); "raising the factor to `z*_j` then loses against a smaller one already close to it": `VarianceBlend.LevelNoisePortfolio.mse_vRule_drift_lt_iff` with `VarianceBlend.abs_sub_vertex_lt_iff` (`z₁ < z*` loses-to iff `z₁ > (2ρ − 1)z*`), exact for year weights `v ∝ w` (`Nᵛ = N*`), which both rules compared there use. The `0.40`, the `5 %` and `26 %`: script `article3-midtercile.js` (S190) |

## Findings in scope

| Finding | Where used, or why not |
|---------|------------------------|
| **121** size belongs in `z`, not in the within-company weights | Proposition 2.3 and Section 3 (S183–S189, `notes/size-exponent.md`); the second-order selection rule for the fitted exponent (`notes/size-exponent.md` §3) is not stated, as in the Finding |
| **122** a drifting level moves the best factor to `ρz*` | Section 3, "A level that drifts" (S190); the estimated `ρ` and why 1988–90 persists weakly stay open |
| 69 class noise: premium weights with `z` from the class noise are the BLUP | the model of Proposition 2.3 (uncorrelated companies, class noise `σⱼ²`); its BLUP statement is the case `v ∝ w`, `z = z*` |
| 89 estimated ultimates as pricing data (`w·p`) | the volume rule `w p` of Section 3 is article 3's Proposition 5.1; the lag-1 rescaled noise (0.19 against 0.44) is the open question of "What is not settled" |
| 116, 117 noise growing with the level biases the fitted mean | not used: estimation (article 2) |

Open: the lag-1 rescaled noise `0.19` against `0.44` over all years; under `ν₀/(w^κ p)` the share `p` cancels (Google Deep Review, `paper/reviews/2026-12-20-deepreview-article3-review.md`, section B). It needs a study splitting the lag-1 and all-years fits by company tercile.
