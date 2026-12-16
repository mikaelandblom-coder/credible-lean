# Owner's read of the journal article, 2026-12-16

The owner annotated a PDF of `paper/journal/article.tex` (27 notes; title page version line
"Version 1, 14 December 2026", content as of commit c39edd3). Owner: "look at my annotations as
suggestions, I trust your judgement. But if I found real gaps we need to be careful not to add
them back to our second article." Triage (Default chat). **Fixed** = changed in `article.tex`;
**answered** = no change needed, answer here; **gap** = a real gap, also listed for article 2 in
`paper/journal/SERIES.md`.

## Real gaps

1. **p. 2, the "large card" (gap).** Owner: is this the thesis model, where correlation shrinks
   with volume? Not an intended assumption, and not sensible in general. *Yes.* (M2) fixes the
   correlation `ρᵢⱼ`, so with `σ²/w` the noise covariance falls with volume; a shock that hits
   every card alike does not (Finding 23, `Credibility/Models/Shock.lean`). For two cohorts
   `z₁ > 1` iff `v₁ < K₁₂ < τ² + v₁` (Theorem 5.1; the upper end is the singularity) (the shared noise exceeds the cohort's own noise). Under (M2) a large
   card gets there by size alone; under a shock with equal loadings and constant volumes all
   covariances are equal, so by Corollary 4.5 every `z` lies in `(0, 1)` and the blend's price is
   zero. With loadings `λ`, constant volumes: the lower condition reads `λ₁(λ₂ − λ₁)c > s₁²/w₁` (derivation, not
   in Lean): the card must be hit *less* by the shock than the other, and large. **Fixed:** intro
   example, contributions, new Remark 2.4 (fixed correlation or common shock), end of §9,
   conclusion items 1, 2, 4. Results for a general `K` are unaffected; only the reading of
   examples in terms of size changed. Lean follow-up: a two-cohort statement in `Shock.lean`
   (condition for `z₁ > 1` under loadings) and a line under Finding 23 (next-chat prompt).
2. **p. 11, comparing Bühlmann–Straub without its own estimators (gap).** Owner: does the cost of
   using BS on correlated data mean anything if BS's estimators are not used too? *Partly
   right.* Prop. 4.9 compares true-parameter rules. The fitted BS estimates `τ² − c̄` (Finding
   49); for two cohorts it still costs at most `1/(1 − ρ²)`, for three or more it can exceed the
   true-parameter bound (1.635 against 1.5625 at `r = 0.5`). **Fixed:** Remark 4.10 says so,
   citing the companion paper.
3. **p. 22, the promise of a hand check (gap in process).** Owner does not want to promise it.
   **Fixed:** the promise and the list of statement groups are gone; the AI-review paragraph
   shrank to one sentence ("Is this part really needed?"). `PLAN.md` decision updated.
4. **p. 21 and p. 3, "the common shift is the correction to use" vs the best correction (gap in
   wording).** The conclusion recommended the shift while Theorem 7.4 gives the best correction
   `γ*`. **Fixed:** contributions and conclusion name `γ*` as the best and the shift as the simple
   alternative with a bounded excess.

## Wording (fixed)

- p. 1 title page: repository linked once; comments go to Discussions or Issues.
- p. 1 abstract: "portfolio weight", "quadratic form", "price", "benchmarking" and the
  eigenvalue bound replaced by words; the own-data weight is said to lie between the portfolio
  estimate's weight on the cohort and that weight plus one. (Owner: "is this entity below 1?"
  No: `c₁ = 25/21` in Example 5.6; it is at most `bⱼ + 1`.)
- p. 2 "for every noise covariance" (seems strong): now "for any positive definite covariance
  matrix, taken as known".
- p. 2 contributions hard to read before the article (notation defined later): rewritten in
  words, with `b`, `s²`, `τ²`, `vⱼ` explained first; "loses what?": now "excess mean squared error
  over the BLUP"; clipping sentence: now "guaranteed not to raise the error exactly when the best
  factor lies in [0, 1]; otherwise it can" (owner: "harmless only when it does nothing?" No: it
  is about clipping an *estimated* factor; Prop. 5.7).
- p. 3 "cost": the contributions now define error, cost, loss and price once (excess MSE), and
  translate an MSE ratio into a root-MSE percentage.
- p. 6 Lemma 3.1 proof: one sentence in words before it.
- p. 13 "did we not show the general blend form including `cⱼ`?": now shown,
  `μ̂ⱼᵇ = cⱼμ̂ⱼ + (1 − cⱼ)μ̂₍ⱼ₎` with `μ̂₍ⱼ₎` the portfolio estimate without cohort `j`, rescaled
  (one line of algebra; checked on Example 5.6).

## Answered (no change)

- p. 2 "are all these results obvious?": the Bühlmann–Straub case (diagonal `K`) is classical;
  for a general `K` the factor's form, its range, the own-data bound, the exact price and the
  balance condition are not in the literature we found (Table 1).
- p. 3 and p. 21 "do we explore the equal-covariance case / this model more?": Corollary 4.5
  (closed form), Proposition 4.7 (converse for three cohorts), Findings 5 and 50; it is exactly
  the common shock that hits all cohorts alike (new Remark 2.4). Corollary 6.4 covers moving a
  share `θ` towards the BLUP.
- p. 3 "can the cost tell us something beyond ranking; does `x²` vs `x^2.5` matter?": the cost is
  MSE in squared units of the rate; its root is a standard error. Squared loss is what makes the
  core distribution-free; another loss needs the distribution (LINEX: Findings 106, 107).
- p. 17 "do we cover how to estimate φ*?": `φⱼ` are loss weights the user chooses (e.g.
  exposures), not estimated. `γ*` and `ψ` come from `K` and are estimated by plug-in; what that
  costs is not covered (article 2 territory).
- p. 21 "could clipping be valid if the data are in fact uncorrelated but we assumed
  correlation?": yes. If the truth has `z ∈ [0, 1]` (independent cohorts, or a shock hitting all
  alike), clipping an estimate can only help (Prop. 5.7). The conclusion now says so.
- p. 22 "is 'recomputed from the formulas' enough; simulations?": for exact theorems Lean is the
  check. A simulation could add evidence on what Lean cannot see, that the model's moments match
  data; none is cited in the article. Not added.
