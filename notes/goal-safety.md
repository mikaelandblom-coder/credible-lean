# Goal: when is a fitted credibility rate safe? (chosen by the owner, 2026-12-22)

**Goal in one sentence.** One general theorem, for every model in the repo, that says when a rate built on *wrong or estimated*
second moments is still no worse than the tariff or the portfolio average, and how far its stated error can be off.

Extends Finding 132 (a), which is the equal-weight sum over cohorts, one shared level variance. Part of the spine: E
(`unification.md` §2). Points 1, 2 and 3 are in Lean (`Credibility/Price/SafeFit.lean`, Finding 133); 4 has a short proof by hand, not yet reviewed.

**The sentence for an actuary (2 below).** If your `k` is within a factor two of the right one, credibility is never worse than the tariff
and never worse than own experience, for any cohort, any total and any correlations.
Proviso: the *pattern* of the noise (volumes, correlations) and of the levels is right, and `k` is not fitted from the same data (4 and the hard points).

## Setting
Data `y`, `Cov y = K ≻ 0`, target `θ` with `Cov(y, θ) = ℓ`, `E y = Xβ`. The rule is the BLUP on working moments `K̂ ≻ 0`, `ℓ̂`, first taken
independent of `y`. Its own-data part is `cᵀy`, `c = P̂ℓ̂` (`P̂` as in Finding 132, for a general `X`; `c = K̂⁻¹ℓ̂` with known mean).
So `Xᵀc = 0` and `cᵀK̂c = cᵀℓ̂`. Reference: the rule without the own-data part.

## What is within reach
1. **Factor two, for every target.** Fixed part known (a tariff), or taken with the true GLS weights: `MSE(fit) − MSE(reference) = cᵀKc − 2cᵀℓ`, exactly.
   If `ℓ̂ = λℓ` and `Var(aᵀy) ≤ (2/λ)·aᵀK̂a` for all `a` with `Xᵀa = 0`, the fit is no worse, for *every* target at once (each cohort,
   each total, any volume weights, any `X`). With `K = (2/λ)(1 + ε)K̂` it loses for every target with `c ≠ 0`: 2 is sharp.
   *Proof:* `cᵀKc ≤ (2/λ)cᵀK̂c = (2/λ)cᵀℓ̂ = 2cᵀℓ`. ∎
   Reading: `τ²` overstated up to twofold and noise not understated is always safe on top of a tariff.
2. **`k` within a factor two, both benchmarks.** `K = L + V`, `L̂ = λL`, `V̂ = νV`; only `r = ν/λ = k̂/k` matters.
   - *Not worse than the tariff* (known fixed part) if `r ≥ 1/2`: 1, since `K ⪯ (2/λ)K̂` follows from `λ ≤ 2ν`.
   - *Not worse than own experience* if `r ≤ 2`: the rule is `y − V̂P̂y`, so its own-experience error is 1 with the *noise* as target.
     The average drops out, so this holds for every cohort also when the average is estimated with `K̂`'s weights.
   Both bounds are sharp over portfolios (one cohort: `z → 0`, `z → 1`). So over all portfolios, `r ∈ [1/2, 2]` is exactly the safe range.
   Known for the second half: ridge regression's penalty below `2σ²/β'β` (Theobald 1974). Mahler (1986) has the cost against the *best* rule, at most 1/8 at a factor two (`literature.md` §10cs).
3. **The stated error, any shape.** If no combination of data and target has more than `κ` times its working variance (among combinations
   free of `β`), the true MSE is at most `κ` times the stated one. Covers a wrong `ℓ̂`, an estimated average, any model.
   *Proof:* the prediction error is such a combination. ∎ Known with known means (Stein 1999, §3.2 (4); `literature.md` §10ae); ours to state: with an estimated `β`.
4. **`τ̂²` from the same portfolio.** Known tariff, independent cohorts, `ẑⱼ` computed without cohort `j`: the excess is exactly
   `E[ẑⱼ²](τ² + vⱼ) − 2E[ẑⱼ]τ²`, any claims law, any number of cohorts. So the border is explicit; it is not "always safe": with `J = 20`,
   volumes over a factor 7, every cohort lost at `τ² = 0.05`, none (normal) or 13 (skewed) at `τ² = 0.3` (100 000 simulated portfolios).

## Where it stops being easy (the ambitious part)
- **Estimated average, one cohort, against that average.** 1 and 2 fail for a single cohort when the average uses `K̂`'s weights: `τ² = 1`, `v = (39.8, 11.1)`, `v̂ = (20, 31.6)`
  has `K ⪯ 2K̂`, yet one cohort loses 0.73 (the other gains 0.77). With only `k` wrong, two cohorts are enough: `v = (6, 2)`, `r = 0.5`, cohort 1 has 5/2 against 22/9 (in Lean, `lt_predMse_blup_fitted_average`); by hand, for two cohorts at `r = 0.5`, `τ² = 1`, cohort 1 loses iff `v₁ − v₂ > 2`. Three: `v = (18.7, 6.9, 0.16)`, two of three lose (S210). True in the sum (132 (a)). What is the right per-cohort condition?
- **Wrong shape of the levels.** With `L̂` not a multiple of `L`, `L̂ ⪯ L` and `V̂ ⪰ V` do not make the fit safe, not even in the sum (random search).
  This is the case of a fitted `φ`, group effect or factor. Which condition replaces `ℓ̂ = λℓ`?
- **Same data, correlated cohorts, any claims law.** 4 uses independence. Finding 129 has the normal limit. Does leaving out cohorts or periods carry it over?
- **A check on real data.** `K ⪯ 2K̂` is about the unknown `K`. Can the data support it, or does it only give a direction in which to err?

## Steps (each one chat)
| | Step | Where | Done when |
|---|---|---|---|
| S0 | Prior art | Default | **done 2026-12-22**, `literature.md` §10cs. Left: the closed papers of Trenkler and Wei (1995–97), needed before an article claims the own-experience half as new |
| S1 | 1, 2 and 3 at the level of `Core.blup`; Finding 132 (a) next to it, shared lemmas stated once | lean | **done 2026-12-22**, `Price/SafeFit.lean`, Finding 133 |
| S2 | Instances: tariff, groups, crossed, Kalman, shock, matrix credibility, BF against chain ladder. Corollaries only where `ℓ̂ = λℓ` holds, else 3 | lean | one line each, or the reason it fails |
| S3 | 4, then correlated cohorts | lean | excess and border in Lean; counterexample or proof for the correlated case |
| S4 | The two hard points: per-cohort condition, wrong shape | lean | a theorem or a counterexample for each |
| S5 | One rule for the actuary: handbook, paper, app; whether article 2 builds on it | Default | published |

### Next: S2 (Opus, lean)
**Goal.** For each model in the repo, say which form of Finding 133 it gets: `k` within a factor two (both benchmarks), the general condition only, or the stated error only; one line each, or the reason it fails.
**Open questions.**
- What does "`ℓ̂ = λℓ`" mean when a model has several level variances (groups `φ`, crossed effects, a factor)? One common factor on all of them is covered; errors in their *ratio* are the "wrong shape" of S4.
- Is a Kalman random-walk level a case with `L` known up to one factor, or does the drift variance count as shape?
- Common shock: the shock is noise for the level but part of the target in a forecast. Which side of `K = L + V` is it on for each target?
- BF against chain ladder: is chain ladder "own experience" (`wᵀy`, unbiased) and BF the tariff in the sense of `SafeFit`, given that the pattern is known?
- Matrix credibility: does the scalar-target form cover it (every premium is a scalar target, `lem:CV_blupW_eq_blup`), so that nothing new is needed?
**Suggested approach** (not checked). `SafeFit` takes any `L`, `V`, `X` and `wᵀθ`; for data cells `L = ZGZᵀ` and any `w` with `Zᵀw` the target's loading. So first try to state one lemma for `K = ZGZᵀ + V` and see how many models are instances by their existing `K = …` lemma; write a corollary only where a reader would look for that model by name, else a table row in this note. Known tariff: a design without columns (`residK_of_isEmpty`).

**Stop rule.** S1–S2 are useful alone. If S4 has nothing after three chats, log the counterexamples and go to S5.

## Why this and not the alternatives
- *Another unification:* U0–U6 are done (`unification.md` §3). What is left (roadmap 2g (b)) consolidates one proof and gives no new claim.
- *A cleanup:* four open name clashes in the `PROGRESS.md` backlog, no `sorry`. S1–S2 bring the cleanup that pays, by stating Part E's comparisons once.
