# Goal sketch: when is a fitted credibility rate safe? (proposal, 2026-12-22, owner to decide)

**Goal in one sentence.** One general theorem, for every model in the repo, that says when a rate built on *wrong or estimated*
second moments is still no worse than the tariff or the portfolio average, and how far its stated error can be off.

Extends Finding 132 (a), which is the equal-weight sum over cohorts, one shared level variance. Part of the spine: E
(`unification.md` §2). Nothing below is in Lean; 1–3 have short proofs by hand and were checked on random matrices or by simulation, not yet reviewed.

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
2. **The stated error, any shape.** If no combination of data and target has more than `κ` times its working variance (among combinations
   free of `β`), the true MSE is at most `κ` times the stated one. Covers a wrong `ℓ̂`, an estimated average, any model.
   *Proof:* the prediction error is such a combination. ∎ In kind known (Stein 1990); useful because it covers every model file.
3. **`τ̂²` from the same portfolio.** Known tariff, independent cohorts, `ẑⱼ` computed without cohort `j`: the excess is exactly
   `E[ẑⱼ²](τ² + vⱼ) − 2E[ẑⱼ]τ²`, any claims law, any number of cohorts. So the border is explicit; it is not "always safe": with `J = 20`,
   volumes over a factor 7, every cohort lost at `τ² = 0.05`, none (normal) or 13 (skewed) at `τ² = 0.3` (100 000 simulated portfolios).

## Where it stops being easy (the ambitious part)
- **Estimated average, one cohort.** 1 fails for a single cohort when the average uses `K̂`'s weights: `τ² = 1`, `v = (39.8, 11.1)`, `v̂ = (20, 31.6)`
  has `K ⪯ 2K̂`, yet one cohort loses 0.73 (the other gains 0.77). True in the sum (132 (a)). What is the right per-cohort condition?
- **Wrong shape of the levels.** With `L̂` not a multiple of `L`, `L̂ ⪯ L` and `V̂ ⪰ V` do not make the fit safe, not even in the sum (random search).
  This is the case of a fitted `φ`, group effect or factor. Which condition replaces `ℓ̂ = λℓ`?
- **Same data, correlated cohorts, any claims law.** 3 uses independence. Finding 129 has the normal limit. Does leaving out cohorts or periods carry it over?
- **A check on real data.** `K ⪯ 2K̂` is about the unknown `K`. Can the data support it, or does it only give a direction in which to err?

## Steps (each one chat)
| | Step | Where | Done when |
|---|---|---|---|
| S0 | Prior art: Wei & Trenkler (1995) first (nearest in kind; full text not seen, although the literature index says "full text"), Stein (1990) | Default | credited, or the claim is narrowed |
| S1 | 1 and 2 at the level of `Core.blup`; Finding 132 (a) next to it, shared lemmas stated once | lean | in Lean, new Finding |
| S2 | Instances: tariff, groups, crossed, Kalman, shock, matrix credibility, BF against chain ladder. Corollaries only where `ℓ̂ = λℓ` holds, else 2 | lean | one line each, or the reason it fails |
| S3 | 3, then correlated cohorts | lean | excess and border in Lean; counterexample or proof for the correlated case |
| S4 | The two hard points: per-cohort condition, wrong shape | lean | a theorem or a counterexample for each |
| S5 | One rule for the actuary: handbook, paper, app; whether article 2 builds on it | Default | published |

**Stop rule.** S1–S2 are useful alone. If S4 has nothing after three chats, log the counterexamples and go to S5.

## Why this and not the alternatives
- *Another unification:* U0–U6 are done (`unification.md` §3). What is left (roadmap 2g (b)) consolidates one proof and gives no new claim.
- *A cleanup:* four open name clashes in the `PROGRESS.md` backlog, no `sorry`. S1–S2 bring the cleanup that pays, by stating Part E's comparisons once.
