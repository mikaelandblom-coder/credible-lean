# Sums insured: a cover × layer grid with empty layers and claims stopping inside a layer

Question (2026-12-08): do the unequal-observation results (`Credibility/Models/Unequal.lean`, handbook
`res:unequal`, `res:unequal_est`) cover the card data's grid, where each cover's sum insured `L`
makes the layers above `L` structurally empty and a claim stops inside the layer that holds `L`?
Lean: `Credibility/Fitting/LayerLimits.lean`. Finding 96. Proposal: A7, E10.

## Verdict in one paragraph

`Unequal` is the wrong analogy. There, a cohort misses *periods*: noisy readings of one scalar
level that exists all the same. An empty layer is not a missing reading; its level is *zero by
construction*, and so are its noise and its row of `Λ` and `S`. The right frame is the vector model
(`CoreVector`, `Layers`, `LayerEstimation`): a card's level is one premium per (cover, layer), and an
empty layer is a coordinate that is structurally zero. Most of what the grid needs then follows as
corollaries (below). What is new: (1) the matrix blend does not depend on the units of the layers
(amounts or shares of a fixed sum insured), proved; (2) when cards with *different* sums insured are
pooled, the layer estimators estimate a mixture, and the spread of the cards' means on a layer that
holds a limit is read as level variance (Finding 96, stated with `sorry`, Monte Carlo checked).

## What follows from existing results

1. **One sum insured per cover (the same for every card).** The empty (cover, layer) cells are the
   same for all cards. Drop them: the grid is the set `R` of reachable cells, and `Layers`,
   `LayerEstimation`, `LayerPlugIn` apply with `P := R`. On the full grid `Λ + S` is singular (zero
   rows), so `Z* = Λ(Λ + S)⁻¹` is not defined there (Lean's `⁻¹` of a singular matrix is `0`): the
   blend must run on `R`. A7's "smaller `P` per cover" is exactly this; Finding 63's break-even uses
   `P = |R|`.
2. **A claim that stops inside a layer.** The layer holding `L` pays the band
   `g(y) = min(max(y − a, 0), L − a)`, a band function like any other. `LayerMoments.covariance_csum`
   gives its noise for any size law: `cov = E N·E[gh] + (Var N − E N)·E g·E h`.
3. **Noise at the limit (a mass point at `L`).** The same formula: only `E g`, `E gh`, `E N`, `E N²`
   enter. So the noise of every layer is proportional to the volume whenever `E N` and `Var N` are
   (Poisson, or a mixed Poisson with a per-unit mixing); a mass point at the limit changes the *size*
   of `S` (more `E g²` in the top reachable layer, and full-width pieces in every layer below it, so
   `S` is never diagonal, Finding 62), not its *scaling*. Proposal E10's question "does the mass point
   break the variance proportional to volume" has the answer *no* for second moments. What it does
   change is the fourth moments (`Cumulants`): a capped claim has a lighter tail, so `Ŝ` is less noisy
   than uncapped. Nothing to prove.
4. **Sums insured that differ by card, cut in amounts at every limit.** Each card reaches a prefix of
   full layers, identical in content to a high-limit card's layers if the ground-up claims are common.
   - *Prediction:* the BLUP of a card's total on a ragged grid is `Blup.blup` with the cells
     `{(j, t, p) : p reached by j}` and the layer-indicator design; it exists iff every layer is
     reached by some card (`Blup.info_posDef` needs full column rank). Corollary, nothing new.
   - *Estimation:* entry `(p, r)` of `Λ̂`, `Ŝ` is a scalar bilinear form (`LayerEstimation`
     docstring), so `lambdaHat_unbiased` on the sub-portfolio of cards that reach both `p` and `r`
     is unbiased; needs at least two such cards. This is the vector twin of `res:unequal_est`'s
     per-pair count (there: periods both cohorts share; here: cards that reach both layers). The
     assembled `Λ̂` can fail to be PSD: `ConeProjection`. Corollary; efficiency (using cards that
     reach only one of the two layers) not addressed.
   - Here, and only here, `Unequal`'s *idea* carries over (`PartialCorr`: an entry is estimated on
     what shares it), not its theorems.

## What is new

### (a) Shares versus amounts: the blend is unit-free (proved)

`VecBlendMoments.bestZ_conj`, `errVar_conj`: in units `Dμ` (`D` invertible; amounts =
`diag(L)`·shares) the best matrix is `D Z* D⁻¹` and the error covariance `D·errVar·Dᵀ`. So for one
card with known moments the premium is the same in shares or in amounts. **The choice matters only
through which moments are common across cards**, an assumption about the data, not the blend:

- *amounts common* (claims do not scale with the sum insured: liability-type, Mack & Fackler 2003):
  cut in amounts at the limits, ragged prefix grid (item 4);
- *shares common* (damage ratios scale with the sum insured: property exposure curves; Parodi 2020
  tests when scalability fails): cut in shares, every card has the same full grid, no empty layer,
  the top share layer holds the full-limit claims.

Travel covers (medical, cancellation, baggage) are a mix: medical is amount-like, cancellation and
baggage are bounded by the trip price or the item and closer to share-like. Check per cover on the
data: does the share of claims at the limit move with the limit?

### (b) Pooling cards whose limits differ (Finding 96, `sorry`)

`LayerEstimation.Hetero.withinS_integral`, `lambdaHat_integral`: if card `j` has its own mean `mⱼ`,
level covariance `Λⱼ` and noise `Sⱼ` (the cards' limits differ and the cut is not at the limits, or
the wrong one of shares/amounts is pooled), then with `wⱼ = vⱼ/v`, `D = Σ wⱼ(1 − wⱼ)`,
`m̄ = Σ wⱼmⱼ`, `S̄ = Σ (Tⱼ − 1)Sⱼ / Σ (Tⱼ − 1)`:

    E Ŝ = S̄
    E Λ̂ = D⁻¹ ( Σ wⱼ(1 − wⱼ)Λⱼ  +  Σ wⱼ(mⱼ − m̄)(mⱼ − m̄)ᵀ  +  v⁻¹ Σ (1 − wⱼ)(Sⱼ − S̄) ).

Derivation: `X̄ⱼ − X̄ = Σₖ(δⱼₖ − wₖ)X̄ₖ`, `Σⱼ wⱼ(δⱼₖ − wₖ)² = wₖ(1 − wₖ)`, `Λ̂ = B/D − (J − 1)Ŝ/(vD)`
(`lambdaHat_eq_bg`), `Σₖ(1 − wₖ) = J − 1`. With all moments common it is `lambdaHat_unbiased`.

Monte Carlo check (normal cells, `J = 4`, `Tⱼ = 3, 5, 2, 4`, random volumes, `m = (1, 3, .5, 2)`,
`Λ = (.5, 1, .2, 2)`, `S = (4, 1, 9, 2)`, 400 000 draws): `E Ŝ` 2.698 against 2.700, `E Λ̂` 2.405
against 2.402 (s.e. 0.003).

**For practice.** With common `Λ`, `S` and only the means differing (the straddled layer's expected
payout depends on where the limit falls in it), `Ŝ` stays unbiased but `Λ̂` is too large by the
volume-weighted spread of the means over `D`: every card's `ẑ` on that layer is too high, the
cards are trusted for a difference that is the limit, not the risk. Remedies: cut at the limits, or
put the limit (tier) in the tariff so the means are removed before credibility (`TariffBlend`,
Finding 55). The `Sⱼ − S̄` term is small (`1/v`) and has no sign.

## Parked

- Efficient estimation on a ragged grid (cards that reach `p` but not `r` also inform `Λₚₚ`): REML
  or MINQUE on the ragged design (`FactorHenderson`); not needed for a first fit.
- Development by layer (E10): a claim of a low-limit card stops developing once it hits the limit,
  so the per-layer pattern of a card is the pooled pattern of the cards that reach that layer,
  weighted by their volumes; a pattern fitted per layer mixes limits unless cut at them. Same
  mechanism as (b) for the pattern's mean; not formalized.

## Literature (`studies/literature.md` §10bh)

Klugman (1990), credibility for increased limits: data from lower limits cannot estimate means at
higher ones, the ragged-grid problem. Clark (2011), a tower of excess layers: multi-factor minimum
variance across layers, the matrix blend. Mack & Fackler (2003): in liability claims do not scale
with the sum insured (amounts). Parodi (2020): exposure rating's scalability (shares) and when it
breaks. None gives the pooled estimators' bias of (b).
