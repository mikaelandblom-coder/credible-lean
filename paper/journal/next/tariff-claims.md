# Credibility on a GLM tariff: claim sheet and score (2026-12-28; no draft, owner to decide)

Asked for in `notes/decisions.md`. Findings 138, 139, 151, 160 (146 as a possible extra); prior art `studies/literature.md` §10cu, §10ee; data check S258.
**Result: 16, below the gate (18).** The bus data can be fetched, but they do not show the headline. Recommendation at the end.

Words: *entity* = company or car model with its own level; *class* = tariff class; `m` tariff, `U = zR + 1 − z` level, `R` claims over tariff premium; `κ = σ²/τ²`; `p` = variance power (1 counts, between 1 and 2 pure premium, 2 severity).
*The loop* = GLM with `log U` as offset, then credibility, repeated (Ohlsson and Johansson 2004, 2006, 2010; Ohlsson 2008). Status: [Lean], [hand], [data], [sim].

**Question.** A tariff GLM and credibility are fitted in turns on the same data. Where does that end, and are the prices right?

## Claims
1. **Class premiums (151).** At the loop's resting point, with one parameter per class and each entity in one class, every class is charged at most its claims for `p > 1`, for any data and any factors in `[0, 1]`. For counts (`p = 1`) every class balances. [Lean]
2. **What is left after scaling to the total: the gap between classes.** To first order in `τ²` a class is charged `1 − (p − 1)(1 − z)τ²` of its claims (`z` weighted by the GLM's volumes). So after scaling, classes of small entities are too cheap against classes of large ones, by about `(p − 1)τ²` times the difference in `z`.
   [hand, our derivation, no search made; checked numerically for equal entities and gamma ratios in S258: within 0.003 at `τ² = 0.05`, off by up to 0.031 at `τ² = 0.25`]
   Factors 0.2 against 0.8: severity with `τ² = 0.25`, charged 0.831 and 0.953, a gap of 15 %; `p = 1.5` with `τ² = 0.1`, 0.963 and 0.990, a gap of 3 %.
3. **More rounds do not help (160).** With `κ` fixed and `1 ≤ p < 2` there is at most one resting point, and the loop goes to it from any start if it exists. [Lean] The repair is the GLM without offset in the weights `w(1 − z)`. [Lean: it balances. By hand: right limit for any tariff, known from Ma & Jørgensen (2007), Finding 206]
4. **Counts: no loop needed (139).** With `κ` given and **one row per entity**, the limit is one negative binomial GLM. [Lean] If an entity has rows in several classes (a company with old and new buses) it is not: see "Corrected" below.
5. *Background, not ours:* **`τ̂²` is read too low after a tariff fit (138).** The repair is Sundt's (1987a, §3.3); the bias and its sign are a short step from him (N81). Exact bias, never positive when the tariff has a base level; dividing by the volumes' share left after the fit removes it. [Lean, for least squares; for a log link only approximate, S214 [sim]]
6. *Extra, left out:* when a tariff column is worth its price (146). Another question; it would cost focus.

## Limits, to be stated in any article
- Underpricing is **only for Tweedie and gamma** (`p > 1`). The usual frequency model has none, and Ohlsson's worked examples (car models, buses) are frequencies.
- Practice sets the total separately, and the book says the base premium of the GLM is seldom used. So the level is not the point, only the gap **between classes**; it vanishes if all classes have the same credibility.
- One parameter per class and each entity in one class. With several factors, or entities that change class, the sign can turn (counterexamples in 151 (e)).
- A log-link GLM with `p ≠ 1` and several factors is off balance by class **without any credibility**. On the bus severities that gap is far larger than what the loop adds (below).
- `κ` fixed in 3 and 4; the published loop usually re-estimates it.
- That claims and premium differ by class is not by itself a larger prediction error; that link is simulation only (S214).

## The bus data (S258, exploration)
**They can be fetched.** Same data as the book's `busscase.txt`, by its description: `swbusscase` in the R package CASdatasets (GitHub `dutangc/CASdatasets`, GPL ≥ 2). The book's own site is blocked here, so the two files were not compared.
1,542 rows: company, area (7), bus age class (5), claims, cost, exposure; 1990–98 added up. 666 company codes, where the description says 670. Exposure is described as policy years but is clearly days (9,648 bus-years). No calendar year, so nothing can be held out.

| Claim | On the bus data |
|---|---|
| 1, 2 class gap | **Not shown.** Pure premium (`p = 1.5`): `τ̂² < 0`, so no credibility and no gap, under both tariffs. Severity (gamma): `τ̂² < 0` with the area tariff; with area + age `τ̂² = 0.05`, and that rests on one company (negative without it) |
| same, plain GLM | Severity, area + age, no credibility at all: premium over claims by area already runs from 0.94 to 2.27 (0.98 to 1.40 without the largest company). The loop hardly moves it (0.92 to 2.21) |
| gamma model | Shaky here: 281 of the 616 cells with claims have a cost of zero or less (625 of 3,012 claims), which a gamma GLM cannot use |
| 4 one GLM | Frequency fits the setting, but 315 of 666 companies have several bus ages, so the negative binomial shortcut is **wrong** here: at fixed `κ` its tariff is 0.67 to 2.4 times the loop's |
| 5 `τ̂²` too low | Shown, modest: frequency by area 0.176 against 0.198 corrected; area + age 0.437 against 0.510 (approximate) |
| one company | N145 has 27 % of all claims. With area + age the loop ends at `τ̂² = 3.81`, the repair at 1.40; without the company 0.401 and 0.403 |

So the bus data are a fair example for claims 4 and 5 on frequency, and for "look at your largest company". They are not one for the headline.

## Prior art
Claims 1 to 4 are not in Ohlsson (2008), read in full, in Ohlsson and Johansson (2010, §§4.2–4.5), or in the parts read of Sundt (1987a). But: 5 is Sundt's (known; found by a parallel chat the same day), and so is one refit in credibility weights, for an additive model; 4 is the standard Poisson–gamma mixture and its EM algorithm, what was not found is the statement about the loop; 3 is a short step (N39).
That GLMs without the canonical link lose balance is known; for 1 the sign and size in this loop were not found (N33, short search). Unread and close: Ohlsson (2006), the rest of Sundt (1987a), Gning and Pierre-Loti-Viaud (2013, abstract only).

## Score (gate: total ≥ 18 and N ≥ 3)
| Lead | N | P | G | S | F | Total |
|---|---|---|---|---|---|---|
| **A. The whole loop: claims 1–4, 5 cited** | 3 | 3 | 4 | 3 | 3 | **16** |
| B. Only the class gap: 1–3 | 3 | 2 | 4 | 3 | 4 | **16** |
| C. Only `τ̂²` after a tariff: 5 | 1 | 4 | 3 | 3 | 4 | **15** |

- **N 3 (A, B):** sign, size and the loop's limit were not found, but each proof is short and so was the search; at risk of a 2. C: 1, the repair is in a credibility paper on a car tariff.
- **P 3 (A):** the question is an everyday one; the headline needs `p > 1`, a clear `τ²` and classes with different credibility, and the one real data set tried does not have them. B: 2 for that reason. C: 4, every multi-level factor meets it.
- **G 4:** any data, any factors; but one class per entity. C: 3, exact for least squares, not for a log link.
- **S 3:** "refit in the weights `w(1 − z)`" changes a published recipe, but scaling to the total already hides most of the harm, and that the refit predicts better is not proved.
- **F 3 (A):** three results on one procedure, and one that is only cited. B and C are single points.

Scored by the session that wrote the sheet, not by a fresh scorer.

## Recommendation
No article of its own now. Use the material as the tariff section of article 4 (multiplicative tariffs are already in its row). What would lift it to 18 or more:
1. *P:* a real portfolio with cost data where `τ̂²` is clearly positive, `p > 1`, and classes differ in credibility. Protocol first.
2. *S and G:* a theorem that the refit has a smaller error than the loop for `p > 1`, or claim 2 as an exact bound for several factors.

## Corrected on the way (2026-12-28)
"With `κ` given, fit one negative binomial GLM" needs **one row per entity**, its periods added up and all in one class. The theorem (139, Lean) has one row per entity and stands; our advice left the condition out.
With several rows per entity the loop still solves one likelihood, `Σⱼ [Σₜ Nⱼₜ log mⱼₜ − (Yⱼ + κ) log(Mⱼ + κ)]` with `Yⱼ`, `Mⱼ` the entity's claims and tariff premium [hand; score zero at the loop's limit in S258], but no plain GLM routine fits it. 160 covers such entities as it stands.

## The lead below, worked out (2026-12-28; Finding 206, S260, `notes/tariff-factor-proofs.md`; all by hand)
**Half true, and its repair is known.**
- *True:* for `1 < p ≤ 2` the loop's tariff is too low (some cell; every class with one parameter per class), for any claims law, if the loop has a limit. With one `τ²`, the right `κ` and few entities without claims it is one factor, `1 − (p − 1)τ²` to first order, for every cell of any tariff. One class, one size: at most `τ²((1 − z)^(1−p) − 1)/z` too low, sharp for `p = 2`. The extra error has an exact formula and an upper bound.
- *True, but in print:* the refit in the weights `w(1 − z)` has the right limit for any tariff, `κ`, `p` and `τ²` by class. It is the optimal estimating function of Ma & Jørgensen (2007). The loop itself is repaired by multiplying its GLM weights by `Û^(p−1)`.
- *False in general:* "one factor, whatever the class". With `τ²` unequal between classes, one `κ` for unequal `τ²`, or a wrong `p`, the relativities are wrong as well, a cell can be too high, and scaling the tariff before the credibility step does not repair it.
<!-- novelty: N82 2026-12-29; novelty: N88 2026-12-29 -->
- *Corrected 2026-12-29 (`studies/literature.md` §10fc):* direction and first-order factor are a short step from Ma & Jørgensen (2007), read in full; only the sharp one-class bound is "not found". The N score above was given before that.
- *No lower bound for the loss* from `z` and `τ²` alone: it depends on the skewness.
- *Finite samples, all estimated (simulation):* the refit beats the loop, also with prices scaled, at 50 entities per cell, but not the loop with the *tariff* scaled (no difference, one `τ²` and right `p`); at 3 per cell no gain is seen, and in one of four worlds it is worse.
- *The step to `κ` re-estimated* holds with one common factor: `z` ends right, the level wrong.

**What this changes for a score (owner decides; not rescored):** "one class per entity" and "not shown to predict better" are answered for large classes; the repair can no longer be claimed; the bus data still do not show the effect. Read Ma & Jørgensen (2007) and Lee & Ha (2010) in full before anything is written.

## A sharper lead, as it stood before the proofs (added earlier on 2026-12-28, after the score)
**"Scale the tariff, not the prices."** The loop puts the *whole tariff* too low by about one factor, `1 − (p − 1)τ²`, whatever the class's credibility [hand, first order; S259, one favourable world]. The relativities are then nearly right and the gap between classes comes only from the credibility step on a wrong level.
So practice's cure, scaling the prices to the total, repairs the wrong thing: it left about half of the extra squared error at low `z` in S259. Scaling the tariff until the ratios average to one in the credibility weights, then credibility once, removed nearly all of it. So did the refit.
To prove, in this order (stop at the first that fails):
1. *Literature first:* conditional against marginal means in GLMs with random effects; Lee and Nelder; Campo and Antonio (2022), whose loop takes the level from the credibility step.
2. With `κ` fixed and many entities, for **any** tariff: the refit's class tariffs tend to the true ones (its equations have mean zero at the truth), the loop's do not when `p ≠ 1`. The exact limit in one class, and the first-order factor with a bound.
3. The extra error of the loop, about `(1 − z)(p − 1)²τ²` of the best rule's, as an inequality.
4. What is left when `κ` is estimated, and when `τ²` differs between classes: a counterexample is as useful.

*If* 2 and 3 hold and are not in print, the lead answers what the score marked down (one class per entity, "scaling hides it", "not shown to predict better"). Guess, not a score: 18 or 19. The bus data still do not show it, so P stays 3 until a cost portfolio does.

**Fit with article 4, corrected:** weaker than the recommendation above says. Article 4 is about *which covariance matrix*; the tariff as a change of units (paper §8, `sec:ratio`) is that, the loop is about *how the tariff is fitted*. In article 4 the loop results are one warning paragraph; if article 4 is split, they fit the part "groups and tariffs".
