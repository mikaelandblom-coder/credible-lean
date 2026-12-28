# Statement check of article 2

**2026-12-28:** Section 7 left the article. Rows below on Theorems 7.1 and 7.3, Corollary 7.2 and Table 5 are about `../next/article2-section7.tex`; "§8" is now §7, "§9" §8 and "Appendix C" Appendix B.

## Abstract and introduction, sentence by sentence (2026-12-27)

**Who:** the assistant that rewrote them, in the same session: a self-check, **not a human check and not an independent review.**
**How:** each claim read next to its theorem, table or script output, condition by condition. Numbers recomputed by `studies/runs/article2-figure.py`
(quadrature as in S206, so not an independent method) or read in the outputs named. Theorem numbers are the current ones.
The proofs were not redone. What the cited papers say was compared with the earlier text and `studies/literature.md`, not read again.

| Claim | Source | Conditions, and where the text carries them |
|---|---|---|
| Fitted rate beats the average above 0.84 | Thm 4.1 | normal data; `Σ` known or up to an independent scale with `n` at least proportional to `J` ("separately and well"; in full in §1, Words); `κ → 0` ("none dominating, alone or combined"); limit ("In the limit"); `v_j > 0` ("every cohort that fitting moves"); truncated ("set a negative variance to zero") |
| No cut-off beats always fitting at every ratio | Thm 5.1 (c) | same limit |
| A strict test costs much more than it saves | Table 1; `ρ_c − ρ` recomputed | in units of `s²v_j²`: 5 %: costs up to 0.99, saves up to 0.28; 0.7 %: 2.59 and 0.45. At 20 %: 0.22 and 0.06, so "strict" is needed |
| Exact formula for few cohorts | Thm 6.3 | normal, `D` known, `τ² > 0`, `v_j > 0`; covers a test that reads only the squares `η_i²` and an independent `σ̂²` |
| 27 %, 0.22, 69 %, 30 % | S206, S246, recomputed: 26.7 %, 0.224, 68.8 %, 29.5 % | independent, equal volumes, `J = 6`, `T = 5`, *F* test; "do not differ" is the limit `z → 0` |
| §1 example: 0.18, 0.30, 0.45, 0.09, border 0.25, `h` = 0.51 | recomputed: 0.180, 0.303, 0.450, 0.091, 0.254, 0.509 | `J = 10`, `T = 5`, truncated |
| "wins from a lower ratio than 0.84" | §4, "The limit is slow" | only for the balanced portfolios computed, five periods; the text says so and that unequal volumes have no such rule |
| Each cut-off helps only below half of it | Thm 5.1 (c), `h_c < c/2` | limit |
| Always fitting costs at most a fixed amount more, half its largest price | Thm 5.1 (b) | limit |
| Another yardstick turns the order | §8 item 1, S246 | balanced, 6, 10, 30 cohorts, five periods, 5 % test |
| Few cohorts, equal: closed condition | Thm 6.2 | `J > 3` ("more than three"); cases (I) and (C); only sufficient when truncated |
| Border differs between unequal cohorts | §6 example (simulated) | the text of §6 says "need not be the same" and gives the example |
| Fitted correlation, unequal volumes: open but for one shock | §6, "A fitted correlation" | |
| Three terms for every distribution | Thm 3.1 | second moments and `E B² < ∞` ("if the variances are finite") |
| Cross term zero for normal data under a condition | Thm 3.2 (b), (c) | |
| Cross term to first order, depends on the estimators | Thm 7.1, Cor 7.2 | four moments; one common mean (said under "The closest work"); first order only |
| Hand proofs in §§4–6 | `concordance.md` | |

**Added after ChatGPT's review, same day (again a self-check):**

| Claim | Source | Conditions, and where the text carries them |
|---|---|---|
| True levels uncorrelated | §2; used in every theorem of §§4–6 (`K = Σ + τ²I`) | **was missing in the first version of this table and in the summaries**; now in the abstract, §1 (Words) and §8 |
| Fitting can pay for the portfolio but not for its smallest cohorts | Thm 6.3; example of §6 (2.3, 0.34, 0.88), S246 D: five of ten cohorts lose, `t > 3` | the example is simulated and shows only that it can happen; §1 says simulated |
| 0.84 is not a recipe; estimated ratio has a standard error of about one | §5, Thm 5.1: `ĥ` is normal with variance one in the limit | "with many cohorts" |
| Largest loss 0.11 against 0.22; 69, 79, 96 % against 30, 34, 41 % | `article2-yardsticks.py`: 0.115, 0.224; 68.8, 79.2, 95.8 % and 29.5, 33.9, 41.2 % | balanced, independent, `T = 5` |
| Fails to reject in 48 % | Table 2, row `τ² = 0.0177` | simulated, one design; the text names it |
| Own noise variance falls as one over volume | §2, (M2) and (S) | for a period cell |

**Added with Theorem 5.2, 2026-12-28 (a self-check; the theorem itself was read by a separate session of the same assistant before it was rewritten for the article):**

| Claim | Source | Conditions, and where the text carries them |
|---|---|---|
| Skewed claims: same limits for the errors summed by volume | Thm 5.2 | independent cohorts, limit, summed by volume (abstract); known noise variances (§1, §8); eighth moments, no rare huge claims (§5, §8) |
| 0.23, 0.56, 0.72; 0.44, 0.92, 1.15; 0.10, 0.22, 0.27 against 0.32, 0.45, 0.47 | S262, volumes 1:1, columns `fit` and `sw-robust` | an example of the limit; design in Appendix C |
| Withers and Nadarajah: error larger than the differences | their Theorem 2.1, `O_p(p^(-1/2))`; ours of order `s²·Σπ²/J`, that is `1/J` | read in full |

**Corrected while checking:** the guide's example abstract said "for every cohort"; a cohort the fit does not move ties. It also left out that the 5 % test does
better than always fitting when the cohorts do not differ (30 % against 69 %), and the other yardstick was missing from the introduction.

**Left out of the abstract on purpose** (they stand in §1 or later): the slow limit, the 20 % test, the bound on what always fitting can cost, the cross term.

# The check of 2026-12-22 (PLAN-2 step 6)

**Who:** an AI, Claude Opus, in a separate session (2026-12-22), at the owner's request instead of the owner. It is the
same assistant family that helped write the article: **not a human check and not an independent external review.**
**How:** each numbered result of `article.tex` read next to the Lean statements of `concordance.md` (files read, not
built); every hand proof reworked; quoted numbers compared with the script outputs; abstract, §§1, 7, 8 compared with
the results they summarize; cross-references to article 1 checked against its numbering. Precedent: `../statement-check.md`. Computations: `studies/runs/article2-check.py`.

Verdicts: **same**; **article wider** (the article claims more than the Lean statement; the hand proof was checked);
**hand** (no Lean declaration; proof checked). No Lean statement contradicts the article.

**Later revision (same day, after this check).** Numbers below are those of commit 029d36b. Cut since: §4.1's bound, Prop 5.2–Rem 5.3–Prop 5.4
(now statements in §5.2), Rem 6.5, Prop 6.11, eq. (10), Prop 6.12, Prop 6.13 (text kept in `../next/article2-cuts.tex`). Renumbered: 6.6→6.5,
6.7→6.6, 6.8→6.7, 6.9→6.8, 6.10→6.9. **New and not covered by this check:** case (C) of Theorem 6.9, Proposition 7.1, Theorem 7.2 (proofs written
and simulated in the same session, S201; no separate reader yet).

**Restructured the same day (new lead).** The table below keeps the numbering of 029d36b. Moved out: all of §§3–5 (`../next/estimators-and-repair.tex`). New: Theorems 4.1 and 5.1,
re-derived step by step and tested numerically by a session of the same AI that did not write them first (S205; `notes/worth-any-k.md`, "Independent check"), then written up in LaTeX by that session. Table 4 (S206) agrees with
the earlier Table of borders and with S200's truncated prices. No other reader yet.

## Result by result

| Result | Verdict | Remark |
|---|---|---|
| §2 `K ≻ 0` | article wider | (S) Lean: full period table; the sum over periods covers unequal histories |
| Lemma 3.1 | article wider | `Shock.unbiasedMean_res`: full table; `Unequal.unbiased_dev`: any histories |
| Thm 3.2 | same | Lean assumes the denominator nonzero; `den_pos_of_two_le`, `den_of_overlap_singleton` give the article's condition |
| Thms 3.3, 3.4 | article wider | unequal histories by hand; the identity for `2F` recomputed (part 1) |
| Prop 3.5 | same | (a) Lean excludes any function of the data, the article only quadratic ones |
| §3.2 two periods | **corrected** | see 1 below |
| Thm 3.6 | article wider | (M2) Lean fixes `xⱼ = wⱼ*/w**` and its own table; (S) Lean: any `x`, any unbiased table, full period table. The proof in the text covers both |
| Cor 3.7 | same | |
| Prop 4.1 | article wider | eigenvalue condition and (S) by hand |
| Prop 4.2, §4.1 bound | same | |
| Prop 5.1 | hand | |
| Prop 5.2, Rem 5.3, Prop 5.4 | same | 5.2: the Lean statements take `ρ > 0` where the article does |
| Thm 6.1 | same | |
| Thm 6.2 | (a) same; (b), (c) hand | (c): the covariance condition recomputed for `t` outside `Tᵢ` too |
| Rem 6.4, 6.5 | hand | 6.5: moments of the three-point law agree to order 5, not 6 |
| Prop 6.6 | same | |
| Thm 6.7, Cor 6.8, eq. (9) | same | Lean writes an unbiased fit as `H⁻¹` times forms; any unbiased `𝒬` is the case `H = I`. General `a` (first sum not zero): `crossTerm_henderson` |
| Thm 6.9 | same | estimation term: Lean assumes zero third cumulants, not needed; cross term: no such assumption |
| Thm 6.10 | hand | expectation algebra redone; truncated column reproduced by separate code (part 4) |
| Prop 6.11 | same | `λ` rederived; (b)'s size `0.46` is numerical, its sign is in Lean |
| Eq. (10) | same | variance of `ĉ` rederived |
| Prop 6.12 | hand | (a), (b) reworked; `θ = 1` gives Thm 6.9's cross term |
| Prop 6.13 | article wider | Lean: the bound; the exact ratio by hand |
| §7 yardstick, gain against price | hand | Finding 127. Average's error, gain `(1 − 1/J)zτ²` and the criterion rederived: correct, for the balanced, independent, normal case |

## Corrected in the article

1. **§3.2, false as written:** with two periods, volume weights and unequal volumes the text said that the data "identify
   neither the two variances nor `Σⱼⱼ`". Only the cohort's *own residuals* do not. Contrasts with another cohort observed in both
   periods identify all three (parts 2, 3). The article now gives the identity. Same slip corrected in Finding 23, the
   handbook's caveat and `rem:Shock_two_periods`.
2. **§6.2, wrong order:** `E B₁²` contains moments up to order six (quadratic times linear, squared), not eight.
3. **§§1, 6.5, false as written:** the classical fit's shortfall "is not removed by more data". It is not removed by more
   cohorts; longer histories do remove it when noise is independent between periods (the ratio of Prop 6.13 tends to 1; part 5).
4. **§6.5:** "with three or more cohorts" the bound fails: shown for three only.
5. **§8, opening:** "fitting … without bias" is true of the noise table, `τ²` and `K`, not of the repaired matrix or the rate.
6. **Prop 6.12, §6.1:** the reference rule under damping was not named. It is the undamped rule with true parameters.
7. **§6.2 example:** the percentages were given without the parameters they depend on; added, with a second parameter set.
8. **§6.3:** the largest positive level part found (`+0.38 %`, `ρ = 0.9`, Finding 40) was left out next to the `+0.12 %` case.
9. **§5.1:** "nothing is set by hand" ignored that `ρ̂ ≥ 1` is replaced by a value just below one.
10. **Conditions restored in summaries:** no truncation and `J > 3` (§§1, 8); fixed correlation for the downward bias (§8);
    independent cohorts in the balanced case (Table 3, §§7, 8); unknown inputs of the optimal damping (§1); narrower Lean (abstract).
11. **Smaller:** `r ≤ z/(1 − z)` for the data yardstick; `|Tᵢⱼ| − 2` biases only if `cᵢⱼ ≠ 0`; periods do matter for the first-order
    price when few (a factor up to 2); `ρ̂ ≈ 0` after detrending needs `σ̂ⱼ` of similar size; damping was simulated at `θ = 0.8`
    and `0.5`, not at every `θ ≤ 0.8`; the gamma, largest-cohort (M2) cross term is barely beyond simulation error.

## Not checked

The Lean build and proofs (Default environment); the simulations S180 and S200 were read, not rerun (`article2-check.py`
recomputes only what it lists); what the cited literature says and whether the exact price (Theorem 6.10) is new; the PDF's layout.
