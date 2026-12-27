# Statement check of article 3

## Claims, abstract, introduction, figure and conclusion (2026-12-27)

**Who:** the assistant that rewrote them, in the same session: a self-check, **not a human check and not an independent review.**
**How:** the claims were listed first and the text written from the list; then each claim was read next to its theorem, table or script output, condition by
condition, and next to the model section (§2) and the setting of §5. The proofs were not redone and Lean was not built (no `.lean` file changed).
Real-data numbers were read in the saved outputs of the `article3-*` scripts, `ultimates-pricing.out.txt` and `article8-lag-year.out.txt`. The CAS
prices without and with a year effect were also recomputed by a separate implementation written from Appendix A alone (not saved; matched to the printed
precision, one value 16.48 against 16.52 from rounded constants). That is not a check of the year-effect *fits*: their constants were taken from the appendix.
What the cited papers say was compared with the earlier text, not read again.

**The main point** (reader: a pricing actuary who knows Bühlmann–Straub): young accident years belong in the data, as chain-ladder ultimates with the noise
of exposure times developed share, and every shortcut that uses less than the full data has an exact price.

| Claim | Source | Conditions, and where the text carries them |
|---|---|---|
| Cohorts share one level; true levels uncorrelated; noise may be correlated | §2 | abstract, §1 (The setting). Noise uncorrelated between periods: §1. §5 allows any row covariance: said in §1 |
| Second moments known | every price | abstract ("taken as known"), §1, conclusion 1 and "not settled" |
| Every linear rule on averaged or selected data has an exact cost | Thm 3.1 (i), (ii) | `K̄ ≻ 0`, columns of `A` sum to one and full rank, unbiased rule: §1 ("all rules are unbiased linear"), "averaged or selected"; full statement in Thm 3.1 |
| Chain-ladder ultimate with noise of `wp` loses nothing | Prop 5.1 (ii) | known pattern, positive increments, cell noise uncorrelated with variance ∝ expected size and uncorrelated with the row levels, no calendar-year effect, one common mean, target depends on the row only, `R`, `ν` known: abstract (first four), §1 (bullet "clean"), conclusion 1 |
| `wp` is not by itself the best weight when rows have a year effect | setting of §5 (`R`), S192/S247 | §1 bullet, conclusion 1 |
| CAS: dropping the latest year 2.3 %, the latest two 8.1 %, as mature 14.8 % | S181 | paid, fitted model taken as true, no year effect: abstract, §1, §5 |
| With a year effect per company dropping costs more; `wp` with one noise level costs 3–27 % in the largest third | S192, S247 | five fitted forms, largest third (2.68–26.71); abstract says "largest companies", §5 says "third" |
| Volume-weighted cohort means free: constant volumes; fixed correlation also uncorrelated or proportional; common shock not | Cor 3.2 | volume weights (abstract, §1, after the check); (S): needs `C_ij ≠ 0` or `C_jj > 0` to fail, so "not enough" = not sufficient |
| Invented examples 3–270 % and 5–16 %; Hachemeister at most 0.1 % / 0.6 % | Ex 3.4, 3.5 | rows 1–2; fitted moments (0.100; 0.615 is (S) rounded down from 0.6145) |
| Figure 1: cost of dropping and of "as mature"; volume weights 0 without a year effect, at most 0.5 % with `c = 0.5` | `article3-figure.py` | one cohort level, known mean, years (1, 1, p), `τ² = ν/w = 1`: in the text and caption; labelled an example |
| Bornhuetter–Ferguson: recode or carry moments; a year's ratio is BF with the credibility prior | Prop 5.2, Cor 5.3 | Prop 5.2 is one row, known mean; Cor 5.3 clean development, ≥ 2 rows |
| Reduction known with independent accident years; rule is Korn's | Hesselager–Witting, Happ–Maier–Merz, Korn (read in part) | §1 closest work and Table 1 |
| Remark 3.3 four-cell example and two-cohort argument | Finding 120 | exact fractions in `article3-figure.py`; the argument is hand algebra |

**Corrected while checking** (sentences in the new text, or carried over, that said more than their source): "volume-weighted" was missing for the cohort means;
"with proportional volumes the means no longer suffice" (under a shock they *can* cost, if volumes change over time); "dropping it loses information, as mature
puts too much weight on it" (shown only in the example); "do not feed a Bornhuetter–Ferguson ultimate as data" (Prop 5.2 (iii) says it costs nothing with its
moments); positive increments missing from the abstract.

**Left out of the abstract on purpose:** Bornhuetter–Ferguson, the completed triangle (half of a large company's year deviation is common to all companies, and
without it no gap over the developed share is established: §5 and "not settled"), the later-years comparison where "as mature" did slightly better (§5).

## Earlier passes

The wording of each numbered result against Lean: `concordance.md` (2026-12-20, two AI passes). The audit of 2026-12-26: `notes/audit-articles-2-3.md`.

## Added and checked later on 2026-12-27

**Who:** the assistant that wrote the additions (self-check), then the `sceptic` agent with the claims and the evidence only (AI; it had read the
reproduction script before recomputing, so its recomputation was not blind). **No human check. Lean not built; CI builds it.**

- Proposition 5.5 read beside `VolumeRule.meanVar_volume_lt_iff`, `meanVar_volume_mul_le_of_le`, `meanVar_lowGuess_le`: hypotheses agree.
- CAS figures recomputed from the article's text and the public file (`studies/LOG.md`, S251): four gaps in the text, filled; one rounding error.
- `sceptic`: no false theorem, no wrong headline number; "not yet" for posting on wording (abstract, "over all companies", the later-years result only in
  Section 5, no concordance row, no note on prior work for 5.5). All applied. Not applied: nothing; its remark that no fresh reader has tested the
  final appendix text stands.
