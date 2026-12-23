# Article 10: status

**Retired 2026-12-23, not to be posted** (score 17, below the gate). Folded into article 2 (Theorem 4.1 is its Theorem 6.3), the paper (§5 four paragraphs, §8 on company size, §9 on the seven portfolios)
and the handbook (`res:shareLost`, `res:rangeK`, `res:sameData`). `inventory.md` lists every item with its home. The files stay: the proofs of Findings 141 and 142 are in `article.tex`, and `FINDINGS.md`,
the blueprint, the handbook and the paper point to them. The table and the list below are the record as of the retirement.

| Stage | State |
|---|---|
| 1 Prior art | **done 2026-12-23**: `studies/literature.md` §10cz; Findings 133 and 135 corrected. Unread because blocked: Efron and Morris (1973), Schaible (1978), Bell (2008), Eldar and Merhav (2004) |
| 2 Claim and score | **done 2026-12-23**: lead A (share of the gain lost), 18 and 18 from two fresh scorers, at the gate; all scores and the refuter's corrections in `claims.md`. Studies S220–S224 |
| 3 Draft | **done 2026-12-23**: `article.tex` with full proofs, `concordance.md`, Findings 141 and 142, article 8 retired |
| 4–5 Checks, round 1 | **done 2026-12-23**: eight checkers (proofs blind, Lean, numbers, references, summaries, overlap, referee, actuary), 50 objections, a second agent tried to refute them. No error in a numbered result. Fixed: one false remark (transfer of inequalities), conditions left out, seven roundings, evidence that was oversold (later years; five and not four portfolios fail the preset limits), credit to article 1. Refuted or optional and left: more estimator detail, notation `N` (a noise table in article 1) |
| 4–5 Checks, round 2 | **done 2026-12-23**: four checkers, 20 objections, none refuted by the second agent. No error in a proof. Serious and fixed: "the average" was called volume-weighted also for shared noise, where the results fail for it (now Finding 141 (e)); the advice for a wide range did not say which `k̂` is safe; the worked example held the wrong variance fixed; "never loses" lacked "levels do not move" |
| 4–5 Checks, round 3 (the last) | **done 2026-12-23**: referee, mathematics and numbers, actuary. No error in the mathematics or the numbers. Seven serious points, all omissions or gaps in the advice (three gains outside the model's interval not said; averages read as maxima; the check for size had no yardstick; a range from resampling is too narrow; which `k̂` per cohort; how to compute exact errors). Confirmed in our own run S225 where they were numerical; fixed |
| Recheck of round 3's fixes | **done 2026-12-23**: two wordings of data results wrong (a ratio of sums called an average; "three of six portfolios clearly below the model" rested on intervals that left out the prediction's error). Rerun as S226, corrected: one of six. These last corrections were checked by script and by the author session, not by a further agent |
| Rescore | **done 2026-12-23**: 3/4/5/3/3 = **18**, at the gate, no margin (`SERIES.md`) |
| Prior art read in full, rescore | **done 2026-12-23**: Lemma 2.1, Corollary 3.3 and the canonical cohorts credited; 2/4/5/3/3 = **17**, below the gate |

## Open when it was retired
- **Decided (owner, 2026-12-23): fold into article 2 and the paper, losing no good work.** The score is 17, below the gate, since Farebrother (1984) and Reich and Hodges (2008) were read (`studies/literature.md` §10da; both now credited in the article). Details in `SERIES.md`, "Article 10 after the prior art".
- **Still unread:** Efron and Morris (1973), Schaible (1978), Harville and Fenech (1985), Neuhaus (1988).
- **Skewed claims, Section 6:** "in all 27" designs holds for even years only. Finding 39 (Lean) has worlds where heavy-tailed noise raises the error of the fitted rate, when a cohort's volume sits in one year. Say so, and better replace the simulation by the first-order theorem of Findings 38 and 39 (`SERIES.md`, "general results that could replace its simulations").
- **Focus** (scorer; not applied, the owner's choice): cut Section 5 and conclusion items 2–5, make Proposition 3.5 a remark.
- Article 1's SSRN DOI in the references; article 2 is cited as a draft.
- Lean: Theorems 3.1, 3.2, 4.1, Corollary 3.4 (`SERIES.md`, "Article 10 drafted").

**Next step.** None here. What lives on: the Lean list and the leads in `../SERIES.md`; the limit on skewed claims (Finding 39) is stated in the paper.
