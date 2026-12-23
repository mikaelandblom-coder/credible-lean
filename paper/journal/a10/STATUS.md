# Article 10: status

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

## Open before posting
- **Read 2026-12-23** (`studies/literature.md` §10da): Bell (2008), Eldar and Merhav (2004), Reich and Hodges (2008), Theobald (1974), Farebrother (1984). **To change in `article.tex`** (not done):
  - Credit Farebrother (1984) at Lemma 2.1 (his (7) is the family) and at Corollary 3.3 (the safe half follows from his (12) and (18) by averaging over the levels). Table 1's row "the other simple rate, the average" is wrong for him.
  - Credit Reich and Hodges (2008) at Theorem 3.1 for the canonical coordinates, and drop "known from abstracts or citations only" for them, Bell, and Eldar and Merhav; the table caption the same for Theobald and Farebrother.
  - Bell (2008): the one-area case of Theorem 3.2 (c), beside Mahler (1986).
  - Add Neuhaus (1989) to the related work and beside Corollary 3.4; Efron (2010, ch. 1) as the source read for the balanced fitted case.
  - Rescore novelty (Opus).
- **Still unread:** Efron and Morris (1973), Schaible (1978), Harville and Fenech (1985), Neuhaus (1988).
- **Skewed claims, Section 6:** "in all 27" designs holds for even years only. Finding 39 (Lean) has worlds where heavy-tailed noise raises the error of the fitted rate, when a cohort's volume sits in one year. Say so, and better replace the simulation by the first-order theorem of Findings 38 and 39 (`SERIES.md`, "general results that could replace its simulations").
- **Focus** (scorer; not applied, the owner's choice): cut Section 5 and conclusion items 2–5, make Proposition 3.5 a remark.
- Article 1's SSRN DOI in the references; article 2 is cited as a draft.
- Lean: Theorems 3.1, 3.2, 4.1, Corollary 3.4 (`SERIES.md`, "Article 10 drafted").

**Next step.** The changes from §10da above, then external review of the draft.
