# Claims that cite a study or a simulation (audit, 2026-12-25)

The owner's rule (`CLAUDE.md`, "Five documents", 2026-12-25): no claim in the paper or an article rests on simulation alone. This file lists every claim of
`paper/paper.tex`, `paper/journal/a2/article.tex` and `paper/journal/a3/article.tex` that cited a study, mentioned simulation or seemed to rest on it, what else supports it, and what was done.
Article 1 is posted and frozen: its claims are listed, not changed. Articles 8 and 10 are retired and were skipped.

**How it was done.** Seven auditors (AI) read all of the text by section, checked each claim against `studies/LOG.md`, `FINDINGS.md`, the handbook, the saved outputs and the literature notes, and proposed exact edits; one editor read
and applied them, one section per commit; then fresh reviewers (AI) checked the changed chapters. Line numbers are those **before** the audit (commit 58bd35d). "None" under support means that only simulation stood behind the claim.

**Actions.** SUPPORTED: nothing to change. CITE: the proof or source is now cited. REWORD: cut to what is supported. EXAMPLE, COUNTEREXAMPLE: kept and labelled so. HYPOTHESIS: now an open question. ENGINE: moved to `studies/ENGINE.md`. REMOVE: gone (sizes stay in `studies/LOG.md`).

## Counts

By the first action named in each row (a row can hold two).

| document | claims | supported | cited | reworded | example | counterexample | hypothesis | to ENGINE.md | removed |
|---|---|---|---|---|---|---|---|---|---|
| Paper | 425 | 172 | 19 | 122 | 29 | 18 | 20 | 4 | 41 |
| Article 2 | 51 | 24 | 2 | 9 | 7 | 5 | 3 | 0 | 1 |
| Article 3 | 54 | 28 | 1 | 21 | 1 | 0 | 3 | 0 | 0 |
| **All three** | **530** | **224** | **22** | **152** | **37** | **23** | **26** | **4** | **42** |

Article 1: 43 claims, one breaks the rule, five say more than their support without resting on simulation (last section).
Many rewordings were not about simulation: the text said "usually" or "often" with no source, or left out a condition.

## Hypotheses, ranked

In the paper they stand at the end of Section 11, "Open questions from simulation", in this order; articles 2 and 3 have their own short lists. *Proof*, *study*, *data*: what would settle it, the most useful first.

| # | question | who needs the answer | what settles it | seen in | where |
|---|---|---|---|---|---|
| 1 | When does pulling a cohort's noise variance towards the pooled one lower the error of the fitted rates? | every actuary who fits more than one noise variance; it is the package's default (answered in part 2026-12-25, Finding 191: the claims law decides; a safe factor under independence; a ceiling on full pooling; Finding 192: noise that grows with the level, for a small trust in the own variance only; Finding 193: for a larger one a condition in extreme cases, and moments that do not decide; Finding 202, the whole fit with many cohorts: full pooling reaches the best linear rule, a pull can win with known `τ²` and lose with a fitted one) | a study with a protocol and data on later years, first of how `τ²` is fitted: done, S254, no change passes; the default loses on claim counts, where noise grows with the level, and wins where noise differs for other reasons (the proofs so far: 191 to 193, 202) | S229, S231, S232, S253, S254 | paper |
| 2 | Do skewed claims make a fitted `k` cost the portfolio less than the formula for normal claims, if volumes are even over the years? | whoever uses that table as a cautious figure | proof (first order from Findings 38, 39) | S222 | paper, article 2 |
| 3 | Do right-skewed claims always make a fit with own noise variances under-price? (answered in part 2026-12-26, Finding 198: no, skew alone does not; frequency–severity claims with even yearly volumes and `τ²` known do, proved for any claim-size law that does not move with the level; if it does the sign can turn; open with `τ̂²` from the same claims) | pricing: it is the premium level | proof for a fitted `τ̂²`; data (totals against later claims) | Finding 35's worlds, S92 | paper |
| 4 | How wide must a range for `k` be? (answered in part 2026-12-30: the exact interval under normal noise, Harville and Fenech 1985, does not keep 95 % on skewed claims, and more cohorts mostly make it worse, S271; no range that holds there is known to us) | anyone who quotes a range | a range that holds without normality, or a proof that none can; study done | S225, S271 | paper |
| 5 | What does the budget on the adjustments cost a portfolio that does not need it? | anyone who wants the guarantee of Finding 170 | proof (how often it binds); data | S234 | paper |
| 6 | What does one pass (tariff GLM, then credibility) lose against refitting the tariff? | every pricing actuary who puts credibility on a GLM | data (several portfolios); proof for the log-link correction | S214 | paper |
| 7 | Best linear predictor or blend on the same fitted table? | anyone with a fitted correlation | proof of a condition that can be checked | S52, S72, S74 | paper |
| 8 | Does a fitted correlation that is not there ever cost much, cut at zero? | the choice between Bühlmann–Straub and a correlated fit | proof (bound, unequal volumes) | S101 | paper |
| 9 | Should a small portfolio choose between fits on its own past years, or always use the full one? Also groups or none | anyone comparing models with few years | proof (a bound that allows refitting); data | S77, S198 | paper |
| 10 | Can cohorts be grouped by their own estimates without losing to no grouping? | territories and classes | proof (selection-adjusted risk, unequal volumes) | S96, S157 | paper |
| 11 | How close is a stated error when variances are estimated and claims skewed? | whoever states an error for a rate | proof (one-sided bound under a kurtosis limit) | S19, S25 | paper |
| 12 | What can balancing lose if the same data decide whether to balance? | who must match total claims | proof | S76, S84 | paper |
| 13 | What can REML lose against the pools in a crossed table? | two-way tariffs, small tables | proof; data | S70, S71 | paper |
| 14 | A few months into the year, when do the earned months help? | monthly pricing | data | S140, S141 | paper |
| 15 | How should noise that persists over development months be fitted? | reserving | data (incurred triangles by layer) | Findings 85–87 | paper |
| 16 | Skewed claims: does always fitting still beat testing first? | who tests for differences before fitting | proof for the portfolio sum | S203 | article 2 |
| 17 | Fitted correlation, unequal volumes: is the balanced border (6.4) enough? | correlated lines and regions | proof; one counterexample refutes it | S201 | article 2 |
| 18 | Do the cells still beat the cohort means with a fitted cell covariance? | monthly data with shifting volumes | proof; data | S181, S182 (real data, too small to tell) | article 3 |
| 19 | How much is a large company's youngest year worth on other lines? | who drops or weights the youngest years | data (other Schedule P lines, protocol first) | S191, S192, S217 (real data, one line) | article 3 |

**Not kept**, with the reason: clipping a factor fitted on the same data (S83, S95: no stake seen); a taper by distance (S33, S36, S46, S47: about 20 ordered cohorts only); choosing the damping by leaving out one period (S208: few use a full table);
the shock story of S13 (refuted for equal volumes, Finding 94); recency weights against the predictor (S45); damping against `b ≥ 0` (S145, article 1's breach: worth asking only if someone uses `b ≥ 0`).

## Advice the paper lost

- That the default fit is "best or near best" in most worlds, and that the best linear predictor on the same fitted table is a safe upgrade.
- REML as the choice for crossed tables; merging or grouping cells on a held-out check; pricing a card's months with the product of factors; the season mean.
- "Do not clip a fitted factor by default": the text now says that neither clipping nor keeping is safe in general.
- The rankings behind the package's defaults stand in `studies/ENGINE.md`, with their worlds.

## Decisions

- Study numbers may still support a claim when the study is an exact calculation or real data; the text then names the worlds computed or the portfolios.
- One commit per section for the paper; one commit each for articles 2 and 3, whose edits hang together.
- The figure of crossed tables (S71) is out: it only ranked fits. The figures for S74 and S75 stay, one as the worlds behind an open question, one as a counterexample.
- The paper's 2008-loop, card, slice and crossed-table sizes are out; the rankings stand in `studies/ENGINE.md`, "Rankings behind the defaults (simulation only)".
- The handbook is not named by the rule. Its new entries follow it; its older notes were gone through afterwards (2026-12-25, last section).
- The fresh review found 82 further problems (85 edits), all applied except one sentence whose only support was the reviewer's own unlogged run. Most were missing conditions; the ones that changed a message: the second miss of
  Bühlmann–Straub on correlated cohorts does not "add little" (Finding 49), stated errors "35 % too low" was the wrong way round (26 %), the wrong test was named for S237, the sign of pattern error (Finding 91), and results against us left out (S72, S201, S217, S234, S237, S238).
- Real-data studies stood under "Numerical, simulated worlds only" in the paper's Appendix C (S128, S171–S174, S188, S217, S237): moved.
- Found on the way, not about simulation: Finding 49's bound `1/(1 − ρ²)` is for `τ̂²` at its expected value, not for the fitted rule (corrected in `FINDINGS.md`, paper, handbook, blueprint; article 1, Remark 4.10, has it wrong and is frozen: the note is in `paper/journal/concordance.md`).

## Paper, abstract to §4

| line | claim | studies | what else supports it | action |
|---|---|---|---|---|
| 92 | on four data sets correlation matters more for a total's risk than for a cohort's rate (abstract) | S113 | real data, crop only; Finding 67 proved | REWORD |
| 178 | the same, as one of the three results that carry the paper | S113 | the same | REWORD |
| 325 | what simulation is used for (AI statement) | none | the rule | REWORD |
| 349 | numbers from simulations are not theorems | none | the rule | REWORD |
| 606 | the estimate of tau^2 is often negative | none | happens on real data (S172); "often" unsupported | REWORD |
| 608 | damped plug-in K is positive definite | none | res:damped | SUPPORTED |
| 710 | large or negative weights amplify the errors of a fitted K | none | res:totalGate (error acts on the weights used), Finding 102 | CITE (in the edit) |
| 711 | b >= 0 does not stop z < 0 in fits | S145 | Finding 93, proved for any K > 0 | CITE (study dropped) |
| 712 | what helps is a fitted K with few parameters | S145 | only Finding 148 (narrow) | REMOVE (in the edit) |
| 723 | finance: weights from an estimated K are noisy, shrink for your own loss | none | Ledoit and Wolf 2004, 2017 (abstracts read); "carries over" unsupported | CITE |
| 760-870 | when z leaves [0,1], singularity, c_j, the numerical examples | none | Findings 3, 17, 114, 130; res:z1_range, res:ownWeight | SUPPORTED |
| 875 | clipping a held-out factor never hurts iff the best z is in [0,1] | none | res:clipZ, Finding 36 | SUPPORTED |
| 879 | clipping a true 1.74 costs 30% | S83 cited | exact, Finding 36 | SUPPORTED (study dropped) |
| 878 | clipping the in-sample factor changes at most a tenth of a point | S83 | none (LOG: in sample open) | HYPOTHESIS |
| 881 | don't clip by default | S83 | none for fitted factors | REMOVE |
| 887 | client inside its market | none | Finding 118, res:bestZ | SUPPORTED |
| 898 | extreme fitted factors more often mean a near-singular K | none | that it can: Finding 17 bound; "more often" none | REWORD |
| 947 | weights are not the rescaled factors (one random example) | none | exact counterexample, Finding 4 | SUPPORTED |
| 965-990 | price of ignoring correlation, 1/(1-delta^2) | none | Findings 19, 20; res:ignoreCorr | SUPPORTED |
| 999 | a fitted model adds a few to tens of percent | none cited | res:bsPrice; exact example in Finding 58 (10.6 points) | REWORD |
| 1003-1012 | worst cases 33, 56, 104, 8% | none | res:ignoreCorr (recomputed) | SUPPORTED |
| 1014 | correlation in K matters more than going beyond the blend | none | one exact example, Finding 19 | REWORD |
| 1020-1050 | stated errors about 35% too low; two misses combine; 63.5% | none | Findings 19, 49, 50; res:pseudoTrue | SUPPORTED |
| 1054 | one covariance for all pairs gives exploding factors | none | Finding 56, proved | CITE |
| 1059 | with no correlation the richer fit loses a little to Bühlmann-Straub | S6 | Finding 57 (proved), 58 (exact) | REWORD |
| 1085-1097 | exact price of the blend form, three-cohort example | none | res:blup, Finding 18 | SUPPORTED |
| 1100 | the BLUP's gain survives estimation, beats the fitted blend broadly | S72, S74 | none (LOG: no sign in general) | HYPOTHESIS |
| 1103 | the two tie at rho = 0 | S72, S74 | exact when the fitted rho is 0 | REWORD |
| 1106 | worse in 5 of 56 worlds, up to 34 points better | S72, S74 | none | REMOVE |
| 1108 | its weights cost up to 30 points against a gain of 3-12; the cross term offsets most | S73 via Finding 45, S74 | formula only (res:blupPrice) | REMOVE |
| 1113 | bound (a+A)^2/(4aA) | none | res:workingTable, Finding 152 | SUPPORTED (condition "table not fitted on the same data" added) |
| 1116 | shifted to balance, worse in 2 or 3 worlds | S72, S74 | none | REMOVE |
| 1116 | loses to the full damped table by up to 11 points | S229 | none | COUNTEREXAMPLE |
| 1117 | on a fully estimated K the BLUP is noisy | S30-S32 | Finding 148 only in part | REMOVE |
| 1122-1134 | price of a total: exact, bounds, factor 50 | none | Finding 102; res:totalGate, res:totalGateTrue, res:totalNorm, res:totalNormL | SUPPORTED |
| 1134 | structured K worth twice as much on a total; risk 3-7 times too low; at most 7% | S158 | none for the sizes; direction of the risk: res:totalVar, Finding 67, S113 | REWORD (S158 out) |
| 1143-1170 | the example by hand | none | exact (recomputed) | SUPPORTED |
| 1171 | with strong correlation the blend's price is large | none | exact example only | REWORD ("can be") |
| 1175 | the fit recommended in §5 | none | recommendation rests on simulation | REWORD |
| 1196 | with equal noise nothing to gain, unequal volumes are enough | none | res:blup_equicorr | SUPPORTED |
| 1198 | fitted predictor ties at 0, gains with rho, weights cost most with unequal noise | S72, S74, S73 | exact only at fitted rho = 0 | REWORD |
| 1201 | a wrong shape removes the shock by the wrong mean | none | res:blup_equicorr, Finding 143; crop data S144 | SUPPORTED |
| 1211 | figure: gains with rho, never loses more than a point, balance takes half | S74, S72 | none | HYPOTHESIS (figure kept as the worlds behind the question) |
| 1230-1242 | mix of the two fits, theta*, held-out regression | none | res:plugIn_mix, res:plugIn_proxy, res:heldOut_bias | SUPPORTED |
| 1243 | price of one held-out year at least sigma^2(1 - rho) | none | res:heldOut_price | SUPPORTED |
| 1244 | 5-15 and 2-5 times the gain | S64 | example of the price | EXAMPLE (output gives 5-14) |
| 1246 | so keep theta = 1 | S64 | none for fitted moments | REMOVE |
| 1275-1286 | aggregation is lossless iff | none | Findings 92, 119, 120; res:ultCL | SUPPORTED |
| 1286 | under 1% at correlation 0.6 or less; 17%; 2.0-3.9%; 4.0% | S179 | exact, two-cohort worlds | EXAMPLE |
| 1298 | recency weighting costs 6-31%, almost nothing when the factor forgets | S43 | exact, 4 cohorts x 5 years; res:blup | EXAMPLE |
| 1300 | the predictor puts a nearly flat weight on own years | S43 | exact table: up to 0.49 on the last year | REWORD (was wrong) |
| 1303 | best lambda by size | S44 | exact in those worlds; Finding 154 in part | EXAMPLE |
| 1306 | noisier cohort wants the longer memory, for volume weights | none | Finding 154 | SUPPORTED |
| 1308 | the plug-in predictor stays ahead of the fitted lambda | S45 | none | REMOVE |
| 1311-1335 | price of an omitted shared term; common accident-year effect | S195, S196 | res:sharedPrice, res:sharedFree; real data (CAS), worded for it | SUPPORTED |
| 1340 | fit the predictor on a table with few parameters | none | Finding 148, narrow | REWORD |
| 1399 | negative weight in every correlated world | S27 | exact | SUPPORTED (labelled exact) |
| 1401 | misses balance by over 1% in half or more of the draws | S27 | res:balance gives when it is off | EXAMPLE |
| 1410 | all three ways cost accuracy; the costs are exact | S28 | exact, 19 worlds; two cost nothing for Bühlmann-Straub | REWORD |
| 1418 | bending z costs up to 96% | S28 | exact; res:bestBalanced | EXAMPLE |
| 1421 | recomputing the collective is never clearly cheaper than a shift | S28 | res:commonShift: it is one of its corrections | CITE |
| 1426 | the shift is the cheapest of the three, at most 41% | S28 | exact, 19 worlds | EXAMPLE |
| 1441 | without correlation the cost vanishes | none | false for unequal noise: 3-14% (exact) | REWORD (correction) |
| 1446-1460 | cost of a shift | none | res:balanceCost, Finding 46 | SUPPORTED |
| 1460 | with fitted moments either side can win, 0.82 to 2.2 | S75 | none for frequency | COUNTEREXAMPLE |
| 1463 | always balancing costs up to twice the floor | S75 | none | REMOVE |
| 1465 | balance iff the plug-in cost is negative; regret 9, 15, 83 points | S76, S84 | Finding 153 only with separate data | HYPOTHESIS (regrets out) |
| 1479 | figure: about as good with equal noise, up to 2.2 times worse with a spread | S75 | none | COUNTEREXAMPLE |
| 1484 | the unbalanced fit under-prices, down to -2.1% | S76 | Finding 35: bias formula proved, sign first order by hand | EXAMPLE |
| 1492-1506 | the shift is best for independent cohorts; false under correlation | none | res:commonShift, Finding 16 | SUPPORTED |
| 1506 | the difference is small, and provably so | none | bound proved; 0.2% in the example | REWORD |
| 1511 | never more than 2.2% worse in 2000 random worlds; small for moderate correlation | none | refuted in general (Finding 16) | REMOVE |
| 1513 | 12.8% worse with one large cohort | none | exact, Finding 16 | COUNTEREXAMPLE |
| 1526 | bending z is the costliest way | S28 | exact, 19 worlds | REWORD |
| 1531 | the app's switch balances only when it pays | S76, S84 | none | REWORD |

## Paper, §5, first half

| line | claim (short) | studies | what else supports it | action |
|---|---|---|---|---|
| 1551 | fitted error is larger than stated, by a price that can be estimated | none | Finding 144 for the best predictor, unbiased moments; not general | REWORD |
| 1557-1583 | estimators unbiased, T and J at least 2, denominators, volume w p | none | res:estimation, res:bs_tau, res:unequal_est, Finding 7 | SUPPORTED |
| 1583 | pooled pattern makes the fitted correlation positive with no shock | none | Finding 91, but the sign depends on the mean structure (v) | REWORD ("can") |
| 1589 | tau-hat squared is often negative | none | that it can: exact | REWORD |
| 1592-1597 | damped table valid; tapering keeps it valid | none | res:damped; Schur, Furrer et al. 2006 | SUPPORTED |
| 1598 | blend uses K-hat only through b and z | none | definition | SUPPORTED |
| 1599 | a taper buys the blend nothing | S33 | none (LOG: open) | HYPOTHESIS |
| 1600 | the predictor gains from a taper with about 20 cohorts, loses with few | S36 | none (LOG: open) | HYPOTHESIS |
| 1601 | the data can decide on a taper, no tuning | S36, S46, S47 | none; S47 finds the signal timid | REMOVE |
| 1602 | best theta grows with correlation and history | S1 | res:bestTheta for the table only; Finding 149 against for the rates | REWORD |
| 1604 | theta = 1: K-hat not positive definite in nearly a quarter of draws | S2 | rank argument (exact, equal volumes, J at least T) | CITE + EXAMPLE |
| 1606 | damping has a worst-case bound | none | res:ignoreCorr | SUPPORTED |
| 1613 | best theta for the table | none | res:bestTheta | SUPPORTED |
| 1615 | rates want less damping, most under heavy tails | S12 | Finding 149: can want less | REWORD |
| 1617 | the app's rule works because it uses the correlation's noise | S40 | the two variances are exact / first order; "works" is not | REWORD |
| 1620 | the exact covariance variance damps more and does worse | S40 | damps more: exact; does worse: simulation | REWORD |
| 1621 | no rule on the table's error can be right | none | Finding 149 | SUPPORTED |
| 1623 | hypothesis: K-hat sees this history's shock | S13 | refuted for equal volumes, Finding 94 | REWORD (stale) |
| 1625 | K-hat is worth more as a measurement of this history | S13 | none | REMOVE |
| 1628 | same lesson in finance | none | Ledoit and Wolf 2017 (literature.md:57) | SUPPORTED, narrowed |
| 1628 | leaving one year out does not help, same reason | none | none; Finding 132(e) and S208 point the other way for the predictor | REMOVE |
| 1637-1642 | one common covariance breaks with unequal volumes | S4 | Finding 56 | SUPPORTED |
| 1643 | one rho gives a valid K-hat | S15 | res:posdef (S15 is exact) | SUPPORTED |
| 1645 | pooled rho unbiased with true sigmas | none | res:pooled | SUPPORTED |
| 1648 | rho-hat biased up; variances low in every simulated draw | S81 | Finding 48: exact mechanism, conditional sign | REWORD |
| 1652 | bias +0.06 to +0.13; removing it does not help the rates | S81 | none; older variance step | REMOVE |
| 1655 | noise of the variance from the volumes, trust cap (T-1)/(T+1) | S17 | res:vcKappa, Finding 51 (needs a positive pooled variance) | SUPPORTED, condition added |
| 1657 | fourth cumulant usually 0 on aggregate data | none | none | REWORD ("cut at 0") |
| 1661 | removes 1.3-3.3-fold excess, cuts under-pricing to a quarter | S82 (S89, S92) | none | REMOVE (in ENGINE/LOG) |
| 1664 | costs 15 points with a spread of 256, full table better in 6 of 8 | S229 | Findings 150, 163: no rule on the variances alone | COUNTEREXAMPLE, sizes out |
| 1669 | no fixed weight safe; exact pool never hurts | none | Finding 150 | SUPPORTED |
| 1671 | only a bounded factor is safe, price for claim-free cohorts | none | Finding 155 | SUPPORTED |
| 1673 | cap better in 37 of 56, worse in 11, up to 21 points | S231 | none for the ranking | COUNTEREXAMPLE + HYPOTHESIS |
| 1677 | own-years noise estimate is 25% low; 0 for a claim-free region | S88 | Finding 47, res:vcW; Finding 51 | SUPPORTED |
| 1679 | its unbiased correction makes the rates 4 points worse | none (S80, S227) | Finding 95: need not be better | REWORD |
| 1684 | Bühlmann-Gisler: noise of variances, equal pooling | none | eq. 4.23, literature.md:1913 | SUPPORTED |
| 1686 | fourth cumulant not estimable from aggregate data | none | none | REMOVE |
| 1688 | per-group variances typically cost more than they gain | none | book pp. 164-165, literature.md:1946 | SUPPORTED, page fixed |
| 1690-1696 | precision from volume only through the mean; joint blend; counts | none | Findings 68, 70; res:jointBlend, res:countsTotals (known collective) | SUPPORTED |
| 1696 | level-dependent variance leaves the weights best linear | none | Finding 69, res:levelNoise | SUPPORTED |
| 1698 | own-variance weights lost by 7-48 points | none (S115) | not covered by the theorem | REWORD |
| 1699 | common variance fails, separate one is fragile | S16 | res:vcKappa: relative variance 2/(T-1) | REWORD |
| 1701 | weights that follow the variance bias the level | none | Finding 117 | SUPPORTED |
| 1704 | default 8-18% low, pooled within 2% | S175 | Finding 117 | EXAMPLE |
| 1706 | cross-fitting over years removes only part | S175, S176 | Finding 117: the condition is about the level, not data reuse | CITE, reworded |
| 1706 | nonnegative series bound | none | Finding 116 (Lean) | SUPPORTED |
| 1708 | so the fit reads differences as noise and sets tau to 0 | S174 | not claimed in general by Finding 116; real data S173 | REWORD to those data |
| 1710 | most robust over 45 worlds, best almost everywhere | S15-S17 | none | REMOVE |
| 1711 | equal to Bühlmann-Straub without correlation | none (S101) | Finding 57: small price, conditions | REWORD |
| 1712-1717 | what is and is not proved for the fit | none | res:pooled, Finding 48 | SUPPORTED |
| 1719 | rates robust to the bias of rho-hat in simulation | none (S81) | none | REMOVE |
| 1720 | rates lose asymmetrically in the variance | none | Finding 95, res:bs | SUPPORTED |
| 1722 | quality of the whole is numerical | none | Finding 186: no guarantee (Lean) | REWORD |
| 1729 | real data: correlation is a time effect, gain within chance | S86, S90 | real data, worded for them; S85, S107 in §9 | SUPPORTED |
| 1738 | studies and theorems give the starting points | none | see the rows | REWORD |
| 1746 | table: no correlation, negligible cost in simulation | S101 | Finding 57 | REWORD |
| 1747 | table: correlation plausible, 45 worlds | S15-S17 | res:posdef, res:pooled; no ranking | REWORD |
| 1748 | table: predictor on the same K-hat | S52, S72, S74 | Finding 45 (no sign), 152 (sufficient condition) | REWORD |
| 1749 | table: many ordered cohorts, taper | S36, S46, S47 | none | REMOVE (hypothesis) |
| 1750 | table: immature years | none | Finding 89, res:ultCL | SUPPORTED |
| 1751 | table: exposure balance | none | res:balanceCost, Findings 16, 46 | SUPPORTED |
| 1752 | table: skewed claims, pooled variance or balance | none | Finding 35: balance proved, pooled only simulated | REWORD |
| 1753 | table: variance grows with the level | S174, S175 | Findings 69, 116, 117, res:ratioUnits | CITE, studies out |
| 1754 | table: matrix predictor | none | Finding 22 with true moments; fitted: Finding 63 | REWORD |
| 1755 | table: monthly data | none | judged with §8.x by its auditor | SUPPORTED (Section 8, monthly data) |
| 1756 | table: crossed, REML from the pools | S70, S71 | res:crossed_est, res:crossed_pool; ranking open | HYPOTHESIS |
| 1757 | table: groups | S69 | res:groups_pool, res:heldout | CITE, study out |
| 1758 | table: richer fit only above its price | none | res:bsPrice | SUPPORTED |
| 1762 | pools 122%, thesis fit 152%, REML 118%; 49 against 16; clip positive in half the draws | S70, S71 | none | REMOVE + HYPOTHESIS |
| 1770 | group weights move the blend little | none (S69) | none | REMOVE |
| 1775 | figure: crossed fits | S71 | none | REMOVE |
| 1791 | zero parameter never pays against the best fit; ordinary fit in a third | none | Finding 148; the third is an exact computation | SUPPORTED, says "computed exactly" |
| 1794-1800 | column, average of two, choosing by a score | none | res:columnWorth, res:chooseTwo | SUPPORTED |
| 1806 | stated error 13-50% too small | S18 | res:statedError for the predictor; S18's fit is the blend | COUNTEREXAMPLE |
| 1807-1812 | stated error at most the best rule's; exceptions | none | Finding 144, Zimmerman-Cressie, Prasad-Rao | SUPPORTED |
| 1816 | under heavy tails the cross term is negative | S21 | Finding 38: balanced, first order; Finding 39: can flip | REWORD |
| 1819 | level part never positive, any volumes; can flip | none | res:bsPrice, Finding 39 | SUPPORTED |
| 1822 | so a fitted model can beat the best fixed-weight blend | S9 | the exact split | COUNTEREXAMPLE, world named |
| 1829-1834 | normal data: estimating only costs; conditions | none | res:plugIn, Finding 126 | SUPPORTED |
| 1833 | otherwise usually small | none | none for "usually small" | REWORD |
| 1840 | gain and price computable from one data set | none | res:blup, res:bsPrice as formulas; first order can be far off (S180) | REWORD |
| 1842-1857 | the two laws; exact price; 161, 269, 51% | none | res:bsPrice, Findings 37, 127; Peixoto-Harville | SUPPORTED |
| 1858 | choosing by gain against price was 1.2 better | S57 | none | REMOVE |
| 1860 | now 3.4 worse, up to 19; keep the shrunken variances | S228 | the law prices unshrunk variances: exact | REWORD, advice to ENGINE |
| 1870-1882 | fit against average and own mean; 0.47, 0.23, 0.30, 0.18 | none | Finding 128 (formula, quadrature), Peixoto-Harville | SUPPORTED |
| 1885-1892 | 0.84 threshold, costs of testing | none | Finding 129, res:alwaysFit | SUPPORTED |
| 1893 | need not hold for skewed correlated claims; slow limit | S203, S206 | Finding 129(c); S206 is numerical integration | CITE, REWORD |
| 1895 | Molina et al. reach it by simulation | none | published source, said as such | SUPPORTED |
| 1896 | 20% test within 3% on their example | S204 | Finding 129(d) | EXAMPLE |

## Paper, §5, second half, to §7

| line | claim | studies | what else supports it | action |
|---|---|---|---|---|
| 1903 | whole estimated table: correction n/(n-J) too steep, average dearer | - | Finding 131 (a), by hand, normal, any Sigma | SUPPORTED |
| 1905 | equal independent cohorts, many: fit wins if T/J at least 3.4; z > 1/3; towards 1/2 | (S207) | Finding 131 (c), by hand | SUPPORTED |
| 1908 | tau2 weighted by the estimated table finds differences that do not exist | - | Finding 131 (b), exact | SUPPORTED |
| 1912 | damped table no worse if no difference has more than twice its variance; halfway damping never loses (known variances) | - | Finding 132 (a), (b); res:tableWorth, Lean | SUPPORTED |
| 1919 | small differences: even the diagonal table needs ten periods | - | Finding 132 (c), by hand, normal | SUPPORTED |
| 1920 | best theta depends on the shape of the correlations; no formula in J/T finds it | - | Finding 132 (d), large-portfolio formula; Finding 149, Lean | CITE |
| 1922 | leaving out one period finds the best theta | S208 | only: score unbiased for one period less (132 (e)); S14 against | HYPOTHESIS |
| 1923 | within 4 % of the best theta; the app's rule within 20 % | S208 | none (144 simulated portfolios) | ENGINE |
| 1924 | differences too small to measure: no damping helps | (S208) | Finding 129 (a): below 0.84 the fit loses with the right table | REWORD |
| 1948-1983 | figure and text on the factor two for k | - | Findings 133, 134, 136; res:safeK, Lean; exact ends too | SUPPORTED |
| 1987-2000 | which pattern for which benchmark | - | Finding 134, res:safeBench, Lean; shock and layers by hand | SUPPORTED |
| 2004-2015 | z fitted without the cohort: safe iff its error is at most z* | - | Finding 135, res:safeFitted, Lean, any law | SUPPORTED |
| 2016 | with a shared shock the formula promises a gain where there is a loss | S212 | Finding 135, counterexample in Lean: it can | REWORD |
| 2020 | excess 0.06 against 0.71 tau2 | S212 | illustrates 135 (e) | EXAMPLE |
| 2027 | k at least 3/4 of the right one is enough, independent cohorts | - | Finding 136, res:safeOne, Lean | SUPPORTED |
| 2031 | correlated noise: no such range exists | - | Finding 136: one counterexample at 2k | REWORD |
| 2032-2044 | several level variances; crossed factors; portfolio and single cohort | - | Findings 137, 159, 161, 166, Lean | SUPPORTED |
| 2054-2061 | share lost is a square; 1, 11, 36 % at z = 1/2 | - | Finding 141, res:shareLost, Lean | SUPPORTED |
| 2065 | commercial auto: k, range, shares lost | S224 | real data (S220) and closed form | CITE |
| 2069 | that portfolio gained less on later years | - | real data, Section 9 (S220) | SUPPORTED |
| 2073 | table of shares and points | S224 | closed form, known mean | SUPPORTED |
| 2092 | at most an eighth above the best rate for a factor two, any total | - | Finding 141 (b), Lean; Mahler 1986 | SUPPORTED |
| 2095 | formula rough with few cohorts: 9 and 33 points | S224 | exact, for the volumes computed | EXAMPLE |
| 2097 | shared noise: no wrong k safe against the volume-weighted average for every total; damage at most 1/8 | - | Finding 141 (e), by hand | SUPPORTED |
| 2100 | storm example, 8 and 12 % | S224 | exact, already labelled as an example | SUPPORTED |
| 2101 | variances within 20 %: at most 4 % lost; fails for an estimated average with a wrong noise pattern | - | Finding 141 (d), Lean; example exact | SUPPORTED |
| 2107 | choice of k in a range | - | res:rangeK, Finding 141 (c), by hand | SUPPORTED |
| 2118 | k fitted on the same data: exact price; 12 and 27 % | S224 | Finding 142, res:sameData, by hand, normal | SUPPORTED |
| 2122 | 146 cohorts at z = 0.2 | S224 | exact quadrature | CITE |
| 2123 | what data tell about k grows with the sum of squared factors | - | Fisher information (142); Peixoto and Harville 1986 | SUPPORTED |
| 2128 | skewed claims: the portfolio mostly loses less than the formula | S222 | none (27 simulated designs) | HYPOTHESIS |
| 2129 | single cohorts can lose more: 101 against 67 % | S222 | - | COUNTEREXAMPLE |
| 2130 | smallest cohort up to twice the formula's share | S222 | - (one counterexample is enough) | REMOVE |
| 2131 | volume concentrated in one year can raise the price | - | Finding 39, Lean, first order | SUPPORTED |
| 2140 | random halves more than a factor two apart in five of seven portfolios | S225 | real data, worded for them | SUPPORTED |
| 2141 | bootstrap range too narrow with few cohorts; 87 and 81 %; k below it | S225 | none in general | EXAMPLE |
| 2143 | upper end infinite in more than half of the cases | S225 | none | REMOVE |
| 2143 | how the range should be widened | S225 | exact under normal noise only (§10fj) | HYPOTHESIS |
| 2154 | with skewed claims use a pooled variance or balance | - | res:bs, res:randomWeights: exact without correlation | REWORD |
| 2155 | bias is the sum of covariances of weight and estimate | - | res:randomWeights, Lean, any law | SUPPORTED |
| 2158 | own variances price the portfolio too low under right skew | - | Finding 35 (c), first order | REWORD |
| 2162 | by 0.4 and 2.4 % | (Finding 35) | simulated, an older fit | EXAMPLE |
| 2164 | bias can be predicted from one data set, to first order | - | res:varQuad, res:randomWeights | SUPPORTED |
| 2168 | that gets within 30 % of the simulated bias | - | none | REMOVE |
| 2171 | a pooled variance removes most of the bias | - | res:bs: all of it for Bühlmann-Straub | REWORD |
| 2172 | balance removes it in every world | - | res:randomWeights, Lean | SUPPORTED |
| 2174 | under correlation balance is expensive, cross-fitted level cheaper | S63 | res:balanceCost: can only cost, known moments; "cheaper" none | REWORD |
| 2177 | cross-fitted level: when unbiased | - | res:randomWeights, Lean | SUPPORTED |
| 2183 | cross-fitting removed part of the 8-18 % | S175 | illustrates Finding 117 (Lean) | EXAMPLE |
| 2186 | removed the under-pricing with varying volumes | S82 | illustrates res:randomWeights | EXAMPLE |
| 2188 | at most one point dearer, 2-46 points cheaper than exposure balance | S63 | none | ENGINE |
| 2189 | worse portfolio level when noise variances differ; the switch shifts when it pays | - | price computed by res:balanceCost; sizes S75 only | REWORD |
| 2194 | jackknife right within 15 % with ten years | S19 | none (General: open); size already in ENGINE.md | HYPOTHESIS |
| 2196 | jackknife cautious under heavy tails | S23 | theory: no cross term | REWORD |
| 2197 | Stein's estimate comparable, better under heavy tails, too small with short histories | S25 | res:givenLevel; Finding 165 for the exact part | REWORD |
| 2199 | neither gives this data set's error | S26 | by definition | SUPPORTED |
| 2206 | check K before inverting | - | res:exists, res:damped | SUPPORTED |
| 2211 | without correlation the full table loses to Bühlmann-Straub; why | S6 | Finding 148 (first order, best fit) | REWORD |
| 2215 | price of one pooled correlation; volume spread | - | Findings 57 (Lean), 58 (exact, in worlds) | REWORD |
| 2218 | cutting rho at 0 removes the loss; recommended fit no worse at rho = 0 | S101 | none beyond first order | HYPOTHESIS |
| 2222 | "study numbers come from simulated worlds" | - | - | REWORD |
| 2230 | "evidence for" tapering, damping, theta, variance fit | S2-S115 | mostly none | REWORD |
| 2310 | the fit can beat the floor under heavy tails | S9 | Finding 38 | COUNTEREXAMPLE |
| 2317-2325 | error given the level, its estimate, the observed best mean | - | res:givenLevel, Lean; Jiang, Nguyen and Rao 2011 | SUPPORTED |
| 2326 | observed best mean as a fit: sizes, worse with own variances | S59-S62 | S59 exact, in three portfolio shapes | REWORD |
| 2329 | size trends are rare once the tariff has a size factor | - | none | REMOVE |
| 2331 | a trend column gains far more, visible price | S62 | res:columnWorth, Finding 146, Lean | REWORD |
| 2335 | error given the level z + (1-z) xi^2 | - | res:givenLevelRatio, Lean | SUPPORTED |
| 2335 | coverage 96 and 50 %, whatever the noise law | S159 | formula under normal noise; depends on z | REWORD |
| 2335 | bootstrap and conformal repair only the average | S159 | literature section 10bt | REWORD |
| 2338 | best LINEX loading | S160 | res:linex, Lean, normal | SUPPORTED |
| 2338 | a growing loading pays only with skewed levels | S160 | Finding 106: Bayes premium with normal levels | REWORD |
| 2338 | infinite loss for lognormal levels; gamma form | S161 | res:linexTail, Lean | SUPPORTED |
| 2347 | best damping and fitted error depend on the noise law | S7, S21 | res:varQuad, Finding 38 | CITE |
| 2355 | intervals around shrunk estimates covered 2-4 % | - | Reluga et al. 2026 | SUPPORTED |
| 2377-2433 | variance of quadratic estimators; what "normal" means | - | res:varQuad, res:bsPrice, Findings 37, 115 | SUPPORTED |
| 2446-2468 | estimate cumulants; rule of thumb by claims per cell | - | res:varQuad; scaling exact for compound Poisson | SUPPORTED |
| 2467 | skewness matters most for claims | - | only that it biases (35) | REWORD |
| 2472-2484 | heavy tails lower the first-order error; exceptions | - | Findings 38, 39 (Lean), 40 (exact) | SUPPORTED |
| 2503 | infinite fourth moment: the rule damps everything | S42 | exact: infinite variance gives theta 0 | SUPPORTED |

## Paper, §8

| line | claim | studies | what else supports it | action |
|---|---|---|---|---|
| 2589 | only pairs that overlap need a correlation; per-pair count; one shared period | - | res:unequal 88, res:unequal_est 89, Findings 8-10, 12 (proved) | SUPPORTED |
| 2638 | short new cohorts get a small z; weighted variances "not studied yet" with unequal lengths | - | one degree of freedom is a count; stated as unknown | SUPPORTED |
| 2759 | a pooled fit of the group part "exists and has been simulated" | S69, S77 | describes the software, claims nothing | SUPPORTED |
| 2794 | two-by-two example 5.94 / 5.13 / 3.58 / 4.81 | - | exact, by hand (notes/crossed-2x2.md) | SUPPORTED |
| 2837 | one pass with an estimated pair table is as good as knowing it | S69 (sim) | res:groups_pool covers a known table only | REWORD |
| 2840 | phi tau^2 stays noisy with 2-4 groups | S69 (sim) | count of group contrasts, normal levels (by hand; cf. Finding 44) | REWORD (exact bound) |
| 2841 | whether to use groups matters more than the weights | S69 (sim) | none | REMOVE |
| 2842 | the held-out score is unbiased in every world | - | res:heldout, if the scored noise is independent of the fit | REWORD (condition added) |
| 2843 | picks groups in 34-54% of draws; regret 5, 6, 10; differ by 0.2 points | S77 (sim) | none; sizes stay in LOG | REMOVE, HYPOTHESIS |
| 2898 | inside a portfolio merging "usually" pays sooner | - | closed form for equal noise, no correlation; grid otherwise | REWORD |
| 2902 | the order can reverse | - | exact computation, notes/merging-cohorts.md | SUPPORTED |
| 2953 | three units: 0.680 against 0.742 | - | exact, Finding 14 | SUPPORTED |
| 2975 | seven cohorts split into outliers and the rest | - | exact, Finding 41 | SUPPORTED |
| 2986 | pre-test merging is worse than both fixed rules at the tie | - | Finding 43, normal noise (stated) | SUPPORTED |
| 2993 | groups cut by SURE 2-74% worse than one group in every world | S61 (sim) | res:cutFloor (proved), Finding 100 (derived) | REWORD |
| 2994 | cuts chosen on held-out years still lose unless clusters are far apart | S96 (sim) | none | HYPOTHESIS |
| 3044 | Riegel (2026): external information helps mainly when the triangle is not very volatile | - | published source, read in full | SUPPORTED |
| 3062 | the best weights can be negative | - | Finding 25 | SUPPORTED |
| 3077 | unbiased tables are almost never valid | - (app draws) | none for "almost never" | REWORD |
| 3079 | the projection brings them closer in every draw | - | res:valid_tables, in the fit's norm | REWORD (norm named) |
| 3104 | cross term -79% against -24%, a factor of three | S165 (exact) | Finding 110; one design | EXAMPLE |
| 3108 | ANOVA up to five times worse with unequal volumes | S166 (exact) | designs computed | REWORD |
| 3109 | so fit roughly normal claims by REML or MINQUE | - | Finding 111 at the true K only | REWORD (condition) |
| 3110 | with heavy tails no fit ranks first everywhere (7.0/15.6, 18.2/10.2) | S166 (exact) | Finding 111 (b) | SUPPORTED (counterexample) |
| 3119 | the DM test finds a 30% gap in a fifth of draws, rejects too often | none cited (40 app draws) | Finding 60 for low power, proved | REWORD |
| 3123 | cost of choosing at most twice the noise the fits differ in | - | res:choiceCost, Finding 125 | SUPPORTED |
| 3132 | the bound is usually far above the actual cost | S198 (sim) | only that it is an upper bound | REWORD |
| 3135 | nested choice gives a fair score for the procedure | S198 | res:heldout, with independence | REWORD |
| 3136 | it typically overstates today's error; needs about six years | S198 (sim) | shorter histories: by construction | REWORD |
| 3137 | choosing is insurance: costs when the full fit is right, saves when wrong | S198 (sim) | none | HYPOTHESIS |
| 3138 | a recent change is invisible to a rolling origin | S198 | by construction, and the change term of res:choiceCost | REWORD |
| 3171 | lag loadings: rescale each cell; cost of ignoring them | S129, S130 | Findings 74, 75 (proved); S129 real data for the size of a loading | CITE |
| 3227 | leaving out the shared noise biases Lambda-hat down | S67 (sim) | res:vecSpread, if positively correlated | CITE (condition added) |
| 3231 | dividing by T - p biases rho-hat to zero | - | res:lineResid | SUPPORTED |
| 3250 | joint blend 0.977 against 0.973 | - | Finding 22 (exact counterexample) | SUPPORTED |
| 3272 | a gain from a joint fit is expected in practice | - | none for fitted covariances | REWORD |
| 3300 | the product never lost in 324 worlds | - (exact sums) | Finding 72 proves Poisson-gamma | EXAMPLE |
| 3327 | equality condition | S116 (exact) | Finding 72 | SUPPORTED |
| 3330 | outside conjugacy the split can lose, 3% | S122 (exact) | Finding 72 | SUPPORTED (counterexample) |
| 3340 | no class beyond the conjugate one inherits the ranking | - | Johnson 1957 closes the route, not the ranking | REWORD |
| 3341 | Poisson-lognormal loses only in a corner; typical portfolios are outside | S122 (exact, grid) | worlds computed only; "typical" has no source | REWORD |
| 3351 | affine frequency in (N, Z) can lose 1.6% | S118 (exact) | Finding 72 | COUNTEREXAMPLE ("up to") |
| 3358 | span gains up to 11% | S119 (exact) | res:priceSpan | EXAMPLE |
| 3359 | it pays only with known coefficients; loses 10-50% fitted | S120 (sim) | none | COUNTEREXAMPLE |
| 3362 | beats the product only on large portfolios (0.82/0.90) | S121 (sim) | none | REMOVE |
| 3364 | for practice, price with the product | S120, S121 (sim) | proved only for a conjugate frequency | ENGINE |
| 3365 | with N/(W - Z) the split did not lose in the sweep | S118 (exact) | worlds computed, says "no guarantee" | SUPPORTED |
| 3380 | with the Bayes frequency the split never loses | S118 | Finding 72 (proved) | SUPPORTED |
| 3418 | Wisconsin fund: band counts nearly uncorrelated | - | real data, one portfolio | SUPPORTED |
| 3441 | break-even rule; crossing at 15-25 cohorts | S105 (sim) | Finding 63, res:layerBreakEven (first order) | EXAMPLE |
| 3443 | Wisconsin: matrix beats split in nine refits of ten, a tie on average; bands close | S104 | real data, bootstrap; so worded | SUPPORTED |
| 3478 | a few years of a heavy tail do not identify the cap | - | real data, sec:data | SUPPORTED |
| 3500 | near-diagonal moments: price one layer with split | - | res:layerPrice, first order | SUPPORTED |
| 3526 | pooled MINQUE far more stable than rank-one forms | S132 (exact variances) | Finding 80 for the level dependence | EXAMPLE |
| 3528 | the plug-in weight did not beat Z = p | S132 (sim) | none | COUNTEREXAMPLE |
| 3528 | if Z* is 1 or more it beats Z = p by far | S133 (sim) | none | REMOVE |
| 3529 | clipped at 1 it never beats chain ladder | S133 | true for fixed weights; no statement for a fitted one | REWORD |
| 3533 | fit a cover's layers jointly unless levels are close | - (Finding 83, sim) | first-order break-even, derived | REWORD |
| 3539 | noise covariance must be estimated; else noise is read as level | - | Finding 84 (derived) | SUPPORTED (kept) |
| 3542 | within-month residuals see 1/6 to 1/200 of the noise | - (sim) | Finding 85, one simulated world | EXAMPLE |
| 3545 | the fits then halve their error and reach Cape Cod | - (sim) | none | ENGINE, HYPOTHESIS |
| 3546 | the fit's cost is mostly the shape over maturity | - (sim) | none | REMOVE |
| 3560 | the SE is calibrated within one segment | S136 (sim) | the formula under its own assumptions | EXAMPLE |
| 3560 | too small on a mixed slice | S136 (sim) | none | COUNTEREXAMPLE |
| 3561 | about 1.8 times too small on real paid data | S136 | real data, CAS | SUPPORTED |
| 3563 | paid and incurred mostly disagree about their level | none (throwaway run) | by construction: own lag-10 targets | REWORD |
| 3575 | Mack against the product form: small in practice; one-year error about two thirds | - | Gisler 2006, Merz and Wuethrich 2008 | SUPPORTED |
| 3587 | one exponent wins for small companies and loses for large on the CAS triangle | - | real data, S185-S189 under Finding 121 | SUPPORTED |
| 3594 | held-out loss in the middle sizes | S190 | real data, one split; Finding 122 | SUPPORTED |
| 3597 | k/rho constant; 1.5k, 2.25k, 167% | - | Finding 122, by hand | SUPPORTED |
| 3601 | one k for 83 companies; 79%, 141%, held-out changes | S218, S224 | real data and closed form; worded so | SUPPORTED |
| 3617 | weight of a lag-1 year, two thirds and a tenth | S217 | real data, CAS, with intervals | SUPPORTED |
| 3625 | young years as exact cost 5-13% / 61-99% | - (closed form) | Finding 89, known parameters | EXAMPLE |
| 3626 | fitted, the order is lost at three years | S137 (sim) | CAS shows a reversal | REWORD |
| 3627 | CAS paid: as exact 1-2% better, BF 17-21% worse | - (S137) | real data | SUPPORTED |
| 3628 | a market level wins where it drifts, loses in a cycle | S139 (sim) | Finding 90, limit argument | REWORD |
| 3630 | no fitted trend is safe | S139 | CAS turn: 40.6 against 19.7 | REWORD |
| 3630 | season mean is the safer default for the current year | S140, S141 (sim) | unbiased; exact gain of conditioning 2-12% | REWORD, HYPOTHESIS |
| 3633 | a pooled pattern looks like a market shock | - | res:patternExact, Finding 91 | SUPPORTED |
| 3637 | sign of the spurious shock; error factor the same | S151 | Finding 91 (v), derived | CITE |
| 3639 | pattern costs 3.5 times the reserving parameter error | S152 | Finding 91 (vi), formula in one example | CITE |
| 3642 | the tilt matters only for the youngest year of the largest companies | S194 | exact at fitted moments, CAS | SUPPORTED |
| 3664 | independence understates a six-county total threefold | S113 | real data; res:totalVar | SUPPORTED |
| 3667 | fit the correlation for totals, not for rates | - | Finding 65, only if the level share is small | REWORD |
| 3671 | one common covariance fails with a dominant cohort | S4 | Finding 56 (proved) | SUPPORTED |
| 3784 | one pass sees 11, 51, 72, 89% of tau^2 | S214 (sim) | res:tariffTau2, equal volumes: 3, 62, 81, 94% | EXAMPLE (exact) |
| 3786 | 92-98% with the correction on log-link ratios | S214 (sim) | none | REMOVE (bound: open) |
| 3796 | fit the negative binomial GLM once | - | res:tariffLoop, fixed kappa | SUPPORTED |
| 3807 | one pass against the loop: 219/216 ... ; gap grows with z | S214 (sim) | none | HYPOTHESIS |
| 3812 | few entities hurt through tau^2, uneven volumes through the weights | S214 (sim) | res:tariffTau2; equal volumes make the refit vacuous | REWORD |
| 3813 | much of the excess is the tariff's own noise | S214 (sim) | none | REMOVE |
| 3828 | shrunk relativities cut held-out deviance 1.7-2.2 points | - | real data, one portfolio, so worded | SUPPORTED |
| 3834 | the offset loop underprices by up to 5% | S214 (sim size) | res:tariffLoopPow proves the sign | REWORD |
| 3835 | the loop can need hundreds of rounds; degenerate level | S214 (sim) | none | COUNTEREXAMPLE |
| 3837 | with 1-2 entities per cell the correction can do worse than one pass | S214 (sim) | none | COUNTEREXAMPLE |

## Paper, §9 to the appendices

| line | claim | studies | other support | action |
|---|---|---|---|---|
| 3853 | Simulations are a kind of evidence beside theorems and real data | - | the rule | REWORD |
| 3863-3870 | Which score to use (squared, absolute, deviance) | S97 | Gneiting 2011; best constant for absolute error is the median (exact); S97 on this fund | SUPPORTED |
| 3876-3887 | Hachemeister: fitted correlation is a trend; per-state variance moves the rates | S85 | real data, worded for it; res:trend | SUPPORTED |
| 3896-3901 | Workers' comp: correlation is a year effect; value forced | S86 | real data; Finding 64 | SUPPORTED |
| 3902-3907 | Small classes 3 % better, within chance | S86, S90 | real data, bootstrap over classes (update 2026-12-23: 49.4 against 50.9) | SUPPORTED |
| 3908-3914 | Loss-free class; cap (T-1)/(T+1), no zero variance | S87-S89 | Finding 51, res:vcKappa | SUPPORTED |
| 3930-3934 | Entities differ only in small claims | S93 | real data | SUPPORTED |
| 3935 | "Never blend the total alone" | S93, S104 | known moments: matrix never worse (Finding 52); split against unsplit has no order | REWORD |
| 3938-3946 | Bootstrap: split biased, matrix better in 92 % of refits, tie in mean, total costs 1.8 floors | S104 | resampled real data; Findings 61-63 | REWORD ("usually" only) |
| 3949-3954 | Bands uncorrelated though counts overdispersed | S93 | real data; Finding 54 | SUPPORTED |
| 3955-3960 | Frequency x severity 9 % low | S93 | real data; res:prodBias | SUPPORTED |
| 3961-3976 | GLM no better than pool; shrink then blend; Copas factor too weak | S97-S99 | real data, this fund; Finding 55 for the order | SUPPORTED |
| 3977-3981 | No correlation between entities | S98 | real data | SUPPORTED |
| 3992-4013 | Three steps are the best linear rule; Copas factor is the moment estimator; year-aware factor | S99 | Finding 55, res:tariffThenExperience (joint model, known moments) | SUPPORTED |
| 4015-4037 | Sizes on the fund; volume choice changes nothing | S98, S99, S148 | real data | SUPPORTED |
| 4037-4040 | Reset the level in volume w m^(2-p); price 2.5-8 % low | S148 | identity exact for a Tweedie fit; size is the fund's | REWORD |
| 4043-4064 | Covers: correlation does not pay, volume, caps | S109-S111 | real data; Finding 65 | SUPPORTED |
| 4067-4073 | Advice for all heavy-tailed single risks: per layer; matrix "usually" beats split, "surely" with many cohorts | S104 | Findings 52, 63 (first order, balanced); one fund | REWORD |
| 4074-4079 | Use the three steps; rate each cover on its own | S98, S99, S109, S111 | Finding 55; rest one fund | REWORD |
| 4080-4082 | Held-out years "cannot" choose | - | Finding 60 bounds the effect size, it does not say cannot | REWORD |
| 4084-4093 | Where to cap; cap where the spread is clearly positive | S112 | Finding 66; real data | SUPPORTED |
| 4111-4123 | Local noise correlation; pooled correlation cannot see it | S106-S108 | real data; Finding 64 | SUPPORTED |
| 4124-4138 | One-correlation fit breaks down on raw data; shock model does not | S144 | real data (rerun values) | SUPPORTED |
| 4138-4141 | "The weak point is the one-rho shape with per-county variances" | S144 | S144's own rerun: 304 with one pooled variance | REWORD |
| 4141-4145 | These failures are general | S144 | Finding 143, conditions in the text | SUPPORTED |
| 4146-4156 | Modelling the correlation does not pay next year | S107, S108 | Finding 65; real data | SUPPORTED |
| 4157-4163 | Per-county variances gain 1-5 points; RMA's rule loses | S108 | real data, but gain 5 +- 2.7 and 1 +- 1.2 | REWORD |
| 4168-4173 | Compute the level share first; look by distance | - | Findings 64, 65 | SUPPORTED |
| 4174-4187 | Correlation is the main term of a total's risk | S113 | Finding 67; real data | SUPPORTED |
| 4190-4200 | Uzbek regions | S171-S174 | real data; Findings 50, 116 | SUPPORTED |
| 4204-4220 | Common time effect; no gain in rates between cohorts | S109, S113 | real data; Findings 64, 65 | SUPPORTED (4209 "that paid": REWORD) |
| 4221-4224 | "The gains come from..."; pooling what does not differ is cheap | - | S90 within chance; last sentence none, and contradicts line 3885 | REWORD |
| 4226-4228 | "The case for a fit rests on the theorems and the simulated worlds" | - | breaks the rule | REWORD |
| 4233-4248 | Limits of the data; which score | - | real data; as line 3863 | SUPPORTED |
| 4262-4306 | Seven portfolios: k within a factor two, share lost, later years | S220, S221, S223, S226 | real data (random subsets of real units, not simulated worlds); Findings 141, 142; worded for the seven | SUPPORTED |
| 4397-4450, 4495-4591 | "New here" claims, rows N1-N7, N9-N15 | - | Findings named; N9 is a counterexample, N10-N15 as stated | SUPPORTED |
| 4463-4466 | The plug-in K is worth more as a measurement of this history's shocks | (S13) | none; refuted for equal volumes, small otherwise (Finding 94); Finding 149 | REMOVE (replaced by Finding 149) |
| 4541 | Skew makes fits with a variance per region under-price; pooled variance removes it | - | Finding 35: identity exact, sign first order and simulated; balanced fits exact | REWORD |
| 4586 | Afshartous and de Leeuw: estimating costs little, by simulation | - | published source, labelled as theirs | SUPPORTED |
| 4631 | SURE cut 2-74 % worse "in every simulated world" | S61 | Finding 99 (floor of the gain) | REWORD |
| 4633-4646 | Held-out score unbiased; pre-test worse than both at the tie; effect size bound | - | res:heldout; Findings 43, 60 | SUPPORTED |
| 4646 | Held-out years pick the better fit in 3-16 % of draws | S103 | example of Finding 60 | EXAMPLE (one world named) |
| 4647-4652 | Gain at most (1-1/kappa) times the share; 3 % on crop | S107 | Finding 65; real data | SUPPORTED |
| 4652 | "Take the fit the theory recommends"; held-out for groups or none | (S77) | for fitted models theory recommends none; S77 near a coin flip | REWORD |
| 4653-4657 | Held-out cuts lose almost everywhere; whole procedure halves the loss; pays from 3 tau | S96 | E min <= min E (res:heldout); ranking none | COUNTEREXAMPLE + HYPOTHESIS (sizes removed) |
| 4658 | Groups should come from known labels | S96 | a fixed cut costs one unit, a chosen one order n: Finding 99 | REWORD |
| 4659-4663 | Floor of a chosen cut; group credibility near 1 | S155 | Finding 99, res:cutFloor; "near 1" is computed in S155 | EXAMPLE |
| 4664-4665 | Cut loses at least 23 % | S156 | Finding 100, by hand: normal, equal volumes, large n, median cut | REWORD (conditions added) |
| 4665-4666 | Cut wins only on clusters about 3 sigma apart | S156 | limit cases by hand (Finding 100); "only", "3" none | REWORD |
| 4667-4671 | Bootstrap df or held-out check comes close to the better | S157 | identity Finding 101; ranking none | HYPOTHESIS |
| 4672-4676 | Adjusted sum unbiased; ratio has no mean; 0.15 at the null | - | Finding 101 (Lean; 0.151 and the net bias by hand and quadrature) | SUPPORTED |
| 4677-4678 | Excess (2/pi)Z^2(1-Z) at large n | S157, S163 | Finding 101, by hand | SUPPORTED (known sigma^2 added) |
| 4678-4682 | Survives estimated sigma^2; several times worse with unequal volumes | S163 | none | COUNTEREXAMPLE (first half removed) |
| 4688-4692 | REML is the app's default on simulation evidence | S70, S71 | none | HYPOTHESIS |
| 4692-4695 | Two-by-two table: standard deviation at least sqrt 2 times the value | - | Finding 44, normal case, quadratic estimators | REWORD (condition) |
| 4698-4700 | "There the blend form costs most" | S31 | exact in the worlds computed | EXAMPLE |
| 4701 | Sharper taper signal | S47 | none; package option | REMOVE (ENGINE) |
| 4703-4707 | The mix's gain | - | res:plugIn_mix | SUPPORTED |
| 4786-4793 | In-sample shock cancellation | S13, S146, S147 | Finding 94 answers it (hand, first order) | REMOVE |
| 4794-4796 | Jackknife right within 15 %; SURE plug-in open | S19, S23, S25 | none for the size; res:givenLevel | HYPOTHESIS |
| 4797-4799 | Why the unbiased W worsens the rates; why own variances beat pooled | S42, S80, S101 | rankings used as facts; S42 exact part | HYPOTHESIS (merged: pull of a noise variance) / S42 kept |
| 4800-4802 | OBP mean; clipping in sample | S59, S83 | Finding 146 partly; res:clipZ | REMOVE (clipping; OBP mean stays as a gap) |
| 4803-4807 | Reserving gaps | S137, S143 | open work, no ranking claimed | SUPPORTED (as gaps, shortened) |
| 4831-4836 | What changes against Buhlmann-Straub | - | res:ignoreCorr, res:z1_range, res:blup | SUPPORTED |
| 4836-4840 | On four data sets correlation mattered more for totals; gains from a trend, variances, layers | - | totals tested on crop only; Hachemeister's trend shows no gain; workers' comp within chance | REWORD |
| 4844-4874 | Costs at a glance | - | handbook results named; first order said | SUPPORTED |
| 4884-4897 | Steps 1 and 2 | - | res:trend, Finding 55, res:ultCL, ultBF, sharedFree | SUPPORTED |
| 4898-4900 | Step 3: merge only if a held-out check confirms it | - | Findings 43, 60, 99; the check is weak | REWORD |
| 4901-4914 | Step 4: does the correlation matter | - | Findings 64, 65, 67, 91; res:ignoreCorr (worst case, true moments) | SUPPORTED |
| 4915-4919 | Step 5: richer K only if gain exceeds price | - | res:bsPrice, first order | SUPPORTED |
| 4920-4923 | Step 6: skewed claims | - | res:varQuad, res:layers, res:capCut | CITE |
| 4924-4930 | Step 7: is K safe to use | - | checks, no size claimed | SUPPORTED |
| 4931 | Step 8: "Fit with credibility-weighted variances" | (S50, S89, S92) | none; Findings 150, 186 against | REWORD |
| 4931-4936 | Step 8: with strong correlation use the best linear predictor on the fitted K | (S52, S72, S74) | true K only (res:blup); fitted: no order (Finding 45) | HYPOTHESIS |
| 4937 | Step 8: don't clip | (S83, S95) | res:clipZ, conditional | REWORD |
| 4938-4941 | Step 9: common shift | - | res:commonShift, optimal blend, known moments | REWORD (condition) |
| 4946-4951 | More cohorts do not make the correlation more certain | - | false at zero correlation (Findings 57, 58) | REWORD |
| 4955-4957 | "The recommendations for fitted models rest on simulation" | app. | breaks the rule | REWORD |
| 4959-4960 | Bias of the fitted correlation does not matter for the rates | (S81) | Finding 48: only the off-diagonal is exact; rates none | REMOVE |
| 4964-4970 | Pattern error acts as a common factor; a simulated check supports it | S143 | Finding 91; res:patternExact | EXAMPLE, condition "equal levels" |
| 4971 | REML "is tested" | S69-S71, S77 | none | REMOVE (question 3) |
| 4972-4973 | Choosing whether to clip made no difference | S95 | none | REMOVE |
| 5123 | A held-out score removes the winner's curse | - | not for the winner of many (res:heldout) | REWORD |
| 5198-5207 | Appendix: two kinds of evidence, study outcome read as a hypothesis | - | the rule | REWORD |
| 5210-5227 | Table of the simulated worlds | - | description only | SUPPORTED |
| 5228-5231, 5237-5239 | Status of the worlds and of the ledger | - | the rule | REWORD |

## Article 2

| line | claim (short) | studies | what else supports it | action |
|---|---|---|---|---|
| 48-50 | fit beats average for h > 0.84, same for every cohort | - | Theorem 4.1 (Finding 129 a), scope stated | SUPPORTED |
| 51-52 | testing helps only for true h well below the cut-off; strict test can cost far more | S203 limit | Theorem 5.1; Table 1 is closed form | SUPPORTED |
| 53-54 | six cohorts: 5 % test up to 27 % worse, better only for z < 0.22; 20 % nearly the same | S206 | numerical integration, one balanced design, worded so | SUPPORTED |
| 55 | advice "always fit" known from simulations in small-area estimation | - | Molina, Rao, Datta 2015, literature.md:3664 | SUPPORTED |
| 66-69 | J = 10: gain 0.18 / price 0.30; 0.45 / 0.09; border 0.25 | S200, S201 | closed form and quadrature | SUPPORTED |
| 73 | for normal data, scope stated: do not test; mild test does little harm, strict one does | S203, S206 | Theorem 5.1, Tables 1 and 4 | SUPPORTED |
| 89 | "Fits that estimate a correlation are simulated" (a contribution) | S201 | none for unequal volumes | REWORD |
| 101 | tests at 20 % and above practically equal to always fitting, 15 areas | - | published source, worded for it | SUPPORTED |
| 176 | cross term can have either sign | S200 (3) | first order: Theorems 7.1, 7.3; Lean crossTerm_bs_pos_example | SUPPORTED |
| 176 | with heavy tails it can be as large as the estimation term | S180 | first order: Theorem 7.3 (large kurtosis); Table 5 as example | COUNTEREXAMPLE |
| 218 | shifting volumes: cross term not zero, normal data | S200 (4) | Theorem 7.1, first-order value 2.7 % | SUPPORTED |
| 221 | 2.2 +- 0.2 % in a simulation | S200 (4) | the first-order value just before it | EXAMPLE |
| 221-222 | 3000 random portfolios: -3.7 to 30 %, median 0.25 % | S200 (4) | the formula is exact per portfolio; the median is a size in invented worlds | REWORD (extremes stay, median goes) |
| 229 | neither fitted rule (blend, BLUP) always better | - | article 1 Section 6; Finding 45 | SUPPORTED |
| 292 | whole table: slope n/(n-J) | S207 | Finding 131 (a), by hand | SUPPORTED |
| 293 | damping "repairs much of this" | S208 | only the case that follows: tau^2 and variances known, theta <= 1/2 (Finding 132 b, Lean) | REWORD |
| 295 | the limit errs on the safe side; realistic portfolios win below 0.84 | S203 | none for unequal volumes; balanced: exact, border at h = 0.39 to 0.71 (computed from S201 part 1) | REWORD + CITE |
| 295 | mean ratios 0.76-0.81, 0.90-0.93, 0.96-0.98 | S203 | example of Theorem 4.1 | EXAMPLE |
| 295-296 | single cohorts 0.47 to 1.07 | S203 | none, no standard error given | REMOVE |
| 303 | skewed driver: limit 1.28 | S203 driver | proved limit (Finding 129 c) | SUPPORTED |
| 303 | "very many cohorts to see it" | S203 driver | none beyond this example | EXAMPLE |
| 323-346 | Table 1, regret, minimax | S203, S205 | Theorem 5.1, closed forms, Katz 1961 | SUPPORTED |
| 349-351 | robust standard error too small for skewed claims (sizes for J = 30, 100, 300; causes) | S203 rule | none | COUNTEREXAMPLE + HYPOTHESIS |
| 355 | the two published error estimates are not on one footing | S204 | the source itself; exact reading | SUPPORTED |
| 356-375 | Table 2, 23 hospitals | S204 | real design, simulated normal data; same pattern as Theorem 5.1, which does not cover the regression | EXAMPLE |
| 415-420 | price formula, J - 3, 161 / 269 / 51 % | S200 (2) | Theorem 6.1, quadrature | SUPPORTED |
| 421 | first order can also be too low | S200 (2) | exact: z = 0.8 gives 10.1 against 11.9 % | CITE |
| 442-456 | Table 3; correlation acts through v' | S201 (1) | Theorem 6.2, quadrature | SUPPORTED |
| 468-484 | Table 4 and its reading | S206 | numerical integration, designs named | SUPPORTED |
| 487-488 | against the own mean | - | Finding 128 (d) | SUPPORTED |
| 523 | few unequal cohorts: border differs; 2.3 / 0.34 / 0.88 and 0.65 / 0.17 / 0.32 | S222 | Theorem 6.3 (weights depend on the cohort); formula agreed 54 of 54 | EXAMPLE |
| 526 | "when the correlation is fitted too we have no theorem" | - | wrong for equal volumes: Theorem 6.2 case (C) fits it | REWORD |
| 533-534, 539 | fit with correlation crosses below (worth) in all 48, "often far below" | S201 (3, 4) | none | HYPOTHESIS |
| 531, 535 | volume average can lose through a worse mean; 0.16 times | S201 (4) | known parameters: article 1, Theorem on GLS weights; size as example | COUNTEREXAMPLE |
| 536-537 | classical fit above (worth) by up to 46 % | S201 (3) | why: it estimates tau^2 - cbar (exact) | COUNTEREXAMPLE |
| 540 | (worth) a "safe rule" for such a fit | S201 | none | HYPOTHESIS |
| 611-616 | cross term -79 % and -24 % with two fits | yearshock-forms | exact evaluation of (sources); Corollary 7.2 | SUPPORTED |
| 636-643 | kurtosis lowers / can raise the cross term | S200 | Theorem 7.3, Lean | SUPPORTED |
| 649-681 | Table 5 | S180 | the split is exact (Theorem 3.1); sizes are one design | EXAMPLE |
| 683-685 | V_1 off by 0.46 to 4.63, up to 50 times | S180 | balanced: exact, Section 6 | COUNTEREXAMPLE (one figure stays) |
| 685-687 | cross term about 0 for normal, negative for heavy tails | S180 | balanced, first order: Theorem 7.3; no fixed sign with unequal volumes | EXAMPLE |
| 687-689 | negative price is not a gain over the best rule | S180, S200 (6) | the reference is the best linear rule | SUPPORTED |
| 701-702 | conclusions beyond the scope "rest on simulation or are open" | - | none | REWORD |
| 703 | item 1 | S206 | Theorem 5.1, Table 4 | SUPPORTED; last sentence REWORD |
| 704 | item 2, borders | S201 | Theorems 4.1, 6.2, 6.3, Remark 4.2 | SUPPORTED |
| 704-705 | "one portfolio's own data cannot settle it" | - | only near the border: h-hat has standard error one in the limit (Theorem 5.1). At h = 5 they do | REWORD |
| 706 | count only noise not shared | S201 | Theorem 6.2 (C), equal volumes; wrong tau^2: article 1 Remark 4.10 | CITE |
| 708 | first-order price "several times too high" | S180, S200 | exact: 3 times, J = 6, z = 0.2 | REWORD |
| 710-711 | not settled; Katz's rule | S209 | closed forms; the rest is open | HYPOTHESIS (new section) |
| 727 | simulation as a check of formulas | S200-S222 | a statement of what was done | SUPPORTED |
| 893-909 | appendix, designs | S180, S200, S201, S203 | descriptions; follow the edits | REWORD |

## Article 3

| line | claim (short) | studies | what else supports it | action |
|---|---|---|---|---|
| 56-57 | an actuary "rarely" uses raw data; young years "often" dropped | none | none | REWORD |
| 61-62, 88 | young years as chain-ladder ultimates at volume wp lose nothing; dropping is not free | S179 (check) | Proposition 5.1 (Lean), conditions stated | SUPPORTED |
| 62-64 | dropping 1, 2, 3, 5 years 2.3 / 8.2 / 17.9 / 51 %, as mature 14.9 % | S181 | exact price at fitted moments, real triangle, worded so | SUPPORTED |
| 64-66 | a large company's young year deserves nearly a mature year's weight (abstract) | S191, S192 | one triangle; corrected by S217 (Finding 123) | REWORD |
| 67-68 | BF as data is shrunk twice; a year's ultimate is BF with the credibility prior | S179 (check) | Proposition 5.2, Corollary 5.3 (Lean) | SUPPORTED |
| 69-72 | cohort means free: when, under which noise model | S179 | Corollary 3.2 (Lean), Findings 119, 120 | SUPPORTED |
| 71-72 | 0.16 to 270 % in invented examples; at most 0.1 % on Hachemeister | S179, S181 | exact; real data. 0.1 % is under (M2) only, up to 0.62 % under (S) | REWORD |
| 73-75 | every restricted rule has an exact price | - | Theorem 3.1 (Lean) | SUPPORTED |
| 89 | latest two years 8.2 % on the CAS triangle (introduction) | S181 | as above | SUPPORTED |
| 90-91 | year effect: nearly a mature year's weight (introduction) | S191, S192 | as line 64 | REWORD |
| 92 | 11 % more error for BF as data, one example | S179 | Proposition 5.2, exact | SUPPORTED |
| 95-96 | two-card examples with crossing volumes 5 to 16 % | S179 | exact, (S) c = 0.3, 0.6 (4.58 to 16.43) | SUPPORTED |
| 96-97 | Hachemeister at most 0.1 % (introduction) | S181 | (M2) only | REWORD |
| 134-146 | contributions 1 and 2 | - | the results they cite | SUPPORTED |
| 237 | practitioners use volume shares under any model | none | the weights of B\"uhlmann and Straub (1970), in the reference list | CITE |
| 383-396 | Remark 3.3, 3.99 %, one-target counterexample | S179 | Corollary 3.2; Finding 120 (exact rationals; two cohorts by hand) | SUPPORTED |
| 399-428 | table of Example 3.4 | S179 | exact, worlds named; five cells recomputed here, equal | EXAMPLE (already labelled) |
| 425 | rows 1, 2 expensive "as soon as" rho reaches 0.6 | S179 | three values of rho only; recomputed at 0.4 and 0.5: row 1 6.6 and 11.6 %, row 2 11.9 and 20.9 % | REWORD |
| 430-442 | Hachemeister: 0.08-0.10 % (M2), 0.12-0.62 % (S), the reason in the volumes | S181 | exact at fitted moments, real data, worded so | SUPPORTED |
| 442-452 | held-out quarters: 0.19 / 0.22 / 0.09 % model, 5.8 / 6.0 / 2.2 % realized | S182 | real data; "cannot separate from chance" is said | SUPPORTED |
| 475-476 | when the price is small the simple rule is the right one | none | none for fitted moments | HYPOTHESIS |
| 476-477 | the cell rule's risk is the model more than the number of entries | none | the parameter count is a fact, the risk is not shown | REWORD |
| 478-479 | a price of a few percent should not be expected to survive estimation | none | none (LOG S181, S182: "not done") | HYPOTHESIS |
| 479-480 | price large for strongly correlated cohorts whose shares cross or drift, "under either noise model" | S179 | contradicted by the table: drift under (S) costs 0.26 to 1.66 % | REWORD |
| 480 | where the price is zero the cells give nothing | - | Theorem 3.1, known moments | SUPPORTED |
| 482-496 | other restricted rules; the data yardstick | S179 | Theorem 3.1; hand algebra | SUPPORTED |
| 565-574 | enter a year at volume wp; the compression for any R | - | Proposition 5.1 | SUPPORTED |
| 576-584 | noise understated: exact price; example 9.13 % | S179 | Proposition 5.1 (ii), exact example | SUPPORTED |
| 586-591 | the CAS prices without a year effect | S181 | real data at fitted moments | SUPPORTED |
| 591 | with a year effect, largest third 5-9 %, 15-21 %, 0-3 % | S192 | real data at fitted moments, five noise laws | SUPPORTED |
| 591 | "for the smallest third, a quarter is about right" | S192 | contradicted three lines later (0.3-0.6) and by S217 (0.11) | REWORD |
| 592-594 | noise 0.19 (0.09-0.29) against 0.44; the "whole gap" in the largest third | S183, S191 | real data; intervals of the other two thirds contain 1 | REWORD |
| 594-596 | a year deviation is carried whole; nearly a mature year's weight; "four" models | S191, S192 | carried whole: an assumption of the model, on the data about 65 % (S217); five models, not four | REWORD |
| 596 | the "four forms"; the 0.95, 9 % and 21 % come from a fifth, not listed | S192 (M6) | article3-yearprice.out.txt | REWORD |
| 597-598 | volume rule holds within, not between companies (0.05 / 0.22 / 1.04) | S184 | real data, one triangle, points to article 8 | SUPPORTED |
| 640-642 | a mature factor below 1/(3-p) is "common for small cohorts" | none | exact: holds for every small enough cohort | REWORD |
| 643 | "the more common" naive rule | none | none | REWORD |
| 645-648 | mature noise always shrinks twice; 11.1 % example | S179 | algebra on the page | SUPPORTED |
| 655-656 | p is close to the best factor over a wide range | - | Neuhaus 2026 (literature.md 10ch): best parameter-free choice, on average | REWORD |
| 706-707 | plain BF loses little "only" for very young or almost mature years | none | Corollary 5.3 (iii): also small when V is small against the year's noise | REWORD |
| 717-726 | a pooled pattern correlates the cohorts, with positive sign | - | Remark 5.4, pattern from other data | SUPPORTED |
| 728-729 | "a fitted noise correlation on immature data is partly pattern error: it is positive" | S151 | true for a pattern from other data; fitted on the same triangles the fitted covariance is biased down under the chain-ladder mean (Finding 91 (v)) | REWORD |
| 732-733 | the mean survives a fitted pattern | - | Mack 1993; Taylor 2003 | SUPPORTED |
| 735 | "the weights change little" | S194 | only on the CAS triangle; the general result is the tilt | REWORD |
| 736-746 | exact price; one tilt per accident year | S194 (check) | Finding 91 (vii), Lean | SUPPORTED |
| 748-750 | keeping wp costs at most 0.2 % / 3.3 %; the largest companies pay most | S194 | exact at fitted moments, real triangle, limits stated | SUPPORTED |
| 750 | "For practice, keep wp" | S194 | about pattern error only; collides with the year effect (S192: wp costs 13-27 % for the largest third under four of the five laws) | REWORD |
| 762-763 | conclusion 1, first part | S181 | Proposition 5.1; real data | SUPPORTED |
| 764 | conclusion 1, year effect, as a general rule | S191, S192 | one triangle | REWORD |
| 765 | conclusion 1, BF as data | - | Proposition 5.2 | SUPPORTED |
| 767-768 | the price "can be large" where shares cross or drift; Hachemeister 0.1 % | S179, S181 | Example 3.4; 0.1 % is (M2) only | REWORD |
| 769-771 | conclusion 3 | - | Corollary 5.3 | SUPPORTED |
| 776-777 | fitted moments not covered | S181, S182 | says what is open, not what would settle it | HYPOTHESIS |
| 804-806 | scripts check identities on random instances | S179 | a statement of what was done | SUPPORTED |

## Article 1 (posted and frozen: listed only)

| line | claim (short) | studies behind it | what supports it | keeps the rule? (and what a new version would do) |
|---|---|---|---|---|
| 57-62 | best factor for every K; above one, negative, own-data weight bounds | S177 (check only) | Theorems 4.2, 5.1, 5.5, Lean | yes |
| 63-66, 170-173 | blend can have markedly more error; a third in a three-cohort example | S177 (check only) | Theorem 6.2; exact example, recomputed 33.6 % | yes, "can" and the example is named |
| 66-69 | best blends need not balance for any positive volumes; shift bounded | - | Theorems 7.2, 7.7; section 9 is an instance (signs of b/(1-z) are mixed) | yes |
| 122-127 | a large card hit less by travel years can have factor above one | - | Remark 2.4; Shock.errCov_lt_K_iff_loadings, Lean | yes |
| 140-142 | ratio 1.34 is about 16 % in root error; errors are averages over cohorts | - | arithmetic (1.157); Core.integral_sq_blend_given_level | yes |
| 159-161, 1462-1464 | clipping never raises the error iff best factor in [0,1]; otherwise it can | S83, S95 not used | Proposition 5.7, Lean | yes |
| 188-194 | cost of plain BS with known parameters, bound; stated error off at first order | - | Proposition 4.9, Lean; Stein 1999 | yes, "with its parameters known" is said |
| 257-260, 1477-1479 | on four public data sets correlation matters more for the risk of a portfolio total than for each rate | S113 (totals); S86, S90, S106-S108 and others (rates) | real data. Rates: held out, no clear gain. Totals: measured on the corn data only, for clusters of a county and its neighbours (median 6), 3.1 +- 0.1 times the independent squared error; Finding 67 (variance of a total) is proved | yes for the simulation rule (real data), TOO WIDE: one data set, neighbouring counties, not four and not a portfolio total. Would say so |
| 260, 1478 | data do not show that modelling correlation improves rates; no claim made | same | real data | yes |
| 377-379 | one common covariance on spread volumes can make the largest cohort's factor unbounded | - | CommonCov.avgCov_gt_of_dominant, exists_bigZ, Lean (Finding 56) | yes |
| 421-427 | cohort means not sufficient in general; excess is exact; zero for constant shares or no correlation | - | Findings 92, 120, Lean | yes |
| 427-428 | the excess "is small for moderate drift in the shares" | none (Finding 92, numbers) | exact calculation, two cohorts, five years, one growing 20 % a year: 0.16 / 0.91 % at correlation 0.3 / 0.6. Recomputed, plus 0.9: **6.9 %**; volumes (1, 1.5; 1.5, 1): 0.4 / 2.2 / **17 %** | not a simulation, but TOO WIDE: false for strong correlation. Would give the numbers with the correlation, or drop "small" |
| 463-468 | GLS weights can be negative; optimal for the true K; "not necessarily stable" when K is estimated | S145, S2 | Theorem 3.2; "not necessarily" claims only possibility | yes (counterexample use) |
| 757-761 | at r = 0.5 at most a third more error; true error 0.5 to 1.5 times the stated | - | Proposition 4.9, recomputed | yes |
| 761-764 | BS estimate of tau^2 is biased by the average noise covariance | S94 (check only) | Model.tauHatBS_unbiased_corr, Lean | yes |
| 764-765 | "For two cohorts the fitted rule still costs at most 1/(1 - rho^2) times the best" | - | TwoCohorts.linMse_pseudoTrue_le, Lean: only for BS with tau^2 replaced by the *expected value* of its estimate | not a simulation, but **FALSE AS WORDED**. With the estimate itself (balanced, normal, noise variance known, truncated at 0; recomputed by integration) the ratio is 1.07 to 1.28 at rho = 0, bound 1; 1.07 to 1.15 at rho = 0.2, bound 1.04. Would say "with tau^2 at the expected value of its estimate"; see Part 5 |
| 765 | for three or more it can exceed the bound of (a) "slightly" | none (Finding 49, numerical search) | exact evaluation of instances. Recomputed: 1.583 against 1.5625 (J = 3), 1.845 against 1.800 (J = 4), at r = 0.5; the search in Finding 49 gave 1.635 | "can exceed": yes, counterexample. "slightly": TOO WIDE, largest found for equal correlations, no bound was known then (since: `A/a`, Finding 194). Same expected-value caveat |
| 766 | with estimated parameters on both sides the comparison can turn | S6, S177 (BS 7.15, fitted BLUP 7.84) | simulated example; also at correlation 0 the richer fit has only its price (Finding 57, first order) | yes, "can" (counterexample) |
| 843-847 | factor 1.18; singularity at 1/2 | - | Theorem 5.1, recomputed | yes |
| 877-880 | near the singularity z is very sensitive, c bounded | - | Proposition 5.3, algebra (known-K formula; plug-in obeys the same algebra) | yes |
| 936-950 | Example 5.6, clipping costs 15 % | S177 (check only) | exact, recomputed (15/13) | yes |
| 975-983 | weights b >= 0 do not remove negative factors | S145 (check only) | algebra and Lean (Finding 93); example recomputed | yes |
| **983-985** | **"Against a nearly singular estimated K, damping is the better tool; if a sign rule is required, clipping z is."** | **S145** | the error comparison: none beyond S145 (27 worlds, gamma noise, one common correlation, one volume, J = 5, 10, 20, T = 3, 4, 5). Proved only: damping gives K > 0 (Prop. 8.2), b >= 0 leaves negative factors | **BREACH**: general, worded as advice, no source and no companion citation. New version: "Damping (Section 8) removes the singularity, and clipping gives a factor in [0, 1]; the constraint b >= 0 guarantees neither. Which fit has the smaller error is not known in general." |
| 1035-1052 | when the price is zero; 2.8 % example | - | Theorem 6.2; recomputed | yes |
| 1067-1069 | fitted BLUP reads every covariance; extra error can be larger; neither ordering holds in general | S73 | Finding 45: exact weight errors in Lean; first-order price evaluated in random directions, both signs occur (no data drawn) | yes |
| 1069-1070 | in fitted examples the plug-in BLUP can lose to the plug-in blend | S72, S177 | simulation, worded "can" | yes (counterexample). Would add the size and the worlds: S72 rerun on today's fits, worse in 3 of 56, by at most 0.5 points |
| 1070-1071 | the price is a gain on offer, not guaranteed by fitting | same | follows from the counterexample | yes |
| 1113-1120 | three-term BLUP reading | - | Proposition 6.5, Lean | yes |
| 1171-1173 | no exposure measure balances; balance is the wrong target for the best blend | - | Theorem 7.2 | yes |
| 1242-1249, 1279-1283 | shift loses 0.012; "matters little here"; bounds 0.012, 0.065, 0.095 | S177 (check only) | exact, recomputed | yes, "here" |
| 1325-1330 | unbiased estimators | - | Theorem 8.1, Lean | yes |
| 1368-1369 | the estimate of tau^2 is "often negative" | S94, S137 | no source in the text, but an exact calculation exists: balanced normal data, P(F < 1 - z): J = 3, T = 5: 57, 53, 38, 18 % at z = 0.1, 0.2, 0.5, 0.8 | keeps it in substance; would give the exact share with its condition (few cohorts, small z) |
| 1369-1370 | entrywise table need not be PSD, K may not be invertible | S2, S180 | possibility only; example l. 1384 | yes |
| 1370-1371 | "the standard repair" truncates and damps | - | description; no error claim | yes (a source for "standard" would help) |
| 1384-1388 | -1 table stays indefinite above 1/2; example with b = e_1; report c | - | algebra, recomputed | yes |
| 1388-1390 | near a singular K "that calls for stronger damping, not a different summary" | S1, S2 | proof of Prop. 8.2: smallest eigenvalue at least (1 - theta) min N_jj, so more damping bounds the weights | yes if read as stability (borderline); no theorem says the *error* falls. Would add "to bound the weights" |
| 1391-1392 | cost of fitting depends on fourth moments; see companion | - | Findings 37-40 (proved first order) | yes |
| 1396-1447 | the three-cohort example: table, clipping 1.8 %, weights, 1.74 / 1.45 / 1.03, bound 3.77 | S177 (check only) | exact; every number recomputed, all agree | yes, example of the theorems |
| 1448-1449, 1467 | "with strong correlation and unequal covariances it is far larger"; "large for strongly correlated cohorts with unequal covariances" | - | exact examples only, and two of the article's own go the other way: cohort 3 in Section 9 has 1 %, cohorts 2 and 3 in Example 5.6 (correlation 0.75, covariances 3 and 12) 1.8 % | not a simulation, TOO WIDE: "can be large" (as l. 170 says) |
| 1458-1461, 1468-1471 | compute z from K, report c; best correction and shift | - | Theorems 4.2, 5.5, 7.2, 7.4, 7.7 | yes |
| 1472-1473 | estimate unbiasedly; before inverting repair, truncate, damp | - | Theorem 8.1, Proposition 8.2: this makes K invertible | yes, as a condition for inverting; no accuracy is claimed |
| 1475 | with estimated parameters the error is larger than the formulas state | S177: BS ratio 0.88 for E2 cohort 1 | for the best rule: true on average for normal data and an unbiased invariant fit (Finding 126); not for every rule | mostly. The BS formula with true parameters can be beaten by fitted BS (S177). Would say "larger than the best rule's, for normal data" |
| 1497-1500 | simulations reproduce the predicted values; example numbers recomputed | S177; S94 | report of checks done: 144 comparisons, largest deviation 2.0 SE | yes: simulation as a check, not as support |


## Handbook (2026-12-25, a second pass)

The places listed above and the other study citations in `handbook/handbook.tex`, one author, no separate review. Advice with only simulation behind it was cut to what is proved, or to what the package does (said to be a choice); sizes that stay are
labelled as examples from simulated or computed designs; real-data numbers name the portfolio. Rankings newly moved to `studies/ENGINE.md`: one step of MINQUE (S167), the within credibility per cohort (S163). Also changed, without a study number: the recipe's
"best linear predictor does better when `ρ̂ ≳ 0.6`" and the note on valid factor tables. `res:heldout`'s use line needed no change (proved). One correction: the handbook said ANOVA and REML cross terms differ by up to 3×; S165 compared ANOVA with MINQUE forms.
Left as they were: the appendix entries already marked "simulation" or "numerical", and the computed sizes that stand beside a proved result.
