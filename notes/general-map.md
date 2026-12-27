# Map: which study conclusions hold for every world (2026-12-23)

Every study in [`studies/LOG.md`](../studies/LOG.md) whose *General:* line was open, partly, a candidate or missing, read against the Lean files. Five
readers made the map and compared its statements with Lean; those marked by name only were not opened. Results found in the
same night are Findings 144–154 and the Lean part of 141. The *General:* lines in the log are the record per study; this note is the overview.

First count, 175 rows (a row is one study or a few with one conclusion): 8 settled already, 14 proved by hand only, 29 with a candidate statement, 90 partly (a general core, and a ranking or
size that stays numerical), 34 about one data set or a design.

## 1. Statements, ranked by studies closed and by how common the assumption is
"Closes" = the part of the conclusion that can hold for every world. The sizes and rankings in these studies stay numerical.

| Statement | Finding | Closes | Helps with | Assumption in real data |
|---|---|---|---|---|
| An extra covariance parameter that is truly zero never pays, against the best fit without it | 148 | S32 (first order) | S5, S6, S10, S16, S54, S65 | zero fourth cumulants: no, claims are skewed; first order |
| The regret of a choice by an estimated score | 153 | – | S24, S46, S47, S49, S64, S74, S76, S77, S103 | general part: always; `√V/2`: only if the score uses other data |
| Average or choose | 147 | – | S50, S57, S72, S84, S101 | always, but its condition must be checked |
| BLUP on a wrong table against any rule | 152 | – | S30, S36, S50, S52, S72, S74 | common; the bounds must hold for all contrasts |
| The best damping of the table is not that of the rates | 149 | S12 | S1, S3, S7 | counterexample |
| The stated error is too small on average | 144 | S18 | S20, S22, S25 | common; moments not truncated |
| A column pays iff `γ² > Var γ̂` | 146 | S62, S197 (trend) | S59, S196, S199 | common: any volumes, any correlation, known moments |
| Share of the gain lost by a wrong `k` or covariance | 141 | S219 | S210, S220, S224 | common; `k̂` not from the same data |
| A shrunken noise variance is safe iff the factor of the change is bounded (2026-12-24) | 155 | S229 (what is safe) | S80, S92, S227, S228 | common; known mean and `τ²`; against every law and pool, not on average over portfolios |
| A factor for the portfolio with a stated largest loss (2026-12-24) | 157, 162 | – | S47, S49, S76 | always per data set; on average a number of cohorts' noise set by the kurtosis (162), so useful with many cohorts |
| The stated error with a cut `τ̂²` or a refitted average (2026-12-24) | 158 | – | S18, S22 | common, each alone |
| Credibility with its own fitted `k̂` against own experience: no guarantee for Bühlmann–Straub's and one-step MINQUE's, one for Fay–Herriot's (2026-12-24) | 164 | – | S100 | common: any volumes and claims law, independent cohorts; a cap, never a gain |
| Choosing one `k` against the best `k` for the portfolio: order `√J` cohorts' noise is unavoidable under normal noise and the unbiased score reaches it; for all claims laws together no rule on the own means guards better than own experience (2026-12-24) | 167, 168 | – | S100 | one noise variance per unit of volume, independent cohorts; a cap and a floor, never a gain; as a number only for hundreds of cohorts |
| The same with own noise variances: the score with own estimates (2026-12-24) | 175 | – | S100 | any noise variances, skewed claims, few years: common; no year effect, equal year volumes: not common; a cap, never a gain |
| A guard from separate years, better than own experience for every claims law (2026-12-24) | 176 | – | – | skewed claims, two or more years: common; given tariff and known variance of the mean: not common; a cap, never a gain |
| The same without knowing the variance: from three years on, never with two (2026-12-24) | 183 | – | – | three or more years, unknown noise: common; given tariff, plain mean of the years: not common; a weak cap |
| A common year shock leaves the price of choosing `k` unchanged when the average is fitted (2026-12-24) | 177 | – | – | an added shock and proportional year volumes: not common; shocks that multiply: common, and there it fails without the added constant of 181 |
| The price of choosing `k` for any claims law with a variance, no fourth moment (2026-12-24) | 178 | – | – | skewed claims, unequal volumes within a fixed factor: common; equal year volumes, no year effect: not common; a cap, from 36 to 380 cohorts |
| A multiplying year shock: price with the total kept, and a test that survives it (2026-12-24) | 181 | – | – | inflation or weather alike for all cohorts: common; one shock for the whole history: not common; a cap |
| Own noise estimates after a year effect: the cap of 178 with 24 for 6 (2026-12-24) | 182 | – | – | a year effect, own variances, skewness: common; equal year volumes and an added shock: not common; a cap |
| When the mean error has one valley in `k`: volumes within a factor four (2026-12-24) | 169 | – | – | rare: real volumes spread more; then search the whole curve |
| A gain the data can show: a lower limit for credibility's mean gain over own experience with a stated error; and what no data can show (2026-12-24) | 173, 174 | – | S100 | any skewness, unequal volumes: common; one noise variance per unit of volume and no year shock: not common; `k` fixed beforehand; about 100 cohorts for a cautious `k` |
| A gain shown for the `k` fitted on the same data; and what no test on the own means can show (2026-12-24) | 179, 180 | – | S100 | any skewness: common; one noise variance per unit of volume: not common; about 1000 cohorts at equal volumes, 10,000 at volumes 1 to 5 |
| Limits that protect any fit: a budget for the total, `c` standard errors per cohort (2026-12-24) | 170, 171 | – | S233 | common: any claims law and correlation; noise estimates right on average; caps, never a gain |
| The error of Fay–Herriot credibility given the levels, and a stated one on average 0 to 4 too large (2026-12-24) | 165 | – | S18, S22, S25 | normal noise, known `σ²`; portfolio total, not one cohort |
| Any number of crossed factors on wrong variances: no safe range, cap 1/8 when understated by at most a factor two, noise right (2026-12-24) | 166 | – | S213 | common for the cap; the 1/8 needs many factors and cells |
| Weight error between two multiples of the mismatch (2026-12-24) | 156 | – | S50, S72 | always, seldom decisive |
| No fixed shrinkage of noise variances is safe | 150 | S229 (one direction) | S57, S92, S227, S228 | existence of a bad portfolio, not a typical one |
| The offset loop underprices for `p > 1` (each entity in one class) | 151 | S214 (H3) | – | common: gamma or Tweedie tariff with company levels |
| Totals in a two-way table against the tariff; false for three factors (2026-12-24) | 159 | S213 (totals) | – | common; moments not from the same data |
| The refitted tariff loop at fixed `κ`: at most one fixed point, convergence (2026-12-24) | 160 | – | S214 | common: `1 ≤ p < 2`, any full-rank tariff; published loops re-estimate `κ` |
| When shrinking noise variances pays, pool and weight from the same data (2026-12-24) | 163 | S231, S229, S92 | S232 (the fit: small gain) | (a), (b) any noise law; the error estimate only normal noise, and noisy |
| Volume-weighted total against an average from the same data, several levels; no margin for one cohort (2026-12-24) | 161 | S213 (last open rows) | – | the common case; working variances given, not fitted on the same data |
| Fay–Herriot's `τ̂²` rises with estimated variances | 145 | S100 | – | variances from other data; can reverse for skewed claims |
| The best rule relies less on noisier data | 154 | – | S44 | for a memory: weights volume × `λ^age`, same level process; not S44's own weights |

## 2. Settled earlier; the log had not caught up
S68 (`PreTest.lt_gapRisk_of_tie`), S152 (`Core.blup_add_rankTwo_one`), S158 (`Core.totalPrice_le_sum_blupPrice`), S159 (`Core.integral_sq_blend_given_level_ratio`), S172
(`Model.tauHatBS_unbiased_corr`), S174 (`Fin.sq_mean_div_sampleVar_le`), S179 (`Core.blup_cells_eq_cohortAgg_mulVec_iff`), S186–S188 (Finding 121), S190 (Finding 122), S194
(`PooledPattern.blup_pooledPattern`), S210–S212 (Findings 133, 135), S144 (Finding 143, another session).

## 3. The log said more than was proved (corrected there)
- S44 cited a result that does not say it; Finding 154 is the general part, and it does not cover S44's own weights. S73, S75, S88, S89 said "proved" for a conclusion of which only the formula is.
- S14: "undervalues correlation" cannot be a bias of the score, which is unbiased for the fits on the shortened history.
- S2 left out a condition: the estimated correlations must form a valid table.
- S134 and Finding 81: "the best `k` is 0 or 1" is a pattern of its worlds; the formula gives an interior value.
- S133: clipping is safe for a fixed or independent `Ẑ` only. S138, S139: an upper bound was cited as an equality. S91: "in every world" had no proof.

## 4. Not settled, and why
*Worth another try* (statement clear, assumption common):
- **The refitted tariff loop** (S214): settled at fixed `κ` (Finding 160); open is `κ` or a level re-estimated in each round.
- **Many-cohort limits** (S202, S203, S206; Finding 129) and **the same-data `k`** (S222; Finding 142): proofs by hand exist (the limit problem of one normal number, with 0.8399 and `h_c < c/2`, is in Lean: `SwitchNormal`); in Lean the rest needs limit theorems and the distribution of quadratic forms in
  normal data. Large.
- **Estimated coefficients against a fixed rule** (S120, S138): for each realized set of coefficients the loss is the exact quadratic form of `Core.predMse_eq_blup_add`, so for coefficients from other data its mean decides; what is missing is
  a usable estimate of that mean, not the identity.
- **How much spread of the variances makes shrinking them wrong** (S229, S231): no answer in the spread alone (Finding 163: `τ²` and the volumes enter); settled for the variances themselves, with pool and weight from the same data. Open: the rates under skewed claims, and how many cohorts the unbiased estimate needs.

*Clear but narrow:* exact balanced normal price `(J − 1)/(J − 3)` (S54–S56, Finding 127, by hand); excess of a data-chosen cut under normal levels (S156, Finding 100); an estimated unstructured table
(S207, Finding 131, Wishart); an instance of S102 (Finding 58) and of S166 (no fit first under heavy tails) with exact numbers; the forecast of an AR(1) year effect is the last one times `φ^h` (S128); two market paths that
reverse the order of any two rules (S139); clipping a `ẑ` from the same data can hurt (S29, S83, S95); the zero cross term of a year shock for non-normal shocks (S146).

*Doubtful as a theorem:* the sign of the level bias when noise variances are estimated (S175; proved only for weights ordered against the levels in every draw); fitted matrix levels against the diagonal
with nonzero correlations (S65; no sign away from zero); low-rank layers (S153, S154).

## 5. Only about one data set or one design
S8, S11, S19, S20, S23, S24, S33–S37, S41, S42, S45, S48, S51, S57, S58, S79, S91, S123–S125, S142, S148, S177, S181–S184, S192, S199, S216, S217, S220, S221, S223, S225–S228. No statement is expected for their ranking; a
few have a general core listed in section 1.

## 6. How the results were checked
Each of 141 and 144–153 was read by an agent that had not written it (satisfiable hypotheses, trivial cases, words against the Lean statement, duplicates, small numerical checks). No Lean statement was found false. Several
*descriptions* claimed too much and were corrected: 144 (truncation, refitted average), 145 (skewed claims), 147 (closeness is not enough), 148 (best fit, not any fit), 149 (a second world added), 150 (rewritten for random estimates), 152,
153. A last reader compared all entries, log lines and this note with the Lean statements. It found that 154, as first written, claimed too much for S44 (plain weights with growing volumes behave the other way), and about
fifteen missing conditions; all are corrected. Uniqueness in Finding 151 (f) was added after that and had its own reader.
Findings 155–158 (2026-12-24) had two such readers: no Lean statement was false; corrected were "one number per fit" (156), "other years" as independent moments (158), "a few cohorts' noise" and "none for a single cohort" (157), and the reach of the claim about the default (155).
Findings 161–163 (2026-12-24) had one such reader each: no Lean statement was false; corrected were "whatever the pattern" (161: a level the model invents does hurt), "a fixed number, any law" and the size of the price actually seen (162), a missing `f ≥ 0` in the blueprint (162), and the points listed in the commit of 163.
Findings 164–166 (2026-12-24) had one such reader each, and 164 a counterexample hunter: no Lean statement was false; corrected were a bound claimed as special to Fay–Herriot that holds for every fitted `k̂` (164 (d), now proved so), the conditions `s > 0` and `E s ≤ σ²` (164), "from six cohorts" and "useful from 20 cohorts" (165), and "a factor two" without its direction (166).
Findings 167–171 (2026-12-24) had five counterexample hunters before and four such readers after: no Lean statement was false; corrected were "what no method can avoid" (168: only methods that choose one `k`, and only rules that see one mean per cohort), a search for `k` said to be safe below four (169: the score can have two valleys there), figures from data without noise given as means (170), and an answer on reading the limit off the data that was too rosy (171). Finding 172 (one reader): "needs volume ratios of 100" was false, and the laws behind a figure were not named.

Findings 173–177 (2026-12-24) had five counterexample hunters before and four such readers after: no Lean statement was false. Corrected were a margin and the line on year shocks (173), "never" for a law shared by a cohort's years (174), the number of cohorts for rare claims (175), what the guard costs cohorts away from the tariff (176), and that no usual own noise estimate is free of a year shock (177).
Findings 178–183 (2026-12-24) had five hunters before and four fresh readers after: no Lean statement was false. Corrected were a title without its condition on the volumes (178), first sentences that promised too much (179), a floor taken from another formula (180), a missing "is positive" and an average over the shock left unsaid (181), the usual estimate called harmless in small portfolios (182), and a wrong reason for the two-year case (183).
The numerical checks were small and are not studies: they are evidence only where a Finding says "simulated by the reviewer", and their scripts are not saved in the repo.
