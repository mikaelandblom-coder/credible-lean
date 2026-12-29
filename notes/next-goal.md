# The next main research goal: candidates, bar, and what survived

**Where I am** (2026-12-29, night run finished): **no candidate survives as a main goal.** By the rule as written, candidate 5 (can a bigger claim lower the premium?) was the one to take on; its statement is true and proved by hand, but it changes nothing an actuary would do (§4).
Candidate 7 (how many years) is the best lead: its constant is known (Johnston et al. 1999, read 2026-12-29), and the two closest papers, read the same day, ask the sharper question too (§10). What is left is a constant; **parked by the owner 2026-12-29**, and candidate 5 dropped. Short useful answers in §5, unread papers in §7. Sections 1 and 2 are as committed before any search (a36b937).

Asked for by the owner: find the next main goal and take the best candidate as far as it honestly goes in one night. "None survives" is a full result.
The owner decides whether it becomes the main goal; nothing here is decided.

**What was known when this was written.** No search and no derivation on paper yet. While listing the candidates I had rough guesses in my head for 4, 5, 7, 9, 10 and 12 (marked *guess*); they are unchecked and may be wrong.
A word search of `FINDINGS.md` and `notes/` showed nothing on 5, 6, 8, 9, 10, 11 and 12, so these are outside the repo's threads.

## 1. Candidates

Each in words an actuary would use. *Against:* what would count against it, besides the general rules in §2.

1. **Few groups, everything estimated** (seed; thread 2g (d), 2n). With 5 to 20 groups, a few years of skewed claims, and every variance estimated from the same data: is a credibility rate better than charging everybody the average, or charging own experience? From how many groups and years?
   *Against:* the answer depends on the unknown spread between groups in a way the data cannot show (as for the correlation, Finding 203), or it repeats Findings 127–132, 173, 185.
2. **Groups chosen from the same data** (seed; roadmap §3). We merge groups that look alike and then fit the rates on the same claims. How much accuracy does that cost, and how much too confident do we become?
   *Against:* already priced in Findings 43 and 99–101; the rest is known as inference after clustering.
3. **Own experience against a market rate whose error is not known** (seed; `xol-blend.md`). We have our own claims and a market or exposure rate, but no record of how wrong that market rate usually is. How much weight should own experience get, and how much can we lose by guessing wrong?
   *Against:* it is the textbook formula with a worst-case bound in place of a variance, or known as minimax or robust Bayes.
4. **Excess-of-loss layers priced one by one** (seed). Each layer gets its own weight between own claims and the exposure curve. Can that give an impossible tower (a higher layer dearer than the one below it, or a price that changes when the same cover is cut into other layers), and which weights avoid it?
   *Against:* only a consistency remark; practitioners already use one weight, or Clark (2011) has it. *Guess:* falling weights go wrong just when own claims are better than the curve.
5. **Can a bigger claim lower the premium?** (outside) All variances are estimated from the same claims, so one large claim also makes the data look noisier and lowers the weight on own experience. When does a group's own rate fall because its claims went up, by how much, and which ways of fitting never do that?
   *Against:* it needs claims so large that nobody meets them, it disappears with ordinary caps on large claims, or it is known from robust credibility or from the outlier behaviour of the t and F tests. *Guess:* one huge value drives the between/within ratio to a constant.
6. **What one large claim does to everybody else** (outside). The same claim moves the average and the weight for all other groups. How much can one claim in one group move another group's rate, and what limits it?
   *Against:* known as influence functions of robust credibility (Künsch, Gisler and Reinhard); a capped claim solves it.
7. **How many years to use** (outside; near Findings 125, 154, 187). Practice takes a plain average of the last 3, 5 or 10 years. If risks drift in a way we do not know, how much worse can the best plain average be than the best weighting of all years?
   *Against:* known in forecasting (moving average against exponential smoothing), or the constant holds only for equal volumes. *Guess:* a fixed percentage, small.
8. **The rate we start from has already seen the claims** (outside). Each year we blend a five-year average with the current rate, but the current rate was itself built from four of those five years. What weight do the years really get, how far is that from the best, and what should the weight be?
   *Against:* solving for the weights is an exercise, and the best rule is ordinary recursive credibility.
9. **Customers choose** (outside). A rate that is wrong but right on average still loses money, because we win more of what we priced too low. How much margin does a given rate error need, whatever the claims law and whatever the customers know?
   *Against:* a textbook inequality for a mean and a variance (Scarf, Cantelli) with new words; or the auction literature has it. *Guess:* the error's standard deviation times a function of the win rate.
10. **Noise from single claims instead of yearly totals** (outside). With three to five years the noise variance is usually read from the spread of the yearly totals. The single claims also tell it (sum of squared claims). When is that better, and what does it do to the rates?
    *Against:* it needs Poisson counts, and a small year effect makes it too low; known in insurance statistics. *Guess:* always more precise by the same term for every claim-size law, if counts are Poisson.
11. **Credibility from the claims we had or the claims we expected** (outside). Many tables read the weight from the *actual* number of claims. Unlucky groups then get more weight on their bad luck. How much too high does the portfolio come out, and is it ever better?
    *Against:* the mechanism is known in meta-analysis (weights correlated with the estimates; row N8), so a short step.
12. **One client or two** (outside). If a client is split into two smaller ones, each gets less credibility. How much can a client with bad experience gain by splitting, and can a fitted rate be built so that it does not matter how the data are cut?
    *Against:* with a fixed `k` it is a one-line formula. *Guess:* the largest effect is `3 − 2√2`, 17 % of the group's deviation.

## 2. The bar

**Score, 1 to 5 each, written before any search:** U = use in practice (does an actuary meet the question, and would the answer change what they do), A = how common the assumptions are in typical data (unequal volumes, 3 to 10 years, few or many cohorts, skewed claims, variances estimated from the same data),
G = generality (a statement for every portfolio in a named class), N = chance that it is new, P = chance of a proof by hand. Sum out of 25.

| # | U | A | G | N | P | Sum | Why, in short |
|---|---|---|---|---|---|---|---|
| 1 Few groups | 5 | 4 | 2 | 2 | 2 | 15 | the question everybody has; much mined here already, and the border hangs on an unknown |
| 2 Chosen groups | 4 | 4 | 3 | 2 | 2 | 15 | large recent literature on inference after selection |
| 3 Market rate, unknown error | 5 | 4 | 4 | 2 | 4 | 19 | old decision-theory question |
| 4 Layers | 4 | 4 | 4 | 3 | 4 | 19 | every treaty actuary; may be only a remark |
| 5 Bigger claim, lower premium | 4 | 5 | 5 | 3 | 4 | 21 | no assumption on the law at all if it is about the formula itself |
| 6 One claim, everybody else | 4 | 5 | 4 | 2 | 3 | 18 | robust credibility is near |
| 7 How many years | 5 | 3 | 4 | 2 | 3 | 17 | forecasting is near |
| 8 Overlapping years | 4 | 4 | 3 | 3 | 4 | 18 | common in practice, seldom written about as far as I know |
| 9 Customers choose | 4 | 4 | 4 | 2 | 4 | 18 | the tool is a textbook inequality |
| 10 Noise from single claims | 4 | 3 | 4 | 3 | 5 | 19 | Poisson counts needed |
| 11 Actual or expected claims | 4 | 4 | 3 | 2 | 4 | 17 | short step from meta-analysis |
| 12 One client or two | 3 | 4 | 4 | 3 | 4 | 18 | simple with fixed `k`; harder and less clear when `k` is fitted |

**How the choice is made.**
1. All twelve go through steps 1 and 2 of the gate (said without our words; searched in our log and in at least three fields).
2. Then **only N is scored again**, by this scale: 5 = three fields searched, nothing near; 4 = the tools are in print, the question is not; 3 = the question is in print, the answer for our setting is not; 2 = a short step from a named source; 1 = known.
   Any other score is changed only for a factual mistake, and the change is marked *post hoc*.
3. **Dropped** if N ≤ 2, if U ≤ 2 or A ≤ 2. The best three by sum go to step 3 of the gate (closest paper read in full), then N is scored once more.
4. **Chosen:** the highest sum, if it is at least 18 with N ≥ 3. A second one is taken along if it is within one point. A tie goes to the higher U. If none reaches 18 with N ≥ 3, the run stops there and says so.

**What would count against the chosen candidate afterwards** (any of these is reported as the result, not worked around):
- the statement needs a condition that typical data do not meet, or that an actuary cannot check;
- it speaks only at sizes nobody has (claims thousands of times the average, thousands of cohorts);
- a counterexample inside the named class that cannot be removed by an honest, checkable condition;
- the literature found on the way makes it known or a short step;
- it changes nothing an actuary would do.
Two rounds of mathematics and attack without a usable statement: stop.

*The scores are one chat's judgment, made in one sitting, and by the one who also proposed the candidates.* Anything added later is marked post hoc.

*Everything below was written after the search.* **Corrected 2026-12-29:** the first version (92a8355) said that all twelve were known or a short step. A reviewer (agent `sceptic`) showed that this does not follow from §2 for candidates 1, 5 and 7, and found errors in §5. The corrections are marked where they stand.

## 3. Prior art and the scores after it

Six subagents searched, two candidates each, told to find what kills them; at least three vocabularies per candidate. Three more read the closest papers in full for 2, 3 and 4, told to test the first reading in both directions. Sources, how each was read, and what each has and lacks: `studies/literature.md` §10fa.

| # | N before → after | Sum | Why it falls, with the source | *Against* line of §1 |
|---|---|---|---|---|
| 1 Few groups | 2 → 3 | 16 | Below 18 also with 3. Chen, Lahiri & Rao (2025), eq. (6), is for many groups and known noise variances; Findings 127–129, 164/186 and 174 answer much of the rest. *Corrected: first called a short step from eq. (6); for few groups it is not* | met in the main |
| 2 Chosen groups | 2 → 3 → 2 | 16 → 15 | 3 after the search, 2 after the full reading: the search cost is excess degrees of freedom (Hofmeyr 2020, eq. (6); used in Finding 101); overconfidence measured by Akgün & Okui (2026) for large panels | met in the main |
| 3 Market rate | 2 → 2 | 19 | Range known: Bühlmann (1976, seen through Dykstra 1990), Eldar & Merhav (2004), Giacomini et al. (2026) Thm 4.1. No range: a cap of 2.25 times the own error in Oberst et al. (2023), Thm 2. The part that is not short, a gain with unknown noise variance, is our own Findings 183, 188, 190 | met |
| 4 Layers | 3 → 2 | 18 | Question in Jewell (1974, pp. 259–260), who could not prove that his blend falls; the answer is a few lines (§5) and the repair is a standard projection | met in the main |
| **5 Bigger claim, lower premium** | 3 → 3, **closest unread** | **21** | **Not dropped, chosen: §4.** The algebra is short, but no source that I have read makes it so. Grimmett & Ridenhour (1996, abstract only) may. *Corrected: first scored 2; the reviewer thinks 3 or 4* | met, by S265 |
| 6 One claim, everybody else | 2 → 2 | 18 | Künsch (1992) and Gisler & Reinhard (1993) say it in their introductions; the size is one line | met |
| 7 How many years | 2 → 3, **closest unread** | 18 | Reaches the bar, but not within one point of 5, so not taken along; lead L1 in §6. Known: the constant `2/√3` for a random walk (divide the two constants in Figueroa-López & Li 2016) and the question on data (Mahler 1990). Not found: a bound over unknown drifts, few years, unequal volumes. *Corrected: first scored 2* | met for the simple constant |
| 8 Overlapping years | 3 → 2 | 17 | Question posed by Boor (2015); answer by unrolling as Feldblum (1998) and Mahler's (1990) quadratic error | met |
| 9 Customers choose | 2 → 1 | 17 | The bound is Mallows & Richter (1969), eq. (1.2), as quoted by Giannakopoulos et al. (2022) | met |
| 10 Noise from single claims | 3 → 2 | 18 | Textbook variance of a sample variance minus `κ₄/T` (Bohm & Zech 2013 for the claims side) | met |
| 11 Actual or expected claims | 2 → 1 | 16 | Venter (1986) has question and sign; the size is a short step | met |
| 12 One client or two | 3 → 2 | 17 | Rules proof against splitting: Ju, Miyagawa & Sakai (2007, abstract), Schlegel & Mamageishvili (2026); with fixed `k` one line. Both sources are weak: an abstract, and a theorem within its own class of rules | met |

**How firm this is.**
- **A post hoc reading decides 3, 4, 6, 8, 10 and 12.** They fit two lines of the scale: the question is in print without our answer (3), and the answer is a short step from a named source (2). I took the lower line, because the task says to drop a short step; §2 did not say so beforehand. With 3 they would have 18 to 20. None would pass 5, but 3 (20) would then be within one point and be taken along; its hard part is already our Findings 183, 188 and 190.
- "Short step" is one chat's judgment, reviewed once by one agent, which objected to it for 1, 5 and 7 (corrected above) and partly for 12, and raised nothing against the others.
- Full readings for 3 and 4 were done although both were already dropped, as a check of the dropping. They did not raise either.

## 4. Outcome by the rule: candidate 5, one round

**Chosen:** 5, with 21. Its closest paper is unread, so what follows is exploration by the gate: no Lean, no claim that it is new.

**What was asked.** All variances come from the same claims. When does a group's own rate fall because its claims went up?

**Proved by hand** (checked on random tables, S265 part H; no Lean). Notation: `J` groups, `n` years, `p` the group's share of all volume, `a` the year's share of the group's volume, `D` the group's mean minus the volume-weighted average, `z` its credibility.
1. *Only the noise variance can do it.* If the noise variance is not computed from the claim that grows (it comes from elsewhere, from the other groups, or from claims capped below it), the own rate never falls, for any volumes. The rate is `average + zD`. The average grows by `ap` per unit, `D` by `a(1 − p)`, and `τ̂²` by an amount proportional to `D`, so `z` moves in the direction of `D` and `z'D ≥ 0`; where `τ̂²` is cut at zero the rate is the average. So the slope is at least `ap`.
   *Condition:* the group is blended with the volume-weighted average. With the credibility-weighted one small falls are possible (6 of 40,000 random tables, scratch).
2. *Exactly when, equal volumes.* Let `u` be the group's deviation `D` in standard errors of its mean and `v` the year's deviation from the group's own mean in standard deviations of one year. The rate falls with a little more claims **iff** `2(1 − z)·[√n·uv/(J(n − 1)) − (1 − z)u²/(J − 1)] > z + (1 − z)/J`.
3. *A simple check that follows* (maximize over `u`): it cannot happen unless `|v| > (n − 1)·J·√(2(z + (1 − z)/J)/(n(J − 1)))`. With 30 groups, 5 years and `z = 0.5` that year must lie 10 standard deviations out; with `z = 0.1`, 5; with 10 groups, 3 years and `z = 0.1`, 2.4.
4. *One huge year:* with equal volumes `z` goes to 0. With unequal volumes it can stay above 0 (the limit is in the script). *Corrected: §3 first said that it always goes to 0.*

**Attack: does it matter?** (S265, protocol committed first.) In 54 worlds with skewed claims, 10 to 100 groups, 3 to 10 years and unequal volumes, taking away a group's largest claim raised its rate by 5 % or more in at most 0.2 % of portfolios; the border set beforehand was 5 %. With any single claim taken away (post hoc): at most 0.4 % of portfolios; a rise of any size, however small, in up to 9 % of portfolios.

**Verdict:** true, and proved, but it meets §2's "it changes nothing an actuary would do" and "it speaks only at sizes nobody has". Reported as the result, as §2 says. No second round, since no condition would make it matter more. What is worth keeping is one sentence: *a rate that falls when claims rise is a sign that credibility is very low or one year is extreme, and a noise variance from capped claims or from the other groups avoids it.*

No Finding is logged and nothing here is claimed as new.

**Guesses in §1 that were wrong or too strong.**
- 7, "a fixed percentage, small": true for a random walk and equal volumes only. With other drifts or unequal volumes it is larger, and with cyclical drifts ratios of 70 to 1,000 turned up (subagent, computed).
- 12, "the largest effect is 17 % of the deviation": only for two equal parts with the same experience. Putting the bad experience in one small part gains nearly the whole adjustment, or more if the rest is better than the tariff.

The guesses for 4 (falling weights go wrong when own claims are far below the curve), 5 (the ratio goes to a constant), 9 and 10 were right.

**In all:** ten subagents (six searching, three reading, one reviewing); S264 (seven parts, no protocol), S265 (protocol, plus one post hoc run); scratch runs by the subagents and by me that are not saved. No claims data were used. The repairs after the review and §4 have not been reviewed again.

## 5. What is left of use: short answers to everyday questions

None is new; each is a short step from the source in §3. *By hand* = the argument is given here and was checked by me. *Computed* = S264 unless said otherwise. *Subagent* = reported to me and not rechecked.

1. **Towers.** With market curve `m` given, layer `k` priced as `z_k e_k + (1 − z_k) m_k` falls with height for every falling own curve `e ≥ 0` **iff** both `z_k` and `(1 − z_k) m_k` fall with `k`. *By hand:* if both fall, so does each term; conversely take `e = 0`, then `e` flat and very large. Total price the same however the cover is cut, for all `e` and `m`: only with the same `z` in every layer (compare two layers with the two merged). A tower that rises somewhere can be repaired by projecting on falling curves, weighted by layer width: closer to the true tower in width-weighted squared error, and same total. A single layer can get worse (*subagent*).
2. **Merging groups that look alike.** The true error around the chosen groups' own means is at most `n/K` times the stated one (`n` groups merged into `K`, errors weighted by volume, "stated" as if the groups had been given in advance; any volumes, law and merging rule, **if** the noise variance per unit of volume is known and the same for all and noise is uncorrelated between groups; *the condition was missing at first*). *By hand:* it is the squared length of a projection of the noise, so at most that of the noise itself. *Computed,* equal levels, normal noise: 20 into 5, 3.9 times; 20 into 2, 7.1; 50 into 5, 9.5.
3. **A five-year average blended with the current rate,** each year, `z = 0.3`: the newest year gets 6 % of the weight, the fifth newest 17 %. *By hand and computed.* The newest year counts least of the five.
4. **Weight from actual instead of expected claims,** `N/(N + K)`: the total comes out too high, by about `z(1 − z)/n` if all levels are equal and about `1/(n + K)` if they vary as `K` says (`n` expected claims per group). *By hand to first order; computed exactly* for (`n`, `K`) = (20, 20), (20, 100), (100, 100): 0.25 to 2.5 %. *Corrected: this was given as a range for all `n` and `K` from 20 to 100.*
5. **Noise variance from single claims** (`Σ claim²` per year) instead of the spread of `T` yearly totals: with Poisson counts and equal years its variance is smaller by exactly `2σ⁴/(T − 1)`, for every claim size law with a fourth moment. *By hand.* A year effect makes it too low. It does not remove the under-pricing of Finding 35: both estimates have the same covariance with the mean, `κ₃/T`.
6. **Splitting a client** into `n` equal parts with the same experience gains at most `(√n − 1)/(√n + 1)` of the group's *deviation* from the tariff, 17 % for two (at volume `√n·k`). As a share of the *adjustment* it is `k(n − 1)/(V + nk)`: for two parts 33 % at volume `V = k`, up to 50 % for small ones. *By hand* (fixed `k`). *Corrected: this said "of the adjustment" for the first formula.*
7. **Winning what we price too low.** With a rate right on average, the expected shortfall on the clients won is at most `RMSE·√((1 − a)/a)`, `a` the share won. *By hand, from Mallows & Richter.*

## 6. Leads and the next step (post hoc, none has passed the gate)

- **L1, how many years, blended** (candidate 7). Stated as a problem below.
- **L2.** Accuracy of one single layer after a tower has been made to fall, three or more correlated layers.
- **L3.** Least worst regret against a market rate that is off by at most `±B`, noise variance unknown, kurtosis bounded. Near Findings 174, 188, 190, 205.
- **L4.** The best single `z` that makes splitting and cutting irrelevant, and what it costs against `z` by size.
- **L5, conjecture.** Normal noise, known variance, `n` groups merged by least squares: total loss at least `σ²` times the expected number of groups. A subagent proved two groups and found no counterexample for three to six; false without normality.

**The next step as a problem (L1).** A group's level moves around the tariff: `θ_t = tariff + L_t`, with `L` stationary, mean zero and correlation a mixture of `ρ^h`, `0 ≤ ρ ≤ 1`. Yearly rates `X_t = θ_t + noise`, noise variance `σ²/w_t`, volumes within a factor `c`. Compare the best rule of the kind actuaries use, `z × (volume-weighted average of the last n years) + (1 − z) × tariff`, with the best linear rule on all `T` years, in mean squared error for next year's level.
*Is the ratio bounded by a number that depends on `c` only, and what is it?* Guess: for one `ρ` and equal volumes at most `2/√3`, 15 %. Largest found: 1.13 there at 10 years; 1.24 with up to three `ρ`; 1.18 with one `ρ` and `c = 3` (S264, random search, so lower bounds). The reviewer's search went to 1.25, 1.20, and 1.38 with both; one `ρ` with equal volumes stayed under `2/√3` up to 60 years.
*First* the gate: Johnston et al. (1999, *Some properties*) and Foster & Nelson (1996) in full. *Compare with* a mix of a short and a long average (§8). *Against it:* the bound is for the best `n` and `z`, which need the drift, and 3 to 10 years hardly show a drift; so it may say "a plain average can be good enough" without telling which.

## 7. Still unread, most wanted first

1. ~~Grimmett & Ridenhour (1996)~~: read 2026-12-29, §8.
2. ~~Johnston, Boylan, Meadows & Shale (1999)~~: read 2026-12-29, §9. Boylan & Johnston (2003) and Sundt (1988): read 2026-12-29, §10.
3. Foster & Nelson (1996), *Continuous Record Asymptotics for Rolling Sample Variance Estimators*, Econometrica 64, also NBER Technical Working Paper 163 (nber.org refuses automated downloads: ask the owner): L1.
4. Bühlmann (1976), *Minimax credibility*, Scand. Actuar. J., doi 10.1080/03461238.1976.10405603: root of candidate 3.
5. Rosenlund (2010), *Dispersion Estimates for Poisson and Tweedie Models*, ASTIN Bulletin 40, doi 10.2143/AST.40.1.2049229: candidate 10.

Open but on hosts this environment refuses: Pitselis (2024, mdpi.com), Atkins (2024, forum.casact.org), Ju, Miyagawa & Sakai (kuwpaper.ku.edu), Forkman & Piepho (2013, pub.epsilon.slu.se), the GIRO report *Winner's Curse* (2009, actuaries.org.uk).

## 8. After reading three PDFs (2026-12-29, post hoc)

The owner attached three; sources in `studies/literature.md` §10fa. One is the paper asked for, two are other papers by the same authors.

**Candidate 5 is now closed on the literature side too.** Grimmett & Ridenhour have the mechanism (one extreme value makes the F statistic smaller) and the limit: with equal volumes `z = 1 − 1/F`, and their Theorem 2 gives `F → 1`. So §4, point 4, is known for equal volumes, and points 1 to 3 are a few lines of algebra from their formula for `F` (my judgment; they do not discuss a rate).
By the scale of §2 that is N = 2, so 5 would be dropped, and 7 would be the one the rule picks (18, N = 3). Nothing changes in the verdict of §4: true, and too small to matter.

**Candidate 7 stays open; its closest paper is still unread.** What the sister paper adds, for a level that follows a random walk, equal volumes, long history:
- *Known:* a mix of a short and a long average is 9 to 14 % better than the best single one, and an equal mix needs no knowledge of the drift within a reasonable range.
- *Computed* (scratch, their formulas against the best linear rule, error for the level now): best single average 1.19, 1.18, 1.17, 1.16 times the best rule at best lengths 3, 5, 10, 40; best mix of two 1.06, 1.06, 1.05, 1.05.
- *What it means for L1:* the argument against L1 was that 3 to 10 years do not show the drift, so the best length is unknown. A mix may answer that. Sharper question, not searched: *how much worse than the best rule can one fixed mix of a short and a long average, blended with the tariff, be over all drifts in the class and volumes within a factor `c`?*

## 9. How many years: the right paper read, the sharper question searched (2026-12-29, post hoc)

**Known.** Johnston et al. (1999, *Some properties*) prove what §1 guessed: for a level that follows a random walk, equal volumes and an endless history, the best plain average is `2/√3` times the best rule in the limit (15 %), 19 % at a best length of 3. For next year's *outcome* the difference is at most 5 %: for long averages the yearly noise hides it.
**Search** (sources in `studies/literature.md` §10fa): the question "one fixed weighting, drift unknown" is asked in print, for mixes of two averages (Boylan & Johnston 2003) and for geometric weights in credibility (Sundt 1988). Both unread, so gate step 3 is open: no proof, no novelty claim.

**Is the sharper question of §8 well posed? Only partly.** *Computed* (scratch, exploration): 10 equal years, next year's level, correlation `ρ^h` with `ρ` from 0.02 to 1, blended with the tariff, error divided by that of the best linear rule.
- *With a fixed `z`* the ratio has no bound: `z = 0.5` gives 40 when one year's noise variance is 1,000 times the variance of the levels. So `z` must follow the data, and only the *weights by year* can be fixed.
- *With the best `z` for the given weights*, worst case over `ρ`:

| Weights by year, fixed | noise/level 0.001 to 1,000 | noise/level 1 to 19 (*post hoc*) |
|---|---|---|
| last 3 | 3.33 | 2.75 |
| last 5 | 2.09 | 1.83 |
| all 10 | 3.55 | 1.36 |
| equal mix of last 3 and all 10 | 2.15 | 1.50 |
| geometric 0.7 / 0.8 / 0.9 per year | 1.87 / 2.24 / 2.84 | 1.73 / 1.33 / 1.22 |
| best found: 30 % last 3 + 70 % all 10 | – | 1.19 |
| best found: geometric 0.86 | – | 1.18 |

- The wide range has its worst cases at its edge (almost no noise), so those numbers grow with the range. The second range is one-year credibility 5 to 50 %; it was chosen after the first was seen.
- *Against §8:* a mix of two averages has no advantage here over plain geometric weights, and the equal mix is worse than simply using all ten years.
- *Not covered:* unequal volumes, several `ρ` at once, `z` estimated.

**What is left of the lead.** If one year's credibility is between 5 and 50 %, weights that fall by about 14 % a year may never be more than about 20 % from the best rule, without knowing the drift. That is a number from a grid, not a statement for every portfolio. *As a problem:* find the smallest worst ratio over all drifts in the class of L1, as a function of the range of one-year credibility, the number of years and `c`. *First* read the two papers.

## 10. How many years: the two closest papers read (2026-12-29, post hoc)

Sources in `studies/literature.md` §10fa. The gate's step 3 is now done for candidate 7.

| Part of L1 | In print? |
|---|---|
| Best plain average against the best rule, random walk | Known, with the constant `2/√3` (Johnston et al. 1999) |
| Mix of two averages, best lengths and weights | Known (Boylan & Johnston 2003) |
| Drift guessed wrong | Tabulated for a random walk (Boylan & Johnston); for `ρ^h` with a tariff, one numerical example (Sundt 1988) |
| "Older years count a fixed share less" as a practical rule in insurance | Known (Sundt 1988, after Gerber & Jones) |
| **Worst case over all drifts, as a bound; several `ρ`; unequal volumes** | **Not found** in what was read |

**Score.** N stays 3 (the question is in print, the bound is not), so by §2 the candidate still stands at 18. But two lines of §2 count against it: it changes little an actuary would do, since the rule is Sundt's and works in his example; and the worst case speaks at drifts and noise levels that the data cannot show.
*Computed* (scratch; 10 equal years, one-year credibility 5 to 50 %, all `ρ`): Sundt's one-parameter rule, where `c` also sets the tariff's weight, is at worst 85 % above the best rule even with the best `c` (0.90). The 18 % of §9 needs the tariff's weight to be right as well, so it is the credibility factor, not the pattern of the years, that carries the risk; and the price of an estimated factor is our parked thread (roadmap 2m to 2p).

**Parked (owner, 2026-12-29).** What is left is a sharp constant for a known rule. *Keep for practice, credited to Sundt (1988):* if levels may drift, let older years count a fixed share less (10 to 15 % a year on our grid) instead of choosing a number of years, and set the credibility factor separately.
**Return when** the constant is needed, or real data with 10 or more years per cohort can show whether the falling weights help.
