# The next main research goal: candidates, bar, and what survived

**Where I am** (2026-12-29, night run): stages 3 and 4 done. **None of the twelve passes the bar, so the run stopped before the mathematics (§3–4).** What is left of use is in §5, the leads and the next step in §6, unread papers in §7. Sections 1 and 2 are as they were committed before any search (a36b937).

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

*Everything below was written after the search.*

## 3. Prior art and the scores after it

Six subagents searched, two candidates each, told to find what kills them; at least three vocabularies per candidate. Three more read the closest papers in full for 2, 3 and 4, told to test the first reading in both directions. Sources, how each was read, and what each has and lacks: `studies/literature.md` §10fa.

| # | N before → after | Sum | Why it falls, with the source | *Against* line of §1 |
|---|---|---|---|---|
| 1 Few groups | 2 → 2 | 15 | Short step from Chen, Lahiri & Rao (2025), eq. (6): subtract the average's error. Findings 127–129, 164/186 and 174 hold the rest | met |
| 2 Chosen groups | 2 → 3 → 2 | 16 → 15 | 3 after the search, 2 after the full reading: the search cost is excess degrees of freedom (Hofmeyr 2020, eq. (6); used in Finding 101); overconfidence measured by Akgün & Okui (2026) for large panels | met in the main |
| 3 Market rate | 2 → 2 | 19 | Range known: Bühlmann (1976, seen through Dykstra 1990), Eldar & Merhav (2004), Giacomini et al. (2026) Thm 4.1. No range: a cap of 2.25 times the own error in Oberst et al. (2023), Thm 2. The part that is not short, a gain with unknown noise variance, is our own Findings 183, 188, 190 | met |
| 4 Layers | 3 → 2 | 18 | Question in Jewell (1974, pp. 259–260), who could not prove that his blend falls; the answer is a few lines (§5) and the repair is a standard projection | met in the main |
| 5 Bigger claim, lower premium | 3 → 2 | 20 | A few lines of analysis-of-variance algebra: one huge value drives between over within to 1, so `z` to 0. **Closest paper unread** (Grimmett & Ridenhour 1996, abstract only) | met: see below |
| 6 One claim, everybody else | 2 → 2 | 18 | Künsch (1992) and Gisler & Reinhard (1993) say it in their introductions; the size is one line | met |
| 7 How many years | 2 → 2 | 17 | Constant `2/√3` for a random walk: divide the two constants in Figueroa-López & Li (2016); the question on data: Mahler (1990) | met: only for equal volumes |
| 8 Overlapping years | 3 → 2 | 17 | Question posed by Boor (2015); answer by unrolling as Feldblum (1998) and Mahler's (1990) quadratic error | met |
| 9 Customers choose | 2 → 1 | 17 | The bound is Mallows & Richter (1969), eq. (1.2), as quoted by Giannakopoulos et al. (2022) | met |
| 10 Noise from single claims | 3 → 2 | 18 | Textbook variance of a sample variance minus `κ₄/T` (Bohm & Zech 2013 for the claims side) | met |
| 11 Actual or expected claims | 2 → 1 | 16 | Venter (1986) has question and sign; the size is a short step | met |
| 12 One client or two | 3 → 2 | 17 | Rules proof against splitting: Ju, Miyagawa & Sakai (2007, abstract), Schlegel & Mamageishvili (2026); with fixed `k` one line | met |

**How firm this is.**
- Several candidates fit two lines of the scale at once: the question is in print without our answer (3), and the answer is a short step (2). I took the lower one every time, because the task says to drop a short step. §2 did not say this beforehand. **With N = 3 every candidate except 1 and 2 would reach 18,** so N alone decided the outcome, and it hangs on this reading.
- "Short step" is one chat's judgment; no second person has made it.
- For 5, which had the highest sum, the closest paper is unread. But its own *Against* line is met whatever that paper says (S264, exploration): with 10, 30 and 100 groups the year in question is 6, 10 and 21 times the average when the rate turns, and in simulated portfolios as drawn some claim lowers its own group's rate in at most about 11 % without a cap on large claims and 2.5 % with one.
- Full readings for 3 and 4 were done although both were already dropped, as a check of the dropping. They did not raise either.

## 4. Outcome by the rule

Candidate 2 alone went to step 3 with N = 3, and came back with 2; at 3 it would still have had 16, below 18. **No candidate reaches 18 with N ≥ 3. Stages 5 and 6 (mathematics and attack on a chosen candidate) were not run.** No Finding is logged and nothing here is claimed as new.

**Guesses in §1 that were wrong or too strong.**
- 7, "a fixed percentage, small": true for a random walk and equal volumes only. With other drifts or unequal volumes it is larger, and with cyclical drifts ratios of 70 to 1,000 turned up (subagent, computed).
- 12, "the largest effect is 17 %": only for two equal parts with the same experience. Putting the bad experience in one small part gains nearly the whole adjustment.

The guesses for 4 (falling weights go wrong when own claims are far below the curve), 5 (the ratio goes to a constant), 9 and 10 were right.

**In all:** nine subagents (six searching, three reading); one simulation script (S264, seven parts, no protocol); scratch runs by the subagents and by me that are not saved. No claims data were used.

## 5. What is left of use: short answers to everyday questions

None is new; each is a short step from the source in §3. *By hand* = the argument is given here and was checked by me. *Computed* = S264 unless said otherwise. *Subagent* = reported to me and not rechecked.

1. **Towers.** With market curve `m` given, layer `k` priced as `z_k e_k + (1 − z_k) m_k` falls with height for every falling own curve `e ≥ 0` **iff** both `z_k` and `(1 − z_k) m_k` fall with `k`. *By hand:* if both fall, so does each term; conversely take `e = 0`, then `e` flat and very large. Total price the same however the cover is cut, for all `e` and `m`: only with the same `z` in every layer (compare two layers with the two merged). A tower that rises somewhere can be repaired by projecting on falling curves, weighted by layer width: closer to the true tower in width-weighted squared error, and same total. A single layer can get worse (*subagent*).
2. **Merging groups that look alike.** The true error around the chosen groups' own means is at most `n/K` times the stated one (`n` groups merged into `K`, errors weighted by volume, "stated" as if the groups had been given in advance; any volumes, law and merging rule). *By hand:* it is the squared length of a projection of the noise, so at most that of the noise itself. *Computed,* equal levels, normal noise: 20 into 5, 3.9 times; 20 into 2, 7.1; 50 into 5, 9.5.
3. **A five-year average blended with the current rate,** each year, `z = 0.3`: the newest year gets 6 % of the weight, the fifth newest 17 %. *By hand and computed.* The newest year counts least of the five.
4. **Weight from actual instead of expected claims,** `N/(N + K)`: the total comes out too high, by about `z(1 − z)/n` if all levels are equal and about `1/(n + K)` if they vary as `K` says (`n` expected claims per group). *By hand to first order; computed exactly:* 0.25 to 2.5 % for `n` and `K` from 20 to 100.
5. **Noise variance from single claims** (`Σ claim²` per year) instead of the spread of `T` yearly totals: with Poisson counts and equal years its variance is smaller by exactly `2σ⁴/(T − 1)`, for every claim size law with a fourth moment. *By hand.* A year effect makes it too low. It does not remove the under-pricing of Finding 35: both estimates have the same covariance with the mean, `κ₃/T`.
6. **Splitting a client** into `n` equal parts with the same experience gains at most `(√n − 1)/(√n + 1)` of the adjustment, 17 % for two. *By hand* (fixed `k`; the maximum is at volume `√n·k`).
7. **Winning what we price too low.** With a rate right on average, the expected shortfall on the clients won is at most `RMSE·√((1 − a)/a)`, `a` the share won. *By hand, from Mallows & Richter.*

## 6. Leads and the next step (post hoc, none has passed the gate)

- **L1, how many years, blended.** Stated as a problem below.
- **L2.** Accuracy of one single layer after a tower has been made to fall, three or more correlated layers.
- **L3.** Least worst regret against a market rate that is off by at most `±B`, noise variance unknown, kurtosis bounded. Near Findings 174, 188, 190, 205.
- **L4.** The best single `z` that makes splitting and cutting irrelevant, and what it costs against `z` by size.
- **L5, conjecture.** Normal noise, known variance, `n` groups merged by least squares: total loss at least `σ²` times the expected number of groups. A subagent proved two groups and found no counterexample for three to six; false without normality.

**The next step as a problem (L1).** A group's level moves around the tariff: `θ_t = tariff + L_t`, with `L` stationary, mean zero and correlation a mixture of `ρ^h`, `0 ≤ ρ ≤ 1`. Yearly rates `X_t = θ_t + noise`, noise variance `σ²/w_t`, volumes within a factor `c`. Compare the best rule of the kind actuaries use, `z × (volume-weighted average of the last n years) + (1 − z) × tariff`, with the best linear rule on all `T` years, in mean squared error for next year's level.
*Is the ratio bounded by a number that depends on `c` only, and what is it?* Guess: for one `ρ` and equal volumes at most `2/√3`, 15 %. Largest found: 1.13 there at 10 years; 1.24 with up to three `ρ`; 1.18 with one `ρ` and `c = 3` (S264, random search, so lower bounds).
*First* the gate: Johnston et al. (1999) and Foster & Nelson (1996) in full. *Against it:* the bound is for the best `n` and `z`, which need the drift, and 3 to 10 years hardly show a drift; so it may say "a plain average can be good enough" without telling which.

## 7. Still unread, most wanted first

1. Grimmett & Ridenhour (1996), *The Effect of a Variable Data Point on Hypothesis Tests for Means*, Am. Stat., doi 10.1080/00031305.1996.10474362: closest to candidate 5.
2. Johnston, Boylan, Meadows & Shale (1999), J. Oper. Res. Soc. 50, doi 10.1057/palgrave.jors.2600823: closest to candidate 7 and L1.
3. Foster & Nelson (1996), *Continuous Record Asymptotics for Rolling Sample Variance Estimators*, Econometrica 64: L1.
4. Bühlmann (1976), *Minimax credibility*, Scand. Actuar. J., doi 10.1080/03461238.1976.10405603: root of candidate 3.
5. Rosenlund (2010), *Dispersion Estimates for Poisson and Tweedie Models*, ASTIN Bulletin 40, doi 10.2143/AST.40.1.2049229: candidate 10.

Open but on hosts this environment refuses: Pitselis (2024, mdpi.com), Atkins (2024, forum.casact.org), Ju, Miyagawa & Sakai (kuwpaper.ku.edu), Forkman & Piepho (2013, pub.epsilon.slu.se), the GIRO report *Winner's Curse* (2009, actuaries.org.uk).
