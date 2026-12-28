# The next main research goal: candidates, bar, and what survived

**Where I am** (2026-12-28, night run): stage 2 done, the bar below is fixed. Next: stage 3, prior art for every candidate.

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
