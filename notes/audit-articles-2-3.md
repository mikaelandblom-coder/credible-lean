# Audit of articles 2 and 3 before posting

**Started 2026-12-26.** Question (owner): what is wrong in `paper/journal/a2/article.tex` and `paper/journal/a3/article.tex` (both at commit 3577923)?
"Nothing found" is a full result. This part, down to "Results", was committed before any checking. One thing came first: the chat that runs the
audit read both articles, their concordances and the list of Findings once, to make this list.

## What is checked

**Q1. Numbered results: true as stated, and does the proof hold at every step?**

| Id | Item | How |
|---|---|---|
| A1 | a2 Theorem 4.1, one threshold (with Appendix A, steps 0–5, other estimators, estimated scale) | re-derived from the statement alone, before the printed proof is read; new code; then the printed proof step by step |
| A2 | a2 Theorem 5.1 (a)–(c), Table 1 | same |
| A3 | a2 Theorem 6.1, exact price | same |
| A4 | a2 Theorem 6.2, against the average; own mean; Tables 3, 4 | same |
| A5 | a2 Theorem 6.3, any volumes; own-mean version; which estimators it covers | same |
| A6 | a2 §4 remarks: estimated table, damping, Remark 4.2 (skewed claims) | proof read, new code |
| A7 | a2 Theorems 3.1, 3.2, Remark 3.3, Proposition 3.4 | proof read step by step, new code |
| A8 | a2 Theorem 7.1, Corollary 7.2, Theorem 7.3, §7 text, Appendix B | same |
| B1 | a3 Lemmas 2.1–2.3, Theorem 3.1, Corollary 3.2, Remark 3.3, §4 | same |
| B2 | a3 Proposition 5.1, 5.2, Corollary 5.3, Remark 5.4, pattern price and tilt | same |

**Q2. Lean:** A9 (a2) and B3 (a3): every declaration in the two concordances exists, and its statement is read next to the article's sentence. No build.

**Q3. Claims and numbers:** A10, B4: abstract, introduction, examples, tables and conclusion against the results they rest on. A11, B5: every printed
number against its script's saved output, a sample recomputed with new code.

**Q4. Findings 164–198** (F1: 164–181, F2: 182–198): each one against both articles: contradicts, weakens, strengthens, or nothing.

**Q5. Novelty and citations** (N1: a2, N2: a3): each "new", "not found", "known" and each description of a cited work against `studies/novelty.md`, against
`studies/literature.md` (what was read, and how fully), and, where an open copy exists, the source; bibliographic data; published versions of drafts.

## What counts as an error
A sentence, formula, number, table entry or reference that is false, or says more than its support: a statement with a counterexample; a proof step that does not
follow; a condition used but not stated; a Lean statement narrower than the sentence that cites it; a summary stronger than its result; a number that its
script or a recomputation does not give at the printed precision; a novelty or citation claim beyond what was read. Not errors: style, length, a result one could add, a
limitation the article already states where the claim is made.

## Severity
- **S1** a numbered result is false as stated, or its proof fails and is not repaired in a few lines; or the headline advice does not follow.
- **S2** a claim or condition that would mislead a reader about what is shown (abstract, summaries, novelty, a missing condition, a wrong Lean link), or a wrong number that changes a conclusion.
- **S3** a repairable gap in a proof, a wrong number that changes no conclusion, an unclear statement with a false reading.
- **S4** typo, broken reference, stale citation, formatting.

## Procedure
1. Checkers get one item each, with a working copy of the article outside the repo and the evidence in the repo. They read and compute only. A1–A5 get the bare statements first.
2. Each reported problem goes to a fresh agent that tries to refute it, told only the claim and where the evidence is. Small ones may share an agent. Verdicts: **stands**, **refuted**, **undecided**; all stay in this note.
3. The chat that runs the audit compares each surviving problem with the article in the repo, and settles disagreements by its own check, marked as such.
4. A sealed description, fixed before checking, with sha256 `bcc3e581a6ecab10068c8fba8e49a1ee99bdcec07f6f93c5fe18a68b60af70a8`, is printed at the end of this note.
5. Edits to the articles: typos, broken references, stale citations only. Changes to claims, theorems and proofs are listed with exact wording for the owner.

At most 40 agents. No Lean builds, no `.lean` edits.

## Results
*(done 2026-12-26; "refuter" = the fresh agent that tried to break the report; article texts as of commit 3577923)*

**In short.** Every numbered result in both articles is true as stated. One printed proof has a gap (article 2, Theorem 6.1, `J ≤ 3`), closed by one sentence. No Finding 164–198 contradicts a numbered result.
What is wrong is in the text around the results: seven problems of severity S2, five in article 2 and two in article 3. **Neither article should be posted before these seven are settled.** No S1.

### Per item

| Id | Verdict | Evidence | Not checked |
|---|---|---|---|
| A1 | Theorem 4.1 **true, proof holds** | derived blind; 8 families of covariance matrices, up to 250+ cohorts; exact quadrature for `J = 2` | |
| A2 | Theorem 5.1 **true, proof holds** | derived blind; 141,393 points for (c); Table 1 recomputed | Katz's and Hjort's own proofs |
| A3 | Theorem 6.1 **true; printed proof has a gap for `J ≤ 3`** (2.17) | derived blind; quadrature and simulation | |
| A4 | Theorem 6.2 **true, proof holds**; Tables 3, 4 right | derived blind; new code | |
| A5 | Theorem 6.3 **true, proof holds** | derived blind; 154 cases from raw data (`J` 2 to 40, volumes to 1:1000, four estimators), 2,800 comparisons with the spread chance gives; the refuter's own simulation agrees too | skewed data (the theorem is for normal); volumes not proportional over time with correlation (outside its conditions) |
| A6 | Remark 4.2 and the damping sentences: **two false statements** (2.3, 2.4); the rest holds | new code, Lean read | the remark's 18-moment proof only read |
| A7 | Theorems 3.1, 3.2, Remark 3.3, Proposition 3.4 **hold** | proof read step by step, new code | |
| A8 | Theorem 7.1, Corollary 7.2, Theorem 7.3 **hold**; Table 5 reproduced | proof read, new code | |
| A9 | all 35 Lean names exist, no `sorry` or axiom; the Lean behind the damping sentences says less than the text (2.3) | text search, statements read | no build |
| A10 | summaries say more than the results in places (2.2, 2.6–2.9) | read against the results | |
| A11 | numbers right except 2.10 and small ones | saved outputs, a sample recomputed | |
| B1 | Lemmas 2.1–2.3, Theorem 3.1, Corollary 3.2 **hold**; one sentence of Remark 3.3 needs a condition (3.5) | over 3,600 exact cases | |
| B2 | Propositions 5.1, 5.2, Corollary 5.3, Remark 5.4 **hold** | 400 + 200 random instances | |
| B3 | no Lean statement contradicts the article; some hand steps are not in the concordance (3.14) | statements read | no build |
| B4 | the headline rule's own price under a year effect is left out (3.1) | the article's saved output | |
| B5 | numbers right except double rounding and wording (3.7) | saved outputs, a sample recomputed | raw CAS source |
| F1, F2 | see "Findings 164–198" | each Finding against both articles | |
| N1 | a2: descriptions of cited works right; **the number 0.84 is in print** (2.1; found by the refuter, not by N1) | open copies | works listed under 2.1 |
| N2 | a3: **the advice is in print** (3.2) | open copies | Witting (1987), Isotalo and Puntanen (2006) in full |

## Problems and proposed changes

**Applied 2026-12-26, after the owner agreed to all of it** ("I agree with all your suggestions"); the refuted points were left out. The numbers that needed a script are saved as S246 and S247 and agreed with the audit's. (*Correction, same day:* two more agreed changes were missed, see 5.1 at the end; and 3.1's own text was partly wrong, see 4.1 and 4.2.) Kept as printed: "by about $5\%$ and $40\%$" (S222 supports 5 %, the 7 % is from unsaved code) and Theorem 4.1's "any closed interval".
As written before that: nothing below is applied, except where it says "Fixed". Each entry: severity; what the refuter said; the text to change.

### Article 2, severity S2

**2.1 The number 0.84 is not new.** *Stands; the audit chat read the pages itself.* Hjort (1994, J. Am. Statist. Assoc. 89, 665–675; open copy arXiv 2603.26862), eq. (3.3), has the article's `ρ(h)` and "if a ≤ .8399 then the narrow is best and if a > .8399 then the wide is best".
He also has the error of the rule that tests first, and calls 0.8399 "a good choice" of cut-off, which is close to the 20 % test our article finds nearly a tie. Böhnstedt et al. (2019) use the number for a random-effect variance.
Not found there: that it decides for every cohort, volume and correlation when a level is predicted, Theorem 5.1 (c), the regrets.
- *Abstract*, for "the threshold and the comparison of rules are, as far as we know, new":
  `the number $0.84$ is known from the choice between two nested models (Hjort 1994). That it decides between fitted rate and average for every cohort, volume and correlation, and that no cut-off dominates always fitting, we have not found in print.`
- *"What is known"*, for "a theorem: the threshold, that it is the same for all volumes, correlations and cohorts, and the comparison of the two rules":
  `a theorem: that one threshold holds for the fitted rate, the same for all volumes, correlations and cohorts, and that no cut-off dominates always fitting`
- *Same place*, after "nor with testing first.":
  `Hjort (1994) does, for the choice between a model and a wider one with one more, nonnegative parameter: in the limit the narrow model is better up to $0.8399$ standard errors, the number of Theorem~\ref{thm:limit}, and he gives the error of the rule that tests first and suggests that number as its cut-off. B\"ohnstedt et al.\ (2019) use the same number for a random-effect variance. Neither treats prediction of the levels.`
- *References:* the two works. *Unread, so undecided whether they have part of Theorem 5.1:* Han (1978), Yancey, Judge and Bohrer (1989), Inada (1984), Droge (2005), Claeskens and Hjort (2008).

**2.2 "Always fit" depends on how a loss is measured, and the summaries do not say so.** *Stands.* For balanced portfolios with five periods and hardly any difference between cohorts, always fitting has 69, 79 and 96 % larger error than the average (6, 10, 30 cohorts); the 5 % test has 30, 34 and 41 %.
By largest *relative* loss the test wins; in units of the noise variance always fitting wins; with the total variance held fixed the order depends on `J`. The abstract gives only the test's loss (27 %).
- *Abstract*, after "is better only for true factors below $0.22$": `, by up to $23\%$; if the cohorts do not differ at all, always fitting has an error about $69\%$ larger than the average, and the $5\%$ test about $30\%$ larger`
- *Conclusion 1*, add: `This weighs losses in units of the noise variance. Measured by the largest \emph{relative} loss against the better of always fitting and the average, the order is the reverse in balanced portfolios of six, ten and thirty cohorts with five periods: $69$, $79$ and $96\%$ for always fitting, at $z$ near zero, against $30$, $34$ and $41\%$ for the $5\%$ test.`
- The new numbers need a saved script first (`studies/runs/test-first.py` starts at `z = 0.01`).

**2.3 The damping guarantee (Section 4) is false as worded.** *Stands; recomputed by the audit chat.* The Lean theorems compare the fit with the average *it uses itself*. The article's average has the true weights. Two independent cohorts, noise variances 1 and 4, `τ² = 0.05`, `θ = ½`, a table with correlation one: summed error 2.034 for the fit, 1.668 for the average.
It also fails for ordinary tables: ten equal independent cohorts, five periods, sample correlations, `z = 0.05`: 13 % worse on average, and worse in every table drawn. Two conditions are missing too: the table has the known variances on its diagonal, and is independent of the levels as well as the means.
- Replace from "Damping, that is," to "gives it.":
  `Damping, that is, multiplying the estimated covariances between cohorts by a factor $\theta < 1$, gives a guarantee under stronger assumptions, and only against the average that the fit itself uses, with weights from the damped table with $\tau^2$ added, not against $f(0)$: for independent cohorts with known $\tau^2 > 0$ and noise variances, a positive semidefinite $\hat\Sigma$ that has these variances on its diagonal and is independent of the cohort means and the levels together, and $0 \le \theta \le \frac12$, the mean squared error summed over the cohorts is never above that of this average. This average pays for the estimated weights too, so the fit can still lose to $f(0)$ when $\tau^2$ is small. The reason is a condition that holds for every $\Sigma$ and every law: with known $\tau^2 > 0$ and a table independent of the cohort means and the levels together, the fitted rate is no worse than its own average, in the same sum, if no contrast $c^\top\hmu$, $\sum_jc_j = 0$, such as the difference between two cohorts, has more than twice the variance that the table used in the fit, with $\tau^2$ added, gives it.`
- *Open question 3*, last sentence: `Section~\ref{sec:many} has only a sufficient condition, against the fit's own average, for the case where they are known.`

**2.4 The example in Remark 4.2 is not the one computed.** *Stands.* As printed, every other cohort carries `−√(12/J) ζ₀`; then `r → 0` and the limit is 1, so it shows nothing. S203 records that this first version "showed nothing". The numbers belong to the second one, where only the skewed half carries it. Also 0.42 and 1.28 are values at 100 000 cohorts; the limits are 0.43 and 1.30. The remark's conclusion stands.
- Replace from "For an example, let the noise" to "$1.10$ with $100\,000$.":
  `For an example, let the noise of cohort $0$ be $\zeta_0$, that of half of the $J$ other cohorts $\zeta_i - \sqrt{12/J}\,\zeta_0$ with $\zeta_i$ from a gamma law with skewness $2.8$, and that of the rest $\zeta_i$, with $\zeta_0$, these last $\zeta_i$ and the levels normal. Then $\kappa \to 0$, $r \to 0.43$, and the limit at $h = 0.84$ is $1.30$ and not $1$ (by numerical evaluation). In a simulation of this example the ratio was $0.94$ with $20\,000$ cohorts and $1.10$ with $100\,000$.`
- *S4, same remark:* `If $h$ stays in a closed and bounded interval in $(0, \infty)$ and $s\|P\|$, ... tend to zero, the summed`

**2.5 Section 7.4: the classical fit "estimates τ² − c̄" lacks a condition.** *Stands.* True with one `σ²` under (M2), or equal constant volumes. Otherwise, as under (S), there is a further bias: volumes 1 and 10, `σ = (3, 1)`, `ρ = 0.3`, five periods, `τ² = 0.1`: 0.403, not 0.043. Article 1 states the condition (Remark 4.10).
- Replace "it estimates $\tau^2-\bar c$, … With this expected value in place of the estimate,":
  `under (M2) with one $\sigma^2$, or with equal and constant volumes, it estimates $\tau^2 - \bar c$, not $\tau^2$, where $\bar c$ is the volume-weighted average noise covariance between cohort means (article~1, Remark~4.10). With other volumes and noise levels that differ per unit of volume, as under (S), a further bias of either sign is added. With $\tau^2 - \bar c$ in place of the estimate, and the true noise variances of the means,`

### Article 2, severity S3

**2.6 Scope of Theorem 4.1 in the summaries.** *Stands.* "None dominates … any correlation" is wider than the theorem: 100 equal cohorts with one pair at noise correlation 0.97 have different borders (0.30 and 0.64 standard errors). And "known up to one scale" needs enough degrees of freedom: with 4, a small cohort's border is 3.8.
- *Abstract:* `when there are many cohorts and no cohort, and no combination of cohorts, dominates the estimate:` · `for any volumes and any correlation that leave no combination dominant, if the noise covariances are known, or known up to one scale that is estimated independently of the cohort means with enough degrees of freedom (at least in proportion to the number of cohorts)`
- *Contribution 1:* `or known up to one independently estimated scale with degrees of freedom at least in proportion to the number of cohorts,` · *Conclusion 2:* `For normal data, many cohorts of which no combination dominates the estimate, and noise covariances known up to a scale it is when`

**2.7 "Condition (6.2) is Theorem 4.1 for few cohorts."** *Stands.* Its limit is 1 (untruncated fit), not 0.84.
- `Condition \eqref{eq:worth} has the form of Theorem~\ref{thm:limit}, for the untruncated fit: at $\tau^2 = 0$ the standard deviation of $\hat\tau^2$ is $v'\sqrt{2c/(J-1)}$, so the border is $\sqrt{(J-1)/(J-3)}$ such standard deviations, which tends to $1$; truncation lowers the limit to $0.84$.`

**2.8 The introduction drops "many cohorts"; "nearly equal" means a small factor.** *Stands in part.*
- *Introduction:* `For normal data, and either many cohorts with noise covariances that are known up to a scale or a balanced portfolio, the answer to the second is, in short, no:`
- *Conclusion 1:* `and it helps only if the differences between the cohorts are small against the noise in their means (a true factor below $0.22$ with six cohorts and five periods)`
- *Section 6:* `Near $z = 0$, where the differences between the cohorts are small against the noise in their means,` · `believes that the differences are that small`
- *Abstract, "a fixed small amount":* `There always fitting never costs more than the average by more than a fixed amount, half of its own largest price, and a strict test can cost several times that amount.`

**2.9 "A shock that hits all cohorts alike cancels" and Conclusion 3.** *First stands, second in part. Findings 182 and 184 say the same.* It cancels only if the cohorts weight the periods alike. Noise shared by some cohorts only does count (50 pairs with a strong shock each: the border moves from below 0.84 to about 1.05–1.1 standard errors computed from the unshared noise).
- *Section 4:* `A shock that hits all cohorts alike cancels if all cohorts weight the periods alike ($a_{jt} = a_t$): it then adds a multiple of $\one\one^\top$ to $\Sigma$, which does not change $P$. With unequal histories, or volume weights that shift against each other, it does not cancel in full and must be kept in $\Sigma$.`
- *Conclusion 3:* `\emph{With correlated cohorts, put the noise covariances into the fit.} Noise that adds the same covariance to all cohort means, and the same amount to their variances, does not count; noise shared by some cohorts only, or unequally, does. For equal volumes and equal correlation this is Theorem~\ref{thm:worth}: only the noise they do not share counts.`

**2.10 "Up to 23 % smaller" is the edge of the grid.** *Stands.* `the $5\%$ test has an error up to $23\%$ smaller with six cohorts, $25\%$ with ten and $28\%$ with thirty.`

**2.11 Conclusion 1 on tests does not say "five periods".** *Stands in part.* With two periods and six cohorts: 14 % (20 % test) and 67 % (5 % test).
- `With five periods a test at $20\%$ changes little, and a test at $5\%$ can make the error more than a quarter larger in a small balanced portfolio; with two periods and six cohorts the two can make it up to $14\%$ and $67\%$ larger.` (needs a saved script)

**2.12 Cut-offs and test levels.** *Stands.* `In the limit of many cohorts a one-sided test of $\tau^2 = 0$ at the level $5\%$ is $c = 1.645$, and at $20\%$ it is $c = 0.842$. (With few cohorts $\hat h$ is far from normal: it never exceeds $\sqrt{(J-1)/2}$, so with six cohorts it cannot pass $1.645$; Section~\ref{sec:few} uses the $F$ test.)`

**2.13 Open question 1 counts simulations that did not run at the stated `h`.** *Stands for three of the nine skewed cells; the conclusion holds in the others, also in new code.* With gamma levels `h` stays below 1 (portfolio of 30) and 1.73 (100).
- `In simulations of independent cohorts with known noise variances and gamma claims, switching to the average at $\hat h = 0.84$ was not better than always fitting at $h = 0.5$ with $30$ cohorts, at $h = 0.5$ and $1$ with $100$, and at $h = 0.5$, $1$ and $2$ with $300$. (With gamma levels the standard error of $\hat\tau^2$ grows with $\tau^2$, so $h$ is bounded: below $1$ in the portfolio of $30$ and below $1.73$ in that of $100$.)`
- *Appendix C:* `and $h = 0$, $0.5$, $1$ and $2$; with gamma claims $h$ stays below $1$ for $J = 30$ and below $1.73$ for $J = 100$, so there only $h \le 0.5$ and $h \le 1$ are used.`

**2.14 Conclusion 2 understates what is open for skewed claims.** *Stands.* `With skewed claims we have shown $0.84$ only for the squared distances to the best rule, summed over many cohorts, and not for the errors; for a single one of many correlated cohorts even the distance can have another border (Remark~\ref{rem:skewed}).`

**2.15 Open question 4 is already answered "not always".** *Stands in part (Findings 164, 168 suggest it).* 30 equal cohorts, `z = 0.2`, noise ±10 standard deviations with total probability 1/100: 17 times the normal price; one-sided noise gives the same. With `σ²` estimated the refuter found no such case.
- Title: `When is a price computed for normal data a safe figure for skewed claims?` then `Not always. With known noise variances rare large claims can raise it many times: for $30$ equal independent cohorts with factor $0.2$, normal levels, and a noise of the cohort mean that is $\pm10$ of its standard deviations with total probability $1/100$ and zero otherwise, the price summed over the cohorts was about $17$ times the normal one in a simulation, and a one-sided law gave the same.` (needs a saved script)

**2.16 "For unequal volumes and a fitted correlation we have no theorem" is too wide.** *Stands, narrowly (Finding 177).* Theorem 6.3 covers an equal common shock with one `σ²`, equal histories and volumes proportional over time.
- *Contribution 3:* `With a fitted correlation and unequal volumes the question is open, except for a common shock with volumes proportional over time.` · *Open question 2*, after "unequal volumes": `(other than a common shock with volumes proportional over time)`
- *Section 6*, before the sentence: `For unequal volumes one case is covered. Under (S) with $C = c_0\one\one^\top$, one $s_j^2 = \sigma^2$, equal histories, volumes $w_{jt} = w_jg_t$ and volume weights, $\Sigma$ is a known matrix times $\sigma^2$ plus a multiple of $\one\one^\top$, which changes neither $P$ nor $\Sigma P$. The volume-weighted sum of squares of the residuals, after each period's volume-weighted average and each cohort's mean are removed, is $\sigma^2$ times a chi-square variable with $(J-1)(T-1)$ degrees of freedom, independent of the cohort means and the levels. So \eqref{eq:unequal} holds with this $\hat\sigma^2$, whatever $c_0$ is.`

**2.17 Theorem 6.1, `J ≤ 3`: the proof uses a theorem that does not apply.** *Stands; the theorem is true.* Add after the display that says "infinite for $J \le 3$":
- `For $J \le 3$ Theorem~\ref{thm:normal} does not apply, but the price is still infinite: $A$ is square integrable and $B$ is not, so $A + B$ is not.`

**2.18 Section 7.1 names a wrong example.** *Stands.* For the example after Theorem 3.2 the sum is exactly zero.
- `The sum is also zero for the best rule on the cohort means, as in the example after Theorem~\ref{thm:normal}: $g_{lm}^\top y$ is then a contrast of the cohort means, and $A$ is uncorrelated with those. For other rules, for example the factor for independent cohorts used on correlated ones, the sum is in general itself of order $1/n$, and $2\,\mathrm E[AB_1]$ is only a part of the leading cross term.`

**2.19 Text around Theorem 6.3.** *Stands, the first in part.*
- Five of the ten cohorts lose, not only the smallest: `So in a small portfolio a fit can pay for the cohorts together and not for each: of the ten, the five smallest lose, and of the forty none does.` (needs a saved script)
- `What $\hat\sigma^2$ uses besides the squares $\eta_i^2$ must be independent of the means and the levels together, as the residual sum of squares is under the conditions in Section~\ref{sec:many}.`
- `For independent cohorts with equal volumes and one $\sigma^2$ all $z_i$ are equal, and \eqref{eq:unequal} follows from the errors in Peixoto and Harville (1986) by one subtraction; they do not state the comparison with the average.`
- The 54 comparisons are 27 prices, evaluated on the simulated data and divided by the simulated gain: `the price in \eqref{eq:unequal}, with its expectations evaluated on the same simulated data and divided by the simulated gain, agreed with the simulated price within three standard errors in all $54$ comparisons ($27$ prices, each against two simple rates)`
- Proof: `The second sum is positive because $v_j > 0$ (some $(\Sigma u_i)_j \ne 0$). Divide.`
- "a median cohort" (there is none among ten): `and $\sigma^2$ such that a cohort with the median volume (the mean of the two middle ones) would have the factor $0.2$`

**2.20 The 1.46 in Section 6 is for a plain average over cohorts.** *Stands as an omission.* Add: ` when the errors are averaged plainly over the cohorts; weighted by volume it did so already from about $0.4$ times.`

**2.21 What was read.** *Stands.* Replace "We have not read Moran's article, … excerpts only." by:
- `We have not read Moran (1971), Efron and Morris (1973) or B\"uhlmann and Straub (1970). Kackar and Harville (1981, 1984), Prasad and Rao (1990) and Marhuenda et al.\ (2016) we know from abstracts, excerpts and later accounts, and Das, Jiang and Rao (2004) in part.` *Answered by the repo: `studies/literature.md` records Moran and Efron–Morris (1973) as not read, Kackar–Harville and Prasad–Rao in abstract, and no open copy of Bühlmann–Straub (1970) found. I should have looked there before asking.*
- Contribution 4 has no sentence on earlier work: `Without normality, Chen, Lahiri and Rao (2025) give the first-order cross term for independent areas with known sampling variances and a moment estimate of $\tau^2$. Theorem~\ref{thm:general} generalizes it to any quadratic unbiased fit; the moments of quadratic forms behind it are standard, and we have not read Rao and Kleffe (1988), who may have more of it.`

### Article 2, severity S4
All stand unless marked.
- `c = 1.12` → `$c = 1.13$` (minimum at 1.1285). "The more sure one wants to be" → `Beyond that, the more sure …`. "2.49" → `$2.48$` (one label; not a wrong number).
- "by about 5% and 40%" → `by about $5$ to $7\%$ and $40\%$`. The saved run supports 5 %; a longer one gave 6.9 % (s.e. 0.2).
- Theorem 4.1, "any closed interval": *refuted as an error*, it is true also for an unbounded one; `closed and bounded` would follow directly from the text.
- "always beats" → `With the variances known, the best blend is never worse than the portfolio average, and usually better.` "Credibility always pays" → `Credibility never costs anything when the variances are known, and usually pays.`
- "reach the border sooner" (*in part*) → `and, with the same fit that removes the shared part, reach the border sooner.`
- After Theorem 6.1: `For six independent cohorts, case (I), five periods and $z = 0.2$ it is`. Section 3: `gave $2.2\%$, with two standard errors of $0.2$ points`.
- Appendix C, "Estimators": `In all simulations from period data the period weights are the volume weights $a_{jt} = w_{jt}/w_{j*}$, also under (S).`
- Formalization: `others by hand only, among them all numbered results of Sections~\ref{sec:many} to~\ref{sec:few}.`
- `Each expectation has the contrast's part in its own fit in one place:`. 0.88, 0.65, 0.17 are simulated; the formula gives 0.89, 0.67, 0.16.
- "known to be inadmissible" has no source: Sacks (1963), known to us from later accounts. Theorem 6.1: `the $J-3$ usually credited to Efron and Morris (1973)`.
- Andblom (2026a) still needs its SSRN DOI (TODO in the file).
- **Fixed:** title of Chen, Lahiri and Rao (2025) as published; Andblom (2023) was in the list and never cited.
- *Concordance* (notes to add): Theorem 3.2 (a), (b), Proposition 3.4: Lean assumes a positive definite covariance matrix of the data. Corollary 7.2: Lean is for the best linear predictor; the article's form is by hand. Theorem 7.3: that the Lean term equals `V₁` is by hand. Remark 3.3: the two names are weight identities, not the remark's sentences. §7.1 `sum_kappa4_sources` takes the cumulant table as a hypothesis. Damped table: same average on both sides, true variances on the diagonal. Header: §1 has a row. **Fixed:** repeated words in the §7.1 row.

### Article 3, severity S2

**3.1 The recommended rule does badly under the year effect the article itself fits, and this is left out.** *Stands; the audit chat read the output.* `studies/runs/article3-yearprice.out.txt` prices volume `w·p` with one noise level under the five year-effect models at 27.5, 17.6, 2.2, 18.3 and 16.5 % over the best rule (largest third 26.7, 16.1, 2.7, 16.5, 13.5 %).
The article prints only the prices of the *other* rules: dropping the latest year 5–9 %, entering as mature 0–3 %. More than half of the loss is the factor between companies, not the year weights, except in one model.
Second fault: under a year effect "as mature" means the true variances with `p = 1`, not "volume $w$ in place of $wp$" as the article defines it; by its own definition the largest third pays 2–23 %, not 0–3 % (the refuter's code).
Third: a held-out result exists (S137, same data) and is not mentioned: entering young years as mature did 1–2 % *better* than `w·p`, using mature years only 47 % worse.
**"Do not drop" survives everything tried.** That `w·p` is the best weight does not, once there is a year effect.
- *Abstract*, for "and entering the young years as mature $0$--$3\%$ instead of $17\%$.": `and the rule recommended here, volume $wp$ with one noise level, itself costs $3$--$27\%$ more than the best rule. So with a year effect the advice is not to drop the years, not that $wp$ is their best weight.`
- *"On a real triangle"*, after "instead of $4.1\%$.": `These prices are against the best rule of each year-effect model, and ``as mature'' there means that model's own variances with $p=1$. The rule $w\,p$ with one noise level costs $2$--$27\%$ over all companies ($3$--$27\%$ in the largest third), more than entering the young years as mature in this sense in all five models. On later accident years of the same data ($57$ companies, four overlapping cutoffs, one falling market) entering the young years as mature did $1$--$2\%$ better than $w\,p$, and using mature years only $47\%$ worse, so the $14.8\%$ is a price inside the model without a year effect, not a tested one.` and `ultimates-pricing.js` in the script list
- *Conclusion 1*, for "and entering the young years as mature $0$--$3\%$.": `and $w\,p$ with one noise level itself costs $3$--$27\%$ more than the best rule. Not dropping the latest year holds in all five fitted models; that $w\,p$ is the best weight does not.` (The support for the first half, dropping years from the `w·p` rule itself, is the refuter's code; save a script first.)

**3.2 The advice is in print, and two closer works are not cited.** *Stands; the audit chat read Korn's page.* Korn (2015, CAS E-Forum, p. 5) recommends for pricing: chain ladder, an incomplete year weighted by "the premium multiplied by the percentage of the year that we have already observed", not Bornhuetter–Ferguson. Happ, Maier and Merz (2014) compress each accident year of correlated portfolios to one vector. Hesselager and Witting (1988) have sufficiency for one year.
Left for the article: any dependence between the rows, an unknown mean, the prices, the formula for the double shrinkage.
- *Contribution 1*, after "(Proposition~\ref{prop:cl}).": `The advice is not new: Korn (2015) recommends it for pricing, with the premium times the observed share as the weight of an incomplete year, and advises against Bornhuetter--Ferguson ultimates there. That one accident year's reported claims can be reduced to one number, or for several correlated portfolios to one vector, without loss is also known when accident years are independent (Hesselager and Witting 1988; Happ, Maier and Merz 2014). Added here are the same statement for any covariance between the rows, so also for a cohort level that persists over the years, and the exact prices of doing otherwise.`
- *Table 1*, two rows for the second one: `Hesselager and Witting (1988); Happ, Maier and Merz (2014); Neuhaus (2019, 2026) & Credibility reserving with claims weighted by the developed share; a year's reported claims reduce to one linearly sufficient statistic, or to one vector for several correlated portfolios, with independent accident years & The reduction for any covariance of the rows, accident years included, with unknown mean, for any target that depends on the row only; the price of dropping young years or entering them as mature \\` and `Korn (2015) & The pricing advice: chain-ladder ultimates, an incomplete year weighted by premium times the observed share, not Bornhuetter--Ferguson ultimates & That this loses nothing against all the cells, under stated conditions; the exact price of a Bornhuetter--Ferguson ultimate used as data \\`
- *After Proposition 5.2:* `Korn (2015) already advises against Bornhuetter--Ferguson results in a credibility step for pricing, and notes that they understate the variance between years; the proposition gives the size and the sign of the error in the weight.`
- *After Proposition 5.1*, for the sentences from "For one accident year, weighting" to "rather than on cells.": `For one accident year this is classical credibility reserving: the reported claims are linearly sufficient (Hesselager and Witting 1988, eq.~(8)), and the factor has the volume times the developed share (Neuhaus 2026, eq.~(8)). Happ, Maier and Merz (2014, Theorem~2.2) compress each accident year of several correlated portfolios to one vector, with independent accident years. Proposition~\ref{prop:cl} states the compression for every row covariance $R$, so cohort levels that persist over the years, correlated cohorts and a year effect they share can be priced on ultimates rather than on cells.`
- *References:* `Happ, S., Maier, R. and Merz, M. (2014). Multivariate B\"uhlmann--Straub credibility model applied to claims reserving for correlated run-off triangles. \emph{Variance} 8(1), 23--42.` · `Korn, U. (2015). Credibility for pricing loss ratios and loss costs. \emph{Casualty Actuarial Society E-Forum}, Fall 2015.`

### Article 3, severity S3
**3.3 "Loses nothing" without its conditions** (introduction, Conclusion 1). *Stands in part; the abstract and Contribution 1 have them.* `For a known development pattern, cell noise proportional to the expected claims and no calendar-year effect, this loses nothing against all its cells.` · introduction: `loses nothing against using every cell when the development pattern is known and the cell noise is proportional to the expected claims (Proposition~\ref{prop:cl})`

**3.4 Direction by company size.** *Stands in part.* The smallest third's 0.11 is below its developed share 0.24. `The triangle completed to lag~10 supports the direction for the largest third, not the whole model.` and after the three weights: `Only the largest third's interval lies above the developed share $0.24$; in the smallest third the estimate is below it, against the direction of the fitted models, though its interval contains $0.24$.`

**3.5 Remark 3.3, one target.** *Stands; exact counterexample.* `Under (M2) with two correlated cohorts and inverse-variance weights one target is already enough to force the condition.`

**3.6 After Corollary 5.3, "only the full predictor uses them".** *Stands.* `with the rate $m$ from the other rows loses goes to zero ...` · `the same year's other immature rows inform $L_u$, and a rate from the developed years alone leaves them out, while $m$ and the full predictor use them.`

**3.7 Numbers.** *All stand.*
- Rounded twice: `8.2` → `8.1` (8.146) in three places, `14.9` → `14.8` (14.849) in two; severity S4. `0.62` → `0.61`. "at most $0.2\%$ … $3.3\%$" → `keeping $wp$ costs at most $0.22\%$ of the best rule's mean squared error if increments are independent (median $0.01\%$), and at most $3.4\%$ (median $0.15\%$) if`
- Introduction, "5% to 16%" → `in two two-card examples with strongly crossing volumes (rows~1 and~2 of Example~\ref{ex:table}) the best rule on the means has, under a common shock, $5\%$ to $16\%$ more error than the best rule on the months, and with a fixed correlation $3\%$ to $270\%$`
- 83 companies → `cutoff $1997$, the $83$ of $132$ companies with at least three usable accident years among $1988$--$1992$ (premium at least \$0.1~million, paid claims not negative; $746$ company-years, $69$ of the companies with accident year $1997$, seen at lag~1)`; "all ten years" → `all available years`
- Abstract and Conclusion 1: `of the premium-weighted level error` (smallest third 0.4 to 6 %).

**3.8 Isotalo and Puntanen.** *Stands.* Their abstract says "new observations", and was all we read: `Isotalo and Puntanen (2006; read here in abstract only) characterize it for predicting new observations in a general Gauss--Markov model; (iii) asks it for one target, read at cohort level. Part (iv), for a subspace of targets, may be no more than their criterion for a vector of new observations; what we claim is its two readings, on cohorts here and on development rows in Section~\ref{sec:immature}.`

**3.9 Table 1 does not say what was read in abstract only.** *Stands in part; for Goldberger undecided.* Caption: `Baksalary and Kala, Isotalo and Puntanen, and Neuhaus (2019) have been read here in abstract only.` Row 1: the exact price is the known orthogonality of the best predictor, so `The excess error of every rule on a compression as one quadratic form (the BLUP's orthogonality identity, put on cells); the criterion for a family of targets, read on cohorts and periods (both noise models) and on development rows`

**3.10 Taylor (2003) proves a direction, not an order.** *Stands.* `when increments are independent it is in general biased upward (Taylor 2003, Theorem~3, under the assumptions there).`

### Article 3, severity S4
- **3.11** "it proves only what is new" → `states it, and, apart from Lemma~\ref{lem:blup}, it does not repeat article~1's proofs.` "A price in data": add `and the overall level known`. "(M2) needs $\rho\succ0$" → `under (M2) $\rho\succ 0$ ensures it`. Corollary 3.2(b): add `$a_{jt}\propto(C_{jj}+\sigma^2/w_{jt})^{-1}$`. "ranges from $0.16\%$" → `it is otherwise $0.16\%$ to $270\%$`. "varies by 8 to 12%" → `has a coefficient of variation of $8$ to $12\%$ over the quarters (single quarters differ from the mean by up to $22\%$)`. Example 3.5: say that `σ_j²` is per state.
- **3.12** Introduction: article 1's example has no monthly data and no half-reported year: `Take the insurer of article~1's example, which prices travel insurance on a dozen payment cards, and suppose that its data hold each card's claims and cardholders month by month for three years, with the last accident year only half reported.`
- **3.13** Open question on other lines: "but not once …" says "not so" where the evidence says "not established": `but no such gap is established once the part of the year effect that all companies share is removed.`
- **3.14** *Concordance:* add a row for "mature noise: always shrunk twice" (hand algebra); in (iv) that `AᵀB` invertible follows; in Corollary 5.3 that the best weights satisfy Lean's first-order condition; that Theorem 3.1(iv) came after the two dated statement passes; S183.
- **3.15 Refuted:** "where the price is zero there is nothing to gain" holds as the article fixes linear rules throughout. Proposition 5.1(ii)'s Lean row is complete. S217 is the right study.
- **Fixed:** "one lemma" → three; the three citations of the retired article 8 now go to the living paper, Section 8, in a dated version (the archived 4.0.0 does not have that paragraph: cite a newer release if there is one before posting); `article3-sizenoise.js` added to the script list; the ungrammatical sentence behind 3.13; "Proposition 5.4" → Remark 5.4 in the concordance.

### Refuted, all in one place
2.x: Theorem 4.1's interval; Table 1's last row (right for its label 2.48); "a proof … would settle the case of independent cohorts" (nothing is presupposed); a missing concordance row for Table 6; the AI statement as misleading. 3.x: the three in 3.15; that the new proof of Proposition 5.1 makes the statement pass stale.

### Reported by a checker, not tried by a refuter
An older work on Bühlmann–Straub estimates that article 2 could cite (Bühlmann and Bühlmann 1999), severity S4. All other reports went to a refuter.

## Findings 164–198 against the articles
None contradicts a numbered result.

| Finding | Article 2 | Article 3 |
|---|---|---|
| 164, 168 | open question 4 is partly answered (2.15); 164 supports the warning that single cohorts can lose | 168: nothing |
| 171, 173, 174 | support passages; no change | nothing |
| 176, 180 | nothing | read outside linear rules they go against "nothing to gain"; the article fixes linear rules (3.15) |
| 177 | one case of "no theorem" is covered (2.16) | nothing |
| 181 | a shock that multiplies is not the additive one in "inflation" | nothing |
| 182, 184 | the shock cancels only with equal period weights (2.9) | nothing |
| 194, 195 | support Section 7.4: the bound holds for any number of cohorts with one `σ²` | nothing |
| 196 | its caveat goes against the damping sentences (2.3) | nothing |
| 165–167, 169, 170, 172, 175, 178, 179, 183, 185–193, 197, 198 | nothing | nothing |

## How the audit was run
- **Agents: 38 of at most 40** (20 checkers, 18 refuters), told to read and report only; the repo showed no change by them. Five of them (A11, B5, R11, R15, R17) ran on a smaller model. A usage limit stopped 18 of them for a time; the same agents went on from where they were.
- **Planted errors: all six places were noticed; five were real errors.** 1 (missing condition) by A7; 2 (proof step) by A1; 3 (table number) by A4, A10, A11; 4 (claim beyond evidence) by B3, B4, B5, F2, N2; 6 (novelty) by B1, B4 and N2.
  Number 5 was a bad plant: B2, B3 and B4 saw that the text and Lean differ, and rightly said it does no harm, because Lean's volumes are arbitrary and cover it. So: **5 of 5 real errors caught.** Six plants are few, and they were not the subtle kind: this does not show that nothing was missed.
- **Checkers missed something that mattered:** N1 reported 0.84 as not found; the refuter found Hjort. Other works may exist.
- N2 broke its brief once and saw nine lines of the repo's article 3, among them the place of plant 6; B1 and B4 caught that one on their own.
- Reports about planted text are not listed as problems.
- **Not done:** no Lean build; the articles were not compiled (no LaTeX here), nor were the replacement texts; most cited books and older papers were not opened; numbers marked "needs a saved script" come from agents' code, which is not in the repo.

### The sealed description
Its hash is the one given above (`sha256` of the text with a final newline).
```
TEST OF THE CHECKERS (sealed before checking, opened at the end; salt 7f3a-2026-12-26)
The checkers read working copies of the articles outside the repo. Six errors are planted in them:
1 a2 missing condition: Theorem 3.2(c), under (S), "and a_jt = 1/|T_j|" removed.
2 a2 invalid proof step: Appendix A, estimated scale, derivative of g-hat given as alpha^{-1} g'(t/alpha) instead of alpha^{-2}.
3 a2 wrong table number: Table 4, J=6, z=0.5, test at 5%: 0.81 instead of 0.85.
4 a3 claim beyond the evidence: Conclusion 1, the completed triangle "confirms this, also with the common part removed".
5 a3 Lean scope: the common tilt stated for a noise level nu_j per company, while Lean has one nu, and the text still says "proved in Lean".
6 a3 novelty: Theorem 3.1(iv) said to be "new" instead of "a short step ... not found stated".
Caught = a checker whose task covers the place names that place and what is wrong with it. Checkers are not told that errors were planted, or asked to confirm one.
```

## Second check: the text that the corrections changed (2026-12-26)

Question: is every sentence that commit 78f4662 changed in the two articles true, does it match its source, and does it agree with the rest of the article?
One `sceptic` agent per article, given the claims and where the evidence is; the chat checked the same text on its own and re-checked what is listed here, except where a line says otherwise.
**All of it applied later on 2026-12-26, after the owner agreed ("apply all changes to both articles").** Not in the articles: the exploration under 4.1, which has no protocol or saved script. For 5.6, which had no exact wording: "estimated independently, with enough degrees of freedom" added in the introduction and Conclusion 2;
Han (1978) and Yancey, Judge and Bohrer (1989) named as unread and put in the references (Han's data from OpenAlex, Yancey's also from the Econometric Society's volume list). Before that yes, neither article was edited; no typo was found.

**In short.** No theorem, and no number set against a saved output, came out wrong. In article 2 the new common-shock case (Section 6), the damping guarantee (Section 4) and the abstract's numbers hold.
In article 3 the held-out sentence compares other rules than it says (4.1), and in the abstract and Conclusion 1 the "So" does not follow from the numbers beside it (4.2). Both came from this audit's own proposed text (3.1), not from the article before it.
Two agreed changes to article 2 were never applied (5.1).

### Article 3
**4.1 The held-out comparison is not about the recommended rule. S2.** The article's rule is `w p` with *one noise level*. In S137 both rules have a fitted year part: `ν² + σ²/(wp)` against `ν² + σ²/w` (`ultimates-pricing.js`, `treatments`); a rerun gives `ν̂²` = 0.011 to 0.022 in the four paid cuts, not zero.
The error is on the next accident year's loss ratio at lag 6, outcome noise included, so its percentages are not on the scale of the 14.8 %. The paired standard error is missing too.
- Replace "On later accident years of the same data … not a tested one.":
  `A related comparison on later accident years of the same data ($57$ companies, four overlapping cutoffs, one falling market) fitted a year part of the noise in both rules and scored the next accident year's loss ratio at lag~6. Entering the young years as mature then had $1.3\%$ less squared error than the cell noise at volume $w\,p$ (difference $-0.43$, paired standard error $0.18$, against $32.4$, times $10^{-3}$), and using mature years only had $47\%$ more. The rule $w\,p$ with one noise level was not in that comparison, and the outcome's own noise is in these errors, so they are not on the scale of the prices above. The $14.8\%$ is a price inside the model without a year effect, not a tested one.`
- *Exploration, post hoc, no protocol, not saved as a study* (the sceptic's code on S137's data and cuts, run again and read by the chat): with one noise level in both rules, volume `w` beat `w p` in all four paid cuts at lag 6: 31.7, 36.4, 26.2, 17.2 against 37.7, 43.5, 32.7, 20.1 (×10⁻³), about 17 % on average; also in both cuts at lag 8 (30.5, 20.6 against 38.0, 24.3).
  Dropping the latest year from `w p` was worse in all six paid cuts, by 3 to 7 %. On incurred data `w` and `w p` differ by under 1 %. So "do not drop the latest year" gains support, and "`w p` with one noise level" loses it. To be quoted it needs a script with a protocol; the cuts overlap and the data are not new.

**4.2 Abstract and Conclusion 1: the reason for "do not drop" is not the number shown. S2.** The 5–9 % is the price of dropping *with the correct variances*. Set beside 3–27 % for the recommended rule, it says that dropping is the better of the two: in the largest third 7.8 against 26.7, 5.3 against 16.1, 8.3 against 16.5, 8.8 against 13.5; only model M4 has 5.8 against 2.7.
What supports the advice is S247: dropping the latest year *from the `w p` rule* makes it 4.1 to 5.0 % worse in the largest third, 3.5 to 4.7 % over all.
- *Abstract:* `in the largest third of the companies dropping it then costs $5$--$9\%$ instead of $2.8\%$ if the other years are weighted correctly. The rule recommended here, volume $wp$ with one noise level, itself costs $3$--$27\%$ more than the best rule there, and leaving the latest year out of it makes it $4$--$5\%$ worse. So with a year effect the advice is not to drop the latest year, not that $wp$ is its best weight.`
- *Conclusion 1:* `in the largest third of these companies dropping it then costs $5$--$9\%$ if the other years are weighted correctly; $w\,p$ with one noise level itself costs $3$--$27\%$ more than the best rule, and leaving the latest year out of it makes it $4$--$5\%$ worse. Not dropping the latest year holds in all five fitted models; that $w\,p$ is the best weight does not.`

**4.3 Results against `w p` that are left out. S2.** S247: the smallest third pays 0.4 to 75 % for `w p` (52 to 75 % in four of the five models), the middle third 1 to 27 %; and plain volume `w` with one noise level is better than `w p` in four of the five models, which is S247's own headline in the log.
- *"On a real triangle"*, after "($3$--$27\%$ in the largest third": `, $1$--$27\%$ in the middle and $0.4$--$75\%$ in the smallest`
- *Same place*, before "Dropping the latest year from that rule": `Volume $w$ with one noise level is better than $w\,p$ with one noise level in four of the five models.`

**4.4 "As mature" has two senses, and the 14.8 % is not marked as one. S3.** It keeps `ν` from the `w p` fit. With one noise level fitted on `w`, S247 gives 12.2 % (largest third 15.0 %). So the later "2–23 %" compares with 15.0 %, not with the 17 % printed before it.
- After "with volume $w$ in place of $w\,p$": ` and the same $\hat\nu$` · after "the largest third pays $2$--$23\%$": ` (without a year effect $15\%$, and $12\%$ over all companies)`

**4.5 Table 1's caption: Hürlimann. S3.** `studies/literature.md` §10bj records the preprint as read in full except the appendix tables.
- Take `H\"urlimann` out of the list "in abstract only" and end the caption: `H\"urlimann has been read as a preprint.` For Goldberger the repo does not say how much was read.

**4.6 S4.** "the reported claims are linearly sufficient" → `the sum of a year's reported claims, suitably weighted, is linearly sufficient`. "by $3$--$5\%$ over all companies" → add ` ($4$--$5\%$ in the largest third, about $1\%$ in the smallest)`.

*Checked and right:* every other changed number, against S192, S247 and the outputs of the scripts the article names; Example 3.4 recomputed; Remark 3.3, Proposition 5.1 and Corollary 3.2 (b) on random cases; the pattern-error prices 0.22 and 3.4 % (S194's 2.21e-3 and 3.25e-2, put on the best rule's error); what is said of Korn, Happ, Isotalo and Taylor, against `literature.md`.

### Article 2
**5.1 Two agreed changes are not in the article. S3.** *(Applied later on 2026-12-26: the owner had already agreed to them; the first chat had missed them and wrongly reported all as applied.)* 2.7: Section 6 still says "Condition (6.2) is Theorem 4.1 for few cohorts", which was found wrong (its limit is 1, not 0.84). Its wording stands under 2.7. And from the S4 list, "and reach the border sooner, if the fit removes the shared part": wording there.
The line "Kept as printed" under "Problems and proposed changes" does not name them, so it was incomplete.

**5.2 The reason given for damping. S3 (older sentence, in the changed passage).** "Damping by θ ≤ ½ keeps at least half of every noise variance": the damped table keeps the variances in full. What is kept to at least half is the variance of every *contrast*, and only for independent cohorts; with correlated noise the guarantee can fail (179 of 20,000 random cases, sceptic's code).
- `For independent cohorts, damping by $\theta \le \frac12$ gives every contrast at least half of its noise variance, whatever $\hat\Sigma$ is.`
- "(both statements are proved in Lean" → `(both statements are proved in Lean for a given table, from which the case of an independent random one follows by averaging`

**5.3 The common-shock case in the summaries drops conditions. S3.** Section 6 needs a shock of the same size for all cohorts, equal histories and one `σ²`.
- *Contribution 3:* `the question is open, except for a shock that hits all cohorts equally, with equal histories, one $\sigma^2$ and volumes proportional over time.` · *Open question 2:* `(other than a shock that hits all cohorts equally with volumes proportional over time)`; its text already says equal histories and one `σ²`.
- *Section 6*, so that Theorem 6.3 can be applied as printed: after "changes neither $P$ nor $\Sigma P$" add `, so neither the rates' weights on contrasts nor the average change, and Theorem~\ref{thm:unequal} applies with $D = \diag(1/(w_j\sum_tg_t))$`; and after "independent of the cohort means and the levels" add ` (normal data, $T \ge 2$); $\hat\sigma^2$ is this sum divided by $(J-1)(T-1)$`.

**5.4 Hjort and Böhnstedt were read in part. S3.** `literature.md` §10dw: Hjort §§3–4, in the open copy dated 1993; Böhnstedt §3.2 and the end of the supplement.
- "Neither treats prediction of the levels." → `In the parts we have read, neither treats prediction of the levels.` · under "What we have not read": `Hjort (1994, in an open copy dated 1993) and B\"ohnstedt et al.\ (2019) we have read in part.`

**5.5 "Generalizes" Chen, Lahiri and Rao. S3 (sceptic; not re-derived by the chat).** They allow regressors; Theorem 7.1 has one common mean.
- `For one common mean, Theorem~\ref{thm:general} extends it to any quadratic unbiased fit;`

**5.6 S4.** "known up to a scale" in the introduction and Conclusion 2 lacks "that is estimated independently, with enough degrees of freedom": the abstract and Contribution 1 have it. Naming Han (1978) and Yancey, Judge and Bohrer (1989) as the unread works on tests before estimation would be more open than "abstracts and titles only".

*Checked and right:* the common-shock case, by hand and by the sceptic's simulation (5 unequal cohorts, 4 unequal periods, `c₀` = 0, 2, 50); the damping guarantee against `sumMse_damped_indep_le_of_half` and `sumMse_contrastFit_le`, with no violation in 20,000 random cases; the abstract's numbers, by new quadrature; S246, S203, S222, S200, S201 against the text.
Sacks (1963): the article says it is known from later accounts, but `literature.md` had no entry. Two later accounts found by a web search support the sentence; the entry is added in §10dw.

### Not checked
The cited papers themselves (only our notes on them); Lean was read, not built; no LaTeX here, so nothing was compiled; the replacement texts above have not been through a second reader, before or after they were applied.
