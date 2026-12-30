# Paper changelog

What changed in the paper (*Credibility for correlated data: one covariance matrix from pricing to reserving, checked in Lean*), newest
first. The title page of every PDF says "version of <date>, commit <hash>": if
your copy is older than the top entry here, the
[latest PDF](https://mikaelandblom-coder.github.io/credible-lean/latest/?paper)
has the changes listed above your date. Exact differences:
`git log -p -- paper/paper.tex`.

One line per change a reader would notice (a new or rewritten paragraph, a
corrected claim, a new section); renumbered handbook citations and typo fixes
are not listed.

## 2026-12-30
- New, §8, groups: a shared term left out, estimated freely or given credibility, with the three error formulas (no claim of novelty).
- New, §3 and §8: the exact cost of ignoring correlation, and no border from few years; the spread of yearly totals as an error of a total, and what few years cannot show (Findings 203–205).
- §8, tariffs: the loop's tariff is too low by about `(p − 1)τ²` when `τ²` is common; the refit is Ma & Jørgensen's (2007).
- Balance: the full predictor keeps the total for any level correlation when noise is uncorrelated with variance ∝ 1/volume (Gisler 1987).
- Open directions: the exact interval for `k` under normal noise is in print (Harville & Fenech 1985) and did not keep 95 % on skewed claims in simulated worlds; pulling noise variances (Finding 202).
- **Corrected:** the year-centred Bühlmann–Straub has been run on the crop data (no gain); it said it had not.
- Credit added: Cochran (1954), Gning & Pierre-Loti-Viaud (2013), Mack (2000), Mahler (1986) and others.
- Web version: the figures are drawn again.
- §9, the Wisconsin tariff: the missing level term does not move the year-aware factor on this fund, and the formula's one-metric assumption does not hold for the fund's version (study 269).

## 2026-12-29

- Credibility on top of a tariff GLM: **corrected**, the year-aware factor counts the entities' own levels as effects of the tariff and is somewhat too large; what that costs at most (Finding 55).- Credit: the per-pair count for cohorts with different histories is in print (Andronov 2022), not ours.

## 2026-12-28
- New, §7 ("Beyond second moments"), moved from article 2: what the first-order price leaves out, and a table with an example of what a cut and damped fit costs under four laws.
- Corrected, appendix on novelty: the common shift is the best balance *if* the blend is the BLUP, not only then; the exact condition is stated.
- Credit: from the BLUP the shift is best for any covariance matrices (Bell, Datta and Ghosh 2013); "tariff first, then experience" is a short step from Piepho, Williams and Ogutu (2013).
- §8, tariffs fitted on the same data: the leverage correction of the level variance is credited to Sundt (1987).
- §5, the price of a `k` fitted on the same data for unequal volumes: a short step from Efron and Morris (1973), now read in full; it said "not found in print".
- Corrected, §8, tariff fitted on the same data: one negative binomial GLM replaces the loop only when each entity is in one class, with its periods added up; the condition was missing.

## 2026-12-27
- Credit, §5 and Related work: the price of estimated weights, `(J − 1)/(n − J)`, and borders against a fixed portfolio are known in finance (Kempf and Memmel 2006; Frahm and Memmel 2008); the threshold 0.84 is Hjort's (1994). §8: volume `w·p` in pricing is in Korn (2015), one vector per accident year in Happ, Maier and Merz (2014).
- Corrected, §5: skewness alone does not decide whether a noise variance per cohort under-prices; the proved case and its conditions are stated (Finding 198), and the open question in §11 narrowed.
- Corrected, §5: the damping guarantee is against the fit's own average, not the portfolio average in general, and is for the best linear predictor, not the blend (Findings 132, 196).
- New in §5: measured relative to the better rule, always fitting loses more than a 5 % test when cohorts hardly differ.
- New: bounds for Bühlmann–Straub with its own random `τ̂²` (§3; Findings 195, 197); young accident years with a year part in the noise, volume `w` against `w·p` (§8; Finding 201); projecting an invalid table and the rates (§8; Finding 200); more on pulling noise variances to the pool (§11; Findings 191–193).

## 2026-12-25
- Corrected, §3: the sampling error of `τ̂²` does not simply come on top of the bounds for Bühlmann–Straub on correlated cohorts; the random estimate can cost more or less than its expected value (Finding 49, second correction).
- New in §3: at the expected `τ̂²`, at most the eigenvalue ratio of the noise correlation table times the best, for any number of cohorts, when the average noise covariance is not negative (Finding 194).
- **No claim rests on simulation alone any more** (all sections; list in `notes/simulation-claims.md`). A simulated number is now an example, a counterexample or an open question; the open ones are gathered at the end of §11, each with the worlds it was seen in and what would settle it. Rankings of fits moved to `studies/ENGINE.md`.
- Advice that is gone or weaker because only simulation supported it: which fit to use (§5 says that no theorem ranks them), the best linear predictor on a fitted table as a safe upgrade, REML for crossed tables (its figure is out), "don't clip", merging cohorts if a held-out check confirms it, "price with the product", the season mean for the current year.
- New in §5: "Can a fitted `k` do badly?" (without limit, for the usual estimates and for the app's default; Findings 164, 186), "A budget as a repair" (at most four times own experience's error, for any fit; Finding 170), "Can your own data show that credibility pays?" (Findings 173, 174, 185) and "The average level, or next year's?" (Finding 187).
- Corrected, abstract and §1: only the crop data show that correlation matters for a total's risk and not for a rate; the text said "four public data sets".
- Corrected, §3: the bound `1/(1 − ρ²)` for Bühlmann–Straub fitted on two correlated cohorts holds with `τ̂²` at its expected value; the sampling error of `τ̂²` comes on top (Finding 49, corrected).
- Corrected, §3: Bühlmann–Straub's stated errors in the three-cohort example are about 26 % too low (the true ones are 35 % above them; the paper had "35 % too low"); and its lowered `τ̂²` does not "add little": in that example the costs go from 14.3, 9.2, 0.4 % to 24.4, 16.9, 2.0 %.
- Corrected, §§11–12: a noise covariance fitted on immature data is not always positive; the sign depends on where the pattern comes from (Finding 91).
- Corrected, §4: without correlation, forcing balance is free only with one noise level; with unequal ones it costs 3 to 14 % in the worlds computed.
- Corrected, §3: the full predictor does not put a "nearly flat" weight on a cohort's own years.
- Corrected, §5: the explanation that a fitted table measures this history's shock is refuted for equal volumes (Finding 94); the cross term under heavy tails is not always negative (Finding 39).
- Corrected, §9: on the crop data the one-correlation fit fails with a pooled variance too; no gain was shown from Hachemeister's trend.
- Corrected, §12: with no correlation, more cohorts do sharpen the estimated correlation (Finding 58).

## 2026-12-24
- §5, several level variances: with three or more crossed factors no range is safe, but variances understated by at most a factor two, noise right, cost at most an eighth of the tariff's error (Finding 166); the text said "a little".
- §5, several level variances: what holds against an average estimated from the same data, for the portfolio and for one cohort (Finding 161).
- §8 "Credibility on top of a tariff": at a fixed variance ratio the loop converges, also with several rating factors, whenever it has a resting point (Finding 160); the paper called this open.
- §5, several level variances: the guarantee against the tariff now covers totals in a two-way table; with three crossed factors it fails (Finding 159).
- §5, shrinking the noise variances: what is safe is now known, a cap on the factor by which a cohort's own variance may be changed (Finding 155); it said this was open. As a fit it wins in most simulated worlds but loses clearly with equal variances and short histories (S231), so the default stays.
- §5 "The error of a fitted model": the inequality for the stated error is now credited as known (Zimmerman and Cressie 1992).
- §8 "Credibility on top of a tariff": with a Tweedie or gamma GLM the published loop (levels as offset, then credibility) charges every class of a one-way tariff too little at its resting point; the repair is a refit in the weights `w(1 − z)`. Proved; the paper called `p ≠ 1` open (Finding 151).
- §5 "The error of a fitted model": the error a fit states about itself is too small on average for every design and distribution, with two exceptions named (Finding 144). It was only a range from a study.
- §5, new paragraph "Keep it simple: what is proved": when a covariance parameter, a tariff column, an average of two rates or a choice by score pays (Findings 146–148, 153). The advice is narrower than "fewer parameters win".
- §5, corrected emphasis: shrinking each cohort's noise variance is a default chosen by simulation, not a proved best; no fixed strength is safe in every portfolio (Finding 150).
- §3, corrected: a large cohort wants a shorter memory than a small one when the common factor lasts for many months, not always (Finding 154).
- §3 a bound for the best linear predictor on a wrong table (152); §5 why the table's error cannot set the damping (149); §9 the general reasons why a year effect breaks a one-correlation fit, and the repair, not yet run on the crop data (143); "what a wrong `k` costs" is now checked in Lean except the range for `k` (141).

## 2026-12-23
- The best linear predictor, updated: with today's fits it loses to the blend by at most 1.3 points and gains up to 34 (it said 6 and 72), also when the rates are shifted to balance; Figure "fitted BLUP against the fitted blend" redrawn from the rerun (S72, S74).
- Crop insurance, corrected: on raw data with a year effect one common correlation breaks down harder than said, nine times the pool's deviance with five years, not three (S144). Divide the year index out first.
- Crossed groupings: today's numbers (S70, S71), figure redrawn.
- Balance: the rule "balance only when the plug-in cost is negative" loses up to 9 points, not 7, with today's fits, and on average slightly more than never balancing (study S76 rerun).
- Workers' compensation, corrected: the small classes gain 3% from their own variances, not 9%, and the fitted correlation is 0.07, not 0.17, with today's variance step (still within chance).
- "Common mistakes": the variance step's cost where the variances truly differ by a factor 256, as in the thesis's own example (study S229).
- §5, corrected: choosing between a variance per cohort and a pooled one by "gain against price" no longer beats correlated Bühlmann–Straub, whose variance step already shrinks (3.4 points worse on average; study S228). It was 1.2 points better with the variance step of the time.
- §3 and "Common mistakes", corrected: what the full correlation table loses without correlation comes with a separate variance per cohort, not with the estimated correlations (study S6).
- Three study numbers corrected after rerunning the old studies: the Hachemeister correlation is 0.33 before the trend is removed (0.50 with an older variance step), held-out years pick a truly better fit in 3–16% of draws (was 1–15%), and choosing on held-out years whether to clip `ẑ` is no longer listed as open (study S95: no difference seen).
- §5, four new paragraphs: what a wrong `k` costs (the share of the gain lost is a squared relative error of a weight; an example in points), what to use when only a range for `k` is known, the price of a `k` fitted on the same data with the cohort included, and a routine for deciding whether a `k` is good enough (Findings 141, 142; by hand, not in Lean; known pieces credited).
- §9, new subsection "How well is k known?": seven public portfolios. Often not to a factor two with 20 units; by the formula that costs little in four; five of seven fail the limits set beforehand, and later years neither confirm nor refute the formula.
- §8 "Size belongs in the factor": what one `k` for all company sizes costs on the CAS triangle, with its wide interval, and the right constant for later years when levels move.
- §5 "How wrong may k be?", novelty corrected: for a whole portfolio both halves of the factor two follow from formulas in Farebrother (1984); the statement is ours, the mathematics is not. No result changed.
- §8 (ultimates as pricing data), corrected: a young year of a large company deserves about two thirds of a mature year's weight on the CAS triangle, not "nearly" all of it; the projection carries only part of the year's own deviation (Finding 123).
- §5 "How wrong may k be?": the tariff half for one risk with a known mean is credited to Meyers (1985).
- §5 "How wrong may k be?": new figure of the safe ranges of k̂/k for each benchmark; stated more exactly what the volume-weighted average needs of the noise, and added the condition for a fitted factor against an average.
- §5 "How wrong may k be?": the own-experience half is classical (ridge regression with prior information; Tamaschke, Trenkler and Wei 1997), and the criterion for an independent fitted factor is credited to Brown and Cohen (1974), who have it for normal data; no result changed.
- §5 "Estimating the parameters", new: how wrong `k` may be (within a factor two is never worse than the tariff or own experience), which pattern each benchmark needs, what fitting `k` on the same portfolio costs and how a shared shock fools it, rounding `k` up, and several level variances (Findings 133–137).
- §3 "The credibility factor": new paragraph "Any number of cohorts": the own-data weight exceeds one exactly when the noise a cohort shares with the rest exceeds its own (Finding 130).
- §5 "Estimating the parameters": the exact price of fitting on normal data against the first order (Finding 127); new paragraphs on when the fitted rate beats the portfolio average and why not to test first (Findings 128, 129), and on whole and damped covariance tables (Findings 131, 132).
- §8 "A multiplicative tariff as a change of units": correlated noise carries over to the ratios with a smaller correlation between entities (Finding 140, corrects the earlier sentence).
- Same section, new: a tariff fitted on the same data: why the level variance comes out too low and how to correct it, the Poisson loop as one negative binomial GLM (Findings 138, 139), what one pass costs (S214), a step-by-step recipe (with shrinking the tariff as an optional step), and what is open.

## 2026-12-22
- §5 "The error of a fitted model": for normal data "estimating can only cost" holds for the best rule on all the data the fit reads; for a rule on cohort means it also needs proportional volumes for correlated cohorts (Finding 126).
- One sentence or two each: cohort means priced for one target only need not pass the test (Finding 120); the split of the error into factor and year-weight prices with the CAS evidence (Finding 121); the `w p` discount for young years assumes no year effect (Finding 123).
- Monthly data: new paragraph "What choosing can cost": picking the best-scoring fit costs at most the noise in the directions the fits differ; balance the fits to one volume-weighted mean first; what a simulation at card-portfolio size showed about nested selection (Finding 125, S198).

## 2026-12-21
- §3 "Beyond the blend": new paragraphs on the exact price of a term the model leaves out, the mean per column that removes it, and the common accident-year effect on CAS paid (median 1–10 %, max 3–24 % of the MSE); a sentence each on the pooled pattern's tilt and on accident years in the checklist (Findings 91, 124; S194–S196).

## 2026-12-20
- Reserving section (before "Ultimates as pricing data"): new paragraph "Size belongs in the factor, and drift moves the best factor": a level that drifts between fitted and scored years moves the best held-out factor to $\rho z^\ast$, so a size-aware factor loses held out when $z_1>(2\rho-1)z^\ast$ (Findings 121, 122; S190).
- §3 "Restricted rules have an exact price" rewritten: the exact test for when cohort means lose nothing (Finding 92), corrected claim ("under 1%" holds only for ρ ≤ 0.6; 6.9% and 17% at ρ = 0.9), and the common-shock case where proportional volumes are no longer lossless (Finding 119).

## 2026-12-19
- Worked numbers corrected after an AI review: §3.2's three-cohort negative-factor example now prints $b \approx (1.06, -0.08, 0.02)$, $z_1 \approx -0.50$ (was $(1.17, -0.18, 0.01)$, $-0.47$); §3.4's three-mean split of cohort 1's BLUP weights is $0.80 / -0.255 / 0.455$ (was "exactly" $0.80 / -0.25 / 0.45$); §4's benchmarking shares say what they are shares of.
- Appendix A ("Changes from the thesis") moved out of the paper into a frozen companion, *The 2023 thesis, formalized* (`thesis/formalized/`, `/latest/?formalized`): the corrections list and the concordance (thesis equation, handbook, Lean). §1 has one paragraph linking it; the "Beyond the thesis" list is dropped (it repeated the sections and their See lines); the paper now carries no Lean names; appendices renumbered (A Concept index, B Notation, C The simulation studies).
- §3 "Above one" (negative factors): a client inside its market has a best factor in $[-s/(1-s), 1)$, negative with true moments; use the market without the client, $Z_- \in [0,1)$, never clip (Finding 118, Parodi and Bonche 2010); concordance entry (14) now has Lean names.
- §10 novelty table, Finding 35 row: Hamman et al. (2018) read in full; their bias of inverse-variance weights arises under normal data too (Hedges' $d$ has its own estimate in its variance formula, none at zero effect), so no skew is needed there either and the skew channel is still not theirs; Wang and Fuller stay abstract only.
- §10 novelty table, Finding 35 row: Doncaster and Spake (2018) read in full; under normal data their own-variance weights leave a mean unbiased and understate its variance, so the skew channel is not in their paper.
- §3 "Above one": a factor above one is about shared noise exceeding the cohort's own, not size; under a shock with loadings it needs unequal loadings, equal loadings keep every factor in $(0, 1)$ (Finding 114); same point in §8 "Shocks that do not shrink", the clipping row of the thesis comparison and the concordance. §5: the best balanced correction is named, the shift is the simple alternative with a bounded excess; new paragraph "How to read a cost" (root, data and caution yardsticks). §10 novelty table: three abstract-only rows annotated or softened (no open full text reachable).
- §5 "Which fit to use" (new row), the variance-step bullet and the cross-fit paragraph: a variance that grows with the level makes weights built on a cohort's own variance put the portfolio level low by $\sum_j\operatorname{Cov}(b_j,\mu_j)$ (8--18 % in simulation), cross-fitting removes only part (Finding 117, S175, S176); zero-heavy loss costs make per-cohort variances read level differences as noise (Finding 116, S174).
- §9: new paragraph "A short, zero-heavy record: Uzbek cotton and grain" (S171--S174).
- §8.2 "Ultimates as pricing data": a year's ultimate is BF with the credibility estimate of the level as prior, Mack's credible reserve exactly (Finding 113); the volume rule $w\cdot p$ for any level covariance (T8, Finding 89). §8.8 and §10 "Error of a fitted model in reserving": Taylor (2026) as one state-space model of CL, BF, Cape Cod and Gluck's weights.
- §3 "Are negative weights acceptable?": the nonnegative-weights result (Finding 93). Appendix A concordance: equality cases, excess and uniqueness, the two-cohort limit, best correction, BF ultimate (Finding 112, 113). References: Taylor (2026), Gluck (1997).
- §"Beyond second moments", "What normal means here": says which normal-noise results are cumulant results (only the crossed pool's $\operatorname{Var}(D^2)$, with $+\kappa_4$ in general) and which need the whole law (Findings 43, 105, 106, 101); concordance entry for Finding 115.

## 2026-12-14
- §1 table and §11 list: the price of the blend form is zero for two cohorts only away from the singularity $b = e_j$, where it is positive.

## 2026-12-13
- §1.1: new paragraph "Who did what, and what was checked by hand": a statement on the use of AI (the author wrote the 2023 thesis and directed the rest; derivations, proofs, simulations and text since were produced with an AI assistant) and on what Lean, simulation and AI review each cover; formal statements and proofs not yet checked by hand. "What machine-checked means" now says Lean vouches for the Lean statement, not for its paraphrase.
- §8.3: new paragraph "What the fit costs, and which fit to use" (Findings 108--111, S165, S166): a distribution-free standard error of a fitted $K$ (only the excess kurtosis enters); the plug-in's cross term for any linear covariance model, its Fay--Herriot case (Chen, Lahiri and Rao's $2g_4$) and the balanced year-shock closed form; the cross term belongs to the fit (ANOVA against REML, up to a factor of three at small cohorts); MINQUE at the true $K$ is best with zero fourth cumulants, no fit ranks first with heavy tails. Appendix A entry; two references.
- §8.3 "Choosing cohorts from the same data": the large-$n$ excess $(2/\pi)Z^2(1-Z)\sigma^2$ of the selection-adjusted blend holds with $\sigma^2$ estimated but not with unequal volumes (up to $0.27\sigma^2$ even with a per-cohort within credibility) (Finding 101, S163).
- §8.8 "A persistent shock over many years: the Kalman form": cites Pinquet (2020) for the known sign result (one stationary AR(1)) and says what Finding 103 adds (time-varying $\varphi_t$, $q_t$, product form); new reference.
- §8: new §8.8 "A persistent shock over many years: the Kalman form" (Findings 103, 104: the recursion is the closed-form predictor, also with an unknown mean) and §8.9 "A multiplicative tariff as a change of units"; §8 intro lists them. §10 "Time" no longer calls the Kalman form open; Henderson III is stated as one generic estimator (Appendix A entries).
- §8 intro: no longer says every extension is a new $K$; lists each subsection's part of the Lean library (A--G). New §8.7 "Totals over correlated cohorts, and one common covariance" (Findings 67, 56) and a concordance entry.

## 2026-12-12
- "Given the levels": new paragraph "One-sided loss": under exponential (LINEX) loss the best loading given the level is the cohort's bias plus $\tfrac a2 w^2D$, and the blend plus $\tfrac a2 zD$ is best on average over normal levels; without an exponential moment of the levels every shrunk premium has infinite expected loss; gamma levels with count data give the multiplicative loading $g(a zD/\mu)$ (Findings 106, 107, S160, S161). The sentence "load for one-sided risk by the distance from the collective" is dropped: it holds only for skewed levels.
- "Given the levels": a cohort's error given its level is $z + (1-z)\xi^2$ times the average error, so an interval from the average MSE covers central cohorts at about 96\% and cohorts above 1.5 level-sd at about 50\%; bootstrap and conformal intervals fix the average only (Finding 105, S159).
- §8.4: new paragraph "Which estimation error: the reference class" (Mack vs the exact product form; Gisler's reading; one-year vs run-off). Citations only.
- §8.4 "Ultimates as pricing data": the spurious shock from a pooled development pattern has the sign of the triangle's dependence (positive additive, negative chain-ladder), and its cost in a next-year price is about 3.5 times the reserving parameter error (paid example).
- §8.3: the adjusted group credibility: the adjusted between sum of squares is unbiased for any noise law, the ratio is not (no mean for a fixed cut under normal noise; truncated, up by about 0.15 at the null and down away from it).
- Best-linear-predictor section: new paragraph "The price of a total": a fitted $\hat K$ reaches a total only through its error on the total's own weights; the exact gate on the fitted weights, the first-order-only bound with true weights (counterexample), the guarantee under $\hat K\succeq(1-\varepsilon)K$, and the S158 totals result.

## 2026-12-10
- §8.3 "Choosing cohorts from the same data": the winner's curse of a data-chosen cut now has a floor (the best cut gains at least the squared mean absolute deviation, so with no groups it costs about (2/π)(n − 1) noise units), a statement that the hard cut loses to Bühlmann–Straub on a continuous spread of levels, and a correction (count the cut's degrees of freedom: mean gain = signal + σ²(df − 1)); the open line now asks for a uniform bound on the adjusted rule. Concordance entries for Findings 99 and 101.
## 2026-12-09
- Novelty table: Poon and Lu (2015) now read in full (the missing pages supplied by the owner); no change to the claims.
- §8.4: Riegel (2026) read in full (owner-supplied author copy); the sentence now says what the model does (market moments given, EM, helps for low-volatility triangles) instead of "abstract only".
- Novelty table, BF/CL/Benktander row: Mack (2000) read in full; with a random prior his optimal weight is the wrong-prior weight of Finding 76 (prior variance in place of squared bias), so the row no longer implies the prior's pull towards chain ladder is new.
- §10 novelty table: Hürlimann, Merz–Wüthrich and Afshartous–de Leeuw read in full; the cross-cohort shock row now says that the shared factor estimates already put cross-accident-year terms into the prediction error of a total (Merz–Wüthrich 2007), and that only their use in a fitted correlation is not found.
- Novelty table: Avanzi, Taylor and Wong (2016) read in full; their mechanism (an omitted shared covariate leaves a common shock between triangles) is stated in the row.
## 2026-12-08
- References (ChatGPT review B12): every entry now has a checked title, venue and pages; Doncaster and Spake is 2018; "Copas (1986)" is Jones and Copas (1986); the unconfirmable Datta et al. (1991) is replaced by Fay (1987) and Datta, Day and Basawa (1999); §10's "some references are from memory" caveat is removed. Poon and Lu (2015) and Riegel (2026) have no open copy and stay partly read / abstract only.
- §2, §3.1, §3.2, Conclusion (ChatGPT review A7–A11): $K = L + N$ with which part each extension changes, and second moments do not cover tail or quantile loss; new paragraph "Are negative weights acceptable?"; a three-cohort example by hand with a negative $b$, $z_1 > 1$, $c_j$ and the blend against the BLUP (the blend form costs 34\%, 23\%, 1\% there, so "a little" is dropped); $\hat K$ diagnostics in the checklist and a paragraph on how much information the correlation has.
- Abstract, §1, §5, §9, §10 (ChatGPT review A1–A6): the abstract no longer says no positive volume measure balances the best blend (false in general: two equally noisy cohorts with $\rho > 0$ are balanced by equal volumes); it says the best blend need not be balanceable by any positive volumes, and §4's closing sentence is conditional. Abstract and §1 credit Poon and Lu (2015) for the model and BLUP and name the new part; §1 gets three headline results (factor outside $[0,1]$, price of the blend form, risk of totals vs rates); "no tuning" is qualified (one common $\rho$, $\hat\rho$ clipped at 0, no unbiasedness theorem for the weighted variances); §9 is called diagnostic case studies with its limits listed.
- §6 and §9 (Findings 95, 92, 16): the best fitted noise variance is not the closest one (understating is worse iff $z < 1/2$ on the multiplicative scale); aggregating cells to cohort means is free or under 1\% for realistic share drift; the common shift's 2.2\% holds for moderate correlation and volume spread only (12.8\% counterexample).
- §8.5 and Appendix A (Findings 83, 93, 97): the delta-method standard error of ultimates is exact for affine estimators in Lean and needs the covariance of the years' targets as its last term (a total's SE is too small otherwise); the slice estimators' unbiasedness (Finding 83) and the sign of $z$ under $b \ge 0$ (Finding 93) get concordance entries.
- §8.5 and Appendix A (Finding 96): new paragraph "Sums insured": empty layers are zero levels and the blend is unit-free (amounts or shares); pooling cards whose limits fall inside a layer inflates $\hat\Lambda$, now proved in Lean (`LayerLimits.lean`).
- §8.5 and Appendix A (Finding 72): conjugacy is now proved in Lean for Poisson--gamma, binomial--beta and negative binomial--beta (the last needs a beta shape above 1); the conjugate case of split against totals no longer rests on an assumed posterior mean for these three (COM-Poisson stays assumed). Concordance lists the three theorems.
- §9.3 (property fund): the multiplicative step 3 is now tested with volumes $w\,m^{2-p}$ at $p = 1$, $\hat p = 1.74$ and $p = 2$ (S148, Deep Review lead 5): the volume does not matter once the level is balanced, the additive step finds no blend, and a shrunk tariff must be rebalanced in $w\,m^{2-p}$. "We have not run it on the fund" removed.
- §11 "Open items from the studies": the in-sample shock cancellation item (S13/H4) is rewritten after Finding 94 (S146, S147): with equal volumes the shock never enters the plug-in cross term, which is $\le 0$ for every $\theta$; with unequal volumes only a non-normal shock enters, negative, a few percent of the floor, small next to damping's bias in $E B^2$.
- §9.4 (crop data): the breakdown of the one-$\rho$ fit on raw five-year data is now tested (S144, Deep Review lead 1): the shock model with a constant loading and one process variance does not break down; per-county variances or a loading by level bring it back. "Not tested separately" removed.
- §11: new paragraph "Open items from the studies" listing the open or partly open studies not named elsewhere (S13/H4, S19, S23, S25, S42, S59, S80, S83, S101, S137, S143, counts $\times$ severity SE).
- Novelty table: a row for Finding 65 (a better level estimate gains little held out), after a literature check; one sentence in §8.4 citing Riegel (2026) on calendar-year effects with prior information. Wen and Liu (2026) checked and not cited.

## 2026-12-07
- External review of 2026-12-07, part A and B1--B3 done: corrected claims (the three choices are made in sequence; a negative $z_j$ needs only $b_j > 1$, so with three or more cohorts it is not a two-cohort affair; part way to the BLUP helps more than in proportion; the merge rule's $V$ is the noise variance; the cross term vanishes under joint normality of levels and noise; pooling's "one unit per cohort" needs the loss weighted by precision, or one $\sigma^2$ per unit of volume), regularity clauses (positive definite $\hat K$, full-rank $X$, $z_j \ne 1$, $\Var(\hat\mu_j - \hat\mu) > 0$), stale "not yet" claims removed, "never hurts, for every held-out $\hat z_j$", the balance counterexample with one $D$ and its volumes, limits of the pooled cumulant estimator, see-lines completed, long Lean names break in Appendix A, Appendix D relabelled (real data; simulation and real data) and its truncated lines completed, and seven new rows in the novelty table.
- Finding 91: a pattern fitted on the pricing triangles themselves is exact within a year and first order across years, with a third-moment remainder (one sentence in "Ultimates as pricing data", concordance entry).
- Title page: contact line (project repository, email).
- New title: "Credibility for correlated data: one covariance matrix from pricing to reserving, checked in Lean". Second-read fixes (`paper/review-2026-12-07.md` C1–C4): workers' compensation's last year "may not be fully developed" (the other three data sets are), consistently in §9 and "What is not settled"; a fitted `ρ̂` or `Ĉ` on immature data is partly pattern error (one sentence in §5 and in the checklist, Finding 91); §8.6's last sentence in plain words; the novelty caveat dropped from "What is not settled" (the "Read" column in §10 stays).
- "What is not settled" and §8.4 "Ultimates as pricing data": the pooled-pattern factor is exact when the pattern is fitted outside the pricing cells, first order when fitted on the pricing triangles themselves (Finding 91 (iv), handbook entry on exact pattern-error moments).
- "What is not settled": pattern error as a cross-cohort shock is no longer called unknown; it is a common factor to first order and inflates a fitted `Ĉ`/`ρ̂` (Finding 91, S143); what stays open is pooling against cohorts with different patterns.
- Pre-review edits (`paper/review-2026-12-07.md`): "the floor" defined where it first appears (§3.4); abstract, contribution 3 and the Conclusion now list crossed levels and reserving; affiliation on the title page; an unlogged paid-against-incurred number dropped from §8.6; immature years placed in the estimation advice (a checklist step, a row in "Which fit to use", a pointer in the model's watch list, a sentence in §5 that `w·p` is just another volume); "What is not settled" says the advice on immature years is tested only on CAS, and that pattern error as a cross-cohort shock is open; §5 and §8.6 paragraphs open with the recommendation, most study citations moved to the See line.
- §8.4 (reserving): three paragraphs. "A triangle by cover and layer" (Findings 83–87: the chain ladder as a Bühlmann–Straub mean over development months, joint fits per cover, the noise covariance of layers, and the across-month noise fit when incurred noise persists). "A standard error for every ultimate" (Finding 88, S136: closed form, delta method, coverage; paid vs incurred flags mostly detect a level gap). "Ultimates as pricing data" (Findings 89–90, S137, S139, S140: chain-ladder volume w·p, BF as a recode, a common market factor, the current year).
- §6 (fits): why a region's variance gains from volume only through its mean, the joint blend of mean and variance, a variance that depends on the level, and where the variance helps the mean (Findings 68–70); concordance entry. Open directions: Jewell's conjugate fact is used as a hypothesis by Findings 70 and 72, not proved.

## 2026-12-06
- §8.4 (monthly data with a common factor): a paragraph on loadings that depend on the cell (development lag): the predictor rescales by `L_target/L_lag` itself with one past loading, rescale each cell with several lags, and the cost of ignoring the loadings is bounded by the covariance misfit (Findings 74, 75; studies S129, S130). Concordance entry added.
- §8.6 new subsection "Reserving: chain ladder and Bornhuetter–Ferguson as one blend" (Findings 76–80): the best chain-ladder weight as a covariance ratio, its estimation from a paid triangle (singular per accident year, nonsingular pooled, also for MINQUE), and in simulation the plug-in beats Benktander's $Z = p$ only when $Z^\ast \ge 1$ (studies S132, S133). Concordance entry added.
- §8.5 "Split pricing against the totals" (Finding 73): how much the split can lose to the totals for every count law (the frequency credibility's miss of the Bayes frequency times the severity's heterogeneity); for mixed Poisson counts the ranking holds only for gamma mixing, and Poisson–lognormal loses only in a corner (study S122). Concordance entry added.
- §8.5 paragraph "The pure premium" (Finding 71): the error of the product `φ̂ψ̂` no longer needs third and fourth moments; given the claim counts only the severity's second moments enter (exact formula, Finding 33 refined); product against Bühlmann–Straub on the totals is a comparison of two formulas (never lost in 324 Poisson–gamma worlds, general ranking needs the law of the counts). Concordance entry extended.
- §8.5 new paragraph "Split pricing against the totals" (Finding 72): why the split price with the expected claim rate never loses to any price affine in the totals (conjugate counts: Bühlmann–Straub frequency; non-conjugate counterexamples); the span pricer for zero-inflated counts and that it does not pay when fitted (S119–S121); for zero-modified counts of fixed shape, $(N, Z)$ is sufficient and the Bayes frequency removes the conjugacy condition (proved in Lean). Concordance (Appendix A) lists the Lean names.

## 2026-12-04
- §1, §8.4 and the novelty table (§10): Bühlmann and Moriconi (2015) are the reserving precedent for a period shock common to all cohorts (one equal loading, independent levels, run-off triangle, unbiased variance estimators); "new" now covers general loadings, correlated levels, any volumes and unequal histories, and the constant-volume limit.

## 2026-12-02
- §3.4 new paragraph "How the fitted predictor reads": the recommended one-correlation fit's BLUP is three weighted means (exact with stable volume shares), with the worked example, what it explains (S72/S74, Finding 45, the crop breakdown) and that unequal volumes alone make it differ from the blend; §5 table and §12 step 6 point to it.
- §9 and §12: the four review leads applied to the data and the conclusion: why a one-correlation fit breaks down on raw crop data (one correlation counts only (1 − ρ̂) of a county's noise), the multiplicative step for the property fund's GLM (not run), and in §12 two new rows in "The costs at a glance" (balancing by a shift; a total's risk) and four steps of "From data to a model" extended.
- §9 US crop insurance: "Where it matters: the risk of a total" replaces "not tried here": the variance of a total over neighbours is about three times what independence gives (S113, Finding 67, new Handbook result `res:totalVar`); the BLUP's point prediction of the total does not improve.
- §10 and §11 "Multiplicative tariffs": with a known tariff, ratios of actual to expected are cells of the additive model with volumes w·m^(2−p) (Ohlsson & Johansson 2006, new Handbook result `res:ratioUnits`); a tariff fitted on the same data stays open.
- §4 "Is the shift the best balanced correction?" and §10: the common shift now provably loses at most the blends' price against the BLUP (Finding 16 bound; Handbook result on the common shift extended).
- §3.4 "What the blend leaves out": with one common correlation the BLUP is a three-term blend (own estimate, GLS mean, σ-weighted mean) and the blend again when the σᵢ agree (new Handbook result `res:blup_equicorr`).
- Corrections after an external review: §3.2 z₁ > 1 only below the singularity; §4 a balancing volume also turns negative when some z_j > 1 with every b_j > 0; §5/§7 the zero cross term (Handbook (34)) and "linearity costs nothing" need joint normality of data and target, levels included, not just vanishing cumulants; §12 step 3 now starts from the level share (Finding 65) and warns about the pooled ρ̂ after a year index (Finding 64); four public data sets (not three) in §1, §12 and Appendix D; §10 cites Nelder–Verrall, Ohlsson, Künsch and Gisler–Reinhard; references completed.
- §12 Conclusion: "What to do differently" becomes a seven-step path "From data to a model" (each step to its section and handbook result, and the handbook's worked example), with a new table "The costs at a glance" (ignoring correlation, blend form, balance, estimation, choosing cohorts); repository file paths moved out of the running text into the *See* lines (external review).
- §8.5 new paragraph "Where to put a large-loss cap" (Finding 66: the count above the cut decides; exact two-cut break-even) and §9 property fund: the rule on the Wisconsin claims (S112: the moments it needs are not identified in five years); "Left open" updated.
- §9 Wisconsin property fund: new paragraph "By coverage" (S109–S111: no gain from correlation across covers, the amount insured is not the right volume but changing it does not pay, a cap per cover helps the small covers) and a matching line in "What the fund shows"; "Left open" updated.
- §9 "What the four agree on": the property fund's within-cohort correlation that paid is between layers of the same claims; across an entity's coverages the level-share check leaves under 0.1% to gain on the package (S109).

## 2026-12-01
- §9 US crop insurance, rewritten like the other data sets: data and RMA's own rule, the thin set (small counties, five-year fits, S108), the level-share check that predicted every outcome, per-county variances again the gain, RMA's neighbour rule worst on small counties, and a "What the crop data show" summary. Corrected: short histories and small cohorts do not make the correlation pay (they were named as where it would).
- §9 is now "Four public data sets": new subsection US crop insurance (RMA corn counties): correlated noise between neighbouring counties is real and local; the pooled ρ̂ after a year index is forced to about −1/(J − 1) (Finding 64); modelling the correlation does not pay held out, because the level error is a small share of a year's error (Finding 65).
- "What the four agree on": a fitted correlation is mostly a time effect; the cross-cohort case is real (crop) but pays only with short histories or for totals.
- "Which fit to use": a held-out score rewards a better level estimate only in proportion to the level error's share (Finding 65).
- Workers' compensation: the "−0.01 detrended" is the value removing a year index forces (about −1/(J − 1), Finding 64); it rules out a common correlation, not a local one.
- Abstract: "every result is machine-checked" narrowed to every result the paper calls proved; simulation and data results are reported as such.
- Three public data sets, "What the three agree on": new bullet: the correlation that paid is within a cohort (layers), none of the three data sets shows cross-cohort correlated noise beyond a common time effect.
- Three public data sets, watch-outs: the entity and class bootstraps are conditional on the years observed.
- The Wisconsin property fund: the held-out shrinkage factor is now fitted with the GLM and its Tweedie power refitted in each inner fold (results unchanged, S98, S99).
- References: Yang and Wang (2024) title and authors checked; *Loss Data Analytics* added with the data files' location.
- References: a finishing pass adds volume, issue, pages and author initials to about 45 entries, checked against open records.
- Introduction: contribution 3 (further situations) no longer repeats the Lean claim; contribution 4 carries the formalization and the gaps it found. Section 9 is announced as three public data sets, not four.

## 2026-11-30
- Corrected: the Wisconsin layer comparison (S104) was rerun with a fixed random-number generator. The matrix blend beats split in 92% of bootstrap refits but ties on average (not "14% better"); unsplit costs about 1.8 floors (not 2.6).
- §8.5 "Fitted layer moments" and the fund bullets: the matrix blend's fitting price in closed form and the break-even number of cohorts against split (Finding 63, S105).
- §8.5 "Fitted layer moments": the sign of the cross term settled (Finding 62): zero for independent size bands, so split is never dearer there; layer slices are never diagonal, so split is biased. "What the fund shows" no longer lists it as open.
- Appendix "Changes from the thesis", *Beyond the thesis*: now lists every finding (43–51 and 56–58 were missing).
- Abstract: names the formalized base (classical results proved in one notation) and the long-run project; drops the stale count of 42 findings.
- Introduction: a fourth contribution, the formalized base (classical credibility results proved in Lean in one notation, as special cases of a few theorems about $K$); new paragraph "A long-run project" in How to read this paper; Conclusion: new paragraph "What comes next".
- The Wisconsin property fund: the review is closed; new paragraph "What the fund shows" (blend per layer, matrix blend when layer noise is correlated; the three tariff steps with γ_Q; five held-out years cannot choose the fit) and what is left open.
- Choosing the cohorts: the held-out paragraph now gives the reason (first-order noise against a second-order gap) and the effect-size bound $\sqrt{\bar M W/(c\sigma^2)}$, proved for every distribution (Finding 60), with the practical rule.
- Several quantities per cohort: new paragraph "Fitted layer moments": the layer moments are estimated without bias with one volume per cell (Finding 59); fitting them costs the matrix blend a price split does not pay for one layer's premium (Finding 61); on the Wisconsin data the matrix blend still wins for layers and ties with split for size bands (S104). New watch-out: with fitted moments the matrix blend's guarantee is gone.
- The Wisconsin property fund: the layer bullet now says the matrix blend beats split by 14% of the floor in an entity bootstrap (S104), replacing "adds nothing here".
- Choosing the cohorts: held-out years rarely decide between two good fits (Finding 60, S103).
- App pointers: the app now shows one world at a time with the panels World, Fits, Data, Accuracy, Decide and How it's computed; the paper's app links use these names.
- Recipe, "Don't fit more covariances than the data carry": the 1/(JT − 1) price of a pooled correlation holds for equal volumes; a volume spread raises it (Finding 58), the clip at 0 removes it.
- Recipe and decision table, "No sign of correlation": the recommended fit (one correlation, variances by credibility) no longer loses to Bühlmann–Straub at ρ = 0; the earlier gap was the old variance blend (S101).
- Recipe, "Don't fit more covariances than the data carry": the pooled correlation costs, to first order with equal volumes, Bühlmann–Straub's price divided by JT − 1 (Finding 57).
- Correlation fits, "One correlation": when one common covariance fails, as a volume condition: the largest cohort $1/\rho^2$ times every other forces it, a volume ratio at most $1/\rho$ rules it out (Finding 56).
- Several quantities per cohort: new paragraph "Claim-size layers and bands": the matrix blend over layers beats split and unsplit credibility, which have no order between them (answers Robbin 2013); layers always covary, size bands are uncorrelated when the bands' claim counts are, so blend bands, not layers, apart and check the within-cohort correlation of band counts, not their dispersion (Findings 52–54).
- §9, the Wisconsin property fund: new paragraph "Credibility on top of a tariff GLM": the best linear predictor fits the tariff in credibility weights, shrinks its covariate part by one factor (Copas' γ is its moment estimator), then blends each entity with zⱼ; with year shocks shared by a tariff cell the factor comes from per-year refits (γ_Q; on the fund Q = 137 on 44 df, sandwich γ 0.86 against a held-out optimum near 0.3). Finding 55 is now proved (concordance, Appendix A).
- New §9, "Three public data sets": Hachemeister's states, workers' compensation and the Wisconsin property fund, scored on held-out years: what each taught (a fitted correlation is a time effect; gains come from per-cohort variances and the low claim layer; a GLM with covariates is no better than the pool held out; shrink the tariff, then blend the experience) and the Findings they led to (51, 54, 55). Absorbs §5's "On real data".
- Appendix D: each study now says what is general about it (proved, partly, refuted in general, open, none), with the handbook result or Finding; ten headlines reworded to stand alone.
- New Appendix D, "The simulation studies": the simulated worlds (moved from §5) and a ledger of every study the paper cites, grouped by trust label (exact, exact in part, explained by theory, numerical, hypothesis, real data). Study numbers are now set in sans serif (S18), so a simulated result reads apart from a proved one (Handbook (n)).
- Choosing cohorts: cuts of the sorted estimates chosen on held-out years still lose to one group unless the cohorts form clusters about 3τ apart (S96); groups should come from known labels. The "open" item on cross-fitted grouping is answered.

## 2026-11-29
- §5 (variances by credibility): the volume-based ζⱼ is at most (Tⱼ − 1)/(Tⱼ + 1) in every world, for any data (Finding 51, now proved), so no region gets a zero variance.
- §3 "What ignoring correlation costs": Bühlmann--Straub's stated MSE on correlated cohorts is off by the factor 1 − δ₋ to 1 + δ₊, first order, against a second-order efficiency loss (Finding 19, Stein 1999 §3.2); example: about 35% too low.
- §5 (variances by credibility): the app's noise of σ̂ⱼ² now comes from the volumes (Handbook Result 42, S92), not from each region's own years, which gave loss-free regions full trust; effects on the claim worlds and on Finding 35.
- §9: the two-sided misspecification bound is credited to Stein (1999, §3.2) and Cleveland (1971); "new here" narrowed to the estimated-mean, credibility form and sharpness within credibility models; the novelty table updated.
- §5 "On real data": the 9% gain on small workers' comp classes is now marked within chance (S90); Frees, Young and Luo (2001) on the same data (zero class-years dropped, Bühlmann–Straub preferred, no per-year effect tried).
- §5 (variances by credibility): cites Bühlmann and Gisler's normal-theory noise of σ̂² (eq. 4.23) and says what skewed claims add, and their warning on per-group variances; open directions: evolutionary credibility is their ch. 9, not ch. 10.
- §9, novelty table: Poon and Lu (2015) now checked in the article itself (model, estimators, crop data, simulation), not only via Poon's thesis; it also assumes equal histories, so the per-pair count (Finding 9) stays new.
- §5, §6: claims checked against Lean one by one (second external review, last item): nine hidden hypotheses now stated (common σ for the classical τ̂², positive pair counts, the damping price as a bound, independent years for the corrected Wⱼ and the cross-fitted level, first order and no excess kurtosis for the price laws, weights summing to one, next year's noise uncorrelated with the data).
- References: nine unchecked titles confirmed; Happ, Maier and Merz is 2014, not 2011.
- §5 "On real data": the variance blend named as the weak step (S86–S88), in place of "a loss-free cohort needs a guard".
- The See lines are set small and apart from the text.
- §9 new table "Novelty, claim by claim": each "new here" with its closest prior work, what differs, and whether that work was read in full; the "from abstracts" caveats in §9 and §11 now point to it.

## 2026-11-28
- New: a reference list (before the appendices), so the PDF stands alone; unchecked titles are marked as such.
- §1.1, §5, §6: what is proved is stated exactly: "every result the paper calls proved"; for the app's fit,
  `K̂ ≻ 0`, the blend and the pooled `ρ̂` (true `σⱼ`) are proved, the credibility-weighted variances are not; the
  moment layer's unbiasedness covers the thesis's estimators, not ratios of them (second external review).
- §5 new paragraph "On real data" (S85, S86): Hachemeister's states and Klugman's workers' compensation classes;
  `ρ̂` is a common time effect (≈ 0 once removed), the gain over BS comes from per-cohort variances, and a
  loss-free cohort is priced at 0 without a guard.
- §5 Estimating the parameters: corrBS's `ρ̂` is biased up by the low level of the credibility-weighted variances, which
  leaves `K̂`'s covariances alone (Finding 48); the unbiased `Wⱼ` exists but worsens the rates (Finding 47).
- §5 Estimating the parameters: the cross-fitted balance level works for any volumes, also volumes varying by year (S82);
  the study worlds now vary volumes by year (S84).
- §3.2 The credibility factor: an estimated `ẑ` from other data is safe to clip iff the best `z` is in `[0, 1]`, but that is
  unknown and the costs are lopsided, so don't clip by default; a held-out clip-or-keep choice is open (§11, S83).
- §3 What ignoring correlation costs: with equal noise covariances the fitted Bühlmann–Straub costs at most
  `vⱼ/(vⱼ − c)` and under-weights own experience, for any number of cohorts (Finding 50).
- §3 What ignoring correlation costs: a fitted Bühlmann–Straub also lowers `τ²` (Finding 49); for two
  cohorts the cost stays within `1/(1 − ρ²)`, from three cohorts it can exceed the true-`τ²` worst case
  (63.5% against 56% at `r = 0.5`).
- §8 Trend lines: correlated cohorts in regression credibility are credited to Poon (2013,
  ch. 5), who gives the predictor with the collective line known; new here is only the
  estimated collective line and the matrix blend.
- §9 Small-area estimation: the common shift is best for any BLUP (Wang, Fuller and Qu) and
  any posterior mean (Datta et al. 2011); the claim for the blend is now "best when it is the
  BLUP" (Finding 18's condition), not "only for independent cohorts".

## 2026-11-27
- Figures for the main study results (from the external review): Figure 1 in §3.4,
  the fitted BLUP against the fitted blend with and without the balance shift (S72,
  S74); Figure 2 in §4, the cost of balancing by noise-variance spread (S75); Figure 3
  in §5, REML and the thesis fit against the pools on crossed tables (S71). Drawn
  from the study outputs by `scripts/paper_figures.py`.
- §8.2 Groups: the held-out choice of groups or none in simulation (S77: least regret,
  at most 4 points, though its picks barely follow the shared share); the open item
  "groups or not" removed from §10.
- §5 choice table: crossed groupings now start with REML on the cell means (S70, S71);
  a new row for groups sharing a level (one GLS pass; groups or none on held-out years).
- §10 Open directions: the group fit marked done, its open part now "groups or not, by
  held-out score"; small crossed tables rewritten around REML as the app's default and
  Finding 44's 2×2 warning.
- §3.4 Beyond the blend: the fitted BLUP beats the fitted blend broadly when rates are
  not shifted afterwards (S72, S74); its larger weight price (Finding 45) is mostly
  offset by the cross term; its balanced losses are the balance step's. Choice table:
  "ρ̂ ≳ 0.6 → BLUP" replaced by "rates not shifted afterwards → BLUP".
- §4 Balance: balancing as a choice of portfolio level, with its exact cost
  (Finding 46); the app's switch now balances only when that cost is negative (S76).
  Conclusion updated to match.
- Title page: version line (date and commit) and a link to this changelog.
- §1 "Four documents": the paper described as the main document that grew out of
  the 2023 thesis (not "the up-to-date thesis").
- §8.2 Groups and shared levels: fitting φτ² by one GLS pass on the pair table;
  the app's "BLUP groups" fit.
- §8.3 Choosing the cohorts: the winner's curse of merging cohorts that look
  close, exact under normal noise (Finding 43); choose on a held-out year.
- §10 Open directions: crossed levels, the default fit and trend lines marked
  done; winner's curse first; small crossed tables and the mix's gain added as
  open fits.
- Catch-up: forecasting and fitting the trend lines, what the blend leaves out
  and the held-out mix (part way from blend to BLUP), crossed pool weights and
  the default fit.

## 2026-11-26
- §3.4: the BLUP as GLS mean plus predicted residuals; the blend as one row.
- §8: crossed levels, best pool of pair estimators (GLS on the pair table).

## 2026-11-25
- Review: new §3.4 "Beyond the blend" (BLUP of any target, restricted
  predictors, recency weighting), new §7 "Beyond second moments", §9 rewritten,
  new §11 Conclusion; Appendix A covers Findings 6–42.

## 2026-11-22 (release v3.0.0)
- Plug-in error and unbiasedness, Finding 35 and balance, tapering; the general
  target, season, factor model and its estimation, valid tables, choosing
  between fits on data; known trend and serial correlation.

## 2026-11-20
- Regrouped into ten sections with run-in paragraphs; the matrix blend added.

## 2026-11-17
- First complete draft (all sections and appendices).

## 2026-11-16
- First draft of §1–6 and Appendices A and C.
