# What the book has taken over

The checklist for retiring the handbook, the paper and articles 2 and 3 (owner, 2026-12-30). The documents themselves are not touched:
no pointers, no shrinking, only corrections of errors. When a document has no line left with status `part`, `plan` or `undecided`, it is archived whole
(the PDF stays online marked as replaced by the book, the source leaves `main`; release v4.1.0 holds it).

**Status:** `in` = in the book · `part` = some of it, the line says what is missing · `plan` = waiting for that chapter · `out` = left out, with the reason ·
`else` = lives elsewhere in the repo · `undecided` = no chapter in the plan covers it (the word also stands inside `part` lines: search for it).

**When a chapter is finished,** settle its lines: `in` with the book's label, or `out` with a reason. A chapter need not take everything planned for it.

**How it was made (2026-12-30).** The lines for Part I (`in` and `part`) come from comparing statements in the text, not by running Lean, and nobody has checked them a second time.
`plan` is a first sorting by subject after `notes/book-plan.md` §5; most of those results were sorted by title only. Every `out` is Claude's proposal. "Out:" inside a `part` line needs nothing more.

| | in | part | plan | out | else | undecided | all |
|---|---|---|---|---|---|---|---|
| Handbook results | 28 | 16 | 112 | 3 | 0 | 3 | 162 |
| Paper sections | 2 | 14 | 10 | 2 | 1 | 0 | 29 |
| Articles 2 and 3 | 6 | 1 | 16 | 1 | 0 | 0 | 24 |

## 1. Handbook
Labels are the handbook's, without `res:`.

### The core: everything follows from K
| Result | Status | Where, or why |
|---|---|---|
| `bestZ` The best credibility factor | part | `prop:line` (any two premiums). The client inside its own market (Finding 118): not in the book, undecided |
| `invVar` Within a cohort: inverse-variance weights | in | `prop:means` for `σ²/w`; other variances are a case of `thm:linear` |
| `gls` Across cohorts: GLS weights | in | `thm:linear`, `cor:formula` with the target `μ`. Non-negative weights: open question `q:convex` |
| `upsilon` Every cohort covaries equally with the portfolio | in | the "Test" after `def:means` |
| `z` Credibility for correlated cohorts | part | the factor: `prop:line`, `eq:retune`. Out: the bound `τ²/m` on the own weight (the book works with the best rule's weights) |
| `diag` Uncorrelated cohorts: Bühlmann–Straub | in | `thm:bs` |
| `posdef` K is positive definite | in | after `def:means`; with a shock `eq:shockcov`. |

### Special cases
| Result | Status | Where, or why |
|---|---|---|
| `bs` Bühlmann–Straub is a special case, and it is balanced | in | `cor:bscells`, `cor:balance` |
| `sizeInZ` Size belongs in the factor, not in the year weights | in | a wrong factor: `thm:one`, `prop:kappa`; the right year weights and what the volumes alone cost: `prop:effective`, first section of ch. 5 with its table. Out: the price of wrong year weights as a formula of its own (`thm:price` gives it) |
| `balance` Which weights balance the blend | out | only the classical case is in (`cor:balance`); for the rest `thm:total` gives the answer a reader needs |
| `bestBalanced` The best blend that is balanced | out | shifting the rates is better (`thm:total`) |
| `commonShift` If you must balance, shift all rates | in | `thm:total`, from the best premiums. Out: the bound when one starts from the blends |
| `two` Two-cohort credibility | in | `thm:equal`: two cohorts always have equal covariances (said after `thm:blend`) |
| `z1_range` Credibility above one, and below zero | part | own weight above one: `prop:own` and the text after it. Out: the factor below zero and the singularity (they belong to `z`, not to the rate) |
| `ownWeight` The own-data weight outside [0, 1], any number of cohorts | part | above one: `prop:own`. Below zero: undecided |
| `clipZ` When clipping is harmless | part | a known factor: ch. 4, "Before you trust the answer". A fitted factor: ch. 12 |
| `equalcov` Equal covariances | in | `thm:equal` |
| `ignoreCorr` What ignoring or damping correlation costs | part | ignoring: `cor:wrong`(a). Damping: ch. 11. The exact cost for one cohort: undecided |
| `workingTable` The best predictor on any wrong table | in | `thm:wrong` |
| `pseudoTrue` Bühlmann–Straub fitted on correlated cohorts | plan | ch. 12 |
| `fittedRandom` Bühlmann–Straub with its own random fitted τ²: bounds, and where there is none | plan | ch. 12 |

### The moments are real
| Result | Status | Where, or why |
|---|---|---|
| `mse` The blend is optimal in true mean squared error | in | `thm:linear`, `prop:line`: the book works with random variables from the start |
| `forecast` Next year's premium: the same z | in | `prop:targets`(b) |
| `integral_quad` "Unbiased" is the true expectation | plan | ch. 10 |
| `exists` The assumptions are consistent if and only if rho is PSD | in | `rem:compatible`, for one table with the target in it |
| `givenLevel` Given the level: the error, and its estimate | part | the error: `prop:fixed`. Its estimate from the data, and the total over cohorts: undecided |
| `givenLevelRatio` Given the level: the error as a multiple of the average error, and the interval's coverage | part | the ratio follows from `prop:fixed`. Coverage under normal noise: appendix "beyond second moments" |
| `linex` Exponential (LINEX) loss: the loading on the blend | undecided | ch. 2 says only that another loss gives another rule |
| `linexTail` Exponential (LINEX) loss: heavy-tailed levels, and gamma levels with Poisson noise | undecided | ch. 2 says only that another loss gives another rule |
| `totalVar` The variance of a total | part | the error of the observed total and of the total of the best rates, in the example of ch. 4; why volume and cohorts do not remove a shock: `thm:yeartotals`. The formula for the variance of any total is not printed |

### Beyond the blend: the best linear predictor
| Result | Status | Where, or why |
|---|---|---|
| `blup` The best linear unbiased predictor | in | `thm:linear`, `cor:formula`; when it is a blend: `thm:blend`; cohort means: `prop:means`. When means lose nothing under a shock: `prop:shockmeans` |
| `affineClass` Restricted classes: what a rule with fewer degrees of freedom costs | in | `thm:stairs`, `thm:price` |
| `blupUnits` Change of units, and linearity in the target | part | linear in the target: `prop:targets`(a). Change of units: ch. 14 |
| `blup_residual` GLS mean plus predicted residuals | in | `cor:formula`, last line; going part of the way: `thm:price` |
| `blup_gauge` Which residual row to report | out | a reporting choice for residual weights, which the book does not use |
| `blup_equicorr` One common correlation: three means | undecided | not taken in ch. 6: equal *correlations* with unequal volumes are not an equal shock (`thm:equal` is about covariances) |
| `tariffThenExperience` Tariff first, then experience | plan | ch. 14 |
| `ratioUnits` A multiplicative tariff: ratios with effective volumes | plan | ch. 14 |
| `ratioCorr` Correlated noise on the ratios | plan | ch. 14 |
| `tariffTau2` τ² after a tariff fitted on the same data | plan | ch. 14 |
| `tariffLoop` The loop between a Poisson GLM and credibility | plan | ch. 14 |
| `tariffLoopPow` The loop with a Tweedie or gamma GLM | plan | ch. 14 |
| `blupRankOne` A common loading in the range of the design | part | `prop:common`. Out: unequal loadings, `u1ᵀ + 1uᵀ` |
| `sharedPrice` The price of ignoring a shared term | in | equal shock: `thm:shockfree` (bound, zero price), `thm:growth` (exact). A lasting shared term: `prop:common` |
| `sharedFree` When a shared term leaves the weights alone, and a pooled pattern | part | a term along the design: `prop:common`. A pooled pattern: ch. 9 |
| `threeChoices` A shared term: left out, estimated freely, or given credibility | in | ignored, year taken out, best: `thm:shockfree`, `thm:yearout`, `cor:border`, `thm:growth` |

### Estimating the parameters
| Result | Status | Where, or why |
|---|---|---|
| `estimation` Unbiased estimators | plan | ch. 10 |
| `pooled` One common covariance or correlation | plan | ch. 10 |
| `bs_tau` The classical Bühlmann–Straub fitted τ² | plan | ch. 10 |
| `yearCentred` A year effect common to all cohorts | plan | ch. 10 |
| `damped` A damped plug-in fitted K is positive definite | plan | ch. 11 |
| `bestTheta` The optimal damping of the table | plan | ch. 11 |
| `tableWorth` When a fitted table beats the average | plan | ch. 12 |
| `safeK` k within a factor two | part | one cohort, known mean: `prop:safe`. Portfolios: ch. 12 |
| `safeBench` One pattern per benchmark | plan | ch. 12 |
| `safeFitted` A credibility factor fitted on the same portfolio | plan | ch. 12 |
| `safeOne` One cohort against the fitted average | plan | ch. 12 |
| `safeLevels` Several level variances | plan | ch. 12 |
| `shareLost` The share of the gain lost by a wrong k | plan | ch. 12 |
| `rangeK` Only a range for k is known | part | the geometric mean, known mean: `cor:geo`. The rest: ch. 12 |
| `sameData` k fitted on the same data, the cohort included | plan | ch. 12 |
| `fitGuarantee` A fitted k: no guarantee, or a factor four | plan | ch. 12 |
| `budget` Two limits that give any fit a guarantee | plan | ch. 12 |
| `gainShown` A gain over own experience that the data can show | plan | ch. 12 |
| `nextYearGain` A gain shown by next year's claims | plan | ch. 13 |
| `nextLevel` The average level, or next year's | plan | ch. 7 |
| `randomWeights` Estimated weights: the bias, and what balance protects | plan | ch. 12 |
| `balanceCost` The cost of a common shift | part | the shift for the best premiums: `thm:total` and the text after it. Any rates: ch. 12 |
| `plugIn` The price of plugging in | plan | ch. 12 |
| `statedError` The error a fit states about itself | plan | ch. 12 |
| `columnWorth` When a column is worth its price | plan | ch. 13 |
| `blupPrice` The best predictor's price over the blend on the same fit | plan | ch. 12 |
| `totalGate` A total's plug-in price: the gate on the fitted weights | plan | ch. 12 |
| `totalGateTrue` A total's plug-in price: the gate from the true weights | plan | ch. 12 |
| `totalNorm` A total's plug-in price: norm form, known τ² | plan | ch. 12 |
| `totalNormL` A total's plug-in price: norm form with a level error | plan | ch. 12 |
| `plugIn_mix` Part way from the fitted blend to the fitted best predictor | plan | ch. 12 |
| `plugIn_proxy` Choosing θ on held-out data | plan | ch. 13 |
| `heldOut_price` The price of one held-out year | plan | ch. 13 |
| `heldOut_bias` The held-out bias under the factor model | plan | ch. 13 |
| `bsPrice` What fitting Bühlmann–Straub costs, to first order | plan | ch. 12 |
| `fitWorth` The fitted rate against the portfolio average | plan | ch. 12 |
| `alwaysFit` Always fit: one threshold for any noise covariance | plan | ch. 12 |
| `hendersonCov` The covariance of a fitted K (Henderson III, MINQUE) | plan | ch. 10 |
| `crossTermFit` The plug-in's cross term for any K linear in its parameters | plan | ch. 12 |
| `fayHerriotCross` Fay–Herriot: the cross term in closed form | plan | ch. 12 |
| `yearShockCross` Year shocks: the cross term, and the balanced closed form | plan | ch. 12 |
| `minqueBest` MINQUE at the true K minimizes the plug-in's variance term | plan | ch. 12 |

### Beyond second moments
| Result | Status | Where, or why |
|---|---|---|
| `varQuad` The variance of a quadratic estimator | plan | ch. 10 |
| `vcW` The variance of a region's noise variance, from its own years | plan | ch. 10 |
| `vcKappa` The noise of a region's variance from its volumes, and its credibility | plan | ch. 10 |
| `jointBlend` Mean and variance blended jointly | plan | ch. 8 |
| `countsTotals` Counts against totals | plan | ch. 8 |
| `levelNoise` A noise variance that depends on the level | in | ch. 2, text after `prop:add` (the average noise variance). A noise variance that follows the unknown mean: open question `q:variance` |

### Cohorts observed over different periods
| Result | Status | Where, or why |
|---|---|---|
| `unequal` Unequal lengths: the recipe still works | in | uncorrelated noise: `cor:bscells`, and with a yearly part `cor:effective`. A shock and any histories: `thm:yeartotals` to `cor:border` |
| `unequal_est` Unequal lengths: estimation | plan | ch. 10 |

### A shared level within groups
| Result | Status | Where, or why |
|---|---|---|
| `phi` One shared level drops out | part | the rates: text after `prop:common`. What the estimators see: ch. 10 |
| `groups` Several groups | in | `thm:groups`, for uncorrelated errors. Correlated errors: `thm:regionshock`, `cor:both`. Out: the best factor when there is one collective figure for all (the best rule replaces it) |
| `twostage` Two-stage weights | in | `thm:groups`(a), for uncorrelated errors. Errors correlated within a group: `thm:regionshock`(a), `cor:both` |
| `est_groups` Estimating with groups | plan | ch. 10 |
| `groups_pool` The best pool of pairs | plan | ch. 10 |
| `groupEffect` Each group's own effect: Henderson's equations | in | the rate of a group and its error: `thm:groups`(b); any errors: `thm:linear`. Out: Henderson's equations, another way to compute the same |
| `crossed` Crossed K | in | `def:crossed` and the text after it, with `thm:linear`. Out: Henderson's equations |
| `crossed_balanced` Crossed credibility, balanced table | in | `thm:fulltable`. A common correlation of the errors only changes `v`: `prop:common`. Out: the loss of a blend with one factor for all three layers |
| `crossed_missing` A cell without data | in | `prop:emptycell`; any table: "How to do it", step 5. Out: the closed formula for its error |
| `crossed_est` Estimating the crossed variances | plan | ch. 10 |
| `crossed_pool` The best pool within a class | plan | ch. 10 |

### Choosing the cohorts
| Result | Status | Where, or why |
|---|---|---|
| `merge` The merging rule | plan | ch. 13 |
| `pool_intervals` Pooling: optimal cohorts are intervals | plan | ch. 13 |
| `blend_intervals` Blend with a common variance: optimal cohorts are intervals | plan | ch. 13 |
| `heldout` Held-out score | plan | ch. 13 |
| `chooseTwo` Two rates: average or choose | plan | ch. 13 |
| `choiceCost` The cost of choosing | plan | ch. 13 |
| `cutFloor` Floor of a data-chosen cut | plan | ch. 13 |
| `cutDf` Mean gain of a cut and its degrees of freedom | plan | ch. 13 |

### Monthly data
| Result | Status | Where, or why |
|---|---|---|
| `shock` Shock plus process noise | in | `def:shock`, `prop:loadings`; the yearly part `σ₀²` by the remark after the definition |
| `shock_est` Estimating shock and process noise | plan | ch. 10 |
| `patternExact` A pooled pattern error: exact moments | plan | ch. 9 |
| `season` When the season drops out | plan | ch. 7 (monthly data, owner 2027-01-02) |
| `factor` The factor model | plan | ch. 7 (monthly data, owner 2027-01-02) |
| `factorL` Loadings per cell | plan | ch. 7 (monthly data, owner 2027-01-02) |
| `factorScale` The scale is automatic | plan | ch. 7 (monthly data, owner 2027-01-02) |
| `factor_est` Estimating the factor | plan | ch. 10 |
| `valid_tables` Constrained tables | plan | ch. 11 |
| `factor_extra` What the factor adds to any statistic | plan | ch. 7 (monthly data, owner 2027-01-02) |
| `relativity_factor` Relativities that need no factor model | plan | ch. 7 (monthly data, owner 2027-01-02) |
| `kalman` The Kalman recursion is the best linear predictor | plan | ch. 7 |
| `kalmanMean` Unknown mean | plan | ch. 7 |

### Trends and several quantities
| Result | Status | Where, or why |
|---|---|---|
| `trend` Trend first, then blend | plan | ch. 7 |
| `vector` The best credibility matrix | plan | ch. 8 |
| `vecForecast` Forecasting the line | plan | ch. 7 |
| `freqsev_joint` Joint against separate | plan | ch. 8 |
| `layers` Claim-size layers: split, unsplit, matrix | plan | ch. 8 |
| `layerEstimation` Estimating the layer moments | plan | ch. 8 |
| `sliceEstimation` Estimating the slice moments of a triangle | plan | ch. 9 |
| `sliceNoise` Noise of a triangle's slices: shared layers and persistent claims (numerical) | plan | ch. 9 |
| `layerPrice` The price of fitted layer moments | plan | ch. 8 |
| `layerBreakEven` Matrix blend against split: the break-even | plan | ch. 8 |
| `bandCov` The noise of a cell's bands | plan | ch. 8 |
| `capCut` Where to put a large-loss cap | plan | ch. 8 |
| `prodBias` The bias of the pure premium | plan | ch. 8 |
| `purePremiumMse` The MSE of the pure premium | plan | ch. 8 |
| `splitTotals` Split pricing beats the totals | plan | ch. 8 |
| `splitMiss` The price of a frequency that misses | plan | ch. 8 |
| `splitLoss` How much the split can lose to the totals | plan | ch. 8 |
| `priceSpan` Credibility on a span of both pricers | plan | ch. 8 |
| `spanClosed` Closed form of the span pricer | plan | ch. 8 |
| `suffNZ` (N, Z) is sufficient under zero-modified counts | plan | ch. 8 |
| `splitZM` Split beats the totals under zero-modified counts | plan | ch. 8 |
| `vecSpread` The spread of vector estimates | plan | ch. 10 |
| `lineResid` Residuals of the cohort lines | plan | ch. 10 |

### Reserving: chain ladder, Bornhuetter–Ferguson and the weight between them
| Result | Status | Where, or why |
|---|---|---|
| `bfcl` The best chain-ladder weight | plan | ch. 9 |
| `bfclCells` The weight read off the cell model | plan | ch. 9 |
| `bfclPlugIn` Estimating the weight from a triangle | plan | ch. 9 |
| `bfclPooled` Pooled, the triangle is enough | plan | ch. 9 |
| `bfclMinque` MINQUE on the triangle | plan | ch. 9 |
| `ultErr` Error of the chain-ladder/BF blend | plan | ch. 9 |
| `ultSE` Standard error with parameter error: one delta method | plan | ch. 9 |
| `ultPricing` A pricing step on ultimates is a predictor from aggregated data | plan | ch. 9 |
| `ultCL` A chain-ladder ultimate is an observation with volume w·p | plan | ch. 9 |
| `ultBF` Bornhuetter–Ferguson as pricing data | plan | ch. 9 |
| `ultCurrent` The current year's ultimate in the monthly model | plan | ch. 9 |

### Parts that are not numbered results
| Part | Status | Where, or why |
|---|---|---|
| Setting, with the translation to Bühlmann–Straub | in | ch. 2 and 3, Appendix A |
| Credibility on a GLM tariff, step by step | plan | ch. 14 |
| Appendix: a worked example | out | the book has its own data set and examples |
| Appendix: Findings | else | `FINDINGS.md` |
| The "use it" and "watch out" lines | plan | go with their result; look at them when a chapter is written |

## 2. Paper
Labels are the paper's, without `sec:` or `app:`. Sections that only hold subsections are not listed.

| Section | Status | Where, or why |
|---|---|---|
| `intro` Introduction | part | example and best factor: ch. 1; the rest is about the paper |
| `read` How to read this paper | out | about the project; the preface has what the book needs |
| `model` Cohorts, periods and error terms | in | ch. 2, `def:model`; ch. 3, `def:means` |
| `K` From data to K | part | ch. 2, "How to do it"; singular tables `rem:compatible`. Estimated tables: ch. 11 |
| `weights` The weights | part | ch. 2 and 3. Negative weights: open questions `q:sign`, `q:convex`. Out: the finance connection |
| `z` The credibility factor | part | ch. 3 and `prop:line`. Out: the singularity. The client inside its market: undecided |
| `special` Special cases | part | `thm:bs`, `thm:equal`, `cor:wrong`. How to read a cost: undecided |
| `blup` Beyond the blend: the best linear predictor | part | ch. 2 and 4. A term the model leaves out: `thm:shockfree`. The price of a total: ch. 12 |
| `balance` Balance | part | `cor:balance`, `thm:total`. Out: general balance weights and the best balanced blend |
| `estimation` Estimating the parameters | part | known-parameter part (a wrong or uncertain `κ`): ch. 1 and 4. The rest: ch. 10 to 13 |
| `moments` Why the moments are real | part | built into the definitions of ch. 2. Given the levels: `prop:fixed`, the rest undecided. One-sided loss: undecided |
| `beyond` Beyond second moments | plan | ch. 10, 12 and the appendix "beyond second moments" |
| `unequal` Cohorts observed over different periods | part | uncorrelated noise: `cor:bscells`, `cor:effective`. Correlated: `thm:yearout`; the count in the estimators: ch. 10 |
| `groups` Groups and shared levels | part | one shared level: after `prop:common`; groups and crossed groupings: `thm:groups`, `def:crossed`, `thm:fulltable`. Correlated errors and a shared term: `thm:regionshock`, `cor:both`; estimation: ch. 10 |
| `cohorts` Choosing the cohorts | plan | ch. 13 |
| `factor` Monthly data with a common factor | plan | ch. 7, 10 and 13 |
| `vector` Several quantities per cohort | plan | ch. 7 and 8 |
| `reserving` Reserving: chain ladder and Bornhuetter–Ferguson as one blend | plan | ch. 9 |
| `totals` Totals over correlated cohorts, and one common covariance | part | with a shock the best rates do not add up to the observed cost: after `thm:growth`, and `thm:total`; one common covariance: ch. 10. An honest error for a total: undecided |
| `kalman` A persistent shock over many years: the Kalman form | plan | ch. 7 |
| `ratio` A multiplicative tariff as a change of units | plan | ch. 14 |
| `data` Four public data sets (with its four subsections: Hachemeister's states, Workers' compensation, The Wisconsin property fund, US crop insurance) | plan | ch. 15 |
| `sevenk` How well is k known? Seven public portfolios | plan | ch. 15 |
| `related` Related work | part | credit is given chapter by chapter ("Sources and credit"), so each chapter takes its part |
| `open` Open directions | part | each chapter has "What is open"; items without a chapter are to be sorted before the paper is archived |
| `conclusion` Conclusion | plan | ch. 15 ("From data to a model"); the rest is about the paper |
| `index` Concept index | out | the book gets its own index, if any |
| `notation` Notation | in | Appendix A |
| `studies` The simulation studies | else | `studies/LOG.md`; the book claims nothing on simulation alone |

## 3. Articles 2 and 3
| Article | Result | Status | Where, or why |
|---|---|---|---|
| 2 | `thm:split` The error of a fitted rule | part | the identity is stated in ch. 4, question "Scaling instead of shifting". Its use: ch. 12 |
| 2 | `thm:normal` Normal data | plan | ch. 12 |
| 2 | `rem:blendblup` Blend or best predictor, fitted | plan | ch. 12 |
| 2 | `prop:gain` Price against gain | plan | ch. 12 |
| 2 | `thm:limit` One threshold | plan | ch. 12 |
| 2 | `rem:skewed` Skewed claims, one cohort | plan | ch. 12 |
| 2 | `thm:switch` Switching against always fitting | plan | ch. 13 |
| 2 | `thm:skewed` Skewed claims, the whole portfolio | plan | ch. 13 |
| 2 | `thm:bsexact` The exact price for normal data | plan | ch. 12 |
| 2 | `thm:worth` The fitted rate against the average | plan | ch. 12 |
| 2 | `thm:unequal` Any volumes, known noise pattern | plan | ch. 12 |
| 3 | `lem:blup` Best unbiased weights, any target | in | `thm:linear` |
| 3 | `lem:vertex` Vertex form | in | `prop:line` |
| 3 | `lem:invvar` Inverse-variance weights | in | `prop:means`, `thm:linear` |
| 3 | `thm:price` The price of a restricted rule | in | `thm:price`, `thm:stairs`, `eq:pricequad` |
| 3 | `cor:free` When cohort means are free | in | uncorrelated noise: `prop:means`; with a shock: `prop:shockmeans` |
| 3 | `rem:shock` Proportional volumes are not enough under a shock | in | `prop:shockmeans`; the example where much is lost: ch. 3, "Before you trust the answer" |
| 3 | `ex:table` What the price is in numbers | out | the book has its own examples |
| 3 | `ex:hach` Hachemeister's states | plan | ch. 15 |
| 3 | `prop:cl` Chain-ladder ultimates lose nothing | plan | ch. 9 |
| 3 | `prop:bf` A Bornhuetter–Ferguson ultimate used as data | plan | ch. 9 |
| 3 | `cor:bfult` A year's ultimate with the credibility estimate as prior | plan | ch. 9 |
| 3 | `rem:pattern` A pooled pattern correlates the cohorts | plan | ch. 9 |
| 3 | `prop:volume` Volume w against w·p for a company's mean | plan | ch. 9 |

Article 1 stays (posted). Articles 8 and 10 are retired and need no lines: their content went to the paper and article 2, and is counted there.
