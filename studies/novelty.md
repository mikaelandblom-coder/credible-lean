# Novelty register: what we call new, and what has gone stale

One row per claim of novelty, whichever document makes it (owner asked, 2026-12-23). Rules and tag format: `scripts/novelty_check.py`.

**When prior art turns up:** (1) note it in `studies/literature.md`; (2) here: change *Status* and *Read*, set *Changed* to today, say what was found in *Note*;
(3) run `python3 scripts/novelty_check.py`: it names every place left to correct; (4) correct the wording there, or leave it on the list: the SessionStart line keeps showing it; set a tag's date only after its text agrees with this row.
A new claim gets a row and a tag in the same commit.

- *Status:* `not found` (searched, not found; never "is new"), `short step` (not stated in print, but a few lines from a named source), `known` (in print).
- *Changed:* the day the status or its reason last changed; a letter for a second change the same day (`2026-12-23b`). First registered 2026-12-23, so earlier changes are in the logs only.
- *Read:* how the closest work was read: `full`, `part`, `abstracts`. A `not found` resting on abstracts is weak.
- *Posted:* posted (frozen) articles that make the claim, `article@date compared`.

| Id | Claim | Status | Changed | Read | Posted | Note |
|---|---|---|---|---|---|---|
| N1 | The blend's factor for any positive definite `K`; when it leaves [0,1] (Findings 3, 17) | not found | 2026-12-23 | full | 1@2026-12-23 | Closest: Poon and Lu (2015) |
| N2 | Group levels with correlated noise, pair estimators (13) | not found | 2026-12-23 | part | — | Bühlmann and Moriconi (2015) |
| N3 | Exact price of the blend form, and when it is zero (18) | not found | 2026-12-23 | full | 1@2026-12-23 | Goldberger (1962) has the identity it sits in |
| N4 | Cost of ignoring correlation with an estimated mean, free of `τ²` (19, 20) | not found | 2026-12-23 | part | — | Stein (1999, §3.2), known means |
| N5 | The common shift is the best balance iff the blend is the BLUP; its loss otherwise (16, 18) | not found | 2026-12-23 | part | 1@2026-12-23 | Wang, Fuller and Qu (2008), read through two surveys |
| N6 | Per-pair count for unequal histories (9) | not found | 2026-12-23 | full | 1@2026-12-23 | Poon (2013) |
| N7 | Exposure-weighted pooling is weighted k-means; intervals (14) | not found | 2026-12-23 | full | — | van Rijn, Weber and Merz (2026); Fisher (1958) |
| N8 | Skewed claims make a variance per region under-price (35) | not found | 2026-12-23 | part | — | Wang and Fuller (2003), abstract |
| N9 | Sign of the noise-kurtosis cross term with estimated noise variances (38–40) | not found | 2026-12-23 | part | — | Chen, Lahiri and Rao (2025) |
| N10 | Tariff first, then experience, is one two-level BLUP (55) | not found | 2026-12-23 | abstracts | — | Copas (1983) and followers |
| N11 | Closed-form price of the fitted matrix blend against split slices (63) | not found | 2026-12-23 | abstracts | — | Datta, Day and Basawa (1999) |
| N12 | Split frequency × severity against totals; the bound outside the conjugate case (71–73) | not found | 2026-12-23 | abstracts | — | Diaconis and Ylvisaker (1979) |
| N13 | BF, CL and Benktander as one blend with exact `Z*`; estimating it from one triangle (76–80) | not found | 2026-12-23 | part | — | Mack (2000), Hürlimann (2009) |
| N14 | A pooled development pattern is read as a common shock by a fitted correlation (91) | not found | 2026-12-23 | part | — | Avanzi, Taylor and Wong (2016) |
| N15 | Bound on what a better level estimate can win held out (65) | not found | 2026-12-23 | part | — | Afshartous and de Leeuw (2005) |
| N16 | `k` within a factor two is safe against the average and own experience, whole portfolio (133, 134 (c)) | short step | 2026-12-23b | full | — | Two lines from Farebrother (1984), §10da. One cohort: Meyers (1985), Morris and Lysy (2012) |
| N17 | A fitted factor under a common shock: no condition on second moments suffices; the repair (135 (b)–(e)) | not found | 2026-12-23 | part | — | (a) is Brown and Cohen (1974) for normal data |
| N18 | One cohort against the average with the rule's own weights: `k̂ ≥ ¾k` (136) | not found | 2026-12-23 | abstracts | — | |
| N19 | Several level variances need only be misjudged alike (137) | not found | 2026-12-23 | abstracts | — | Counterpart for own experience: Tamaschke et al. (1997) |
| N20 | A whole estimated or damped covariance table against the average (131, 132) | not found | 2026-12-23 | abstracts | — | Pieces classical (§10cp, §10cq) |
| N21 | Bias of Bühlmann–Straub's `τ̂²` after a tariff fit; the GLM–credibility loop as one GLM (138, 139) | not found | 2026-12-23 | abstracts | — | Short search (§10cu) |
| N22 | Share of the gain lost by a wrong `k`, its bounds, and a range for `k` (141; paper §5, handbook; article 10, retired) | short step | 2026-12-23b | full | — | Family: Farebrother (1984); coordinates: Reich and Hodges (2008); one cohort: Mahler (1986), Meyers (1985) |
| N23 | Exact price of a `k` fitted on the same data, unequal volumes and correlation (142; article 2, Theorem 6.3; paper §5, handbook; article 10, retired) | not found | 2026-12-23 | part | — | Balanced: Peixoto and Harville (1986). Efron and Morris (1973) unread |
| N24 | One threshold for when a fitted rate beats the average, any noise covariance (129; article 2) | not found | 2026-12-23 | part | — | Advice known: Molina, Rao and Datta (2015) |
| N25 | First-order cross term of the plug-in for any `K` linear in its parameters, and the best fit (109–111) | not found | 2026-12-23 | part | — | Call it a generalization until Rao and Kleffe (1988) is read |
| N26 | Price of an omitted shared term as a maximum over contrasts (124) | not found | 2026-12-23 | abstracts | — | Haslett and Puntanen (2010–2013) |
| N27 | When a compression is free for a whole family of targets (120; article 3) | short step | 2026-12-23 | part | — | From Isotalo and Puntanen (2006), as article 3 says |
| N28 | Exact, distribution-free gap between the true and the mean stated error of a fitted BLUP (144) | short step | 2026-12-24 | part | — | Inequality: Zimmerman and Cressie (1992, Thm 3.2; Eaton 1985), no distribution. Exactly twice the price for normal data, complete sufficient unbiased fit, linear K (Thm 3.4; Harville and Jeske 1992). The exact shortfall for any design and law not seen. Basak et al. (2004) unread; §10dd |
| N29 | Fay–Herriot's `τ̂²` rises on average with estimated noise variances, truncation included (145) | not found | 2026-12-24 | part | — | DerSimonian and Kacker (2007) and Paule and Mandel (1982) read: monotone, convex spread; nothing on estimated variances' effect on `τ̂²` |
| N30 | One border for a tariff column for every target, credibility included (146) | short step | 2026-12-24 | part | — | Fixed effects, every linear combination: Magnus (1999, Thm 2.1), read, crediting Toro-Vizcarrondo and Wallace (1968), unread |
| N31 | Average or choose: the border (147) and half a standard deviation (153) | short step | 2026-12-24 | part | — | 147 known: Singh (2026, unread), Bates and Granger (1969). 153: Manski (2004, working paper) and Stoye (2009, preprint) treat bounded outcomes only; no variance-only bound there |
| N32 | Superfluous covariance parameters (148) and a fixed shrinkage of noise variances (150) for every world | not found | 2026-12-24 | abstracts | — | Two short searches (§10dc, §10dd) |
| N33 | Sign and size of the balance gap of the GLM–credibility loop for `p ≠ 1` (151) | not found | 2026-12-24 | part | — | Loop: Ohlsson and Johansson (2006) in part, their 2003 report in full, no remark on balance; Ohlsson (2008) and the 2010 book still unread |
| N34 | A shrunken noise variance has bounded relative regret iff its pull is bounded (155) | not found | 2026-12-24 | abstracts | — | Bounding the pull is known for means (Efron and Morris 1971, 1972) and robust variance shrinkage exists (Phipson et al. 2016, read in part, no risk bound seen); few searches (§10de) |
| N35 | Two-sided bound on a fit's weight error by its mismatch, and the mean mismatch (156) | short step | 2026-12-24 | abstracts | — | Perturbed normal equations; Finding 102 has the upper bound for totals |
| N36 | A distribution-free guarantee for a factor chosen by an unbiased error estimate (157) | short step | 2026-12-24 | part | — | Stein, Mallows; Li (1986, unread, through Xie, Kou and Brown 2012, read in part); sharper under normal data |
| N37 | Bounds on the stated error with a cut level variance or a refitted average (158) | short step | 2026-12-24 | abstracts | — | From Finding 144 (Zimmerman and Cressie 1992) |
| N38 | Any total in a two-way table is safe against the tariff when the level variances are misjudged alike; false for three factors (159) | not found | 2026-12-24 | abstracts | — | One search (§10df): papers on wrong dispersion matrices ask when the predictor stays best, not when it beats the mean; the tool is a discrete maximum principle |
| N39 | The GLM–credibility loop at fixed `κ` as alternating minimization of one Tweedie GLM: uniqueness and convergence for `1 ≤ p < 2` (160) | short step | 2026-12-24 | abstracts | — | Joint likelihood of a GLM with random effects: Lee and Nelder (1996); existence and uniqueness for an exponential-family chain ladder: Taylor (2015); Ohlsson (2008) unread (§10df) |
| N40 | Volume-weighted total of rates with several level variances against an average from the same data: safe if no level is overstated by more than twice as much as the noise; no margin for one cohort, but one it can compute (161) | not found | 2026-12-24 | abstracts | — | One search (§10dg): papers on wrong dispersion matrices ask when predictors coincide; own-experience half is ridge theory (Swindel 1976, Farebrother 1984) |
| N41 | The fitted portfolio factor's price bounded by a number of cohorts' noise set by the kurtosis, independent cohorts, no normality, reference and noise estimated from the same data (162) | short step | 2026-12-24 | abstracts | — | Oracle inequalities for normal data (Droge 1998; Giraud 2008; Arlot & Bach 2009; §10dg) are of the same kind and sharper |
| N42 | When shrinking noise variances pays with pool and weight from the same data: border, guarantee, sign turning twice with τ², unbiased error estimate for the whole fit (163) | short step | 2026-12-24 | abstracts | — | Estimate: Stein's and the chi-square identity; Jing, Li & Pan 2016 (unread) closest; the sign change was not found |
| N43 | Bühlmann–Straub's `τ̂²` and one-step MINQUE give credibility an unbounded price, any noise law; Fay–Herriot's keeps it below four times own experience if the noise is not overestimated on average (164) | not found | 2026-12-24 | abstracts | — | Minimaxity of empirical Bayes rules with unequal variances, normal noise: Shinozaki and Chang (1993, 1996), unread and closest; Tan (2016) says such rules can deteriorate (§10dh) |
| N44 | Error of Fay–Herriot credibility given the levels, normal noise: the implicit root adds between 0 and 4 noise units for any covariance and design; stated error on average at most 4 too large (165) | short step | 2026-12-24 | abstracts | — | Stein's identity; Shinozaki and Chang (1993, 1996) may contain the case of independent cohorts (§10dh) |
| N45 | Three crossed factors: no safe range of variance errors against the tariff; variances understated by at most a factor two, noise right: the largest loss over all numbers of factors is 1/8 (166) | not found | 2026-12-24 | abstracts | — | The cap is Kantorovich's constant (Finding 152); one search on wrong variance components in crossed models (§10dh) |
| N46 | A `k` chosen by the unbiased score costs at most a constant times `√J` cohorts' noise against the best `k`: four moments, average and noise variance from the same data, explicit constant (167) | short step | 2026-12-24 | abstracts | — | The order is Kneip's (1994, unread) for known variance and light tails (§10di) |
| N47 | Lower bounds: choosing one `k` costs at least of order `√J` under normal noise; over all claims laws no rule on the own means has a smaller guaranteed price than own experience (168) | not found | 2026-12-24 | abstracts | — | The two-point method is standard; eight searches (§10di) |
| N48 | The mean error has one valley in `k` if the volumes are within a factor four, and beyond four it can have two (169) | not found | 2026-12-24 | part | — | Two valleys are known for ridge regression: Yilmaz & Heckel 2022; the border was not found (§10di) |
| N49 | Own noise variances break the factor four of Fay–Herriot credibility; one scaling of all adjustments, or a limit per cohort, restores it for any fit and claims law (170, 171) | short step | 2026-12-24 | abstracts | — | The limit per cohort is Efron & Morris's (1971, 1972) (§10di) |
