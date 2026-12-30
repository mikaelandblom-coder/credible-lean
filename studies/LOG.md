The log of all numbered simulation studies (index below); scripts and outputs are in
`runs/`. It began as the damping study (formerly `damping-theta.md`). Its first part was
absorbed into paper §7 and §8 on 2026-11-16.

# Damping θ and the common-covariance fit: a numerical study

2026-11-14. Script: `studies/runs/damping-theta.js` (run `node studies/runs/damping-theta.js 1000 tau`;
output in `runs/damping-theta.out.txt`). It uses the app engine's world (motor by region, skewed draws,
σ = 6, 500 vehicle-years per region and year, volume spread 1) and its fits, with the same
1000 draws for every column (common random numbers). Entries: exposure-weighted MSE of the rates
relative to the floor (100 = best blend with known parameters).

The study findings are numbered S1, S2, … (cited as "finding S19" in `studies/` and `app/`), so
they do not clash with the numbered findings of `FINDINGS.md`. Each carries a label for how far it
can be trusted if the simulated world changes:

- *[exact]*: follows from a formula in the second moments or a proved theorem; no simulation,
  holds for any noise law with those moments (the numbers still depend on the worlds chosen).
- *[theory]*: the direction or mechanism follows from a known result (cited in the finding);
  the size is numerical.
- *[numerical]*: observed in the simulated worlds only, within Monte Carlo error (1000–2000
  draws). It may change with the world model, the noise law or the fits.
- *[hypothesis]*: a proposed explanation, not checked separately.

Each observation the paper cites ends with a *General:* line: whether a statement for every world
covers it (*proved*, with the handbook result or Finding), covers part of it (*partly*), contradicts it
(*refuted in general*), is still to be found (*open*: a candidate target), or is not expected (*none*:
about one data set or the study design). The paper's Appendix D shows it (`scripts/paper_studies.py`).

A finding with two labels has parts of both kinds; the text says which part is which. Statements
about the floor (true `K` and `τ²`, fixed weights) are linear rules, so they can always be computed
exactly (`runs/exact-balance.js`) and should be, rather than simulated.

## Index (S1–S67)

One row per observation: number, script (output in the matching `.out.txt`), headline. Later chats
continue the numbering here; the full text and its trust label are below.

| S | Script | Headline |
|---|---|---|
| S171 | `runs/uzb-cotton.js`, `data/uzb/cotton-region.csv` | Practice (literature §10ai-2, Finding 50), **cross-region correlation of annual cotton loss costs, 13 Uzbek regions × 15 years (2010–24, siat.stat.uz 1.03.03.0073), paper's recipe (linear trend, θ = 90 %)**: the paper's EPV 0.00537, VHM 9.73e-5, plain Z 0.214 and Surkhandarya T₀ 7.94 % reproduce; the S106 pair estimator (unit weights) gives mean ρ̂ = **0.75** (78 pairs, year bootstrap 5–95 %: 0.25–0.93; permutation null 0 ± 0.03), so the correlated Z = n/(n + v₀/a) = **0.80** (bootstrap 0.42–0.95; 0.58 with the covariance share 0.47 instead of the correlation), against plain 0.21; 80 % of region-years have no loss, so ρ̂ is that of rare common-shock years (2016–20, 2024), not of a smooth year effect; same direction at 85 % (Z 0.34 → 0.89) and 80 % (0.41 → 0.91, 42 of 78 pairs undefined) |
| S172 | `runs/uzb-grain.js`, `data/uzb/grain-region.csv` | Practice (literature §10ai-2, Finding 50), **grain analogue of S171** (13 Uzbek regions × 15 years, siat.stat.uz 1.03.03.0009, θ = 90 %): the paper's `VHM < 0`, `Z = 0` reproduces (`VHM −1.08e-5`), and a common year shock explains it: mean pair ρ̂ = **0.50** (78 pairs, year bootstrap 5–95 %: 0.09–0.79; permutation null 0 ± 0.03), year means carry 41 % of `EPV`; removing the year mean flips `VHM` to +7.4e-6; correlated Z = **0.36** (0.11–0.87; 0.19 with covariance share) against plain 0; 15 % of region-years have a loss, 13 of 13 regions in 2018 alone; at 85 % plain 0.13 → 0.55 (45 of 78 pairs), at 80 % 11 regions have no loss, so nothing is estimable |
| S173 | `runs/uzb-hetvar.js` | Practice (literature §10ai-2, Finding 50; S171/S172), **per-region Z for the Uzbek cotton and grain series (θ = 90 %) with unequal region variances in the correlated model (S106's pair estimator, engine `fitVC`, MINQUE τ̂²)**: the app's credibility step for the variances finds no spread (cotton β̂² = 0, so every σ̃ⱼ² = the pooled 0.00537 and **Z = 0.58 in all 13 regions**, S171's covariance-share value; the raw σ̂ⱼ² range 818×); in grain it finds a little (σ̃ⱼ² 14×) and τ̂² falls to 0, so Z = 0 (pooled 0.19); raw own σ̂ⱼ² (no smoothing) give ρ̂ 0.71 / 0.49 and τ̂² = 0, Z = 0 in both crops; the region variance tracks the region mean (rank correlation 0.95 cotton, 0.91 grain: a censored loss cost), so unequal variances absorb the VHM; bootstrap 5–95 % of own-σ̂ⱼ² Z spans 0 to 0.2–1 by region: **per-region Z is not estimable from 15 years here**, only the pooled 0.58 / 0.19 are stable |
| S174 | `runs/uzb-levelz.js` | Exploration (S173, S115, Finding 69; literature §10by), **per-region Z for short, zero-heavy loss costs that does not read level differences as noise** (Uzbek cotton and grain, θ = 90 %): why S173's own variances give `τ̂² = 0` (Finding 116: a nonnegative series with `k` loss years of `n` has `n·L̄²/s² ≤ k(n − 1)/(n − k)`, every region here at `t² ≤ 4.3`); the fix: a level index from the uncensored detrended yield ratio (`s_R`, rank correlation with `L̄ⱼ` 0.98 cotton, 0.86 grain), prior level `mⱼ = c·s_Rᵃ` by log-link moment equations (`a` 2.1 / 2.4), Ohlsson–Johansson ratio units `L/mⱼ` with volumes `mⱼ^(2−p)` (`p̂` 2.0 / 2.7 → 2) in corrBS with one pooled variance: the level is carried by `mⱼ` (rates 0.6–8.3 % cotton against pooled 1.2–5.7 %), the leftover relative spread `Var U` is 0, so Z on the loss cost is 0 (bootstrap 95 % ≤ 0.63; `τ̂² > 0` in 30 % of draws); held-out years tie every method within 0.5 % except own variances (+12 % / +9 %); resampling world (truth = full-data `L̄ⱼ`): own mean 82 / 95, synthetic `mⱼ` 85 / 97, level-credibility 94 / 100, own variances 459 / 372 (pooled = 100) |
| S175 | `runs/levelnoise-bias.js` | Review B2 (Finding 117; S173, S174, Findings 69, 116), **does the fitted portfolio level stay unbiased when the noise variance grows with the level (σⱼ² ∝ μⱼ^p, p = 0–2) and the levels are skewed (lognormal / gamma, mean 1, CV 0.8), unequal volumes, J = 10 / 30, T = 6 / 12**: the app default corrBS (per-cohort credibility-weighted variances) is **biased low by 8–18 % of the level** for p ≥ 1 (aggregate premium −5 to −15 %, top third of cohorts −50 to −75 %), not shrinking with J (30 cohorts: −11 to −18 %); one pooled variance (`vcP`) and BS are within ±2 % at every p; the oracle with the *true* per-cohort σⱼ² is as biased (−15 to −24 %) and the oracle with the true pooled `E σⱼ²` is not, so the cause is weights that see the level, not estimation noise; τ̂² is a minor channel (the true τ² removes at most 4 of the 8–18 points); two-fold cross-fitting over years removes only part (−4 to −17 %); pooled variance plus a prior level (ratio units) keeps the pooled level (±2 %) and halves the per-cohort MSE (0.22–0.45 against 0.46–0.59 in units of τ²) |
| S176 | `runs/levelnoise-tilt.js` | Finding 117 (S175; `Core.Estimates.integral_randomLin_tilt_sub_nonpos`), **does the proved tilt formula `E μ̂ − μ = E(Σⱼ bⱼμⱼ − Σⱼ aⱼμⱼ)` give S175's oracle bias with no noise at all, and how good is its first-order term**: noise-free, from levels and volumes only, −14.7 / −18.8 / −20.5 % (J = 10) and −15.4 / −19.5 / −21.2 % (J = 30) at p = 1 / 1.5 / 2, against the simulated oracle −15.3 / −19.6 / −20.3 and −16.0 / −19.2 / −20.8; the first-order term `−p E[Σ aⱼ(1 − zⱼ)] Cov(ln μ, μ)` is right at p = 0.5 (−9.3 against −8.2) and overshoots at p ≥ 1.5 (weights saturate) |
| S177 | `runs/article1-sim.js` | Review (owner, 2026-12-16; article 1 §9 and Example 5.6), **do the article's error formulas describe raw period data with skewed noise, under fixed correlation (M2) and under a common shock**: 8 worlds (2 examples × M2/shock × volume ×1/×4), 40000 draws each, gamma noise and levels; blend, BLUP, Bühlmann–Straub, clipped blend, common shift and best balanced correction for each cohort: **144 comparisons, largest deviation 2.0 standard errors** (the tables of §9 and the 15 % of Example 5.6 reproduce); balance of γ* holds to 1e-14 on every draw. Fitted (Theorem 6.1, θ = 0.5, J = 3, T = 4 / 12): fitted blend and BLUP cost 1.0–1.4× (E1) and 1.3–2.8× (E2) the known-parameter errors, and the fitted BLUP is not better than fitted BS for the two noisy cohorts of E2 |
| S178 | `runs/group-thinning.js` | Exploration (PLAN Parked "Choosing cohorts from data by data thinning"; S96): **Poisson-thinned folds** (cut on fold 1, blend on fold 2, ε = 0.3 / 0.5 / 0.7) against S96's held-out-year choice and one group, S96's 72 worlds as Poisson counts plus two calendar-year-shock worlds: thinning beats one group in 0 of 72 worlds (fold-2 fit, any ε) and 5 / 5 / 7 (refit on all counts), worse in 56–72; S96 had 16 (7 + 9). Verdict: stop, no Finding, no app step |
| S179 | `runs/article3-numbers.js` | Evidence for article 3 (Finding 92; Findings 23, 89, 113; `paper/journal/a3/article.tex`), **every number of the article recomputed, and its identities checked on random instances**: the price of aggregating cells to cohort means in 6 two-cohort worlds under (M2) and under a common shock (S) (Finding 92's table reproduced: 3.40 / 19.78 / 152.36 % for crossing shares (1,4;4,1) at ρ = 0.3 / 0.6 / 0.9; **under (S) proportional volumes are not lossless**, 2.0–3.9 % at c = 0.3 / 0.6, constant volumes are); the exactness criterion of Theorem 3.1(iii) held in every world; Propositions 5.1, 5.2 and Corollary 5.3 hold to 1e-8 on 200 random cell models |
| S180 | `runs/article2-numbers.js` | Evidence for article 2 (`paper/journal/SERIES.md` row 2; Findings 23, 38, 108–110, 115; Handbook res:estimation, res:damped), **the estimators, the repair and the error split on raw period data** (J = 6, T = 6 and 24, unequal histories and volumes, (M2) and a common period shock, normal / gamma(2) / t(5) / Lomax(5) levels and noise, 100 000 draws per world): the unbiased estimators of `Ĉ`, `ŝ²`, `τ̂²`, `K̂` are unbiased (1104 entries, max \|z\| 2.94, none beyond 3); raw `K̂` is not PD in up to 18.9 % of draws, damping θ ≤ 0.8 makes it PD in every draw, though with ragged histories the estimated correlation table is never PSD (res:damped's hypothesis), only `λ_min > −(1−θ)/θ`; the error split adds up and `E A²` equals the formula, but the first-order price `g₃` is 0.5–50 × the simulated one; **the cross term is ≈ 0 for normal laws and −11 to −60 % of the known-parameter MSE at the smallest cohort for gamma, t, Lomax; with Lomax(5) the fit beats the known-parameter linear BLUP at the smallest cohort** |
| S181 | `runs/article3-realdata.js` | Evidence for article 3 (S179, S126/S131, Theorem 3.1, Proposition 5.1), **real-data illustration, at fitted moments**: Hachemeister (5 states × 12 quarters), the fitted correlated model (ρ̂ = 0.33) taken as true cell model (M2): the price of the best rule on claim-weighted state means over the best rule on the 60 cells is **0.08–0.10 % of the cell error** (0.04–0.05 % more typical error) for each state as target, and exactly 0 with BS fitted (ρ = 0); the test of Theorem 3.1(iii) agrees in all 10 cases; state claim shares drift ≤ 3.3 points and never cross, own volume CV 0.08–0.12. CAS wkcomp paid (83 companies, p₁ = 0.24 … p₉ = 0.99), BS on chain-ladder ultimates with volume w·p: dropping the latest 1 / 2 / 3 / 5 years costs 2.3 / 8.2 / 17.9 / 51 % of the level error, entering them as if mature (volume w) 14.9 %; the noise check shows the youngest year (a = 1) less noisy than ν/(w p) says (ν̂ 0.19 against fitted 0.44) |
| S182 | `runs/article3-heldout.js` | Evidence for article 3 (S181, Theorem 3.1), **held-out quarters on Hachemeister, at fitted moments**: `E.fitVC` on the first k = 4 / 6 / 8 quarters, fitted 60-cell covariance (M2), target = each state's claim-weighted mean of the held-out quarters: the `fitVC` rule on state means costs 0.19 / 0.22 / 0.09 % more expected error than the cell predictor under the fitted model (S181's price, best rule on means, full fit: 0.08–0.10 % of the level error); realized against the actual held-out means the cell predictor wins by 2–6 % of the squared error, 5 states, one split; plus the S181 a = 1 noise check read, not tested |
| S183 | `runs/article3-bootstrap.js` | Evidence for article 3 (S181, S182), **bootstrap of S181's by-seen-lag noise check over the 83 companies, and the a = 1 estimate by company size**: ν̂(a = 1) = 0.185 has a 95 % interval 0.09–0.29, outside the fitted 0.44 (0.00 of 2000 replicates reach it); the low value is largely company size: ν̂ rises with premium at every lag (terciles about 0.03 / 0.2 / 0.9), so the volume rule ν/w is too noisy for small companies; within large companies a = 1 is still lower (0.27 against 0.9–1.3). Not tested: a model for the noise's dependence on size. |
| S184 | `runs/article3-sizenoise.js` | Evidence for article 3 (S181, S183), **size-dependent noise `ν₀/(w^κ p)` in the immature-years model, fitted, and S181's prices re-run with it as the true model**: κ̂ = 0.34 (95 % company-bootstrap interval 0.26–0.43; κ = 1 and κ = 0 both excluded), so the noise of an ultimate falls only like `w^0.34`, not `w`. The prices barely move: dropping the latest 1 / 2 / 3 / 5 years 2.49 / 8.82 / 18.83 / 52.86 % (S181: 2.27 / 8.15 / 17.92 / 51.22), young years entered as mature 16.96 % (14.85); the new cost is ignoring size: the constant-ν rule `w p` is 21.95 % worse than the best rule (39 % at κ = 0). |
| S185 | `runs/article3-sizeheldout.js` | Evidence for article 3 (S181, S184), **held-out ultimates for the size-dependent noise `ν₀/(w^κ p)`, and size in τ²**: fit on accident years 1988–92, score on 1993–97 (chain-ladder ultimates, 75 companies; κ̂ = 0.49 on the training years, bootstrap 0.37–0.61): the `w^κ p` rule is **5.4 % better per company** (median over 1000 company-bootstrap refits, interval −15.5 to +3.3 %, better in 89 % of replicates; −12 % in the smallest size tercile, +4 % in the largest) but **1.7 % worse premium-weighted** (interval −2.1 to +8.3 %, better in 23 %): the gain is small companies, not shown to be real; a size trend in τ² is there (τ̂² ∝ size^−0.30, LR 4.4 vs 3.8, bootstrap 0.10–0.50, only once the noise is size-scaled) and does not improve held-out error (R3 +0.35 %, R4 against R2 −1.0 % per company) |
| S186 | `runs/article3-sizeheldout.js` | **S185 repeated with training 1988–90 and 1988–94** (same script, `NTR` = 3, 7; NTR = 5 reproduces S185): the size pattern is stable, the totals are not. `w^κ p` against `w p`, smallest / middle / largest size tercile, per company: **−12.4 / −1.3 / +3.8 %** (train 88–92), **−12.9 / +7.1 / +6.8 %** (88–90), **−29.8 / −11.7 / +7.6 %** (88–94): small companies gain in every split, the largest lose in every split (bootstrap share better 8, 11, 7 %); premium-weighted `w^κ p` is worse in all three (+1.7, +4.9, +7.9 %, interval excludes 0 only for 88–94). κ̂ = 0.49, 0.37, 0.34. The per-company total moves with the split (−5.4, +0.2, −19.2 %) |
| S187 | `runs/article3-sizeclass.js` | Evidence for article 3 (S185, S186), **a middle rule between `w p` and `w^κ p`, fitted on the training years only**: exponent `κ_S` (fitted on the smaller half by training mean premium) for companies at or below the training median size, 1 above (weights `(w/c*)^k p`, continuous at the median). Same three splits. Premium-weighted it is a hair better than both in every split (vs `w p` −0.2 / −1.2 / −0.2 %, vs `w^κ p` −1.9 / −6.9 / −7.8 %), but against `w p` the bootstrap interval holds 0 each time (better in 64 / 78 / 64 % of replicates): the large companies no longer lose, the small ones keep only part of the gain (smallest tercile −7 / −13 / −9 % against `w p`, `w^κ p` −12 / −13 / −30 %); per company it beats `w p` (−4.0 / −7.3 / −5.9 %) and `w^κ p` only once (−7.9 % in 88–90) |
| S188 | `runs/article3-sizecurve.js` | Evidence for `notes/size-exponent.md` (S185–S187), **two noise exponents, within a company and between companies**: fitted jointly on the training years, within `κ_W` = 1.05 / 0.87 / 0.95 (bootstrap intervals contain 1), between `κ_B` = 0.44 / 0.33 / 0.29; swapping the parts of R1 `w p` and R2 `w^κ p` shows R2's small-company gain is all in `z` and its large-company loss all in the within-company weights (+4.4 / +7.3 / +6.8 %); R6 (`w p` within, size in `z`: weights `c^(κ_B−1) w p`) against `w p`: per company −7.0 / −1.1 / −21.5 %, premium-weighted −0.2 / +1.6 / −0.6 % (intervals contain 0), largest tercile −1 / −1 / −0 %; both rules over-credit large companies on held-out years (scale of `z` 0.3–0.8) |
| S189 | `runs/sizeexp-theory.js` | Evidence for `notes/size-exponent.md`, **price of a wrong noise exponent by size, synthetic** (J = 75, n = 5): exact three-term split `MSE* + (τ²+N*)(z−z*)² + z²(N^v−N*)` matches Monte Carlo (worst gap 2.1 %, MC error); under a correct power law the fitted exponent wins in every tercile (sd of κ̂ 0.051 normal, 0.074–0.077 gamma(2), formula `√((2+γ₂)/(J(n−1)s_ℓ²))` 0.051 / 0.081), ties at κ = 0.97; S187's curved law with constant premiums does not make it lose for large companies; with premiums moving within companies (log-sd 0.4) and noise 1/w within, c^−0.4 between, `w^κ` loses its large-company gain (−0.3 % vs −3.6 %) and R6 beats both in every tercile |
| S190 | `runs/article3-midtercile.js` | Evidence for article 3 (Gemini review B) and Finding 122, **why R6 (`w p` within, size in `z`) loses +10 % against `w p` in the middle tercile of the 1988–90 split (S188)**: spread over the tercile (16 of 24 companies worse, largest 33 %, without it +7.1 %, without the two largest +5.4 %); the training deviations of the middle tercile do not predict the held-out ones (slope −0.03; per held-out year −0.29 to −0.14 in 1992–95, positive in 1991, 1996–97); in that split the whole triangle persists weakly (held-out scale of R6's `z` over all companies 0.40, against 0.92 and 1.57 in the longer windows; R1's τ̂² 0.0106 / 0.0074 / 0.0047 falls with the window). Parametric bootstrap under fitted R6 (B = 2000): without drift the middle tercile loses ≥ +10.2 % in 5 % (normal and gamma(2)), its slope ≤ −0.03 in ≤ 1 %; with a level drift ρ = 0.40 (the split's own) median +4.9 %, ≥ +10.2 % in 26 %. Reading: a systematic weak persistence of 1988–90 deviations (drift moves the best factor to ρz*, Finding 122), which costs most where R6 raises a factor R1 already has moderately close (the middle sizes), plus tercile noise; not a defect of size in `z` |
| S191 | `runs/article3-yeareffect.js` | Evidence for article 3 (Section 5) and article 8 (open question "the youngest ultimates"), Finding 123, **the lag-1 gap (0.19 against 0.44) split by company size, and four noise models**: not composition (lag-1 mean re-weighted to the all-rows size mix 0.179); the gap is in the largest tercile only: mean rescaled noise at lag 1 over lags 7–10 is 0.72 / 0.95 / **0.25** (smallest / middle / largest; bootstrap 0.27–1.62, 0.24–2.36, **0.10–0.46**); the power law `ν₀/(w^κ p)` (p cancels) predicts 1.23 / 1.11 / 1.10, a year deviation `c + φ/(w p)` predicts 0.80 / 0.47 / 0.32 (φ̂ = 0.041, ĉ = 0.023, c > 0 in every replicate); by deviance the two tie (2102 / 2112), `c + ν₀/(w^κ p)` fits best (2071, κ̂ = 0.58). Reading: in large companies the noise of an ultimate about the company level is almost all a year deviation that the chain-ladder projection carries whole, so a young year's ultimate is about as noisy as a mature one's (Finding 123: lag ratio `(Ap+B)/(A+B)`, share of the year part 0.99 in the largest tercile) |
| S192 | `runs/article3-yearprice.js` | Evidence for article 3 (Section 5) and article 8 (Section 4), Finding 123, **S181's Part 2 prices with a year effect in the true model, by size tercile**: dropping the latest 1 / 2 / 3 / 5 years costs 7.4 / 17.4 / 29.6 / 64.7 % under S191's M2 (S181: 2.3 / 8.2 / 17.9 / 51.2), largest tercile 7.8 / 18.0 / 30.6 / 66.8 (S181 2.8 / 10.1 / 22.7 / 67.3); entering young years as mature 0.6 % (S181 14.9), largest tercile 0.2 (17.2), smallest 5.7 (4.1); the weight of a lag-1 year relative to a mature one is 0.87 at the median largest-tercile premium (0.33 smallest); the same signs under M3, and with A ∝ 1/w within a company (best fit, deviance 2025) |
| S193 | `runs/article3-pattern-size.js` | Evidence for Finding 91 (vii) (article 3, Remark 5.4; review 2026-12-21 B), **size of a pooled fitted pattern's error against the volume rule `w p`**, CAS paid, first-order `Γ` at S181's fitted moments, no simulation: per company the youngest year's pattern variance is at most 1.5 % of its own noise (median 0.03 %), the Hadamard parts below 0.1 %; the shared part's spectral `ε` is 0.33 (additive increments; 0.93 under `Γ^CL`), because the shared error is commensurate with a whole accident year of the portfolio (0.076 for the youngest); bound: price of keeping `w p` ≤ 0.25 × the pattern's own cost; incurred not applicable |
| S194 | `runs/article3-pattern-price.js` | Evidence for Finding 91 (vii) (b)–(d), **exact price of keeping the volume rule `w p` under a pooled fitted pattern**, CAS paid, S181's fitted moments, dense solves (746 cells, one per company): price / MSE median 0.010 % (max 0.22 %) under additive increments, 0.15 % (max 3.3 %) under `Γ^CL`; own-year proportions move ≤ 0.7 % / 2.0 % in total variation; new weights are exactly `w p` times one period tilt common to all companies; the smallest companies still pay a floor (no per-company bound on the price); the `T`-dimensional price formula matches to 10⁻¹⁰ |
| S195 | `runs/shared-term-price.js` | Exploration (Finding 124; `notes/shared-term-price.md`), **the shared-term price at its other instances**: two extensions of `Core.isGreatest_predMse_sub_blup_add_sandwich` (any design; a target that loads the term) match exact prices to 10⁻¹¹ in 329 random worlds; CAS paid: a common accident-year effect is in the data (`ĉ = 6.6 ×10⁻³ > τ²`, the underwriting cycle), and ignoring it with one collective mean costs median 1.3 %, max 20 % of the MSE (iid form); a calendar-year inflation shock at sd 5 % costs median 0.2 %, max 3.4 %; crossed table: a one-way model loses nothing for row targets when balanced, 7 % unbalanced |
| S196 | `runs/shared-term-refit.js` | Exploration (Finding 124), **S195's common accident-year effect with the model refitted**: moments and REML agree on a common variance 7.7–8.8 ×10⁻³ (iid), ν drops 0.44 → 0.23–0.26; AR(1) fits φ = 0.88–0.98; the price of ignoring it is median 0.9–10 % of the MSE and max 3–24 % across iid/AR(1) and two noise models (best fit, with a size-independent company-year part δ: median 0.9 / 1.8 %, max 11 / 3 %, largest company ≤ 1.6 %); a mean per accident year costs median 0.1 % with no effect present |
| S197 | `runs/combine-features.js` | Exploration / decide (thesis proposal, sec. "Combining extensions"), **which features to fit together on a card portfolio**: trend, frequency × severity, layers and young months, all 32 fits, J = 5/20/80 cards × Y = 2/3/5 years × 8 scenarios, against the oracle with true moments; with J ≥ 20 and a trend larger than its standard error, all together is best or near (median 46 % / 13 % above the oracle against 227 / 220 % for totals on developed months); with J = 5 no trend; adding the trend pays about iff γ > sd(γ̂) (779 of 864 pairs); one slope per layer is unusable |
| S198 | `runs/nested-selection.js` | Exploration / decide (thesis proposal, sec. "Comparing models on data"; `notes/model-comparison.md` §4), **does nested model selection work at card-portfolio size**: five S197 fits, J = 5/20/80 × 5/8/12 years, eight worlds (four simulated from fitted models, a yearly shock, two breaks); the nested score is unbiased for the choosing procedure but overstates today's error (median 33–149 %) and does not exist at 5 years; the winner's own score is optimistic by at most a quarter of the level error in the median; choosing costs 28 % of the best fit's error in the median (worst 1380 %) against 0 % (419 %) for always the full fit, and helps exactly where the full fit's structure is wrong |
| S199 | `runs/combine-features.js --layer-trend` | Exploration (S197's per-layer trend), **claim-inflation slopes per layer shrunk toward one common slope** (one scoring step, sandwich covariance, moment τ²; nothing hand-set): it removes the blow-ups and beats unshrunk per-layer slopes, but for the card **total** never beats one common slope (which is exactly right there); for pricing **one layer** per-layer slopes are best for the bottom and middle layers, common or shrunk for the sparse top |
| S200 | `runs/article2-price.py` | Evidence for article 2 §6 (Findings 37–40, 45, 49, 94, 108–110, 115; new 126, 127), **the price of fitting recomputed**: closed forms against the general fourth-moment formula; exact against first-order price of balanced BS on normal data (factor `(J−1)/(J−3)`; truncated far below it at small `z`); normal data with a rule on cohort means can have a nonzero cross term |
| S201 | `runs/article2-worth.py` | Evidence for article 2 §7 (Finding 128), **when the fitted rate beats the portfolio average**: closed-form threshold in `z` (T = 5, untruncated 0.47 / 0.37 / 0.23 for J = 6 / 10 / 30; truncated 0.30 / 0.25 / 0.18), unchanged by equal correlation or a common shock; with unequal volumes a fit that models the correlation never crossed above it (48 worlds), the classical fit did in 3 |
| S202 | `runs/worth-any-k.py` | Exploration, **one threshold for any portfolio (conjecture)**: near `τ² = 0` price/gain of the truncated fit tends to a function of `h = τ²/sd(τ̂²)` only, equal to 1 at `h = 0.84`; unequal volumes, common and regional shocks, skewed claims (J = 30–300) approach it from below on average over cohorts |
| S203 | `runs/worth-limit.py` | Finding 129, **the threshold proved, and testing for it does not pay**: ratios of single cohorts close in on `R(h)` as `κ → 0` (normal, volumes 1:30, shocks); a skewed counterexample for one cohort, visible at `J = 100 000`; switching to the average on an estimated `h` beats always fitting only for very small `h` |
| S204 | `runs/hospitals.py` | **Test first or always fit, on the 23 hospitals of Datta, Hall & Mandal (2011)**: compared on one footing, always fitting loses little at `τ² = 0` (0.0128 against 0.0105) and wins at their own estimate; their 20 % test is within 3 % of always fitting |
| S205 | `runs/worth-proof-check.py` | Separate check of the hand proofs of Finding 129 (Theorems A and C): identities, inequalities and the cut-off table reproduced |
| S206 | `runs/test-first.py` | **Test first or always fit with few cohorts** (balanced, normal, T = 5, exact by quadrature): a 5 % F test is better only for `z` below 0.22 / 0.19 / 0.12 (J = 6 / 10 / 30) and up to 27 / 22 / 14 % worse above; a 20 % test is at most 6 % worse |
| S207 | `runs/worth-table.py` | **Is the fitted rate worth it when the whole noise table is estimated?** Exact moments confirmed; with many cohorts it needs 3.4 periods per cohort, or a true `z` above 1/3 at one period per cohort; in typical worlds halfway damping beats the whole table in 103 of 108 cases |
| S208 | `runs/worth-damped.py` | **A damped estimated noise table: when does the fit beat the average, and which damping is best?** Halfway never loses for independent cohorts with known variances; best `θ` from 0.2 to 0.9 at the same `J/n` and size of correlations; choosing by leaving out one period is within 0.7 % of the best fixed `θ` on average, the app's rule 6 % off with mixed signs |
| S209 | `runs/katz-rule.py` | Exploration, **Katz's smooth rule against the truncated fit, limit problem of Finding 129**: better for `h > 0.64`, twice as costly at `h = 0`, same largest price |
| S210 | `runs/safe-factor-two.py` | **`k` wrong by at most a factor two: never worse than the tariff, nor than own experience**, any levels and noise; one cohort can lose to the *fitted* average |
| S211 | `runs/safe-models.py` | **Finding 133 by model**: never worse than the *volume-weighted* average cohort by cohort; one pattern per benchmark; groups, crossed, Kalman, shock, layers and BF, with the cases that lose |
| S212 | `runs/safe-fitted.py` | **`z` fitted on the same portfolio without the cohort itself**: safe iff its error about the right `z` is at most that `z`; a shared shock breaks the formula, fitting on differences between the others restores it |
| S213 | `runs/safe-shapes.py` | **One cohort against the fitted average; level variances misjudged separately**: `k̂ ≥ ¾k` is enough for independent cohorts; level variances within two of *each other* are safe against the tariff, each within two of the truth is not |
| S214 | `runs/glm-onepass.js` | **A log-link GLM tariff fitted on the same data: what one pass (GLM, then credibility) loses**: with few entities per cell the loss is `τ̂²` read far too low (0.1 × true at 2 per cell), repaired by a leverage correction; with many it is small (≈ 2 points at 30) unless volumes are very uneven, where the level weights matter; the 2004 loop underprices up to 5 % for `p = 1.5` |
| S215 | `runs/nfip-county.js`, `data/nfip/florida-county-year.csv` | **Florida flood insurance (NFIP), 67 counties × 16 years: Bühlmann–Straub against correlated-county fits, held out by year**: the correlated fits do not pay (app fit `τ̂² = 0`, i.e. the state rate; distance fit at BS or slightly worse); leave one year out, no method, BS included, beats the state rate beyond one standard error; county relativities hardly persist |
| S216 | `runs/nfip-zone.js`, `data/nfip/florida-county-zone-year.csv` | **Florida NFIP again, with a flood-zone tariff**: on S215's score (each year counts once) the zone tariff ties the state rate (100.1) and county credibility on top adds nothing beyond its SE; the zones' relativities flip between storm and dry years (A/X). With the year's total known and dollars scored (post hoc) the tariff gains 6 % (deviance 11 %), from 2022 and 2024 |
| S217 | `runs/article8-lag-year.js` | **Lag 1 or accident year 1997?** The low noise of the youngest ultimates is a lag effect (largest companies: ten-year ratio 0.37 [0.25, 0.51]), but the lag-1 projection carries about 65 % of a year's deviation, not all of it, and about half of that deviation is common to all companies |
| S218 | `runs/article8-safe.js` | **One noise level for all sizes against no credibility**: by fitted moments worse than the own mean for 38 of 83 companies [0, 71], never worse than the collective; held out, clear in one split of three; size in the factor helps the smallest third (one clear split) and not the middle third |
| S219 | `runs/article8-border.js` | **Where one `k` loses, and by how much at worst**: closed forms checked on a grid; the three-term split with any reference checked by simulation |
| S220 | `runs/article10-fitted-k.py` | **How far off is a fitted `k` on public data?** Fitted on 20 units, `k` is within a factor two of the rest's in 31–62 % of draws (seven portfolios, below half in four), yet the share of the gain lost is mostly small, except against the simple rate that is already nearly right |
| S221 | `runs/article10-k-error.py` | Exploration, post hoc: the error of a fitted `k` is typically several times what normal theory says (median 4 in variance, range 0.6 to 10), and one unit can carry it |
| S222 | `runs/article10-same-data.py` | **`k` fitted on the same data, the cohort included**: the exact normal formula holds in 54 of 54 comparisons; with skewed claims the portfolio loses less than it says, the largest cohort can lose more against its own experience |
| S223 | `runs/article10-heldout-loss.py` | **What a `k` off by two or four costs on later years**: too little power to confirm or refute the formula (10 of 12 wide intervals contain it); it misses for Schedule P workers' compensation, where a larger `k` than the fitted one was better |
| S224 | `runs/article10-numbers.py` | The closed-form numbers of article 10: loss by `z` and `r`, exact loss of a fit on balanced normal data, ranges for `k` |
| S225 | `runs/article10-range.py` | **How good is a bootstrap range for `k`**: from 20 cohorts it contains `k` in 87 % (normal levels) and 81 % (exponential) of cases, not 95 %, and misses with `k` below it; random halves of real portfolios often give `k` more than a factor two apart |
| S226 | `runs/article10-gain-refit.py` | Post hoc correction of S223: with the prediction refitted, the gain of credibility on later years is short of the model's beyond the error in 1 of 12 cases (Schedule P workers' compensation against the average), borderline in commercial auto |
| S237 | `runs/real-gain.js` | **Real data, exploration (results seen before the commit; all data used before): Bühlmann–Straub's held-out error is 73 to 106 % of own experience's on ten tables from five sources**, half of the intervals reach 100; the gain test of 179 cannot say yes there (20 to 322 usable cohorts), that of 185 says yes once, for a reason that proves nothing; volumes are 686 to 77,000 to one |
| S238 | `runs/level-drift.js` | **Real data (used before, new question; protocol committed first): no table shows a general movement of levels away from the average, but most cannot tell**: three of ten told, one of them (towards, CAS workers' compensation) also at 99.5 %, and that one has dull explanations → 187 |
| S249 | `runs/article1-v2.py` | Exact numbers for article 1, version 2: figure 1, the cost of cohort means with one cohort growing 20 % a year (0.16 / 0.91 / 6.94 % at `ρ` = 0.3 / 0.6 / 0.9), Bühlmann–Straub at the expected `τ̂²` (three cohorts: 1.59 against the bound 1.56), and the probability of a negative `τ̂²` |
| S250 | `runs/noise-projection.js` | **Projecting a coverage table in units of the noise (Finding 200): slightly better in the slices fit on independent noise, much worse there on coupled draws, worse in the layers fit: no default changed** (protocol first; first run broken by a reporting bug, rerun unchanged; the slices switch the rule asked for was withdrawn, post hoc) |
| S251 | `runs/article3-outside.py` | Reproduction of article 3's triangle figures from its text and the public CAS file: **all recompute after the description was completed** (four gaps); one figure was rounded wrong (27 % is 28 %); the later-years difference holds only at five unconverged rounds (−0.43; converged −0.41) |
| S271 | `runs/k-interval.js` | **The exact interval for `k` does not keep 95 % on skewed claims** (protocol first): below 93 % in 31 of 63 skewed worlds with 5 to 20 cohorts (lowest 75.6 %), and more cohorts mostly make it worse (56 % at 160 in the worst world); `E.kRange` is below 93 % in all 96 worlds compared, yet nearer 95 % than the exact interval in 16 |
| S270 | `runs/steady-pull-short.js` (+ `steady-pull-posthoc.js`) | **A pull rule for 2 and 3 years (`corrBS/5`: call the excess spread true when the volumes do not tell; protocol first): steady there and much better than `corrBS/4`, but does not pass; no default changed.** It loses up to 39 points to `corrBS/3` with skewed claims, equal true variances and equal volumes. "4 years or more is fine" (S268, post hoc) is not confirmed either: better on average, the same two bad worlds, and `corrBS/4`'s weight is not always steady |
| S269 | `runs/lgpif-glm-levels.js` (+ `-posthoc.js`) | **S99 again with the entity levels taken out of the year-aware factor (Finding 55 (D); protocol first): the factors do not move.** The level variance is estimated at 0 in every fold, so γ_Q is unchanged (0.553, × split 98.9; γ CV 98.4, difference +0.48 ± 0.65); a check without that estimate raised γ (0.644). *Post hoc:* even at S148's τ̂² no factor falls by more than 0.03 |
| S268 | `runs/steady-pull.js` | **A repair of `corrBS/3`'s pull with equal volumes (`corrBS/4`; protocol first): steady (*corrected by S270: not always with 5 years*), but does not pass; no default changed.** Its weight no longer depends on units, order or tiny volume differences; accuracy fails the protocol, chiefly with 3 years of data; the pooled rule for volumes that do not tell is far worse |
| S267 | `runs/switch-pulled-noise.py`, `.js` (+ four explorations) | **Own noise variances pulled to the pool, skewed claims (protocol first; Finding 208 (c)): the default `corrBS/3` loses to the average at small factors from about 100 cohorts, `BS/1` does not; with 30 cohorts or larger factors no failure.** Post hoc: rare losses can leave no border even when the total is kept; with equal or nearly equal volumes the pull's weight is not determined by the data |
| S266 | `runs/switch-estimated-noise.py` | **Always fit or test first with estimated noise variances, skewed claims (protocol first; Finding 208 (a), (b)): one pooled scale behaves as known variances, border 0.84; one variance per cohort fails** (price/gain 13, 259, 3,475 at 100, 1,000, 10,000 cohorts); pooled scale fails if large cohorts are noisier per unit |
| S265 | `runs/claim-lowers-rate.py` (+ one post hoc) | **A real claim almost never lowers its own group's rate enough to matter (protocol first; counts against candidate 5 of `notes/next-goal.md`)**: a rise of 5 % or more when the group's largest claim is taken away in at most 0.2 % of portfolios in all 54 worlds; any claim taken away (post hoc) at most 0.4 % |
| S264 | `runs/next-goal-checks.py` | **Exploration, no protocol: seven small checks for `notes/next-goal.md`** (a bigger claim that lowers a rate, merging equal levels, plain average against best weights, overlapping years, actual against expected claims, falling towers); no method ranked, no candidate passed the prior-art step |
| S263 | `runs/tiny-cohort.py` | **Counterexample found by a review, repeated on fresh draws: with skewed claims one very small cohort among many independent ones can lose by fitting at `h` = 1** (price/gain 1.61, 2.07, 2.38 at 100, 1,000, 3,000 cohorts; normal data 0.69, 0.66); S262's example in the unit of article 2, Theorem 5.2 |
| S262 | `runs/switch-skewed.py` | **Exploration: always fit or test first with skewed claims, independent cohorts, actual errors**: prices move towards the normal-data limits `ρ(h)`, `ρ_c(h)` as cohorts grow (100 to 10,000), slowly; a 5 % test helps at `h` ≤ 0.5 and loses at `h` ≥ 1 in every case (`notes/switch-skewed.md`) |
| S261 | `runs/three-choices.py` | **Exploration: a shared term left out, estimated freely or given credibility**: hand formulas match exact errors in 1,000 random worlds; a working covariance between ½ and 2 times the true one never lost to either simple choice (`paper/journal/next/article4-claims.md`) |
| S260 | `runs/tariff-factor.py` | **Check of hand proofs and hunt for counterexamples (protocol first; Finding 206): the bound for the loop's tariff held in 20,000 random laws; "one factor" fails with unequal `τ²`, a wrong `p` or large `τ²`**; the refit has the right limit in every case. Finite samples, all estimated: the refit wins at 50 entities per cell, and at 3 per cell it does not, and once loses |
| S259 | `runs/tariff-level.py` | **Exploration, one world: the loop GLM–credibility puts the whole tariff too low by about one factor, `1 − (p − 1)τ²`**, whatever the credibility. Scaling the prices to the total leaves a gap between classes and half of the extra error; scaling the *tariff* before the credibility step removes nearly all of it. By hand to first order, not proved |
| S258 | `runs/tariff-bus.py` | **Real data, exploration: the Swedish bus data for a tariff article.** Fetchable (CASdatasets), good for claim frequency; the loop's underpricing (Finding 151) does not show: `τ̂² < 0` for pure premium, and for severity it rests on one company. A negative binomial GLM is not the loop's limit when companies have buses in several age classes |
| S257 | `runs/total-spread-murders.js` (+ two post hoc) | **Real data for the stated error of a total** (protocol first; Finding 204; US county murders, not insurance): from the yearly totals it is less wrong than Bühlmann–Straub's own (log score −4.8 ± 2.0, 90 % interval holds 86.5 % against 60.5 %) but still too small; against the correlated fit no difference in score at 5 training years, better at 10; most of the gain over Bühlmann–Straub is had from a noise variance per county, without correlation |
| S255 | `runs/estimated-corr.js` | **Is a yearly shock estimated from few years worth modelling for the rates?** (protocol first; Finding 203): always fitting one with a loading per cohort fails the bar (41 better, 9 worse of 64 where it should win; limit 6), fitting it when it shows: 49 and 2; a plain year effect wins under equal shocks. The spread of the yearly totals is an honest error on average (Finding 204), its 95 % limit fails with rare bad years |
| S256 | `runs/estimated-corr-checkA.py`, `runs/estimated-corr-checkC.py` | Check of the by-hand formulas of Findings 203 to 205 with separate code: **one claimed border was false** (lost in 4,266 of 8,685 worlds where it promised a gain), one turns round when `τ̂²` is cut at zero; the exact formulas hold |
| S254 | `runs/tau-step.js` | **Should the default estimate `τ̂²` another way? No default changed** (protocol first): weights from the pooled variance beat it in 143 of 144 claim-count worlds (mean −16 points of the floor, −29 at 1 claim a year, −5 at 12) but lose in 89 of 164 worlds of S167's and S229's kind (mean +4.5, up to +34); real tables 7 better, 3 worse, mostly under 1 %, one veto. Eq. (39) much the same |
| S253 | `runs/whole-fit-tails.js` | Exploration (Finding 202), **the default's pull of the noise variances in the whole fit, 10 to 200 cohorts:** with about 2 claims a year and one in a hundred 30 times as large the default has 41 to 56 % more error than Bühlmann–Straub at 100 and 200 cohorts, with eq. (39)'s `τ̂²` none; with milder or 20 claims a year within 9 % |
| S252 | `runs/article3-outside-post.py` | **Post hoc, exploration, against our advice:** on later accident years, exposure `w` with one noise level beat the fitted year-part `w·p` rule (27.9 against 32.3, difference −4.45 ± 1.38), one falling market; 95 % intervals for article 3's two headline prices (1.5–2.9 %, 11.7–16.7 %) |
| S240 | `runs/random-fit-check.py` | Exploration (Findings 49, 195), **Bühlmann–Straub with its own random `τ̂²` against the best rule**: normal claims, equal volumes: at most 1.92 times the best in the grid (proved: `3 + ρ`); a small cohort beside a large one: hundreds of times; skewed claims can break the bound `max(own, 2·best)` proved for normal ones |
| S241 | `runs/blend-damped-check.py` | Exploration (Finding 196), **the app's blend on a table damped halfway loses to its own average in 2 of 24 rows, by under 1 %**; the blend around a credibility-weighted average never lost to its own, but its error is up to 34 % larger than the app's when cohorts are correlated |
| S247 | `runs/article3-weights.js` | Confirms audit numbers (protocol first, not blind; Finding 123, article 3): **with a year effect the rule "volume `w·p`, one noise level" costs 2.2 to 27.5 % over the best rule and is worse than plain volume `w` in 4 of 5 fitted models**; dropping the latest year from it still costs 3.5 to 4.7 % in all five |
| S248 | `runs/jackknife-errors.js` | **Extending the jackknife to the seven stated errors without one: none passes the rule set beforehand.** BS comes closest (bias gone: median stated/true 0.70 → 0.94; but worse for the data set in hand in 34 of 96 worlds, limit 19). Nothing added to the package |
| S246 | `runs/article2-audit-numbers.py` | Confirms audit numbers (protocol first, not blind; Findings 128, 129, article 2): **by largest relative loss the 5 % test beats always fitting** (30, 34, 41 % against 69, 79, 96 % for 6, 10, 30 cohorts, five periods); rare large claims make the price 17 times the normal one when the noise variance is known |
| S245 | `runs/rma-corn-bsy.js` | **Real crop data (used before; protocol committed first), Bühlmann–Straub with a year-centred noise variance (`BSy/1`, Finding 143) did not predict better than plain BS**: relativities 103.8 against 99.8 (pool = 100), difference 4.0 ± 2.6, and no better than the pool, although `τ̂²` is cut to 0 in 36 fits instead of 116 |
| S244 | `runs/own-variance-sizes.py` | Exploration (Finding 198), **claim sizes that move with the level turn the sign**: many small claims (dear) against few large ones (cheap), own noise variances, `τ²` known: rates +1.3 % too high with two cohorts, +2.7 % with 20 |
| S243 | `runs/own-variance-sign.js` | Exploration (Findings 35, 198), **the total of a fit with own noise variances**: with `τ²` known too low in 15 of 16 worlds (−0.7 to −48 %), +10.8 % in one (yearly volumes 20 to 1, hardly any real differences); the default `corrBS/3` too low in all 16 (−0.0 to −17.4 %) |
| S242 | `runs/random-fit-tails.py` | Exploration (Findings 195, 197), **the random `τ̂²` under skewed and heavy-tailed claims, two cohorts**: unbiased given the rest, worst found 2.39 times own experience (proved: 5/2); `max(own, 2·best)` broken by symmetric laws; with the kurtosis capped, broken from 6, not at 5 (a search, no proof) |
| S239 | `runs/expected-fit-check.py` | Exploration (Findings 49, 194), **Bühlmann–Straub at the expected `τ̂²` on equally correlated cohorts: largest cost found 1.635 at `J = 3`, `r = 0.5`, proved bound 4; the random `τ̂²` can cost more or less than the constant** |
| S236 | `runs/year-effect-score.js` | **`k` chosen with residual noise estimates (year's average taken off first, Finding 182)** passes its protocol by a hair: at a 20 % yearly shock better than the plain spread between years in 8 of 16 worlds (all with real differences between cohorts, by 4.5 to 16.7 points), worse in the other 8 (equal levels, by 0.9 to 3.4). One constant that keeps the total never hurts and hardly helps (−0.6 to +0.1 points) |
| S235 | `runs/own-score.js` | **`k` chosen by the score with each cohort's own noise estimate (Finding 175)** passes its protocol against the pooled one (better in 14 of 24 worlds with unequal noise, 11 of them with very skewed claims, worse in 5, −2.8 to +1.3 points), but both scores stay behind today's default in 22 of those 24 (own: mean +4.4 points) |
| S234 | `runs/budget-guard.js` | **Two limits with a guarantee for any fit (Findings 170, 171).** The budget for the total passes: at most 1.3 points worse than the default in 48 ordinary worlds, better in 30 of 32 with one far-out cohort (up to 190 points). The limit of two standard errors per cohort fails (up to 10 points worse in ordinary worlds) and is dropped as a general rule; no default changed |
| S233 | `runs/spread-guard.js` | **The larger of MINQUE's and Fay–Herriot's `τ̂²`** (Finding 164) fails its protocol: criterion (i) met (worse than the default by more than 5 points beyond 2 SE in three of 24 ordinary worlds), criterion (ii) not met (better in all 8 far-out worlds with volume spread 2); the rule is dropped and no default changed |
| S232 | `runs/one-weight.js` | **One fitted weight for the portfolio's noise variances** (Finding 163) passes the protocol's three criteria: against the default better in 21 of 40 fresh worlds, worse in 4, but the mean gain is only 1.6 points (−10.3 to +3.2), and where the variances differ it stays far behind the cap and the own-data weight; no default changed |
| S231 | `runs/pull-cap.js` | **A cap of one standard error on the change of each noise variance** (Finding 155) beats the default in 37 of 56 worlds and loses in 11 (mean −9.3 points), but costs up to 21 points where the variances are equal and histories short: the protocol's rule keeps the default |
| S229 | `runs/thesis-shape-default.js` | With the thesis's own σⱼ² spread (1/16–16) today's corrBS loses to the thesis's full damped fit in 6 of 8 worlds (mean 6.6 points): S92's variance step costs 15.2 points there, S167's MINQUE gives 5.6 back |
| S228 | `runs/gain-price-app.js` | The app's "corrBS g/p" (region variances only when they are worth their price) is worse than today's corrBS: +3.4 ± 0.4 points of the floor on average, worse in 16 and better in 0 of 24 worlds; always pooling +28.9 |
| S227 | `runs/vcw-corr-named.js` | S80 again with every fit named: the corrected Wⱼ still worsens the rates against the raw Wⱼ (+4.6 and +4.1 points on two seeds, 23 and 24 losses of 36), and shows no difference on average against today's default, the volume-based Wⱼ |
| S1 | `runs/damping-theta.js` | The best fixed θ grows with the correlation and with the data |
| S2 | `runs/damping-theta.js` | θ = 1 (no damping) is risky |
| S3 | `runs/damping-theta.js` | A shrinkage rule from data is near the best fixed θ |
| S4 | `runs/damping-theta.js` | The common-covariance fit (G1 as stated) breaks down when volumes differ |
| S5 | `runs/damping-theta.js` | A common *correlation* works best overall |
| S6 | `runs/damping-theta.js` | At ρ = 0, BS is still slightly better |
| S7 | `runs/damping-dist.js` | The best fixed θ depends on the distribution |
| S8 | `runs/damping-dist.js` | The θ̂ rule tracks the best θ under every law |
| S9 | `runs/damping-dist.js` | The fit can beat the floor under heavy tails |
| S10 | `runs/damping-dist.js` | Per-region variances are fragile with short histories |
| S11 | `runs/damping-vhat.js` | It is worse than the normal-theory rule |
| S12 | `runs/damping-vhat.js` | Damping's fault is its target, not V̂ |
| S13 | `runs/damping-vhat.js` | Why: Σ̂ from the same years as the means, so GLS cancels the shock (hypothesis H4) |
| S14 | `runs/damping-vhat.js` | Cross-validation (leave one year out) is no help |
| S15 | `runs/damping-vhat.js` | A common correlation needs no damping |
| S16 | `runs/damping-vhat.js` | Correlated BS (one σ², one ρ) is best wherever its assumptions hold |
| S17 | `runs/damping-vhat.js` | Credibility for the variances fixes correlated BS's pooled σ̂² |
| S18 | `runs/msep.js` | Plugging the estimates into the known-parameter MSE understates the error |
| S19 | `runs/msep.js` | The jackknife MSEP is right on average within about ±15% |
| S20 | `runs/msep.js` | The estimation part g₃ is 6–50% of the MSEP |
| S21 | `runs/msep-terms.js` | The cross term C follows the excess kurtosis, not the skewness |
| S22 | `runs/msep-terms.js` | The jackknife g₃ is good with T = 10 (0.87–1.15 of the true E[d²]) and too large with T = 5 (up to 2.7×) |
| S23 | `runs/msep-terms.js` | The jackknife MSEP has no C at all |
| S24 | `runs/sure.js` | SURE-chosen τ² (Xie–Kou–Brown style) is worse than the moment fit everywhere |
| S25 | `runs/sure.js` | SURE as an error estimate for the moment fit is right on average within −30% / +15% |
| S26 | `runs/sure.js` | Neither SURE nor the jackknife predicts the error of one particular data set |
| S27 | `runs/vc-balance.js` | Negative b and off-balance are properties of the optimum, not of the fit |
| S28 | `runs/vc-balance.js` | Forcing exposure balance is not cheap |
| S29 | `runs/vc-balance.js` | z > 1 is harmless |
| S30 | `runs/blup-pairs.js` | BLUP on corrBS's `K̂` never loses to corrBS |
| S31 | `runs/blup-pairs.js` | The blend form is expensive with country structure |
| S32 | `runs/blup-pairs.js` | BLUP on the full `K̂` is high-variance |
| S33 | `runs/taper.js` | The taper does not beat damping for the blend |
| S34 | `runs/taper.js` | Not the rule's fault: the shape does not help even at its best fixed ρ |
| S35 | `runs/taper.js` | corrBS's one common ρ̂ still beats the taper in ordered worlds |
| S36 | `runs/taper-blup.js` | With many ordered regions the taper pays, through the BLUP |
| S37 | `runs/taper-blup.js` | With few regions or one common ρ the taper does not pay |
| S38 | `runs/damping-cumulant.js` | The formula is right and the kurtosis term is large |
| S39 | `runs/damping-cumulant.js` | The covariance-form θ̂ damps more than S3, and that hurts at high ρ |
| S40 | `runs/damping-cumulant.js` | Why S3 works: its V is the correlation's, not the covariance's |
| S41 | `runs/damping-corr-exact.js` | Normal theory reproduces S3, and the true cumulants hardly move it |
| S42 | `runs/damping-corr-exact.js` | With infinite kurtosis the exact rule fails |
| S43 | `runs/ewma-decay.js` | EWMA loses because it sees only its own cohort |
| S44 | `runs/ewma-decay.js` | A size-dependent λ comes out of the model for free |
| S45 | `runs/ewma-decay.js` | Fitted, the plug-in BLUP beats EWMA |
| S46 | `runs/taper-signal.js` | The taper signal is safe: it seldom tapers when ρ is common |
| S47 | `runs/taper-signal.js` | The taper signal is timid where the taper matters |
| S48 | `runs/taper-signal.js` | The regime matters as much as the method |
| S49 | `runs/taper-signal.js` | Leave-one-year-out is bolder but noisier, and not better overall |
| S50 | `runs/regime-check.js` | corrBS's lead holds in every regime (corrected 2026-12-23: over BS yes, in all 40 worlds; over the full damped fit not in the thesis's own shape, S229) |
| S51 | `runs/regime-check.js` | The thesis's own shape keeps the gaps large |
| S52 | `runs/regime-check.js` | The BLUP on corrBS's `K̂` beats corrBS wherever ρ ≥ 0.6, in every regime |
| S53 | `runs/price-formula.js` | The oracle part decides the sign |
| S54 | `runs/price-formula.js` | Estimating one correlation is free; estimating J variances is not |
| S55 | `runs/price-formula.js` | Why gaps shrink at high z |
| S56 | `runs/price-laws.js` | The laws hold for z ≥ 0.6, and reverse below |
| S57 | `runs/gain-price.js` | The gain-against-price verdict picked the better variances with the corrBS of the time (1.2 points better on average); corrected 2026-12-23: not with today's, which already shrinks the variances (3.4 ± 0.4 points worse, S228) |
| S58 | `runs/gain-price.js` | The bound decided better than the exact form with the corrBS of the time; corrected 2026-12-23: today the exact form has the lower regret and neither beats corrBS |
| S59 | `runs/obp-mean.js` | With known parameters the OBP mean pays only under a trend, and fails with a σⱼ spread |
| S60 | `runs/obp-mean.js` | Fitted, the OBP mean is a wash |
| S61 | `runs/obp-mean.js` | Never cut the sorted estimates by SURE |
| S62 | `runs/obp-mean.js` | A trend is a fixed effect |
| S63 | `runs/rho-channel.js` | Balance to the cross-fitted level, not to exposure |
| S64 | `runs/held-out-theta.js` | Choosing θ on a held-out year costs more than it can gain; take θ = 1 |
| S65 | `runs/vector-lambda.js` | With known `Λ` every correlation pays; fitted, the diagonal wins almost everywhere |
| S66 | `runs/vector-lambda-damp.js` | Weight the moment `Λ̂` by exposure and damp its off-diagonals |
| S67 | `runs/vector-lambda-shocks.js` | Model the shocks: corrected `Λ̂` and the joint BLUP |
| S68 | `runs/pretest-merge.js` | Merging when the gap looks small loses to both rules (exact, normal) |
| S69 | `runs/group-fit.js` | Fit `φτ²` by one GLS pass on the pairs; groups or not matters more |
| S70 | `runs/crossed-small.js` | Small crossed tables: REML on the cell means is never much worse than the default and often far better |
| S71 | `runs/crossed-fit.js` | REML holds on larger crossed tables (up to 6×4): the app's crossed default |
| S72 | `runs/recommended-fit.js` | Balanced, no fit wins: the BLUP gains with equal σⱼ and high ρ, loses with a wide σⱼ spread; g/p adds nothing (2026-12-23, today's fits: loses by at most 0.5 points; g/p costs 1.6) |
| S128 | `runs/cas-schedulep.js wkcomp` (section 4) | Practice, S127's year effect as an AR(1) common shock cov = c·φ^|s−t| on workers' comp: pair products by year lag give φ̂ = 0.98 ± 0.01 (grid edge; the shock is a trend, variogram rising to lag 7, R² 6.1% against 0.9-1.7% for independent years), the cell-level BLUP with the AR forecast of the target-year shock beats BS by 36 ± 7% (large third 42 ± 8%) held out, but so does the one-line BS + last year's portfolio residual (41 ± 7%), AY 1997 loses +9 to +15% with either, and the AR(1) gain is a trend carry-forward available only if lag-10 values of the last year are known; other liability and commercial auto: c ≈ 0, no AR gain |
| S129 | `runs/cas-realtime.js` (`cas-schedulep-data.py … lags`) | Practice, S128's BS + η in real time on workers' comp (η from the immature lag-1 diagonal instead of lag 10): the lag-1 portfolio residual tracks the lag-10 one (correlation 0.93 over ten AYs) but at 1/2.3 of its size; held out, raw η₁ gains -20 ± 3% over BS (S128's lag-10 η: -41 ± 7%), η₁ scaled by the fitted slope -29 ± 7% (large third -34 ± 9%), the pooled level ratio (0.94-1.0) does nothing; η from an older, more mature column is worse (lag 2: -13, lag 3: +4); AY 1997 loses +3 raw, +20 scaled; the slope is fitted on lag-10 values not yet known in real time |
| S130 | `runs/cas-realtime.js` (section 3) | Practice, S129's scale without lag-10 values: b_m = slope of the lag-m portfolio residual on the lag-1 residual (AYs 1..k-m, known in real time): η₁ × b₂ -24.2 ± 4.6 and × b₃ -21.3 ± 4.9 against raw -20.3 ± 2.8 and the unavailable lag-10 slope -29.4 ± 6.8 (large third -28.1 / -24.8 / -23.5 / -34.4); b_m grows with the folds (1.1 to 1.8, 2.2) but stays below the lag-10 value 2.3, and the 'latest mature lag' version collapses (b 0.4-0.9, -16.5); AY 1997 +11 / +17 against +3 raw; the scale is worth at most about 4 points and is not separated from raw |
| S131 | `runs/cas-bf.js [paid]` | Practice, chain ladder vs Bornhuetter-Ferguson vs Benktander on the CAS workers' comp triangle at the end of 1997 (open AYs 1991-97, 560 company-AYs, target the lag-10 ratio), BF prior = company Bühlmann-Straub on earlier developed AYs (no hand-set loss ratio): incurred barely develops (pooled F_a 0.94-1.0), so CL = BF = reported and nothing is learned; on paid (F_1 = 4.1, p_a 0.24 at lag 1 to 0.99 at lag 9) BF beats CL at lag 1 (-41 ± 26%) and loses at lags 4-6 (+39 ± 14%), where the prior misses the downward trend of 1993-95, Benktander is within ±3% of CL from lag 4 on and best overall (-26 ± 12%, all dominated by lag 1); the ex post best CL weight Z*_a is about p_a at lags 1-3 (0.13, 0.44, 0.76) and about 1 at lags 4-6 |
| S127 | `runs/cas-schedulep.js wkcomp|comauto` (`cas-schedulep-data.py`) | Practice, S126 repeated on CAS Schedule P workers' compensation (80 companies) and commercial auto (103): the year effect repeats in workers' comp and is far stronger (shock c = 10.8e-3 ± 2.4e-3, ρ̂ by pair volume 0.06 → 0.89, year-effect test p < 1e-4 in the middle and large thirds; it is a trend, 0.80 → 0.55) and is absent in commercial auto (c = 0, ρ̂ ≈ 0); held out, the shock form still does not beat BS, corrBS gains 3-5% in every third in workers' comp (small half −2.7 ± 0.8, ρ = 0 the same) and −2.8 ± 1.4 in the small half of commercial auto, so the gain is per-company noise variances, not ρ, in all three lines (corrected 2026-12-23, today's τ̂²: workers' comp the same, commercial auto small half −5.4 ± 1.8, other liability no gain, see S126; so in two of three lines) |
| S126 | `runs/cas-schedulep.js` (`cas-schedulep-data.py`) | Practice, CAS Schedule P other liability (131 companies × AY 1988-96, lag-10 loss ratio, volume = net premium, z 0.07–1.00): between-company correlation is small and shows only among the biggest (pair-volume ρ̂ 0 below $3M, 0.05 at 3–30M, 0.25 ± 0.24 above; year-effect test p 0.013 only in the top premium third), shock-shaped not eq. (16)-shaped but not significant (c = 3.0e-3 ± 3.4e-3); held out the shock form ties BS (+0.0 ± 0.8), corrBS gains 7% on the small half (−6.8 ± 1.8) with ρ = 0 the same (corrected 2026-12-23: with eq. (39)'s τ̂², the default then; with today's MINQUE τ̂² it gains nothing in this data, +1.4 ± 3.3, small third +4.1 ± 2.4), the fitted thesis table is independent (θ̂ = 0) |
| S125 | `runs/eumtpl-span.js` (`pg15-data.py`) | Practice, pg15training (100,021 policies, 2 years, 471 SubGroup2 cohorts of ~90 policies, N = PPD+BI claims, Z claim-free), each year held out in turn: product and α-blend beat BS on the totals by 14–16% (level-matched −15.3 ± 4.1 / −15.5 ± 3.8; both directions agree, −10.7 / −18.8) while the Z column adds nothing (span − blend2 +0.7 ± 1.3 pts; in-sample ceiling +0.2 ± 0.4; Z coefficient −0.28 or +0.60 in sample); the gain is the frequency×severity split (severity credibility 0, frequency 0.76 against 0.26 on the totals). Z thread closed |
| S124 | `runs/eumtpl-span.js` | Practice, euMTPL (2.37M policy-years, 108 provinces / 862 province×gender×fuel cohorts, 3 years, counts N, claim-free Z, loss L), held out by year: the span pricer's Z column adds nothing out of sample (province, all claim types: span +4.1 ± 4.1% against the totals while the α-blend of product and totals gives −6.4 ± 1.7%); fine cohorts: blend2 −8.3 ± 1.4, span −7.7 ± 1.5; the Z coefficient flips sign across folds; the gain over BS on the totals comes from shrinking the heavy severity (z_Y 0.07–0.61 against frequency z 0.93–0.98), not from Z; with the Poisson-like claim type cd nothing separates (−1.0 ± 0.4 at best). Zeros 92.3% against Poisson 87.5% (overlapping claim types), cd 96.73% against 96.62% |
| S123 | `runs/lgpif-freqsev.js` | Practice, LGPIF held out: the product (rescaled), BS on the totals, the layer split and S119-style stacked blends (stack weights from an inner leave-one-year-out). Zeros 70.2% against Poisson 62.2% (pooled) but 69.0% at each entity's own rate: entity heterogeneity, not zero-inflation. MSE separates nothing (blend2 −0.00 ± 0.02 vs totals; product +2.2 ± 1.1); the totals/product blend puts weight ≈ 1.00 on the totals (never loses, never gains); the three-way blend gains MAE −3.6 ± 1.4 only with extrapolating weights (totals −0.1 to −1.0, split 1.1–1.9) and under-prices 4% |
| S122 | `runs/freqsev-mixed-poisson.py` | Finding 73: split vs BS on totals under mixed Poisson counts, exact sums: two-point 1.028/1.086 (Finding 72) with the loss bound holding; Poisson–lognormal loses only in the corner CV(ψ) 4, σ/m_Y ≤ 0.3 (CV(φ) 1: 1.003, 1.25: 1.027, 2: 1.045), never above 1.0000 with CV(ψ) ≤ 1, per-claim CV ≥ 1 |
| S121 | `runs/span-fitted.js` | S120 with Finding 72's closed form (G from the fitted severity numbers and (N, Z); h = E[φ g(N, Z)] from held-out counts, fold prices averaged): better than stacking in 3 of 4 worlds, but at J 200, T 5 still behind the product (Δ +0.02 to +0.49, all within 1.5 SE); ahead at T 10 (0.72 vs 0.86, Δ −0.14 ± 0.12) and at J 1000, T 10 (0.82 vs 0.90, Δ −0.084 ± 0.022) |
| S120 | `runs/span-fitted.js` | Finding 72's span pricer with coefficients from the data (held-out-year stacking on the app's layers world): ties the product in the default world (Δ −0.010 ± 0.014); in zero-inflated worlds (π 0.9, CV(λ) 3, J 200) loses to it by 10–50% (2.3–3.2 SE); even oracle coefficients from 40 000 cohorts lose out of sample in 3 of 4; the fitted product beats the totals there (0.72–0.93) |
| S119 | `runs/freqsev-zm-span.js` | Fix for S118: the best linear predictor in {1, T, ψ̂, Nψ̂, Zψ̂} never loses to split or totals (486 ZIP worlds, max 0.9984; S118 counterexample 1.016 → 0.927) and gains up to 11% over the better of the two; the best α-blend of split and totals also never loses (max 0.9996, counterexample 0.997); Bayes still far ahead in skewed worlds (0.598) |
| S118 | `runs/freqsev-zm-bound.js` | S117's open question settled: split with the best affine frequency in (N, Z) can lose to BS on the totals (ZIP, CV(λ) 3, CV(ψ) 4: 1.016; 26 of 486 worlds; 86 of 6400 in a wider sweep), also when fitted with weight E[ψ̂² \| N] (up to 1.004); none at CV(λ) ≤ 1; with N/(W − Z) as third statistic never (≤ 0.9973, within 1% of Bayes) |
| S117 | `runs/freqsev-zm.js` | Exploration, zero-inflated Poisson (π known) with gamma λ: split pricing with two-statistic frequency credibility on (N, claim-free policies) never lost to BS on the totals (432 worlds, max 1.0000), with BS frequency on N alone once (1.0001); the two-statistic credibility is close to E[φ \| N, Z] at small rates (excess ≤ 1% for λ̄ ≤ 0.2) but up to 118% above it at λ̄ = 2, W = 20 (the Bayes premium uses the ratio N/(W − Z)) |
| S116 | `runs/freqsev-conjugate.js` | Finding 72 beyond Poisson–gamma: split vs BS on totals in binomial–beta, NB–beta (size ∝ exposure) and Poisson–gamma never above 1 (630 worlds, exact sums); NB given φ with a non-conjugate gamma prior up to 1.0024 |
| S115 | `runs/vc-varfn.js`, `runs/vc-kappa-lib.js` (`powerFit`, `vfTarget`) | Exploration: a fitted variance function σⱼ² = φ̂·rⱼᵖ̂ as the target of the κ form, in 16 simulated claim worlds where σⱼ² = 20·μⱼᵖ (p = 0, 1, 1.75, 2): it loses to BS by 7–48 points where p ≥ 1 (even with the true p, 1–26; even with the true σⱼ² as input to corrBS, 1–46) while σ̃ⱼ² itself improves (MSE 31–90% of the κ form's); the loss is the consumer's (σⱼ² is a function of the level it weights), not the estimate's. Cross-fitting the consumer is worse (16–104 over BS) |
| S114 | `runs/vc-joint.js`, `runs/vc-kappa-lib.js` (`jointFit`) | Exploration → general target: the joint (μⱼ, σⱼ²) blend of notes/variance-blend.md §3–4, γ and κ̄₃ from the linear moment equation; on S89's worlds (γ = 0) and workers' comp it is no better than κ abs (rates 100–109 against 93–101; held out 97.6 against 96.3, small classes 106 against 98); in frequency worlds (σⱼ² ∝ μⱼ) it predicts σⱼ² better (MSE 63–98% of κ abs) but the rates are no better (104–130 against BS 100); γ̂ is 0.4–0.8 of γ, κ̄̂₃ 0.1–0.4; the form with known parameters helps the mean by 1–11 points |
| S144 | `runs/rma-corn-shock.js` | Practice (Deep Review lead 1), the crop breakdown on raw data refitted with the shock model `C` (Handbook 69–70): with 5 years the one-ρ fit's deviance is 278 (pool 100; 897 with today's τ̂², rerun 2026-12-23), with one pooled noise variance 151 (304), the shock model with constant loading `C = c·11ᵀ` and one pooled `s²` **100.0** (BS 99.3), so the breakdown is not a feature of the data; the same shock model with per-county `s_j²` 168, and with loading ∝ the county's level 152 (pooled `s²`) / 518 (per county): paper §9.4's "loads by the year's index, not by σ̂ⱼ" holds only in part; none gains over BS |
| S145 | `runs/nonneg-b.js` | Practice (Deep Review lead 3), **constraining the portfolio weights to `b ≥ 0`** against damping `K̂` in short histories (T = 3–5, J = 5–20, ρ .3–.9): **it does not remove `z < 0`** — with the KKT multiplier `λⱼ` the best `z` is `(τ²(1−bⱼ) − λⱼ)/g`, so `zⱼ ≥ 0` for every cohort with `bⱼ > 0` and `zⱼ < 0` exactly for excluded cohorts with `λⱼ > τ²` (identity to 1e−10 in 16000 random true K; none with b > 0); in fits `z < 0` appears in 14–52% of draws (GLS on the same `K̂`: ≤ 2%); it does stop the singular-`K̂` blow-up (J = 5, T = 4–5: GLS 475–20992% of the oracle BLUP, `b ≥ 0` 127–203%) but costs 0–161 points against GLS on the same damped `K̂` and **damping beats it almost everywhere**; BLUP on θ̂-damped `K̂` is within 6 points of the best in all 27 worlds |
| S146 | `runs/shock-cross-term.js` | Theory (Deep Review lead 4, H4 of S13), **the plug-in cross term `E[AB]` against the damping θ** in J equicorrelated cohorts of equal volume with a common year shock, pooled fit: **the shock never enters it** (exact: `J·E[AB] = E[(ẑ−z)Q]` with `Q` free of the shock; normal noise and levels give 0 for any shock law), and to first order `E[AB] ≈ −(J−1)τ⁴v'[κₑv' + κᵤ(v'+h)] / (J²(τ²+v')(τ²+v'+h)²)`, `h = (1−θ)ρv`: **negative for every θ** when the kurtoses are ≥ 0; Monte Carlo matches the noise-kurtosis term (−36.0 vs −34.8 ×10⁻⁶) and approaches the level term as J grows (ratio .69 at J = 10, .91 at J = 50); damping costs through `E B²` (ρ .9: 1109 → 21 ×10⁻⁶ from θ = 0 to 1), not through the cross term (−14 → −5); H4 refuted for equal volumes, open for unequal; Finding 94 |
| S147 | `runs/shock-cross-unequal.js` | Theory (H4 of S13 after S146), **the plug-in cross term `2E[AB]` with unequal volumes** (app default world, spread 1, growth .03; J = T = 10; `fitCorr` common and full, θ = 0 / .5 / .9 / 1): **H4 holds in sign where the shock is not normal**: a heavy-tailed shock year inflates both the means (η̃) and Σ̂ (its shock part is exactly `Ŝ_η ssᵀ`, `sⱼ = √(ρvⱼ)`), and the fit uses it; first-order term `2E[AB]_κη ≈ 2κ_η Σⱼωⱼaⱼ[Σαₜ⁴∂_q gⱼ + (1−Σαₜ⁴)/(T−1)∂_λ gⱼ]`, negative and growing with θ (full fit, ρ .9: −10 → −58 ×10⁻⁶ per unit κ_η from θ = 0 to .9); Monte Carlo right in sign and θ-shape, .4–.9 of the size; all normal: 0 (±10); engine laws, ρ .9, full fit: −34 / −92 / −128 vs −29 / −47 / −57 with a normal shock; small next to `E B²` (2942 → 1942 from θ = 0 to .9): the shock adds ~7% to the case for θ near 1; Finding 94 |
| S149 | `runs/tilt-sigma.js`, `app/engine.js` (`opts.tilt`) | Exploration (Finding 95, Finding 47's open hypothesis), **tilting the blend's σ̃ⱼ² by the fitted z** in S80's 36 worlds (J = 8, gamma noise, 2000 draws): the diagonal's v = σ̃ⱼ²/wⱼ* gets the z that averages z over σ̃ⱼ²e^{±eⱼ} (eⱼ = √(ζⱼWⱼ)/σ̃ⱼ², no free number; up where z > ½, down where z < ½). Mean −0.43 points of the floor against the default, 15 wins, 7 losses, range −4.7 to +3.2; the reversed shift is worse (+0.91, 24 losses); gains sit where the default is already poor (T = 3, σⱼ spread 2: 329% → 324%), none at equal σⱼ or the thesis regime at T = 10 (+0.5). Not a default |
| S150 | `runs/mwh-shared-T.js` | Exploration (Finding 91, literature §10bn), the **multivariate Hertig lognormal model with a cross-cohort block in `T`** against S143's pooled-pattern factor (paid/incurred, J = 2 and 4, 200 000 draws): a non-zero block **does not reproduce S143's factor**: same size by construction, but **flat in accident year, present in the realised ultimates, no prediction error** (a correlated-level effect), where S143's is nested (0 for developed years), absent from the realised ultimates and all prediction error. Neither fit reads the block: `Ĉ₁₂` ≈ 0 ± 0.17 ×10⁻⁴ (centring removes a flat part), `ρ̂` < 0.01 everywhere. And in this **multiplicative** world even the pooled-pattern factor is read with the **wrong sign** (`E Ĉ₁₂` −1.66 ± 0.17 vs first order +0.57; control with no parameter variance −1.05 vs +1.14) |
| S151 | `runs/pattern-shock-mult.js` | Theory (Finding 91 (v), S150's open question), **pooled-pattern CL loss ratios under additive vs chain-ladder-mean (lognormal) noise** (J = 2, 4; paid, incurred, two ages; 200 000 draws): the cross-cohort `Γ` is the older year's `v` (additive) or the **newer year's** (lognormal), matched entry by entry (mean abs. error 0.04 / 0.44 ×10⁻⁴ off-diagonal); the prediction error keeps the older year's in both; `E Ĉ₁₂` flips sign exactly (two ages −3.79 ± 0.07 vs −3.77, additive +3.83 vs +3.75) |
| S152 | `runs/pattern-shock-mult.js … next` | Theory (Finding 91 (vi)), **the stated MSE of a next-year price from cohort means with a pooled CL pattern** (J = 2, 4; paid, incurred, two ages; equal and unequal sizes; 200 000 draws): the extra MSE is the cohort means' constant `m²aᵀΓ^CLa` under lognormal cells (paid 2.96 ± 0.07 vs 2.98; prediction-error `Γ^add` 0.85), `m²aᵀΓ^adda` under additive (0.81 vs 0.81); unequal sizes add `2m²Bφᵀc` (2.57 / 4.11 vs 2.64 / 4.06) |
| S153 | `runs/layers-lowrank.js` | Exploration (Finding 98's open conjecture, Clark 2011 / exposure curves), **a rank-1/2 PSD fit of the layer covariance `Λ` against Finding 59's free fit**, `P = 3` layers, `T = 5`, `J` = 10–200, lognormal and Lomax, scale / scale+freq / +shape / shape-only worlds, 300 draws: the scale idea is right to first order (`Λ` within 3–5% of `f²(cθ²uuᵀ+cs²vvᵀ)`, top eigenvalue 96–99%) but **rank 1 never pays much**: at best 0.5–1.5 points of excess over the oracle blend (`J ≥ 60`, thin data `v = 200`; top layer up to −26 points), loses at `v = 2000` (2.3 → 4.4 at `J = 200`), does not lower the crossing `J` against split, and with a frequency spread costs 5–50× (`2.6 → 115`); rank 2 = free at `P = 3` |
| S154 | `runs/layers-lowrank-P6.js` | Exploration (S153's open question, Finding 98), **the same rank-1/2/3 fit at `P = 6` layers** (equal expected claim share per layer, mean claim 10 000), scale+freq and +shape worlds, `T = 5`, `J` = 10–200, `v` = 200 / 2000, lognormal and Lomax, 300 draws, plus a **data-chosen rank** (eigenvalues of `Ŝ̄^-½(B − Ŝ/T)Ŝ̄^-½` above the Marchenko–Pastur edge `(1+√(P/J))² − 1`, no hyperparameter): **low rank still does not pay in a robust way.** The right rank (2) beats the free fit only in thin data (`v = 200`, `J ≥ 60`) by 1.5–3.3 points of the total's excess over the oracle (lognormal; ≤ 0.6 Lomax) and 3–19 points for the top layer, and loses at `v = 2000` (Lomax 32 against 3.3: a 0.5% third eigenvalue is bias); rank 1 is ×10–1000 off in every world; the data rule tracks free within 0–6 points for `J ≥ 60` (never better by more than 1.7 on the total) and is worse at `J = 10–30`; free crosses split at the grid floor `J = 10` in 6 of 8 worlds (≤ 15 in 7), at or below Finding 63's `J*` in all 8 |
| S155 | `runs/cut-floor.js` | Theory (Finding 99, review lead L1), **the floor of a data-chosen cut** (best two-group cut of the sorted estimates; `n` = 5–100; equal and lognormal volumes; normal, Laplace, skewed noise; null and two clusters `3σ` apart; 5000 draws): the pathwise floor `(Σw|x − x̄|)²/W` held in every draw; at the null `E B*` is 64.0σ² against the floor's 63.4 and a fixed cut's 1 (normal, `n = 100`); the ANOVA group credibility of the fake groups is 0.92 at `n = 20` (0.98 with real clusters) |
| S156 | `runs/soft-vs-cut.js` | Exploration (Finding 100, review lead L1 step 2), **soft membership (Bühlmann–Straub, hierarchical blend) against a data-chosen hard cut** (`n` = 20, 100, equal volumes, normal noise; normal levels `Z` = 0–0.9; two clusters 1–10σ apart, within spread 0 or σ²; 4000 draws): BS beats the cut at normal levels by ≥ 0.23(τ² + σ²) per cohort, as derived (cut 3.86 against BS 0.90 at `Z = 0.9`); the cut wins for tight clusters ≥ 3σ apart (0.035 against 0.90 at 6σ); the hierarchical blend on the cut is in between, loses to BS at the null (0.63 against 0.02) and at normal levels |
| S157 | `runs/cut-select.js` | Exploration (Finding 101, review lead L1 step 3), **fitted rules choosing between Bühlmann–Straub and a data-chosen cut** (S156's worlds, two years of half volume, `R` = 2000): at `n = 100` a held-out year is 0.012 above the oracle min(BS, cut, hier) on average (worst 0.06), the covariance penalty 0.032 (worst 0.29), Engelman–Hartigan 0.040, NPMLE (normal noise) 0.020; the selection-adjusted hierarchical blend (group credibility with the bootstrap df of the cut) needs no choice and is within 0.08 everywhere |
| S159 | `runs/cohort-intervals.js` | Exploration (review lead L4, first step; Finding 105), **per-cohort intervals for the credibility blend, coverage by the cohort's own level, volume and T, under normal, lognormal and compound-Poisson-gamma claims** (J = 30, T = 3, 5, 10, levels lognormal, 1000 draws; naive `blend ± 1.96√MSE`, SURE-bias-aware, parametric and residual bootstrap, split-conformal CSI; the fit never sees the parameters): the model-based intervals cover 80–93% on average and **50–57% for the cohorts above 1.5 level-sd (96–97% for the central ones)**, the mirror of the exact ratio conditional/unconditional MSE `z + (1 − z)ξ²`; the noise law matters ≤ 4 points; conformal CSI hits 95% marginally at twice the width and still covers 71–74% of the extreme cohorts; the blend underprices 37–41% of cohorts by > 10% and 81–85% of the extreme ones |
| S160 | `runs/cohort-linex.js` | Exploration → general target (review lead L4, second step; Finding 106), **the LINEX premium of the blend by the cohort's level** (S159's worlds, J = 30, T = 3, 5, 10, three noise laws, lognormal and normal levels, fitted parameters, `a = 2`; first a Monte Carlo check of `LinexNormal`): with normal levels the average-case loading `(a/2)·MSE` wins on mean LINEX loss overall and in every level bin, though it underprices 81–83% of the extreme cohorts (a loading growing with `|x̄ − μ̂|`: 60–70%); with lognormal levels its mean loss explodes (5–160, extreme bin) and the growing loading is far better: the S159 "cure" is for skewed levels |
| S161 | `runs/cohort-linex.js` | Exploration → general target (review lead L4, third step; Finding 107), **Bayes LINEX premiums for skewed levels** (S160's worlds plus gamma levels with over-dispersed Poisson noise; fifth premium `blend·g(a zD/μ̂)`, the gamma–Poisson Bayes premium, sixth the Bayes premium under a fitted lognormal level law; `a = 2` and `a = 1`): with lognormal levels every credibility premium with weight `< 1` has **infinite** expected LINEX loss (Finding 107 (a)), so S160's means 5–160 were not estimates (rerun: 2.4–1700); the fitted Bayes premiums gain 4–10% in their own world and lose 15–50% to the average-case loading with normal levels |
| S162 | `runs/gluck-gcc.js` | Practice (PLAN-ultimates, Pending from literature; literature §10bv), **Gluck's Generalized Cape Cod (fixed weights `λ^|i−k|`, Taylor's `κ`) against the unknown-mean random-walk BLUP, on chain-ladder row ultimates** with per-year noise `v/p` and the estimated-factor error covariance (N = 8, 12, 20; fast/medium/slow development; κ = 0.25–16): **the excess of Gluck's weights is exactly the fixed-weight price `(d − d*)ᵀK(d − d*)` (formula within 1 point of 20 000 draws); at the current year 2–7% (current-year `p` = 0.70), 6–17% (0.50), 23–56% (0.25), at the two years before ≤ 10% (slow ≤ 40%); with homoscedastic noise it is ≤ 2% (edge effect alone), so the price is the heteroscedastic `v/p` noise; Cape Cod 2–2200%, chain ladder 30–1100%** |
| S163 | `runs/cut-volumes.js` | Exploration (proposal open item A3; Finding 101), **does hierD's large-`n` excess `(2/π)Z²(1 − Z)σ²` hold with unequal volumes and an estimated `σ²`?** (`n` = 4000, normal levels and noise, lognormal volumes log-sd 0, 0.5, 1): **estimated `σ²` (two years) and bootstrap `df̂`: yes, within 0.004 of known `σ²` and true `df`; unequal volumes: no**: Finding 101's rule (one `Ẑ_w`) costs 0.03–0.19 (sd 0.5) and 0.07–0.82 (sd 1) per cohort against ≤ 0.094; a volume-aware `Ẑ_wj` brings it to 0.02–0.12 and 0.02–0.27, near `Ẑ_G²·mean (1 − Z_j)²(g_j − x̄)²`. Side result: the float LCG of S155–S157 has period ≈ 10⁴ |
| S164 | `runs/yearshock-cross.js` | Exact check of a proved formula (Finding 109, `YearShock.crossTerm_yearShock`), **does the year-shock plug-in's closed-form cross term `2Σₗₖ(H⁻¹)ₗₖ S(Qₖ, d*, gₗ)` equal the Monte Carlo `2E[AB]`?** (J = 6, T = 4, unequal volumes, non-normal levels, shocks and noise, two Henderson fits, two parameter sets, 3 000 000 draws): **yes, all 72 comparisons within Monte Carlo error** (rms z 0.92, one |z| > 2, max 2.4); normal world gives 0, skewness changes nothing (Laplace = gamma(2) at equal kurtosis); the term is −69% of the BLUP's MSE at the smallest cohort (exponential, `proj`) and −0.3 to −5.7% at the largest; the shock's own share is ≤ 0.75% (period sums of `d*`, `g` are small for a cohort target) |
| S165 | `runs/yearshock-forms.js` | Exact (Lean's formula in floating point; Finding 110), **does the year-shock cross term depend on which Henderson forms fit `(c, τ², s²)`?** (J = 6, T = 4, seven volume designs, two parameter sets; ANOVA-type `PVₖP` against MINQUE at the true `K`): **same estimator only with equal volumes; otherwise the cross term differs, up to 3× at the smallest cohort (−79% against −24% of the BLUP's MSE at kurtosis 6), mostly through the noise kurtosis; the order flips at the largest cohort; volumes varying only by period change only the shock part** |
| S166 | `runs/yearshock-excess.js` | Exact (closed forms of Findings 108–110; Finding 111), **does the full first-order excess `g₃ + 2E[AB]` of the plug-in BLUP rank the fits the same way in every world?** (S165's designs; ANOVA `PVₖP`, MINQUE `RVₖR`, kurtosis-BIQUE, the excess-optimal fit): **with zero fourth cumulants MINQUE is best for every target (ANOVA up to 5× worse); with noise kurtosis 6 the ranking flips between cohorts of one portfolio (smallest cohort ANOVA 7.0% against MINQUE 15.6% of the BLUP's MSE, largest 18.2% against 10.2%); the optimal fit depends on the target and the kurtoses** |
| S167 | `runs/minque-tau.js`, `app/engine.js` | **Does a one-step MINQUE τ̂² (started from eq. (39)'s own τ̂², on the app's estimated noise table) beat eq. (39) on the premium's MSE?** (156 worlds: app / thesis volumes, volume spread 1–2, T = 3, 5, 10 and ragged, normal / gamma / Lomax α = 3 noise, σⱼ spread 0 / 2, ρ 0 / 0.3): **better in 143, even in 13, worse in none (blend; BLUP worse in 1); mean −5.4 points of the floor (range −26 to +1.1); heavy tails keep the gain (−4.8); the gain is mostly with a σⱼ spread (−9.0, up to −26) and small with equal σⱼ (−1.8); a known τ² would gain −22, so MINQUE recovers about a quarter; truncation at 0 a little rarer; cohort by cohort, with equal σⱼ in the app regime the smallest cohorts lose 3–4 points while the large ones gain** |
| S168 | `runs/equalcov-converse.js` | Exact (Finding 5's converse for J ≥ 4): equal σⱼ and off-diagonal covariances 0.5, −0.1, 0.2, 0.2, −0.1, 0.5 (equal row sums) give b = z/z_* = u/J to rounding for every τ² (0.1–10), though the covariances are not equal; z is the equal-covariance formula with c = the row mean 0.2 |
| S169 | `runs/freqsev-sweep324.js` | Exact sums (Finding 71's sweep): split (BS frequency × BS severity) against BS on the totals, known collectives, Poisson counts with a gamma prior on φ, 324 worlds (λ̄ 0.05–1, CV(φ) 0.05–1, W 1–2000, CV(ψ) 0.05–1, per-claim CV 0.3–3): MSE ratio 0.086–1.00000, none above 1; equal to rounding at CV(φ) = 1 with σ = CV(ψ) (Finding 72's equality surface) |
| S170 | `runs/cohortmeans-cost.js` | Exact (Finding 92's numerical paragraph, from its formula (i)): cost of cohort means against the cell-level BLUP, τ² = s² = 1: crossing shares (1,4;4,1) 3.4 / 20 / 152% at ρ = 0.3 / 0.6 / 0.9, (1,9;9,1) 6 / 35 / 270%; proportional (1,2;2,4) and ρ = 0 cost 0; 20% yearly growth vs flat over 5 years 0.16 / 0.91%, (1,1.5;1.5,1) 0.37 / 2.2% |
| S158 | `runs/struct-k-totals.js` | Exploration (review lead L2, first step), **structured noise covariance `K = L + C + S` judged by premium error, per cohort and for the TOTAL** (J = 30 cohorts on the unit square, very unequal volumes, T = 3, 5, 10; six worlds: none, distance decay, one factor, two factors, decay + factor(s); 300 draws; fits diag, unstructured, taper, distance decay, rank, decay + rank, with the truth as floor): the true correlation structure is worth about twice as much on the total's premium as on a cohort's (T = 10, one factor: 20 points of level error per cohort, 44 on the total); the fitted distance decay gets two thirds of it when the shock is common or spatial and nothing when factors have random signs; the unstructured fit loses 13–29% per cohort in four of six worlds and is a gamble on totals (−30% or +37%); the diagonal fit states the total's noise variance 3–7 times too low in correlated worlds; the realized total error improves ≤ 7% (next year's noise dominates); at T = 3 the noise in `σ̂ⱼ²` costs the total more (47%) than any structure can gain |
| S148 | `runs/lgpif-mult.js` | Practice (Deep Review lead 5), **Handbook (30), the multiplicative blend with volumes `w m^(2−p)`, on LGPIF** (tariff = S97's Tweedie GLM, p̂ 1.74, as fitted or shrunk by S99's γ_Q; ratios `loss/(w m)`, volume `w m^e`, e = 1 (S97–S99), 2 − p̂ = 0.26, 0 (p = 2); leave one year out): the exponent does not matter on this fund once the level is balanced (split: deviance 98.9 / 98.9 / 98.9, Δ −0.02 ± 0.09 for p̂, MAE 96.5 / 96.4 / 96.4, Gini 18.7 / 19.2 / 19.2 ± 6.4); unbalanced, e < 1 under-prices 2.5–8% (pred/act .936, .921 against .975: the shrunk tariff's collective ratio is .963 / .949 in those volumes), which looks like −2 to −2.5 points of MAE and no deviance gain; z ≤ 0.06 for the 99% entity at every e; the additive step 3 (volume w) has λ̂ = 0 and prices as the tariff |
| S113 | `runs/rma-corn-totals.js` | Practice, crop totals over neighbours: next year's dollar error on a county and its same-state neighbours (median 6) has 3.0–3.1× the squared error of uncorrelated errors (4.8 with the state's year effect); the fitted distance correlation predicts 2.5; the BLUP's point prediction of the total gains nothing significant (96.8 ± 4.0); Finding 67 |
| S112 | `runs/lgpif-cap.js` | Exploration → general target: the large-loss cap's cut by Finding 66's first-order condition on LGPIF claims; derivative identity exact (finite differences agree to 3–4 digits); the moments it needs (λ̂_L above 150k, λ̂_LE, λ̂ of the total) are negative, the rule jumps (raw) or picks 5k (λ_L⁺); held out all rules within 0.1 of pool on MSE, split cap 1–2 points better on deviance |
| S111 | `runs/lgpif-volume.js` | Practice, LGPIF by coverage held out: per-coverage BS with amounts, v^α (fitted), a portfolio cap (Gisler, chosen by inner CV) or both; package total: all within ±0.4 of amounts (Finding 65's level share 0%, λ̂_BC = 0 from yearly totals); small covers: cap better in 81–96% of bootstrap draws (median −1.5 to −4.2 points), v^α not (PN +5.9); BC needs claim-level layers (S93, S97) |
| S110 | `runs/lgpif-coverage.js` | Exploration, follow-up to S109: noise per $M shrinks like v^−α with fitted α 0.73 (BC), 0.00 (IM), 0.33/0.62 (PN/PO), 0.96/0.23 (CN/CO), not 1/amount; levels still unidentified at any α (raw Λ̂_kk/μ² from −850 to +60: tail-driven); S109's gate holds for every α (bound on the total ≤ 0.011%, 95% ≤ 0.12% at the fitted α); amount insured is a poor credibility volume for large accounts |
| S109 | `runs/lgpif-coverage.js` | Exploration, the property fund by coverage (`assessor`'s LGPIF: 1,234 entities, six coverages with amounts, BC 83% of losses, unbought coverages missing): cross-coverage noise correlation ≤ 0.15; levels barely identified (moment Λ̂ mostly negative; pair-specific weights give a spurious rank-1 Λ̂); Finding 65's gate bounds the matrix blend's held-out gain over split on the package total at 0.01–0.07% (bootstrap ≤ 0.21%), ≤ 0.5% per coverage except the artefact; F63's J* 2,400–12,700 vs 1,115 entities; held-out fits not run |
| S108 | `runs/rma-corn-thin.js` | Exploration, thin crop data (1,657 counties down to $1000 liability a year, 680 small; fit on 5 years): Finding 65's gate on the fitted distance K̂ gives a level share of 1–14% and a bound of ≤ 1.7% (year index removed; ≤ 5.6% raw) on what modelling the correlation can gain held out; observed: dist within its SE of corrBS ρ = 0 everywhere, also in the 136 of 760 state-windows with share ≥ 10%; the gain over BS on small counties is per-county variances; RMA's circle rule loses on small counties (deviance 110–114 vs BS 93–95) |
| S107 | `runs/rma-corn-dist.js` | A distance-structured noise correlation on the corn counties (ρ = r∞ + r₀e^(−d/R), fitted per pair; after the year index r₀ ≈ 1, R ≈ 30–120 km): held out it ties BS (±1), its BLUP is worse on raw data; RMA's own circle rule is no better than BS (worse with 10 years); why: if K̂ were true, ignoring correlation costs 3–17 % of the level MSE, but the level MSE is only ≈ 3 % of a year's noise, so ≤ 0.5 % of held-out error |
| S106 | `runs/rma-corn.js`, `runs/rma-corn-loyo.js` | First real data with cross-cohort noise correlation beyond a year effect (US crop insurance, corn, 977 counties × 24 years, RMA): after a per-state year index, neighbouring counties' noise correlates 0.48 ± 0.04 (< 50 km), 0.23 (50–100), 0.09 (100–150), 0 beyond 150 km; within a state the mean ρ̂ is −0.000 (forced near −1/(J − 1) by removing a year effect estimated from the same counties, so S86's −0.01 says nothing about local correlation); held out (leave one year out, or 5 / 10 years before), no existing fit beats BS beyond chance (common ρ sees nothing after the year index; the unstructured Σ̂ ties, ±1–2 points; on raw data with 5 years the common-ρ fit and its BLUP break down) |
| S105 | `runs/layer-breakeven.js` | Layer slices of a compound-Poisson cell (lognormal sizes, layers 0–25k–100k–∞, noise correlations 0.13–0.52): split's bias 23–30 % of the floor; the fitted matrix blend (PSD Λ̂) beats split from J ≈ 15–25 cohorts (T = 5), the rule J* = 1 + (P + 1)q/β (20, 63) is conservative; the closed-form first-order price tracks the Monte Carlo from J ≈ 20 at the larger volume and overstates it at the smaller (the PSD projection helps); also: the LCG of three scripts overflowed, S69 and S104 rerun |
| S104 | `runs/lgpif-layer-price.js` | Price of fitted layer moments on the Wisconsin data (entity bootstrap around the full fit, exact extra MSE for the total; corrected rerun, S105): layers, matrix better than split in 92% of refits (median −10.6 % of the floor; split's known-moment bias 11.8) but a tie in the mean (+5.4 ± 6.1, heavy tail); size bands, matrix better in 86% (median −3.7, mean +4.0 ± 2.6); unsplit loses 180–230; Finding 61's cross term positive in both (0.6–0.8 × the fitted-zeros term) |
| S103 | `runs/holdout-power.js`, `app/holdout.js` | Held-out years rarely choose the fit: with 3–17 held-out years the paired test picks a fit that is truly 14–48% better in 3–15% of draws (Regions, Table, Layers, Trend lines; corrected 2026-12-23: this said 1–15%, but the 1% is a case only 1.6% better; today's engine: 4–16%); one year's effect size is 0.06–0.43 of the bound √(M̄W/(cσ²)) (Finding 60); 80% power would take 37 to over 2000 years |
| S102 | `runs/zero-corr-unequal.py`, `runs/zero-corr-unequal.js` | Finding 57's 1/(JT − 1) does not survive unequal volumes: the first-order price of the pooled ρ̂ at ρ = 0 grows to ≈ 3, 9, 15 × BS/(JT − 1) at volume ratios 10, 100, 1000 (MC: 1.6 ± 0.1 points, 0.09 of BS, at J = 20, T = 5, three cohorts ×100); it stays ≤ 0.2 of BS up to ratio 1000 and ≤ 0.55 in MC anywhere; the app's clipped ρ̂ costs 0.0 ± 0.1 there |
| S101 | `runs/zero-corr-price.js` | At ρ = 0 corrBS no longer loses to BS: S50's 10 points (app, T = 5) were the old own-data Wⱼ, not ρ̂ (forcing ρ̂ = 0 moves them ≤ 1.3); with the current Wⱼ corrBS is 0.5–2 points better in all 8 worlds, the pooled ρ̂ alone costs ≤ 0.4 (Finding 57) |
| S100 | `runs/fh-tau.js`, `app/engine.js` | The Fay–Herriot moment τ̂² (precision-weighted, correlations included) against eq. (39) in corrBS and the BLUP: better in the thesis regime (z ≥ 0.6: 19 of 24 worlds, −1 to −5.5 points of the floor) and with a σⱼ spread at equal-ish volumes (−8 to −16), worse at app volume with a wide volume spread (+2 to +8: τ̂² 1.2–1.6× too high); no uniform winner, eq. (39) stays the default (until S167; corrected 2026-12-23: against today's MINQUE τ̂² FH is worse in 33 of 48 worlds and better in 5 for corrBS, 32 and 10 for the BLUP), FH is `opts.tau = 'fh'` |
| S99 | `runs/lgpif-glm-years.js`, `runs/two-level-exact.js` | Why CV shrinks the LGPIF GLM more than Copas: the effects move between years (Q = 137 on 44 df, all in the entity-type block: the base type's pure premium 14–687 per $M); the year-aware γ_Q = 1 − Q/((T − 1)χ²) (0.36–0.75) gives deviance 100.2 alone, 98.9 with split credibility (CV 99.8 / 98.4, sandwich 101.1); Finding 55: tariff-then-experience is the joint BLUP, Copas' γ its moment estimator, checked exactly |
| S98 | `runs/lgpif-glm-shrink.js` | A fair GLM on LGPIF: the covariate part shrunk by γ = (χ² − k)/χ² (Copas; entity-clustered sandwich γ 0.86, model-based 0.47) or by inner cross-validation (γ 0.10–0.40); CV-shrunk GLM × split credibility reaches deviance 98.4, as good as experience credibility alone (98.2) but ranking worse (Gini 19 vs 23); per-coefficient z hurts; no detectable year shock shared within entity type or county (ρ ≤ 0.01), so no correlated-cohort column |
| S97 | `runs/lgpif-glm.js` | Credibility against a Tweedie GLM with covariates on LGPIF (leave one year out): the GLM is no better than the pool held out (Poisson deviance 101.9, Gini 11), credibility on its relativities helps most per layer (split: deviance −1.4 ± 0.65, Gini +4.6 ± 2.6 against the GLM), experience credibility without covariates is best (deviance 98.2, Gini 23); MSE separates nothing; MAE rewards under-pricing on zero-heavy data (pool × 0 has MAE 72) |
| S96 | `runs/group-crossfit.js` | Grouping by a cut of the sorted estimates, chosen on held-out years: loses to one group in 56 of 72 worlds (many candidate cuts: the minimum score is nearly always a split); one group against the whole procedure halves the loss but wins only with clusters ≥ 3τ apart; no app step |
| S95 | `runs/clip-heldout.js` | Clip or keep ẑ chosen on held-out years: no difference anywhere (≤ 0.12 points of the floor), because corrBS's ẑ stays in [0, 1] even where z* = 3.7: with 2–4 regions it pools the variances and shrinks ρ̂, so its K̂ cannot show σ₁ < σ₂ρ; the floor's own clip cost is ≤ 4.8 points; no app step |
| S94 | `runs/bs-tau-bias.js`, `app/engine.js` | Finding 49 sized in the app's worlds: BS's τ̂² estimates τ² − c̄ with c̄ = 13% of τ² at ρ = 0.3, 26% at ρ = 0.6, 52% at T = 5, ≈ 100% at τ = 0.05; group levels and σⱼ spread lower it further; knowing τ² would save BS 10–17 points of the floor, about 10 of them the price of estimating τ² at all |
| S93 | `runs/lgpif-layers.js` | Claim-size layers on real property data (Wisconsin LGPIF, 1,227 entities, 2006–2010, layers 25k/250k given): held-out MSE cannot separate any blend from the pool (top-layer noise); on MAE split beats unsplit by 2.3% of pool (± 0.8), the matrix blend is no better than split (Λ̂ has heterogeneity only in the lowest layer), freq×sev under-prices by 9%; its moment bias correction fails (L̂_FY noise), a balance rescale fixes the level but not the error; size bands: noise uncorrelated across bands despite overdispersed counts, band split = layer split |
| S92 | `runs/variance-credibility.js` (`kappa`), `app/engine.js` | The app's corrBS default variance step switched to S89's volume-aware Wⱼ (σ̄² = σ̂², κ̄ truncated): 45 worlds mean 117.4 against 121.3 (own-data Wⱼ) and 116.0 (model Wⱼ), and better than model Wⱼ in all 12 claim worlds; Finding 35's under-pricing falls to a quarter; limit found 2026-12-23 (S229): with the thesis's σⱼ² spread (1/16–16) this step costs 15 points on average in 8 worlds; S19's jackknife now within 2% |
| S91 | `runs/workerscomp-varfn.js` | A variance function σⱼ² = φ̂·(BS rate)ᵖ̂ in place of per-class variances on workers' comp: p̂ = 1.75 (gamma estimating equations, zero classes kept); held out it is no better than BS (100.9 [99.6, 106.2]) and worse on small classes (104.7 [100.5, 109.2], P 0.03): small classes' BS rate is near the collective, so their σⱼ² is near the pooled one; the classes' variances spread 23 against noise 0.33 around it |
| S90 | `runs/workerscomp-signif.js` | Workers' comp held-out gains over BS are not beyond chance: paired class bootstrap 90% intervals all contain BS (κ abs 96.3 [95.1, 101.3], model W 96.5 [94.8, 103.6]; small classes 98.2 [94.2, 101.3]); the gain comes from the last two years and from 5 classes; κ rel is worse on small classes (104.9 [100.9, 108.4]) |
| S89 | `runs/vc-kappa.js` | Variance blend with the exact noise of σ̂ⱼ² under a compound-Poisson cell, Aⱼσ⁴ + Cⱼκ (κ the fourth cumulant per unit volume, Cⱼ ∝ 1/volume): with the true κ̄ it is at or below BS (oracle 93–106); κ̄ estimated from the classes' squared deviations is 0 in 36–86% of draws and on workers' comp, so the volume term rarely acts. Own-data Wⱼ (the default) is 1.3–3.3× BS's error in claim worlds |
| S88 | `runs/vc-few-years.js`, `runs/variance-credibility.js` | The variance blend's own-data Wⱼ is exactly 0 at T = 2 (equal volumes) and small whenever σ̂ⱼ² is small by chance, so ζⱼ ≈ 1; a model Wⱼ = σ̂⁴·2/(T − 1), the same for all, is better in 27 of 45 worlds (mean 116 vs 121, worst +6, best −82), and slightly on workers' comp |
| S87 | `runs/workerscomp-varW.js` | Why the variance blend (S17) does not pool the small workers' comp classes: their σⱼ² really differ (relative spread 64 vs noise 0.33, even around a variance function p̂ = 1.09), so ζⱼ ≈ 0.99 for any target; pooled-model Wⱼ or a φμᵖ target: all 43.6 vs 44.9, small classes 47.6 vs 46.3 (mixed) |
| S86 | `runs/workerscomp.js` | Real data with z across [0, 1] (Klugman's workers' comp, 121 classes × 7 years): held out, corrBS beats BS by 9% on the small classes (3% with today's variance step, rerun 2026-12-23; ρ̂ 0.07), all of it from per-class variances (ρ = 0 the same); ρ̂ = 0.17 is year effects (−0.01 detrended); all-zero classes get σ̃ⱼ² = 0, z = 1, rate 0 |
| S85 | `runs/hachemeister.js` | First real data (Hachemeister 1975, 5 states × 12 quarters): BS reproduces actuar exactly; raw ρ̂ = 0.50 is the common inflation trend (0.03 after removing it); what moves the rates is per-state σ̃ⱼ² (state 4: 1443 → 1372); held out, cBS ≈ own, BS a few $ worse (corrected 2026-12-23, today's default: ρ̂ 0.33 raw, 0.03 detrended; state 4 1443 → 1394; held out cBS no better than BS) |
| S84 | `runs/volume-default.js`, `runs/balance-rule.js --vol` | Volumes that vary by year become the app default: the page's quoted noise checks stay within simulation noise (skew bias ≤ 0.06 points, power ≤ 0.08), S76's rule keeps its regret (auto 0.6 / max 7.9; today 1.0 / 9.2) |
| S83 | `runs/clip-insample.js` | Clipping corrBS's in-sample ẑ: hurts slightly (≤ 0.1 points) in 7 worlds with every z* in [0, 1] (2026-12-23, today's default: in 1 of 48, by 0.02 points, no more than chance); the app's worlds never reach z* > 1.01, so the large cost (+30%, Finding 36) is unseen there |
| S82 | `runs/balance-volumes.js` | Volumes that vary by year: the cross-fitted level (any volumes now) removes the under-pricing (−166 → +25 bp); `auto` keeps it where that costs error (σⱼ spread) |
| S81 | `runs/rho-level.js` | ρ̂ is biased up (+0.06 to +0.13) by σ̃'s low level (0.63–0.97 of σ̂'s, every draw); ρ̂ from own σ̂ or rescaled σ̃: +0.4, +0.3 points, no default change |
| S80 | `runs/vcw-corr.js` | The corrected Wⱼ (unbiased, Finding 47) fixes Var σ̂ⱼ² and β̂² but worsens corrBS's rates: +4 mean, up to +44 points (T = 3, σⱼ spread 2) |
| S79 | `runs/volume-noise.js` | Volumes that vary by year: the fits and their ranking stand; the balance rule had silently always balanced (no cross-fitted level), up to +110 points; now prices the exposure-weighted level |
| S78 | `runs/psd-projection.js` | K̂ on the nearest PSD Σ̂⁺: the error moves ≤ 0.5 points; Σ̂ is PSD whenever volumes share one shape over the years, and fails at T = 3 with J > T otherwise; the gain is that K̂ ≻ 0 is a theorem in every draw |
| S77 | `runs/group-choice.js` | Groups or none on held-out years: regret 0.9 / max 4.0 (today 1.3 / 4.8, no better than always or θ̂ > 0) though its picks barely follow φ; the stakes are small (−10 to +7 points) |
| S76 | `runs/balance-rule.js` | Balance iff the plug-in cost on K̂ is negative: regret 0.5 / max 6.9 (never 0.4 / 12.2, always 22.2 / 205.6, held-out 10.3 / 99.2) (rerun 2026-12-23, today's corrBS: 1.4 / 8.4, never 0.3 / 13.2, always 23.4 / 209.4) |
| S75 | `runs/balance-cost.js` | Cost of balancing = E(T − μ̄)² − E(r̄ − μ̄)², exact per draw; cross-fitted level 1.2–2.2× corrBS's own error with σⱼ spread 2 |
| S74 | `runs/blup-verdict.js` | The bootstrapped gain-against-price verdict for the BLUP adds nothing; S72's BLUP loss is the balance switch (corrBS itself +22 mean, up to +206 points balanced) |
| S73 | `runs/blup-price.js` | The BLUP's weight price over the blend on corrBS's `K̂`: +32 to +38 points with a σⱼ spread at app volume, ≤ +4 with equal σⱼ; (rerun 2026-12-23, today's corrBS: +15 and +30, ≤ +1); no sign in general |
| S132 | `runs/pooled-minque.js` | Exploration, Finding 78's rank-one forms vs pooled MINQUE (prior I; prior = true table) on simulated paid triangles N = 5..10 (AR(1) φ = 0.5, C = cI, common s², τ², means μⱼpₜ, loadings and volumes from exposure): exact normal-theory RMSE of γ̂, ĉ, ŝ², τ̂² is 20-400 x the true value for the rank-one forms (base worlds, up to 720 at noise ×0.25) (it grows with the level: they are not invariant on the left) against 0.9-26 x for MINQUE(I) and 0.6-18 x for MINQUE(true); P(Var R̂ ≤ 0) of the newest year 49-52% (rank-one), 38% → 0.7% (MINQUE(I), N = 5 → 10), 33% → 0.3% (true prior); the plug-in Ẑ never beats the best fixed weight (Benktander Z = p, excess 0.8-1.8% of the best blend, or CL when φ = 0.9) |
| S133 | `runs/pooled-zhat-far.js` | Exploration, the S132 plug-in Ẑ in worlds with Z* far from p (N = 7, 10; noise-, level- and persistent-factor-dominated): Finding 80's "Ẑ never beats Z = p" fails when Z* ≥ 1 (MINQUE(I) Ẑ 15-629% excess against Z = p 53-1318%), holds when Z* ≪ p (Ẑ 10-41% against BF and Z = p 0.1-4.8%); clipped to [0, 1] Ẑ can never beat CL when Z* > 1, unclipped above, MINQUE(I) Ẑ beats every fixed weight in the level-dominated world at N = 10 (58-75% against CL 214-624%) and at N = 7 for year N−1 (146% against 306%) |
| S135 | `runs/gamma-stability.js` | Exploration → general target: is γ̂ of the joint (μⱼ, σⱼ²) blend stable enough for an app option? Regions world with σⱼ² ∝ μⱼ (γ > 0), J = 10–50, T = 3, 5, 50–1000 vehicle-years: sd(γ̂)/mean(γ̂) 1.3–2.7 at J ≤ 20 (every cell > 1), 0.9–2.0 at J 30–50, P(γ̂ ≤ 0) 35–69% at J ≤ 20 (27–47% at J ≥ 30), median γ̂/γ 0–0.7; engine world and Development world (γ = 0): P(γ̂ ≤ 0) 48–86%; verdict unstable, no app option |
| S136 | `runs/ultimate-se.js` | Practice (PLAN-ultimates U4), a standard error for every ultimate from the triangle alone, calibrated: Mack (1993) for CL, and one delta method (additive model with a random level, Mack 2008 + BS level variance) for CL, BF, Benktander; Development world, realized ultimate, 1000 draws: within one cover the delta SE covers 64–69% / 93–95% (±1/±2 SE) at every age and per accident year, model vs realized error correlation of neighbouring months within ~0.05; raw Mack fails in the tail (56%/82%), smoothing does not fix it; on a slice adding covers with independent shocks CL-type SEs undercover (41–49% ±1), BF 60–67%, fitting each cover and adding restores 66–69%/94–95% (Finding 88); CAS wkcomp vs lag-10: incurred young lags 73–74%/92–94%, paid 54–56%/82–85% (rms z 1.7–1.9), realized error correlation of neighbouring years 0.47–0.61 against the model's 0.18–0.32 |
| S137 | `runs/ultimates-pricing.js` | Practice (PLAN-ultimates U5 study), Finding 89's closed-form table by simulation: CL loss ratios with volume w·p vs CL ultimates as exact vs naive BF (external prior, Cape Cod) as pricing data; R = 20 portfolios, 10- and 3-year paid/incurred patterns, κ = 1, 3, 10, with the pattern pooled-fitted, κ̂ fitted, the Development world's year shock (ν = 0.15), and a CAS wkcomp hold-out pricing accident year c+1 from the cut triangles: known parameters reproduce §6 (MC within 0.01 of the closed form; as exact 1.05–1.99, BF ext 1.01–1.54 of the best MSE); **fitted, the ordering is no longer clean** (CL w·p 1.03–2.14 of the oracle, best of four treatments in 11 of 30 cases; 3-year histories lose 40–110% to estimation, τ̂² = 0 in 25–77%); CAS paid: BF 17–21% worse than CL w·p, **as exact 1–2% better** (−0.43 ± 0.18), mature years only +47%, incurred all within 0.4%; closed form with persistent year effects (AR(1)) reproduces the reversal |
| S138 | `runs/ultimates-persist.js` | Practice (PLAN-ultimates U5, target T7), a fitted year-persistence φ̂ inside the Core BLUP (K = K_level(φ̂) + diag(σ̂²/(w p̂)), AR(1) variogram fit, no hand-set number) against exchangeable CL w·p and "as exact": simulation with AR(1) year effects (target next year's level; R = 20; 3 patterns × κ = 1, 3, 10 × φ = 0, 0.5, 0.9) and the S137 CAS hold-out; known parameters reproduce S137's closed form; **fitted, φ̂ beats both in 5 of 27 cases (10-year histories, κ = 1, φ ≥ 0.5) and loses at κ = 10 and at 3 years**; CAS: φ̂ = 0.98 (ceiling) in all 12 fits, MSE paid 32.4 → 21.7, incurred 48.9 → 28.5, but the gain is mostly a common market movement (falling loss ratios), not company-level AR(1) persistence |
| S139 | `runs/ultimates-market.js` | Practice (PLAN-ultimates U5, T7 follow-up), a **market factor** common to companies (local level or local linear trend, REML on the cross-section means, no hand-set number) plus the company level in one Core BLUP (universal kriging, Woodbury on the Kronecker `K`), pooled-pattern error in `K`; simulation with no / random-walk / trend / cycle / turn markets (R = 20, ten years) and the S138 CAS hold-out; **local level gains 12–56% where the market drifts, costs 1–3% with none, loses 4–23% in a cycle and 7–14% at a turn; a fitted trend loses up to 84%**; CAS: level paid 18.2 (cl 32.4, AR 21.7), incurred 36.2 (AR 28.5); company φ̂ stays 0.98 after removing the market (sim: ≈ 0), so CAS incurred's gain is company drift; Finding 90 |
| S140 | `runs/current-year-ultimate.js` | Practice (PLAN-ultimates U5, Monthly), the **current year's ultimate** with the data ending k months into the year: BLUP (conditional, fitted φ̂) vs unconditional (earned months' CL ultimates + unearned months at the earlier years' season mean); exact gap `(d_U − d*)ᵀK(d_U − d*)` is 2–12% on full data, 2–43% on CL data (most of it shrinking young months); **with φ̂ from two years the fitted BLUP loses at k ≤ 4 (+14…+44%) and ties at k = 8–11**; with φ given it ties early and wins 5–13% late |
| S141 | `runs/current-year-index-middle.js` | Practice (PLAN-ultimates U5, Monthly), S140 follow-up: the current-year BLUP with **φ̂ from the external index** and a **middle predictor** (unearned months at the season mean, earned months shrunk by a BLUP with no autocorrelation: needs Â + Ĉ, ŝ², p̂, Σ̂, no φ), at Y = 2 and Y = 3; **index φ̂ removes the early-year loss (tie at k ≤ 4, +4…+15% at k = 8–11, Y = 3 from k = 4); the middle predictor never loses beyond noise (0…+18%) and takes 33% / 57% / 90% of the exact gain at k = 1 / 4 / 11 (θ = 6, 12)**; a third year alone pins φ̂ from k = 4 |
| S142 | `runs/diagnostics-diagonal.js` | Practice (PLAN-ultimates U7, exploration), two triangle-only diagnostics, a **diagonal (calendar) effect** Q and a **drift by accident year** Tr (standardized link-ratio residuals), against where the delta SE fails: the simulated world (10 × 10, 400 draws) sets the false-alarm level; on CAS wkcomp (61 incurred, 57 paid companies) **Q is far above it (median 1.3 vs 0.73; 44–46% of companies above the simulated 95%) but does not rank companies by SE failure** (Spearman with company rms z −0.05…−0.10; paid SE too narrow at every Q tercile, incurred fine at every Q tercile); Tr is not informative |
| S143 | `runs/pattern-shock.js` | Check (Finding 91), a **development pattern pooled over cohorts as a common shock**: first-order cross-cohort covariance of CL loss ratios `m_i m_j Γ_{ts}` (nested `Γ`, largest in the newest year) against Monte Carlo, and the bias of the off-diagonal shock estimator `Ĉ₁₂` with **no shock** (`C = 0`); **simulated within noise of the first order** (e.g. `E Ĉ₁₂` 3.83 ± 0.11 vs 3.75 ×10⁻⁴, two ages); per-cohort patterns give no cross term; the shock fit books 14% of the pattern's covariance of the means over ten years |
| S134 | `runs/pooled-zhat-shrink.js` | Exploration, shrinking the pooled plug-in towards Benktander, Z_k = p + k(Ẑ − p) (MINQUE W = I; S132 base and φ = 0.9 worlds + S133's four, N = 5..10, newest year and N−1): along the line the excess MSE is a parabola in k with minimum at k_opt = (Z*−p)·E(Ẑ−p)/E(Ẑ−p)²; **the best k is 0 or 1, almost never in between**: 0 where Z* ≈ p or Z* < p (every N), 1 where Z* ≥ 1 (level-dominated, N ≥ 5; persistent factor), 0.5-1 only for Z* 0.7-1.1 (φ = 0.9); k = 0.5 pays 2-5% (base) against Z = p 0.0-1.8% and keeps only 25-40% of the gain at Z* ≥ 1; James-Stein k̂ = d²/(d²+V̂) (V̂ stable, never < 0) lands between (base 4-17%, level-dominated 203-635% against k = 1 186-630%, Z = p 647-1318%); pretest |d| > √V̂ and one REML-style step move little |

## Observations

- S1. *[numerical]* **The best fixed θ grows with the correlation and with the data.** It is 0 at ρ = 0 and close
   to 1 at ρ = 0.9 or with T = 20 years. The curve is flat near its minimum: θ = 0.95 is within a
   few points of the best, *except* with a short history (T = 5) or a small τ (τ = 0.03 at ρ = 0:
   182 against 156 at θ = 0).
  *General:* partly: res:bestTheta gives the best damping of the table (it grows with the signal and falls with the noise of the pairs); the rates want a different θ (S12), so for the rates it is open. Settled 2026-12-23: the error of the table alone cannot give the θ for the rates (Finding 149).
- S2. *[numerical]* **θ = 1 (no damping) is risky.** With T = 5 years and 8 regions, `K̂` is not positive definite
   in up to 23% of draws. With a small τ, θ = 1 costs +60–100 points.
  *General:* partly: res:damped, any θ < 1 keeps K̂ positive definite; the size of the cost is numerical. Condition: the matrix of estimated correlations must itself be positive semidefinite; correlations estimated pair by pair need not be.
- S3. *[numerical]* **A shrinkage rule from data is near the best fixed θ.**
   `θ̂ = ρ̄² / (ρ̄² + (1 − ρ̄²)²/(T − 1))`, with ρ̄ the average estimated correlation over the pairs:
   signal ρ̄² against the sampling variance of a correlation from T years. It lands within 0–2
   points of the best fixed θ in 23 of 24 worlds (worst: +7, at τ = 0.03, ρ = 0.6). It needs no
   tuning and goes to 0 by itself when there is no correlation.
  *General:* partly: res:bestTheta gives the best damping of the table (it grows with the signal and falls with the noise of the pairs), and this rule is its plug-in with the average correlation; the 0–2 points are this world's. The damping that is right for the table need not be right for the rates (Finding 149).
- S4. *[numerical]* **The common-covariance fit (G1 as stated) breaks down when volumes differ.** At θ = 0.95 it is 104–193,180 % of the floor (corrected 2026-12-23: the low end said 116; for some hours this line also called the high end a stray number, wrongly: it is 193,180, at J = 8, T = 10, ρ = 0.6, τ = 0.03). True covariances scale like `1/√(wᵢ* wⱼ*)`, so one common `c`
   exceeds the noise variance `vⱼ` of the large regions. Then `τ̂² + vⱼ − c` in
   `zⱼ = τ̂²/(τ̂² + vⱼ − c)` is near zero: |z| > 3 in 18% of draws at ρ = 0.6 (max |z| ≈ 1600).
   Equal covariances is the wrong one-parameter model unless the volumes are equal.
  *General:* proved (Finding 56, `CommonCov.lean`): the mean covariance exceeds the largest cohort's v_j once its volume is 1/ρ² times every other (exact for two cohorts), never while w_max/w_min ≤ 1/ρ; then z_j is unbounded.
- S5. *[numerical]* **A common *correlation* works best overall.** `Σ̂ᵢⱼ = ρ̄ √(Σ̂ᵢᵢ Σ̂ⱼⱼ)`, damped by θ̂: best or
   tied best in almost every world, often better than the best fixed θ of the full `K̂` (fewer
   parameters to estimate). Its Σ̂ is positive semidefinite for ρ̄ ≥ 0, so `dampedK_posDef`
   applies.
  *General:* partly: the table is positive definite for ρ̄ ≥ 0 (res:damped). Fewer parameters beat more, to first order, when the extra ones are truly zero, both fits are the best ones and fourth cumulants are zero (Finding 148); "best in almost every world" is a ranking.
- S6. *[numerical]* **At ρ = 0, BS is still slightly better** (111 against 114 for the full fit). That is the
   cost of estimating correlations that are not there. Under correlation, BS loses 10–80 points.
   **Corrected 2026-12-23:** the reason was wrong. The 114 is already in the θ = 0 column, where `K̂` has no correlations. In a post hoc check (1000
   draws, today's engine) the damped fit loses 2.7 ± 0.8 points (1 SE) to BS at J = 8, T = 10 and 14.4 ± 1.9 at T = 5 with θ = 0, and the same when
   the estimated covariances are left out of τ̂² too: it pays for a separate variance per region (a second check: own variances with BS's τ̂² still lose 13.4 ± 3.2 at T = 5, pooled ones with the thesis's τ̂² lose nothing). Estimated
   correlations cost extra when undamped (θ = 1: 21.6 ± 7.8 and 27.2 ± 3.1).
  *General:* partly: Finding 57, with equal volumes the pooled ρ̂ costs Bühlmann–Straub's first-order price divided by JT − 1; S101 is about corrBS, not this full fit (corrected 2026-12-23: this line said the gap was the old variance blend and gone; the full fit has no Wⱼ, and a rerun on today's engine gives the same 111 against 114).

## Hypotheses (candidate theorems, replace G1/G2 in PLAN.md)

- **H1 (G1 restated).** With `σⱼₜ² = σ²/wⱼₜ` and a common correlation ρ, the pairwise estimators
  give an (asymptotically) unbiased ρ̄, and the blend with `Σᵢⱼ = ρ √(ΣᵢᵢΣⱼⱼ)` has a usable closed
  form (a rank-one plus diagonal `K`: `Core` already has rank-one `K`).
- **H2 (G2).** The shrinkage θ̂ above is the MSE-optimal θ to first order in 1/T. Hard to prove
  exactly; first check the derivation on paper (Ledoit–Wolf-style).
- **H3.** Clipping is not the main fix for wild z: the wild z come from the misspecified common
  covariance, not from the thesis fit (G3 drops in priority).

Not tested yet: unequal lengths, group levels, negative ρ, a country structure in ρ.

## Does it depend on the noise distribution? (`runs/damping-dist.js`, output `runs/damping-dist.out.txt`)

Same study, J = 8, T ∈ {5, 10}, noise laws with mean 0, variance 1 and excess kurtosis
κ = −2 (two-point), 0 (normal), 3 (gamma k = 2), 6 (exponential), 24 (gamma k = 0.25).

- S7. *[numerical]* **The best fixed θ depends on the distribution**, not only on two moments. At T = 5, ρ = 0.3
   it is 0 for normal or two-point noise and 0.75 for κ = 24. So no theorem with only first and
   second moments can give the optimal θ: fourth moments must enter, as given numbers.
  *General:* partly: res:bestTheta with the variances of res:varQuad, so the best θ for the table depends on fourth cumulants. No rule that uses only the mean squared error of the covariances is right for the rates (Finding 149).
- S8. *[numerical]* **The θ̂ rule tracks the best θ under every law** (within 0–3 points in all 40 cases), although
   its variance term `(1 − ρ̄²)²/(T − 1)` is the normal-theory one. It adapts per draw, and the
   error curve is flat near its minimum.
  *General:* none; a comparison of rules in the worlds visited.
- S9. *[numerical]* **The fit can beat the floor under heavy tails** (93–99 at κ ≥ 6, ρ ≥ 0.6). The floor is the
   best blend with *fixed* weights `z, b`; the fitted weights depend on the data, so the fit is a
   non-linear estimator and is not bound by it. The app should call the floor "the best fixed
   blend", not "the best possible".
  *General:* partly: res:plugIn, the cross term 2E[AB] can be negative; its sign for Bühlmann–Straub is Finding 38 and Finding 39.
- S10. *[numerical]* **Per-region variances are fragile with short histories.** Two-point noise, T = 5, ρ = 0: the
    full fit scores 184 even at θ = 0, BS 118. With T = 5 a region's σ̂ⱼ² is often near 0
    (all years on one side), so its vⱼ ≈ 0 and it grabs the weight. BS pools σ̂² over regions.
  *General:* partly: res:vcKappa and Finding 51 bound the trust in a short history's own variance.

## What a distribution-free theorem can say

- The thesis model assumes only that years are *uncorrelated*. The variance of the pairwise
  estimators involves fourth moments `E[εᵢₜεⱼₜεₖₛεₗᵤ]` across years, which "uncorrelated" leaves
  free. A theorem about Var of the estimators needs either those numbers as parameters or a
  stronger assumption on years (e.g. independent years with given fourth moments). That is a
  modelling choice, not a distribution.
- **Exact and distribution-free:** for estimates `ŝᵢⱼ` with mean `sᵢⱼ` and variance `Vᵢⱼ` (given
  numbers), `E Σ (θŝᵢⱼ − sᵢⱼ)²` is minimised at `θ* = Σs²/(Σs² + ΣV)`. θ̂ is a plug-in of this.
  The link from this proxy loss to the rates' MSE stays numerical.
- **The ratio ρ̄** has no exact moment-based expectation. Avoid it: with a common σ (BS noise)
  the common-correlation `K` needs only `ρσ²` and `σ²`, both with unbiased *linear* estimators,
  so `K̂` is entrywise unbiased with no ratio. With region-specific σⱼ the ratio is unavoidable;
  then only asymptotic results (T → ∞, needs a law of large numbers and independent years) exist.

## A distribution-free θ̂ from the data (`runs/damping-vhat.js`, `runs/damping-oracle.js`)

Rule: `θ̂ = 1 − ΣV̂ᵢⱼ / Σŝᵢⱼ²` (Ledoit–Wolf form), with `V̂ᵢⱼ = T·s²(p)/Dᵢⱼ²` from the yearly
products `pₜ` (independent years, no normal-theory formula); raw and correlation scale agree.

- S11. *[numerical]* **It is worse than the normal-theory rule**, by up to 10 points, at high ρ and with heavy
    tails: it damps too much (θ̂ ≈ 0.5 where the best θ is 0.95–1).
  *General:* none; a comparison of two plug-in rules in the worlds visited.
- S12. *[numerical]* **Damping's fault is its target, not V̂.** The oracle optimum of the stand-in loss
    `E Σ (θŝᵢⱼ − sᵢⱼ)²`, from the true variances: normal, ρ = 0.9: 0.80 (V̂ rule: 0.81, so V̂ is
    accurate there); κ = 24, ρ = 0.9: 0.29 (V̂ rule: 0.52; V̂ underestimates heavy tails from 10
    years). But the best θ *for the rates* is 0.99 there. Heavy tails make Σ̂ a worse estimate of
    the population K, yet the rates want *less* damping.
  *General:* proved by counterexample 2026-12-23: the best damping for the table need not be the best for the rates, and the table's error cannot tell which (Finding 149, Lean).
- S13. *[hypothesis]* **Why (hypothesis H4):** Σ̂ is computed from the same years as the region means. A hard
    winter in this data set inflates Σ̂ in the same draw, and GLS then cancels that very shock.
    So Σ̂ is useful as a measurement of *this* history's common noise, not only as an estimate of
    K. Damping towards the population K throws that away. The same effect lets the fit beat the
    fixed-weight floor (finding S9).
  *General:* partly: refuted for equal volumes (S146, Finding 94: the shock never enters the cross term there, which is ≤ 0 to first order for every θ); for unequal volumes true in sign but small (S147): only a non-normal shock enters, through the shock's sample variance in Σ̂, worth a few percent of the floor against damping's `E B²` gain.

**Consequence for G2.** The shrinkage lemma (θ* = S/(S + V)) is true and distribution-free but
optimises the wrong loss: it is not the θ the rates need. Use damping for safety (`K̂ ≻ 0`) with θ
near 1 once a correlation is clearly present, and θ → 0 only when ρ̄ ≈ 0. The normal-theory rule
does exactly that, which is why it works; its variance formula is not the reason.

## Towards a fit with no tuning (2026-11-14, owner: "the fit is determined by its own data only")

Scripts: `runs/damping-cv.js`, `runs/common-rho.js`, `runs/common-rho-mom.js`, `runs/common-rho-misspec.js`,
`runs/variance-credibility.js` (outputs in the matching `.out.txt`).

- S14. *[numerical]* **Cross-validation (leave one year out) is no help.** Data-only and in theory unbiased for
    ranking methods, but noisy, and too cautious: a held-out year's common shock cannot be
    cancelled, so it undervalues correlation modelling (finding S13). At ρ = 0.9 it scores
    120–129 where the fixed rules score 110.
  *General:* partly: res:heldout and res:heldOut_price; that it undervalues correlation is open. *Correction 2026-12-23:* res:heldout says that the score is unbiased for the error of the fits on the shortened history, for every correlation between cohorts when the years are independent. So an undervaluation is noise or the lost year, not a bias of the score.
- S15. *[exact]* **A common correlation needs no damping.** With one ρ ∈ [0, 1) the estimated table is
    `Σ = Λ((1 − ρ)D + ρG)Λ` (G the Gram matrix `Sᵢⱼ/(wᵢ*wⱼ*)`, D its diagonal, Λ = diag σⱼ), positive
    definite by `K_posDef` for a PSD ρ-table. θ̂ and its normal-theory formula disappear.
  *General:* proved: res:posdef and res:pooled.
- S16. *[theory + numerical]* **Correlated BS (one σ², one ρ) is best wherever its assumptions hold** (one σ², one ρ, `ρσ²` by one moment equation over all pairs, unbiased, no
    ratio): best or within 1 point of best in all 64 worlds where its assumptions hold, and equal
    to BS at ρ = 0. Robust to a country structure in ρ. **But it fails with region-specific σⱼ**
    (139–146 against 121 for the full fit): the pooled σ̂² is its weak point. (Rerun 2026-12-23, today's engine: 139–146 against 118–121.)
  *General:* partly: res:pooled gives the unbiased moment equation for ρσ²; the ranking is numerical.
- S17. *[numerical]* **Credibility for the variances fixes correlated BS's pooled σ̂².** `σ̃ⱼ² = ζⱼσ̂ⱼ² + (1 − ζⱼ)σ̂²` with
    `ζⱼ = β²/(β² + Wⱼ)`: `Wⱼ` the variance of σ̂ⱼ² estimated from the yearly terms (independent
    years), `β²` the between-region variance of the σⱼ² by a moment equation. This is
    Bühlmann–Straub one level up. Then ρ by one moment equation on the standardised pairs. Over 45
    worlds (equal or spread σⱼ, ρ = 0 / 0.6 / countries, three noise laws, T = 5 / 10, J = 8 / 20)
    it is the most robust fit: best or near best almost everywhere, typically 5–30 points better
    than the full fit when σⱼ differ and ρ > 0. Weak spot: two-point noise with T = 5 at ρ = 0
    (182 against BS 116), the lattice case where a region's σ̂ⱼ² is often ≈ 0.
  *General:* partly: res:vcKappa and Finding 51; the ranking is numerical.

## Ansatz

**Correlated Bühlmann–Straub with credibility-weighted variances.** Parameters τ², σⱼ² (shrunk
towards the pooled σ², the shrinkage itself estimated), one ρ; every step a moment equation;
nothing to tune; `K̂ ≻ 0` by construction. Provable pieces, distribution-free:
1. `K ≻ 0` for a common ρ ∈ [0, 1) (corollary of `K_posDef`).
2. Equal σ: the pooled moment estimator of `ρσ²` is unbiased (linear in the data products).
3. The variance credibility factor ζⱼ is the best linear blend of σ̂ⱼ² and the pooled σ̂²: an
   instance of `bs_z` / `Core.bestZ_of_diag`, with the fourth moments as given numbers. Its
   unbiased estimators (`Wⱼ`, `β²`) need independent years.
4. Not unbiased end to end (estimates are plugged into z, as in classical BS). The quality of the
   whole stays numerical, like Prasad–Rao (1990) treat the EBLUP.
Literature to read for it: Ebrahimzadeh et al. (2012) (common-effects estimators), the
small-area work on shrinking means and variances (arXiv 1507.05179), Bühlmann–Gisler on
heterogeneous variances.

## Can the fit estimate its own error? (`runs/msep.js`, output `runs/msep.out.txt`)

Jackknife MSEP of Jiang, Lahiri & Wan (2002, Ann. Stat. 30), deleting one year at a time
(independent years): `MSEPⱼ = g₁₂ⱼ(θ̂) − (T−1)/T Σₜ (g₁₂ⱼ(θ̂₋ₜ) − g₁₂ⱼ(θ̂)) + (T−1)/T Σₜ (rateⱼ(θ̂₋ₜ) − rateⱼ(θ̂))²`,
with g₁₂ the known-parameter MSE (`blendMSE`) and θ̂₋ₜ the parameters re-estimated without year t
(region means kept). Data only, distribution-free, no tuning. 27 worlds, 1000 draws each.

- S18. *[theory + numerical]* **Plugging the estimates into the known-parameter MSE understates the error** by 13–50%
    (ratio 0.50–0.87): it misses the price of estimation. The direction is theory under normal
    noise (Kackar–Harville: MSE = g₁ + g₂ + E[d²] with E[d²] ≥ 0); without normality the cross
    term C of S21 can be negative, so the direction is only numerical there.
  *General:* partly, with proof for the best rule: with unbiased moments and `K̂ ≻ 0` the stated error is on average at most the best rule's true error, for every design and law, and the gap to the fitted rate's error is exact (Finding 144, Lean; res:plugIn). It does not hold for a truncated τ̂² without level differences or for a blend whose average is refitted; how far it can fail there is bounded (Finding 158). For the portfolio's error given the levels a stated error with a proof exists for Fay–Herriot's τ̂², cut, normal noise, known σ² (Finding 165). The 13–50 % are this study's.
- S19. *[numerical]* **The jackknife MSEP is right on average within about ±15%.** With equal σ and T = 10 it is
    0.97–1.02 for normal and gamma noise; heavy tails (κ = 24) overstate by 11–17% (cautious);
    region-specific σⱼ understate by 10–15% (0.85–0.90), probably because the variance credibility
    shrinks the noisiest regions' σ̃ⱼ² towards the pool, a bias the jackknife does not see. T = 5
    is rougher (0.87–1.21). Per region the ratio spreads more (0.66–1.98 in the worst world).
  *General:* open: nothing on the jackknife in Lean.
- S20. *[numerical]* The estimation part g₃ is 6–50% of the MSEP: large with few years or heavy tails, small with
    many regions. That is the "price of estimation" the app shows as fit − floor, now estimated
    from one data set.
  *Post hoc (2026-12-24), from `msep.out.txt`'s rounded columns (naive, jackknife, share of g₃), no new run:* jackknife − naive − g₃,
  the bias correction of g₁₂, is 0.1–1.2 times g₃ in the 27 worlds (median 0.5), Both are estimates (g₃ too large at T = 5, S22), so it does not measure the true second term.

Not measured yet: how noisy one data set's MSEP estimate is (its spread across draws), and
whether an interval `rate ± 2√MSEP` covers the true level as often as it should.
  *General:* partly: that a second term must be added is Finding 144; that it is about as large is a heuristic; the sizes are numerical.

## The two extra terms, measured (`runs/msep-terms.js`, output `runs/msep-terms.out.txt`)

Fit error = e* + d with e* the floor's error and d = fitted rate − floor rate, so
MSE(fit) = MSE(floor) + C + g₃ with C = 2E[e*d], g₃ = E[d²]. In % of the floor MSE, 2000 draws:

- S21. *[theory + numerical]* **The cross term C follows the excess kurtosis, not the skewness.** ρ = 0.6, T = 10: two-point
    (κ = −2) +1.9, normal 0.0, gamma k = 2 (κ = 3) −2.5, gamma k = ¼ (κ = 24) −24.8, and its mirror
    image (skewness −4, same κ) −24.1. Reason: d = (ẑ − z)(μ̂ⱼ − μ̂) + …, a parameter error
    (quadratic in the noise) times a linear term, so e*·d is of fourth order in the noise. Under
    normality the fourth cumulants vanish and C = 0 (Kackar–Harville). Heavy tails make C negative:
    a large shock inflates the deviation μ̂ⱼ − μ̂ *and* the variance estimates, so ẑ shrinks harder
    exactly when the raw mean is most off. The fit corrects itself; that is why it can beat the
    floor.
  *General:* partly: res:varQuad and Finding 38 (the cross term's sign follows the noise kurtosis).
- S22. *[theory + numerical]* **The jackknife g₃ is good with T = 10 (0.87–1.15 of the true E[d²]) and too large with T = 5
    (up to 2.7×)**, also at ρ = 0 (1.5–2.2×), where ρ̂ sits on its truncation at 0. Upward bias is
    expected (Efron–Stein inequality: the jackknife variance estimate is biased upwards for any
    statistic of independent units) and grows near the kinks (truncation of τ̂², ρ̂, β²).
  *General:* none for the jackknife; the exact shortfall of a stated error is Finding 144; with a cut `τ̂²` or a refitted average, Finding 158; one that is safe on average for the portfolio total, Fay–Herriot's τ̂², normal noise, known σ²: Finding 165.
- S23. *[theory + numerical]* **The jackknife MSEP has no C at all.** Jiang–Lahiri–Wan work with the best predictor, whose
    error is orthogonal to every function of the data; a linear credibility blend's error is only
    orthogonal to linear functions, so C ≠ 0 without normality. The earlier 11–17% overstatement
    under heavy tails is this missing negative C.
  *General:* open: theory (Jiang, Lahiri and Wan), not in Lean.

## SURE: choosing the shrinkage, and estimating the error (`runs/sure.js`, output `runs/sure.out.txt`)

SURE (Stein 1981) with Σ̂ from the moment fit plugged in for Σ; 27 worlds, 1000 draws each.

- S24. *[numerical]* **SURE-chosen τ² (Xie–Kou–Brown style) is worse than the moment fit everywhere**: +3 to +25
    points (e.g. 108 → 118 at J = 8, T = 10, normal, ρ = 0.6), also under normal noise. Its τ² is
    too large on average (1.1–4.7× the truth, moment fit 1.0–1.5×) and noisy. Minimising one noisy
    risk estimate over τ² overfits it; Xie–Kou–Brown's gains are for hundreds of units, we have
    8–20. The moment estimator of τ² is the better choice here.
  *General:* none; a ranking in the worlds visited. That the smallest score is optimistic, and what a choice by a score can cost, is Finding 153.
- S25. *[numerical]* **SURE as an error estimate for the moment fit is right on average within −30% / +15%**
    (0.70–1.15), the jackknife within −15% / +28% (0.85–1.28). SURE is better under heavy tails
    (κ = 24: 0.81–1.15 against 1.12–1.28), the jackknife under normal and gamma(2) noise. SURE is
    only exact with Σ *known*; plugging in Σ̂ (from T − 1 degrees of freedom) makes it too small,
    most with T = 5 and with region-specific σⱼ (0.70).
  *General:* partly: res:givenLevel, SURE is unbiased with the noise variances known, and under normal noise the term it needs for a fitted Fay–Herriot τ̂² lies between 0 and 4 (Finding 165); with Σ̂ plugged in open. For the plain stated error the direction is Finding 144.
- S26. *[numerical]* **Neither SURE nor the jackknife predicts the error of one particular data set**: the per-draw correlation of SURE
    with the actual loss is −0.13 to 0.28. The loss of one data set depends on where the unknown
    levels happen to lie; an MSEP estimate is about the average over such data sets. For the app:
    show the MSEP as "typical error", not as an interval that covers the truth in this data set.
  *General:* none: an error estimate is an average over data sets by definition.

**Verdict on the distribution layer (so far).** For choosing the fit it does not pay: the
moment fit wins. For the error estimate, SURE and the jackknife are comparable, with opposite
strengths. A normal-noise refinement that accounts for Σ̂ (its Wishart distribution, independent of
the means under normality) could remove SURE's downward bias; that is the one place where a
distribution clearly helps. Not tried: Hudson's identity for a gamma family (needs a model where the
variance follows the mean, unlike our additive noise).

## corrBS flags and the cost of balance (`runs/vc-balance.js`, output `runs/vc-balance.out.txt`)

corrBS shows negative b in ≈70%, off-balance > 1% in ≈45%, z > 1 in ≈40% of draws at ρ = 0.6,
σⱼ spread (app world, gamma noise). Are these the fit's fault? Compared with the floor (true K, τ²)
and with three ways to force exposure balance Σⱼ wⱼ*μ̂ⱼᵇ = Σⱼ wⱼ*μ̂ⱼ, z kept: BS-style collective
μ̂ = Σ wⱼ*(1 − zⱼ)μ̂ⱼ / Σ wⱼ*(1 − zⱼ); every rate scaled; every rate shifted by the same amount
(benchmarking, Wang–Fuller–Qu 2008, the smallest change in our exposure-weighted loss). 19 worlds,
1000 draws each, errors in % of the floor.

- S27. *[exact + numerical]* **Negative b and off-balance are properties of the optimum, not of the fit.** The floor has a
    negative bⱼ in every world with ρ > 0 (min b −0.003 to −0.09; exact, the floor's b is fixed by K),
    and is off-balance by more than 1% in 54–80% of draws when σⱼ differ (numerical: the share
    depends on the noise law) (5–57% with equal σ and ρ > 0). The blend is balanced, for
    all data, exactly for weights vⱼ ∝ bⱼ/(1 − zⱼ) (since Σ vⱼ(μ̂ⱼ − μ̂ⱼᵇ) = Σ vⱼ(1 − zⱼ)(μ̂ⱼ − μ̂));
    in BS that is vⱼ ∝ wⱼ*, with a diagonal K it is the precision wⱼ*/σⱼ² (checked to 10⁻⁶), and
    with ρ > 0 some vⱼ are negative, so no positive volume measure is balanced. Exposure balance
    is the right target only for BS.
  *General:* proved: res:balance and res:z1_range.
- S28. *[exact + numerical]* **Forcing exposure balance is not cheap.** Best of the three (shift ≈ scale < BS-style): with σⱼ
    spread, +6 to +15 points of the floor at ρ = 0.3 and +14 to +32 at ρ = 0.6 (corrBS 112 → 126 at
    J = 8, T = 10; 116 → 148 at J = 20; numerical), i.e. up to about 30% more error, eating half or more of corrBS's gain over BS (today's corrBS: up to a third, see the update after S29). Balancing the floor itself costs as much, and that part is exact
    (`runs/exact-balance.js`, no simulation): at ρ = 0.6 with σⱼ spread 100 → 121–141 by a shift and
    124–149 BS-style (the simulation gave 122–146 and 125–152); the best balanced blend (FINDINGS
    15) 147–196 over all worlds.
    Why: the exposure-weighted mean carries the common year shock; GLS removes it with the hedge
    weights, balance puts it back into every rate. At ρ = 0, equal σ, it costs 0–1 point. The
    BS-style collective is the worst and unstable when Σ wⱼ*(1 − zⱼ) is small (vc 109 → 208 with
    volume spread 2). So no balance switch in the app.
  *General:* partly: res:bestBalanced and res:balanceCost give the cost exactly; its size is numerical.
- S29. *[exact + numerical]* **z > 1 is harmless.** The floor never has z > 1 in these worlds (exact), but its largest z is 0.87–0.99
    at ρ > 0 (the biggest region, partly hedged by the others); ẑ lands above 1 by estimation noise.
    Capping ẑ at 1 (thesis eq. (34)) changes the error by less than 0.5 point in every world
    (numerical).
    **Updated 2026-12-23** (S28, S29; rerun on today's engine): z > 1 is now in 0 % of draws at σⱼ spread, ρ = 0.6, J = 8, T = 10 (was ≈ 40 %; still 20 % with equal σⱼ), an effect of
    the volume-based Wⱼ. With σⱼ spread a shift costs +7 to +16 points at ρ = 0.3 and +14 to +39 at ρ = 0.6 (up to a third more error; J = 20: 116 → 155), 37–58 % of the gain over BS ("half or more" was loose already: 33–60 % in the saved output). The unstable example 109 → 208 is now 109 → 128. The exact parts are unchanged.
  *General:* partly: res:clipZ and Finding 36 (clipping is harmless iff z* ∈ [0, 1], and for a held-out ẑ); an in-sample ẑ is open (S83).

App: corrBS moves these three flags from warnings to notes ("expected under correlation", or
"with region-specific σⱼ" when ρ̂ = 0 but β² > 0); τ̂² ≤ 0 stays a warning. Lean candidate (Core,
one line from `blend`): Σ vⱼ(μ̂ⱼ − μ̂ⱼᵇ) = 0 for all μ̂ iff vⱼ(1 − zⱼ) ∝ bⱼ; with diagonal K the
balanced weights are 1/(Kⱼⱼ − τ²). `bs_balance` is the BS case.

## The plug-in BLUP under pair-specific correlation (`runs/blup-pairs.js`, output `runs/blup-pairs.out.txt`)

Finding 18 asks whether the best linear unbiased predictor survives estimating `K`. In the app's
own worlds (one common ρ) the BLUP on corrBS's `K̂` beat corrBS everywhere (PLAN 3c). Those worlds
favour it: corrBS's one-ρ̂ `K̂` is exactly right there. Here the noise has a factor structure
(countries with ρ 0.8 within and 0.2 or 0 between, heterogeneous loadings ρᵢⱼ = λᵢλⱼ, two factors
with some ρᵢⱼ < 0), so the one-ρ̂ `K̂` is misspecified. 18 worlds, 2000 draws each, MSE in % of the
blend floor. Two plug-in BLUPs: on corrBS's `K̂` (app fit "BLUP"), and on the thesis's full damped
`K̂` (every pair estimated).

- S30. *[numerical]* **BLUP on corrBS's `K̂` never loses to corrBS.** In all 18 worlds it is at most
    1 point worse (ties in the hard T = 5 worlds) and up to 23 points better (J = 20, common ρ:
    106 → 83; J = 20, 2 countries with σⱼ spread: 119 → 101). Under misspecification its gain
    is −1 to 18 points: it does not turn into a real loss. It costs nothing at ρ = 0 (PLAN 3c). So
    it is a safe upgrade of the blend on the same `K̂`. (Rerun 2026-12-23, today's defaults: never worse in the 18 worlds, up to 20 points better, 102 → 82.)
  *General:* refuted in general: the price has no sign (Finding 45), and the BLUP loses with a spread of noise levels (S72; with today's corrBS by at most 0.5 points). What holds in every world: the BLUP on a wrong table, not fitted on the same data, is no worse than any rule whose error exceeds the best by the factor of Finding 152.
- S31. *[exact]* **The blend form is expensive with country structure.** With true parameters the
    best blend is 6–18% above the BLUP in MSE with heterogeneous loadings or two factors, but 22–36% (J = 8) and
    61–73% (J = 20) with countries. The blend reaches the other regions only through one μ̂, so it
    cannot tell a same-country neighbour from a foreign one. This is the Finding 18 gap at its
    largest, and it grows with J.
  *General:* proved: res:blup (the blend is one linear predictor, so never better); the size is exact for the worlds chosen.
- S32. *[numerical]* **BLUP on the full `K̂` is high-variance.** With strong structure and enough
    data it is the best fit (J = 20, countries: 78, 92, 84, below the blend floor). With T = 5 or
    unstructured loadings it is often the worst correlated fit (up to 141–144, against corrBS 116–126):
    J(J − 1)/2 noisy pairs. The gap of S31 calls for a `K̂` with few parameters that knows the
    groups (ρ within and between: the group-levels step of the PLAN, step 4), and the BLUP on it.
    (Rerun 2026-12-23: 82, 104, 88 in the J = 20 country worlds, still the best fit there but not always below the floor; at T = 5 118–137,
    still behind corrBS and the one-ρ̂ BLUP in all but one world.)
  *General:* partly: res:plugIn (the price E B²). Settled to first order 2026-12-23: a truly zero parameter never pays against the best fit without it when fourth cumulants are zero (Finding 148, Lean). An ordinary fit of the small model can lose to a good fit of the large one, so "fewer parameters win" is not a law.

## Distance taper against damping (`runs/taper.js`, output `runs/taper.out.txt`, 2026-11-22)

App fit "corr taper": the thesis fit with every pair estimated, `K̂ = R ⊙ (Σ̂ + τ̂²I)` with
`Rᵢⱼ = ρ̂^|i−j|` over the region order (`posDef_distTaper_hadamard`). `ρ̂` minimises the plug-in
loss of S3 per distance, `Σ_d n_d [ρ^2d (r̄_d² + (1 − r̄_d²)²/(T−1)) − 2ρ^d r̄_d²]` (r̄_d the average
estimated correlation of the pairs at distance d); with every pair at distance 1 this is S3's θ̂.
New world switch "decays with distance": noise correlation `ρ^|i−j|` (an AR(1) along the region
order). 16 worlds, 1000 draws, MSE in % of the floor; damping by the app's grid rule (θ = 0.95
unless K̂ fails) and by S3's θ̂.

- S33. *[numerical]* **The taper does not beat damping for the blend.** With the plug-in rule it is
    within 0–4 points of S3 damping in the ordered worlds (e.g. J = 8, T = 10, ρ = 0.6: 113 against
    112) and worse in a short history with a common ρ (T = 5, ρ = 0.6: 138 against 128: it keeps too
    much of the noisy far pairs). Against the app's grid rule (θ = 0.95) it gains 1–9 points at
    ρ ≤ 0.6 in the ordered worlds and at ρ = 0 (the grid rule hardly damps), and loses 1–7 at
    ρ = 0.9 and up to 8 with a common ρ = 0.6.
  *General:* open.
- S34. *[numerical]* **Not the rule's fault: the shape does not help even at its best fixed ρ.**
    Sweeping fixed ρ and θ (600 draws, ordered worlds): the best taper and the best damping are within
    1 point (J = 8, T = 10, ρ = 0.6: 110 / 110; J = 20: 110 / 110; T = 5: 123 / 123), and at ρ = 0.9
    damping is better (111 at θ = 0.7–0.8 against 113 at ρ = 0.9). *[hypothesis]* The blend uses K̂ only
    through the GLS weights b and z, and reaches the other regions only through μ̂ (S31), so getting
    the far pairs right buys little; a predictor that uses each pair (the BLUP) might, and is the
    place to try the taper next.
  *General:* open.
- S35. *[numerical]* **corrBS's one common ρ̂ still beats the taper in ordered worlds**: one common ρ̂, misspecified in the ordered worlds, still
    scores 108–122 in the ordered worlds against 109–138 for the taper, the gap largest with T = 5. Few parameters win
    over a better-shaped table of J(J − 1)/2 noisy pairs (as S5, S16).
  *General:* open: few parameters beat a better-shaped table of noisy pairs.

For the app: keep "corr taper" as an option for ordered cohorts (its K̂ ≻ 0 is proved, ρ̂ comes
from the data), not as a recommendation. "corr" now damps by S3's θ̂ instead of the grid rule
(θ = 0.95 unless K̂ fails; kept as `thetaRule: 'grid'`): up to 12 points better at ρ ≤ 0.6, 0–3
worse at ρ = 0.9 (table above, columns "damp grid" and "damp S3").

## The taper on the BLUP (`runs/taper-blup.js`, output `runs/taper-blup.out.txt`, 2026-11-22)

S34's hypothesis tested: plug-in BLUP on the full `K̂` (every pair), damped by S3's θ̂ or tapered
by ρ̂^|i−j|, against the BLUP on corrBS's one-ρ̂ `K̂` (app "BLUP"). 11 worlds, 1000 draws, MSE in %
of the blend floor; "best fixed ρ" sweeps the taper as an oracle.

- S36. *[numerical]* **With many ordered regions the taper pays, through the BLUP.** J = 20, T = 10:
    BLUP taper 104 / 103 at ρ = 0.6 / 0.9, against BLUP on corrBS's `K̂` 113 / 131 and BLUP damped
    109 / 107; J = 20, T = 20, ρ = 0.9: 92 against 114 and 94, below the blend floor. BLUP on one
    common ρ̂ fails here because the far pairs are nearly uncorrelated (0.9^19 ≈ 0.14) while the
    near ones are strong: one ρ̂ fits neither. The fitted ρ̂ is within 1–4 points of the best fixed
    ρ in these worlds.
  *General:* open. A sufficient condition for the BLUP in every world: Finding 152.
- S37. *[numerical]* **With few regions or one common ρ the taper does not pay.** J = 8 ordered, T = 10: about
    even (BLUP taper 112 / 110 / 123 against 114 / 106 / 125 at ρ = 0.6 / 0.9 / σⱼ spread); T = 5:
    worse (131 / 136 against 128 / 118): 28 noisy pairs are too many for 5 years. Common ρ (taper misspecified): 104–133 against 83–103.
    So the shape matters only once the BLUP can use each pair (S31) and there are enough pairs at
    each distance to average over (n_d grows with J).
  *General:* open.

App: fit "BLUP taper" (`fitBLUPTaper`), for ordered regions with many of them; not a default.

## The exact `V` in the damping rule (`runs/damping-cumulant.js`, output `runs/damping-cumulant.out.txt`, 2026-11-23)

G2 asked to plug the proved variance of `Σ̂ᵢⱼ` into `θ* = Σs²/(Σs² + ΣV)` (`Damping.bestTheta`) in
covariance form. The app's `Σ̂ᵢⱼ` (eq. (39)) carries `√(wᵢₜwⱼₜ)`, so its exact variance is
`Cumulants.variance_sum_mul_lin` with the residual coefficients `√wᵢₜ(δₜₛ − aᵢₛ)`; with unit
weights it is `variance_crossResid` (Node test). Engine: `sigmaHatVar`, `covTheta`,
`fitCorr(data, { thetaRule: 'cov', kappa })`. Plug-ins as S3 (one common r̄, σ̂ⱼ); `κ` the excess
kurtosis of the common year shock (`kₛᵢⱼᵢⱼ = κ covᵢⱼ²/(wᵢₛwⱼₛ)`), 0 or the world's true 3 (testing
only). Oracle: `θ*` from the true table. 32 worlds, 1000 draws, MSE in % of the floor.

- S38. *[exact + numerical]* **The formula is right and the kurtosis term is large.** Monte Carlo
    `Var Σ̂ᵢⱼ` (40 000 draws) agrees with `sigmaHatVar` within 1–3% with the true κ; normal theory
    (κ = 0) is 30–45% too small in the gamma worlds. Exact: for `i ≠ j` only the *shared* shock's
    kurtosis enters (region parts independent across regions), so the Lomax claims (α = 3, infinite
    kurtosis of the region part) leave `Var Σ̂ᵢⱼ` unchanged (MC: same within 2%).
  *General:* proved: res:varQuad.
- S39. *[numerical]* **The covariance-form θ̂ damps more than S3, and that hurts at high ρ.** Mean θ̂ at
    ρ = 0.9, T = 10: S3 0.99, cov κ = 0 0.79, cov κ true 0.64, oracle θ* 0.65. Rates: S3 106–110,
    cov κ = 0 107–114, cov κ true 110–117 (T = 5: 122 / 127 / 132). At ρ ≤ 0.6 all within ±2 points
    (cov sometimes 1–2 better with σⱼ spread). κ true lands on the oracle θ* everywhere, so the
    plug-ins are fine: the *target* is what is wrong, as in S12. Gamma and Lomax worlds behave the same.
  *General:* open.
- S40. *[exact + hypothesis]* **Why S3 works: its V is the correlation's, not the covariance's.**
    Balanced, normal: `Var ŝᵢⱼ/(σᵢσⱼ)² = (1 + ρ²)/(T−1)` (`variance_sampleCov`), `Var r̂ᵢⱼ ≈ (1 − ρ²)²/(T−1)`.
    At ρ = 0.9 that is 1.81 against 0.036: dividing by σ̂ᵢσ̂ⱼ removes the noise the pair shares with
    the variances. *[hypothesis]* GLS uses `K̂` through ratios (`b`, `z` are scale-free in `K̂`), so the
    correlation-scale error is the one that matters, and the extra damping the covariance V asks for
    throws away the in-sample shock (S13).
  *General:* partly: res:varQuad gives the variances; the GLS explanation is open.

**Consequence.** Keep S3 as the app's rule; `thetaRule: 'cov'` stays a studies option. An estimate
`κ̂₄` from the residuals is *not* worth planning for G2: the true κ already makes the rule worse.
The next candidate is the exact `Var r̂ᵢⱼ` (a ratio; delta method, needs `Var`/`Cov` of all three
entries, which `variance_sum_mul_lin` gives) with κ, to see whether κ moves S3's θ̂ the right way.

## S3 with the exact correlation variance (`runs/damping-corr-exact.js`, output `runs/damping-corr-exact.out.txt`, 2026-11-23)

S40's next step: keep S3's correlation scale, `θ̂ = r̄²/(r̄² + V̄)`, but take `V̄` as the delta-method
`Var r̂ᵢⱼ` from the exact covariances of `(Σ̂ᵢⱼ, Σ̂ᵢᵢ, Σ̂ⱼⱼ)` (`variance_sum_mul_lin` in covariance
form; engine `sigmaHatMoments`, `corrVar`, `corrTheta`, `thetaRule: 'corr'`), with the fourth
cumulants of the shock and of the region part 0 or the world's true ones (testing only).
Oracle: true r, σⱼ and cumulants. 36 worlds, 1000 draws, MSE in % of the floor.

- S41. *[exact + numerical]* **Normal theory reproduces S3, and the true cumulants hardly move it.**
    With κ = 0 the delta method gives exactly `(1 − r²)²/(T − 1)` in a balanced world (Node test) and
    the same θ̂ and MSE as S3 in every world. The true cumulants raise `Var r̂` by about 55% (gamma;
    Monte Carlo agrees within 1–3%, 20% high with exponential noise), but θ̂ drops only 0.01–0.05 and
    the MSE changes by 0–1 point (gamma, Lomax α = 5). The oracle is 0–2 points better than S3. S3 is
    already within 0–3 points of the best fixed θ, so there is little left to gain.
  *General:* partly: res:varQuad.
- S42. *[exact + numerical]* **With infinite kurtosis the exact rule fails.** Lomax α = 3: the region
    part has no fourth moment, so the delta-method `Var r̂` is ∞ and θ̂ = 0, costing up to 40 points
    (161 against 121 at T = 5, ρ = 0.9). But `r̂ ∈ [−1, 1]` has a finite variance: the delta method,
    not the correlation, breaks down. S3's normal-theory V is the robust choice.
  *General:* partly: res:varQuad needs finite fourth cumulants; a rule for the correlation that needs none is open.

**Consequence for G2 (closes the κ̂₄ question).** No `κ̂₄` for the damping rule: with finite
cumulants it buys ≤ 1 point, and under heavy tails, where it would differ most, the estimate
would be unstable (literature §10l) and the rule breaks. S3 stays; `'cov'` and `'corr'` are studies
options.

## Temporal decay: EWMA years against the BLUP (`runs/ewma-decay.js`, output `runs/ewma-decay.out.txt`, 2026-11-24)

PLAN "Temporal decay" (literature §10l, Morris 2026) in the monthly card world (`app/monthly.js`:
AR(1) factor with φ per month, shock C, process noise s²/w, cohort × calendar-month season as fixed
effects; J = 4, Y = 5). EWMA weights each cohort's own annual means by λ^age (sum 1, so unbiased
under the season). At a fixed λ it is a predictor from aggregated data, so its excess over the BLUP
is exact: `(Ac − d*)ᵀK(Ac − d*)` (`Blup.predMse_aggregate_eq_blup_add`; Node test). "Own years" is
the best predictor from the same annual means (no hyperparameter); EWMA is a one-parameter family
inside it. Engine: `targetMoments`, `predMse`, `ewmaYears`, `ownYearsBest`; rolling-origin fit `ewma`.

- S43. *[exact]* **EWMA loses because it sees only its own cohort.** With the true tables and the
    best λ*, EWMA costs 0–4% over the BLUP when the factor forgets within a year (φ = 0.6, φ¹² ≈ 0)
    and 6–31% at φ = 0.9–0.97, growing with volume. The best own-years weights recover only 1–6 points
    of that. The BLUP's own-cohort weights stay nearly flat over years (0.23–0.49 on the last year),
    while the best own-years weights put up to 0.93 there (and negative weights on older years). The
    BLUP gets its recency from the other cohorts: the factor is common, and their month-by-month
    contrasts (weights summing to 0 per calendar month) estimate it.
  *General:* proved: res:blup (EWMA is a linear predictor); the sizes are exact in the factor model, res:factor.
- S44. *[exact]* **A size-dependent λ comes out of the model for free.** λ* falls with the cohort's
    noise s²ⱼ/wⱼ relative to the factor variance γ: at φ = 0.97, λ* = 0.50–0.69 at w0 = 100,
    0.16–0.29 at 1000 and 0.06–0.08 at 10 000; at φ = 0.9 it goes from 0.68–0.79 to 0.48. Within a
    portfolio the cohort with the lower s²/w (bigger, or less noisy) gets the shorter memory. At
    φ = 0.6 λ* ≈ 0.92 for every size: no decay to fit when the factor forgets within the year. So
    Morris's λ by account size is the trade of noise (more years) against drift (recent years), set
    by s²/w, γ and φ; it needs no extra parameter.
  *General:* partly: for weights equal to volume times a power of λ (the age) the best λ does not fall when the noise rises (Finding 154; the exchange step in Lean, the monotone sensitivity by hand). This study uses the plain power without the volume, with volumes growing 10 % a year, which is not covered: at φ = 0.6 its λ* rises slightly with volume. *Correction 2026-12-23:* this line said proved and cited res:blup, which does not say it.
- S45. *[numerical]* **Fitted, the plug-in BLUP beats EWMA** (2000 draws, MSE in % of the oracle
    BLUP): BLUP 110–123, EWMA λ̂ 110–136, own years 110–131, last year 127–166; EWMA ties the BLUP
    only at φ = 0.6 and nearly at w0 = 100 (117 against 115). λ̂ keeps the order of λ* by size but is
    pulled towards 0.5–0.6 where λ* is small (φ = 0.97, w0 = 1000: 0.49–0.56 against 0.16–0.29, from
    the noisy φ̂), and there the last-year mean (131) does as well as own years and better than EWMA (135).
  *General:* partly: res:plugIn; the ranking is numerical.

**Consequence for the app.** EWMA years is a rolling-origin fit for comparison ("EWMA of own years,
λ fitted"), not a recommendation: it never beats the plug-in BLUP, and its exact loss at a fixed λ is
the aggregation excess. Morris's λ by size is explained by the second-moment model; a likelihood fit
of λ would belong in the distribution layer and is not needed for this.

## A data-side signal for the BLUP taper (`runs/taper-signal.js`, output `runs/taper-signal.out.txt`, 2026-11-24)

S36–S37 left open how a practitioner, who cannot see the world, knows when to taper. `Engine.taperSignal`
judges both candidate correlation tables by S3's plug-in loss per pair: the taper (each r̂ᵢⱼ times
ρ̂^d) by S3's own loss, one common r̄ (as corrBS) by `Σ_d n_d [(r̄ − r̄_d)² − V_d/n_d]₊`. It prefers the
smaller loss, with no tuning constant. `fitBLUPAuto` is the BLUP on the preferred table. First study with
the conventions of `PLAN.md` §1 (factorial grid, paired SEs, two regimes): structure (ordered or
common) × ρ ∈ {0.3, 0.6, 0.9} × J ∈ {8, 20} × T ∈ {5, 10} × regime, 48 worlds, 600 draws.

- S46. *[numerical]* **The taper signal is safe: it seldom tapers when ρ is common.** With one common ρ it tapers in 0–2% of draws, so auto
    equals BLUP on corrBS's `K̂` (whose lead there is 5–38 points). Over all 48 worlds auto is never
    more than 4 points worse than BLUP on corrBS (J = 8, T = 5: 134 against 130, ±3).
    **Updated 2026-12-23** (rerun on today's engine): still no taper with a common ρ; over all 48 worlds the choice is at most 6 points worse than the BLUP, not 4 (ordered cohorts, ρ = 0.6, J = 8, T = 5, app volume: 129 against 123).
  *General:* open.
- S47. *[numerical]* **The taper signal is timid where the taper matters.** In the ordered worlds with ρ = 0.9 it
    tapers in only 13–61% of draws. The taper gains 7–29 points there with J = 20, and auto keeps 0–70% of
    that (J = 20, T = 10, app: 114 against taper 103 and corrBS 132). Regret against the better of the
    two: mean 1.4, at most 13 (± 12) points; within 2 SE of 0 in 36 of 48 worlds. *[hypothesis]* The
    common table's loss ignores how strongly the pairs' errors are correlated (they share the T years),
    so it is too optimistic. A sharper signal would score the two BLUPs directly, e.g. by
    leaving out one year.
    **Updated 2026-12-23** (rerun on today's engine): regret mean 1.5, max 19.9 ± 13.6 (was 1.4, 13.3), within 2 SE of 0 in 40 of 48 worlds; the taper's gain at J = 20, ρ = 0.9 is 4 to 31 points.
  *General:* open.
- S48. *[numerical]* **The regime matters as much as the method.** In the thesis regime (z ≈ 0.7–1.0)
    the gap between BLUP taper and BLUP on corrBS averages 4.5 points (max 12), against 13.7 (max 42)
    at the app default. One ranking flips: J = 8, T = 10, ordered ρ = 0.9 gives corrBS 107 against taper
    109 (app), and 101 against 97 (thesis). Studies run only at the app default overstate every gap
    between fits about threefold for a portfolio with high volumes and equal σⱼ (corrected by S51:
    with the thesis's spread in σⱼ the gaps stay large).
    **Updated 2026-12-23** (rerun on today's engine): gaps 5.1 points in the thesis regime, 17.2 in the app's; still about threefold. The ranking flip is now one point each way, no paired error: undecided.
  *General:* none: about the study grid, not a statement about credibility.

**Consequence.** Keep "BLUP taper" as an option, and use `fitBLUPAuto` in studies. It goes on the page
once the recipe can show a conditional step. Earlier studies in this file ran at the app default only,
so their gaps are upper ends for high-volume portfolios with similar noise (not for the thesis's own
shape, S51). S36's "taper pays with many ordered regions"
holds in both regimes (J = 20, ρ = 0.9: 103 against 132 in the app regime, 96 against 103 in the thesis regime).

- S49. *[numerical]* **Leave-one-year-out is bolder but noisier, and not better overall.** Choosing by
    `Engine.loyoLoss` (refit without year s, score against year s; the noise term is the same for both
    fits, so the difference is unbiased for the MSE difference, with no tuning) picks the taper in
    41–68% of draws in the ordered worlds. It keeps more of the taper's gain there, at times beating both
    fits by choosing per draw (J = 20, T = 5, ρ = 0.9, app: 123 against 130 and 143). But it also picks the
    taper in 26–45% of draws with one common ρ, costing up to 13.5 ± 3.9 points (J = 20, T = 5,
    ρ = 0.6). Mean regret 2.0 against the plug-in signal's 1.4; within 2 SE of 0 in 27 against 36 of 48
    worlds. One held-out year per refit is too noisy a score next to the MSE gap it must detect.
    Keep the plug-in signal (S46). LOYO costs T refits per fit, for no gain.
    **Updated 2026-12-23** (rerun on today's engine): regret mean 2.6, max 21.3 ± 4.8 (was 2.0, 13.5): same conclusion, stronger.
  *General:* partly: a choice by a score costs at most the difference of the scoring errors (Finding 153) and held-out years bound it (Finding 125); the ranking is numerical.

## The headline recommendations across regimes (`runs/regime-check.js`, output `runs/regime-check.out.txt`, 2026-11-24)

Purpose: decide. Are S3, S5, S6 and S16 artefacts of the app's default world? BS, corrBS, the full `K̂`
damped by S3's θ̂ ("corr"), the BLUP on corrBS's `K̂` and own means, on the same draws. Grid: ρ ∈ {0, 0.3,
0.6, 0.9} × σⱼ spread × T ∈ {5, 10} × three regimes (`lib.regimes`: app; thesis = volume 4400; thesisShape
= volume 4400, volumes nearly equal, σⱼ² × 1/16–16 as the thesis's lognormal(16, √2)), J = 8, 40 worlds,
600 draws, paired differences against corrBS.

- S50. *[numerical]* **corrBS's lead holds in every regime.** BS is worse than corrBS in 36 of 40 worlds
    (by 4–86 points of the floor). It is better only at ρ = 0 with equal σⱼ: 10 ± 5 (T = 5) and 2 ± 1
    (T = 10) in the app regime, 2 ± 2 and 0 ± 1 in the thesis regime (S6, smaller). The full `K̂` damped
    by S3 is never better than corrBS beyond 2 SE, and worse in 28 of 40 worlds (S5, S16 hold).
    **Corrected 2026-12-23** (rerun on today's engine): BS is now worse in all 40 worlds, but the full damped `K̂` is no longer "never better": it beats
    corrBS in 6 worlds and loses in 22. Five of the six are the thesis's own shape, where corrBS's error rose from 115–140 to 114–165 % of the
    floor with the variance step of S92. Confirmed on fresh draws: S229.
    *Refined by S101:* the ρ = 0 exception was the own-data Wⱼ of the time; with the current Wⱼ (S89) corrBS is
    0.5–2 points better than BS at ρ = 0 too.
  *General:* partly: res:pseudoTrue and Finding 49 (Bühlmann–Straub fitted on correlated cohorts misses); the ranking is numerical. Averaging the two pays iff their errors differ by at most half their mean squared difference (Finding 147).
- S51. *[numerical]* **The thesis's own shape keeps the gaps large.** Volume alone shrinks them (thesis
    regime: BS − corrBS 0–36 against 2–69 in the app regime), but the thesis's spread in σⱼ² brings z
    down to 0.27 for the noisiest cohorts, and the gaps return (BS − corrBS 43–86). S48's "about
    threefold smaller" holds for volume only. With the thesis's own σⱼ spread, the gaps are as large as
    at the app default, so S36–S47 are not overstated for that portfolio. (Rerun 2026-12-23: BS − corrBS 29–74 there, 1–76 at the app default; same reading.)
  *General:* none: about the study grid.
- S52. *[numerical]* **The BLUP on corrBS's `K̂` beats corrBS wherever ρ ≥ 0.6, in every regime**
    (by 3–37 points; e.g. ρ = 0.9, T = 5: 80 against 118 in the app regime, 110 against 138 with the
    thesis's shape). Elsewhere it is within 2 SE, or at most 1.1 ± 0.5 worse (ρ = 0). Better in 16,
    worse in 7 (all by ≤ 1.1), tied in 17 of 40 worlds. (Rerun 2026-12-23, today's engine: better in 17, worse in 3 by ≤ 0.4; at ρ ≥ 0.6 better in 15 of 20.) *For the owner:* on these numbers the BLUP is the
    better default for the rates. corrBS keeps the blend form `zμ̂ⱼ + (1 − z)μ̂` and its recipe. The
    balance and skew-bias trade-offs (Finding 35, "BLUP pooled") are not scored here.
  *General:* partly: res:blupPrice gives the price to first order; it has no sign in general (Finding 45). A sufficient condition for the BLUP in every world: Finding 152.

## Predicting the gaps from moments: oracle part + price (`runs/price-formula.js`, output `runs/price-formula.out.txt`, 2026-11-24)

Purpose: conjecture and decide. Owner (2026-11-24): findings should depend less on simulation. Every
comparison splits as MSE(fitted F) = **oracle part** (exact: the MSE of F's weights at its limiting
parameters, `Core.linMse`; against the BLUP `CoreMoments.mse_blend_eq_blup_add`) + **price** (from
estimating the parameters; `PlugIn.lean`'s exact identity, whose cross term vanishes under normal noise,
`PlugInNormal`). With pooled variances, BS, corrBS and the BLUP on corrBS's `K̂` depend on the data only
through three quadratic statistics s = (P, Qn, B): the pooled within-region variance, the cross-region
residual products, and the spread of the means. Under normal data their means and covariances are
trace formulas (B is exactly uncorrelated with P and Qn). Two price formulas, both from moments only:
*first order* (Prasad–Rao g₃: Σ Cov(sₖ, sₗ) Gₖᵀ K Gₗ, Gₖ = ∂dⱼ/∂sₖ), and *integrated* (the exact
clipped weights averaged over s by a 3-D Gauss–Hermite rule, P and B on matched gamma scales via
Wilson–Hilferty; it ignores the dependence of s on μ̂, as g₃ does). Check: 2000 simulated draws of the
engine's fits (the re-implementation equals the engine on a draw). 16 normal worlds (ρ × T × regime,
J = 8, equal σⱼ).

- S53. *[exact + numerical]* **The oracle part decides the sign.** Wherever the simulated gap is
    outside 2 SE, the exact oracle gap has the same sign: 26 of 32 gaps, and none of the others has a
    clear sign. At ρ = 0 it is exactly 0 for both pairs, and the simulated gaps are ≤ 0.4 points. Its
    size is within a factor 0.7–1.5 in the app regime, but 2–4 times too small for BS − corrBS in the
    thesis regime, where BS's price matters. **The first-order price** closes that: BS − corrBS
    predicted at 0.7–0.85 of the simulated gap in the thesis regime and 1.1–1.2 at app T = 10, and the
    BLUP gap within 1–5 points. It overshoots 2–3-fold at app T = 5 (BS, ρ = 0.9: 208 against 63),
    where τ̂² is poorly determined and clipped. **The integrated price** fixes app T = 5 (72 against 63)
    and predicts the BLUP gap within 4 points everywhere. But it overstates BS's gap in the thesis
    regime (38 against 19): BS's τ̂² rises when the means spread, which helps it, and ignoring that
    dependence overstates the price.
  *General:* partly: res:plugIn is the exact split. That the oracle part decides the sign is not a law: the price can exceed it (Finding 45).
- S54. *[numerical]* **Estimating one correlation is free; estimating J variances is not.** At ρ = 0,
    pooled corrBS − BS is 0.1 ± 0.3 (gamma, T = 5) and −0.2 ± 0.2 (T = 10), 3000 draws. S6's cost of
    corrBS at ρ = 0 is its variance-credibility step (σ̃ⱼ² per region when the σⱼ are equal): 8.0 ± 1.6
    (gamma) and 4.3 ± 0.9 (normal) at T = 5, 1.2 ± 0.6 and 0.4 ± 0.3 at T = 10. The skew link of
    Finding 35 doubles it. This is the price count of g₃: one ρ̂ pooled over J(J − 1)/2 pairs has a tiny
    variance, while each σ̂ⱼ² has only T − 1 degrees of freedom (relative variance ≈ 2/(T − 1)).
  *General:* partly: the first-order prices for balanced data are proved (Findings 57 and 127), and an extra parameter that is truly zero never pays against the best fit without it (Finding 148); the sizes are numerical.
- S55. *[derived]* **Why gaps shrink at high z.** With z = τ²/(τ² + v), ∂z/∂log v = −z(1 − z)
    exactly. So the first-order price of a variance parameter, relative to the floor, is about
    z(1 − z)·CV² of its estimate. It is largest at z = ½ and vanishes at z → 0 or 1, consistent with
    S48 and S51. *Refined by S56:* this holds for each region's own variance. The price of τ̂² goes
    like (1 − z)/z instead, because τ̂²'s own CV grows as z falls.

**Consequence.** The *direction* of a comparison is a formula: the exact oracle gap. Its size needs the
price, and first order is reliable once each parameter has about 10 years of data or z is high. For
the app this gives a decision rule with no tuning: the oracle gap from the fitted `K̂`, against the
first-order price from the plug-in variances of the statistics (`PLAN.md` Pending, "gain against price").
Lean (2026-11-24, `Credibility/FitStatistics.lean`): the exact Var/Cov of P, Qn, B for any moment
tables (`Cumulants.covariance_stat`, `variance_stat`); cov(B, P) = cov(B, Qn) is the fourth-cumulant
term alone when the means are region-constant, the third cumulants vanish and the region means are
uncorrelated with the residuals, so 0 under normal cells (`covariance_statB_eq`, `_eq_zero`). The
last condition holds for ρ = 0 or proportional volumes (all worlds here), not in general (Finding 37).
The MSE gap between two blends with the same z is an exact quadratic in z
(`Core.linMse_lineWeight_sub`). The first-order price itself stays an approximation, checked here.
  *General:* partly: the laws are first order for balanced data; the exact normal version is Finding 127, by hand.

## Two price laws in closed form (`runs/price-laws.js`, output `runs/price-laws.out.txt`, 2026-11-24)

Purpose: conjecture. In a balanced world (equal volumes, ρ = 0, equal σ, normal noise) the BS factor
is exactly ẑ = 1 − v̂/S², with v̂ = σ̂²/(wT) and S² the sample variance of the J region means. To first
order, with z = τ²/(τ² + v) and the floor ≈ (1 − z)τ²:
  (a) **fitting BS** (τ̂², σ̂²): relative price ≈ (2/J)·T/(T − 1)·(1 − z)/z
      (Var ẑ ≈ (1 − z)²[2/(J − 1) + 2/(J(T − 1))], times (1 − 1/J)(τ² + v));
  (b) **own variances** σ̂ⱼ² instead of one σ̂²: extra relative price ≈ z(1 − z)·2/(T − 1)
      (∂zⱼ/∂log vⱼ = −z(1 − z), Var log σ̂ⱼ² ≈ 2/(T − 1)).
J ∈ {8, 20} × T ∈ {5, 10} × five volumes (z from 0.12 to 0.97), 4000 draws.

- S56. *[derived + numerical]* **The laws hold for z ≥ 0.6, and reverse below.** (a) is within 30% of the
    simulated price for z ≥ 0.58 (J = 8: 10.0 against 11.6 at z = 0.74, T = 10), within 10% at J = 20.
    It equals the exact first-order price (`runs/price-formula.js`) there. Below z ≈ 0.4 it overstates 2–6×
    (225 against 37 at z = 0.12): clipping τ̂² at 0 caps the loss at the pooled tariff's. (b) overstates
    1.1–2× for z ≥ 0.58 (4.3 against 2.0 at z = 0.74, J = 8, T = 10), so it leans toward pooling.
    It understates up to 5× below z ≈ 0.3 (5.4 against 25.8 at z = 0.12, J = 20, T = 5): with few years
    1/σ̂ⱼ² is strongly biased, which first order misses. Reading: the cost of fitting BS falls like
    (1 − z)/(Jz), more regions or more credibility both help. The cost of own variances is at most
    about z(1 − z)·2/(T − 1), i.e. ≤ 1/(2(T − 1)): 12% at T = 5, 6% at T = 10.
    *Lean (2026-11-24, `FitStatistics.lean`):* the balanced identity ẑ = 1 − v̂/S² is exact
    (`Cumulants.bsZ_bsTau2Hat_of_balanced`, with `statB_of_balanced` for S²). Law (a)'s first-order
    price, relative to (1 − z)τ², is exactly (2/J)(1 + (J − 1)/(J(T − 1)))(1 − z)/z, at most the
    study's (2/J)·T/(T − 1)·(1 − z)/z (`bsPrice_of_balanced`, `bsPrice_le_of_balanced`; inputs: the
    normal-theory CVs and cov(v̂, S²) = 0, `covariance_statB_eq_zero`). The exact blend floor in this
    world is (1 − z)τ² + (1 − z)²s/J, so "relative to the floor" is a further first-order step.
    The CV inputs are now derived from the cells (`variance_statP_of_balanced`: Var P = 2σ⁴/(J(T − 1));
    `variance_statB_of_balanced`: Var B = 2(wT)²s²(J − 1)), so `bsPrice_of_balanced_cells` takes only
    τ², σ², w, J, T (no third and fourth cumulants).
    *With fourth cumulants* (`bsPrice_of_balanced_cumulants`): levels κL, noise κN/w² per cell, no
    skew. Var P gains κN/(JT), Var B a term in κL + κN/(w²T³), and cov(B, P) = κN(J − 1)/(JT). The
    price relative to (1 − z)τ² becomes (1 − 1/J)(1 − z)/z·[2/(J(T − 1)) + 2/(J − 1) + κL/(Js²) +
    γN z²/(JT)], γN = κN/σ⁴.
    *Law (b) in Lean (2026-11-24, `ownPrice_sub_pooled_of_balanced`):* with τ² fixed, ∂z/∂log v =
    −z(1 − z), the curvature (1 − 1/J)s and the pooled v̂'s own CV² 2/(J(T − 1)), the extra price is
    exactly (1 − 1/J)²·z(1 − z)·2/(T − 1). The law as stated drops both factors 1 − 1/J: 1.31× at
    J = 8, 1.11× at J = 20, part of its overstatement at z ≥ 0.6 (J = 8: 4.3 → 3.3 against 2.0
    simulated). Against law (a) (`ownPrice_eq_sq_mul_bsPrice`): the same noise in v̂ costs an own
    factor at fixed τ² z² times what it costs BS's ẑ = 1 − v̂/S² at fixed S². So the share of noise kurtosis in the price grows like z² (at low z the positive
    covariance cancels most of it), and the levels' kurtosis adds κL/(Js²) however many years.
  *General:* partly: Finding 127 (balanced normal data, by hand) has the exact price; the reversal at small z is the truncation.

## Choosing the variances by gain against price (`runs/gain-price.js`, output `runs/gain-price.out.txt`, 2026-11-24)

Purpose: decide. `Engine.gainPrice(data)`: on corrBS's fitted `K̂`, the exact oracle gain of region
variances σ̃ⱼ² over one pooled σ̄² (same table, σ̄² in every region), against S56 (b)'s price. Verdict
'region' when the gain is larger. No tuning. It also returns the gains of corrBS over BS and of the BLUP
over the blend. Those carry no verdict: estimating ρ is nearly free (S54), and the BLUP uses the same `K̂`.
"auto" = corrBS pooled unless the verdict is 'region'. 24 worlds (σⱼ spread × ρ × T × regime, J = 8,
gamma noise), 600 draws, paired.

- S57. *[numerical]* **The gain-against-price verdict picks the better variances.** Regret against the better of corrBS and
    corrBS pooled: mean −0.5, at most 3.3 ± 4.9 points, within 2 SE of 0 in 16 of 24 worlds. It beats
    both fixed choices on average because it chooses per data set: with σⱼ spread 1, T = 5, it is 136
    against 144 and 145. With equal σⱼ it picks region variances in 1–23% of draws, with a spread in
    67–100%. Against today's default corrBS: 1.2 points better on average, from 7.5 better to 3.3 worse
    (within noise). Compared with S54: it recovers most of corrBS's cost at ρ = 0 (116 against 123 and
    113), without giving up region variances where they pay.
    **Corrected 2026-12-23: this no longer holds.** Rerun on today's engine, same worlds and draws: auto − corrBS +8.3 on average (was −1.2), at
    most +72.5 (was 3.3); regret 8.4 on average, within 2 SE of 0 in 8 of 24 (was 16). Cause: since S92 corrBS shrinks each σ̃ⱼ², so their
    gain on K̂ is small, while law (b) prices unshrunk variances, and the rule pools too often. (This script also pools whenever τ̂² = 0; the
    app's fit "corrBS g/p" does not: 3.4 ± 0.4 points worse than corrBS, up to 18.9, better in no world, S228.)
  *General:* open. When the average of the two fits beats both: Finding 147.

**Consequence.** The first decision rule built from formulas instead of a simulated threshold. Candidate
for the app's recommended fit: corrBS with the variance step chosen by `gainPrice`. It needs its own
recipe, a conditional step like "BLUP auto". `PLAN.md` Pending, "Gain against price". (Corrected 2026-12-23: no longer a candidate, S228.)

## The exact law (b) in the verdict (`studies/runs/gain-price.js … exact`, 2026-11-24)

Purpose: decide. Law (b) is now proved in the balanced world: the exact first-order price is
(1 − 1/J)²·z(1 − z)·2/(T − 1) (`Cumulants.ownPrice_sub_pooled_of_balanced`), and the study's form is its
upper bound (`ownPrice_sub_pooled_le_of_balanced`), 1.31× at J = 8. Same 24 worlds and draws as S57, the
verdict priced with the exact form.

- S58. *[numerical]* **The bound decides better than the exact form.** Mean regret unchanged (−0.5), but
    the worst world gets worse: equal σⱼ, ρ = 0, T = 5 (z 0.13–0.76) goes from 2.8 ± 2.3 to 4.9 ± 2.6
    (region picked in 34% of draws against 23%); within 2 SE of 0 in 15 of 24 against 16. It helps only
    in the thesis regime with a σⱼ spread at T = 5 (1.2 → 0.5, 1.0 → 0.5). Against corrBS: −1.1 against
    −1.2. Why: below z ≈ 0.3 law (b) understates the true price up to 5× (S56, the bias of 1/σ̂ⱼ², not
    first order), and the bound's slack partly offsets it.
    **Corrected 2026-12-23:** only with the corrBS of the time. On today's engine the exact form has the lower regret (mean 7.3 against 8.4, at most
    63.9 against 72.5; no paired error computed), and neither beats corrBS.

**Consequence.** `Engine.gainPrice` keeps the bound (now proved as a bound), `opts.lawB = 'exact'` for
comparison; the app labels (b) "proved in the balanced world". A price that tracks the low-z bias would be
the next improvement, not the exact first-order form.
  *General:* none; a ranking of two rules for one default.

## The OBP collective mean and grouping when levels trend with volume (`runs/obp-mean.js`, output `runs/obp-mean.out.txt`, 2026-11-25)

Purpose: decide (PLAN Pending, "OBP collective mean"). Does the observed best predictor's collective mean
(weights `∝ uⱼ(1 − zⱼ)²`, `Core.obpMean`, literature §10p) or grouping with a common `τ²` (Finding 41) beat
Bühlmann–Straub (`b ∝ z`) when the levels trend with volume? Grid: the three regimes × J ∈ {8, 20} ×
T ∈ {5, 10} × trend β ∈ {0, 0.5, 1, 2} (levels `1 + τηⱼ − βτsⱼ`, `sⱼ` the standardized volume rank), ρ = 0,
gamma levels and noise, 600 paired draws. Loss given the levels, exposure-weighted. Part A exact with the
true `σⱼ²`, `τ²`; Part B fitted, as paired differences to BS in % of its loss.

- S59. *[exact]* **With known parameters the OBP mean pays only under a trend, and fails with a σⱼ spread.**
    In the app and thesis regimes it is 0.4–1.8% worse than `b ∝ z` at β = 0, even at β ≈ 0.5, and 2–15%
    better at β = 1–2, where it is within 0.4 points of the best fixed `b`. In thesisShape (nearly equal
    volumes, `σⱼ²` × 1/16–16) it is 14–58% *worse* at β = 0 and still 5–15% worse at β = 1. Why: the
    theorem (`condRisk_obpMean_le`) holds the collective mean fixed; as an estimate its variance
    `Σ bⱼ²Dⱼ` is largest where `(1 − zⱼ)²` puts the weight, on the noisiest cohorts.
  *General:* partly: a trend column pays iff `γ² > Var γ̂`, for every cohort alike (Finding 146, Lean). For the OBP mean, which keeps one level, the matching border is not worked out.
- S60. *[numerical]* **Fitted, the OBP mean is a wash.** BS's `ẑ` with the OBP mean: +0.3 to +1.4 at
    β = 0, −0.5 to −5.2 at β = 2 (app, J = 20 best). In thesisShape ±0.2: BS pools `σ̂²`, so the `ẑⱼ`
    are nearly equal and so are the weights (S59's failure needs per-cohort variances). The full OBP
    (`τ²` too by the observed criterion, Jiang–Nguyen–Rao) is worse than that: up to +5.3 (app, J = 8),
    like the SURE-chosen `τ²` in `runs/sure.js` (B). Neither is balanced (`res:balance` needs `b ∝ u(1 − z)`).
  *General:* open.
- S61. *[numerical]* **Never cut the sorted estimates by SURE.** Two groups, own means, one common `τ̂²`,
    the cut of the sorted estimates with the smallest SURE: +2.5 to +74 against BS in every world, worst
    at low credibility. SURE picks it over one group almost always (G-auto ≈ G2-est). Sorting puts the noise
    into the groups: the within-group spread and so `τ̂²` shrink, and SURE for fixed groups does not see
    that the groups were chosen on the same data. The same cut of the *true* level order (a reference)
    is −13 to +13; the cut of the volume order +27 to −3, small gains (≤ 3.3) only at β ≥ 1.
  *General:* open: sorting puts the noise into the groups; compare res:pool_intervals and Finding 41.
- S62. *[numerical]* **A trend is a fixed effect.** The BLUP with design columns `[1, log volume]`
    (`res:blup`, moment `τ̂²` from the weighted-LS residuals as eq. (13)): −3 to −35 at β ≥ 1, −4 to +5
    at β = 0.5, and +0.5 to +12 at β = 0 (the price of the column: largest at J = 8, T = 5, low z).
    It beats every other fit wherever a trend of τ or more is present.
  *General:* proved: with known moments the column pays iff `γ² > Var γ̂`, the same border for every cohort and volume (Finding 146, Lean); a fitted τ̂² that takes up part of the trend is not covered.

**Consequence.** No OBP mean in the app, and no handbook recommendation for it: a "watch out" says why
(`res:bs`). Grouping cohorts by cuts of their sorted estimates must not choose the cut by SURE; the app's
planned grouping step (PLAN "Grouping cohorts") needs a selection-aware criterion (cross-fitting or the
gain against price with the selection in the price) before it is built. A trend in volume, if data show one, goes
in as a design column (an offset in log volume), chosen by gain against price (S57), with its price
visible at β = 0. Parked by the owner (2026-11-25): a size trend is niche, tariffs usually carry size.

### Finding 35's ρ̂ channel: cross-fitting (2026-11-26, `studies/runs/rho-channel.js`, `notes/blup-credibility-form.md` §3)
- S63. *[numerical]* **Balance to the cross-fitted level, not to exposure.** 4000 draws, ten worlds; MSE in %
    of the oracle / portfolio bias in % of the tariff (± 2 SE ≤ 0.15). Leave-one-year-out cross-fitting
    (`cfPool`: the weights for year `s`'s cells from corrBS's pooled parameters fitted without year `s`)
    removes the bias in every world (|bias| ≤ 0.09, all within 2 SE of 0; pooled BLUP −0.47 at `ρ = 0.6`,
    −0.84 at `ρ = 0.6, T = 5`), but costs 4–17 MSE points as a predictor. Keeping the BLUP's regional
    rates and moving only its exposure-weighted level to `cfPool`'s (`shiftBlup`, one common shift) is
    unbiased too and cheap: 112 / 119 / 128 against the exposure-balanced BLUP's 111 / 118 / 127 without
    correlation (default, `T = 4` shape 1, σⱼ spread 1), and 112 / 127 / 112 / 143 against 131 / 147 / 158
    / 145 under `ρ = 0.6` (plain, `T = 5`, `J = 20`, spread 1). So it matches exposure balance where that is
    free and beats it by 2–46 points where it is not, with no threshold on `ρ̂`. Attribution: the pooled
    BLUP with `ρ` fixed at the truth keeps about half the bias (−0.27 against −0.47; `T = 5`: −0.44 against
    −0.84), so `ρ̂` is half the channel, the rest through the pooled `σ̂²`/`τ̂²` ratio. P1 checked: equal
    volumes and `σⱼ`, the pooled BLUP has bias 0 exactly (symmetry), the region-specific one −0.18
    (its `σ̂ⱼ²` channel). The region-specific cross-fit alone over-corrects (+0.10 default, +0.33 `T = 4`),
    likely the level channel (`τ̂²` from the other years' means, skewed levels); not checked.
  *General:* partly: res:randomWeights (the cross-fitted level is unbiased) and Finding 35.

**Consequence (decided 2026-11-27: in the app, `balanceFit` with `target: 'crossFit'`, test "Balance to the cross-fitted level").** The balance switch could balance to the cross-fitted portfolio
level instead of the exposures. General target before building it (CLAUDE.md, general results first): with
year weights `πₛ` common to the regions (proportional volumes, as in the app) and weights `d̂⁽ˢ⁾` summing to 1
and independent of year `s`'s noise, `Σₛ πₛ d̂⁽ˢ⁾ᵀXₛ` has bias `Σₛ πₛ Σᵢ cov(d̂ᵢ⁽ˢ⁾, μᵢ)` (levels only;
0 for fixed levels), any distribution: a corollary of `Core.Estimates.integral_randomLin_sub`. With
region-specific year weights `aᵢₛ` the cross-fit is not exactly translation equivariant (`Σₛ Σᵢ aᵢₛd̂ᵢ⁽ˢ⁾ ≠ 1`).
*Proved 2026-11-26:* `Core.Estimates.integral_crossFit_sub` (`Credibility/RandomWeights.lean`), with independence of
`d̂ᵢ⁽ˢ⁾` and year `s`'s noise `Xᵢₛ - μᵢ` (uncorrelated would do); handbook `res:randomWeights` line, blueprint
`thm:Core_crossFit_bias`. The region-specific case stays a remark (no exact identity).

### The held-out θ̂ of the blend–BLUP path (2026-11-27, `studies/runs/held-out-theta.js`, output `runs/held-out-theta.out.txt`)
- S64. *[numerical + exact]* **Choosing θ on a held-out year costs more than it can gain; take θ = 1.**
    2000 draws, eleven worlds; rates from corrBS (blend, θ = 0) towards the BLUP on its `K̂` (θ = 1), MSE in %
    of the oracle (± 2 SE ≈ 3–14, paired differences far tighter). `hoT`: fit on years `1..T−1`, regress year
    `T`'s blend error on `Δ` across regions (weights `wⱼₜ`), clip to `[0, 1]`, apply to the fits on all
    `T` years; `loyo`: the same regression pooled over every held-out year. Without correlation `ρ̂` is often
    0 (`Δ = 0` in 60% of draws) and every θ ties (112–115). With a common year shock (`ρ = 0.3, 0.6`; `T = 5`;
    `J = 20`; thesis volumes; normal noise) the plug-in BLUP is at or within 0.7 points of the best fixed θ
    (`θ*` = 0.71–1.03), and `hoT` / `loyo` cost 1–15 points against it (`ρ = 0.6`: 114.8 / 114.4 against
    109.4; `J = 20`: 125.2 / 123.5 against 110.5); `θ = ½` is no worse than `θ̂` (112.1, 117.8). `θ̂` before
    clipping has quartiles about −4 / 1.2 / 6 and lands on 0 or 1 in ~90% of draws. Pooling the years
    narrows it (0.2 / 1.5 / 3.8) but does not help the loss. Bias: an iid year shock gives
    `E[Δε] = 0` (year `T` is independent of the fit on `1..T−1`), measured `|E[Δε]/EΔ²| ≤ 0.18`, within noise;
    a persistent shock (AR(1), `φ = 0.5, 0.8`) gives −0.80 and −2.25, pulling `θ̂` down while the best θ is
    2.0–4.2 (the plug-in BLUP on corrBS's `K̂`, which treats years as independent, is too timid there).
    **Why (exact, checked):** given the fit, `θ̂ = θ̃ + ΔᵀWε/ΔᵀWΔ` with `θ̃` the draw's own best θ, so its loss
    exceeds the draw's best by `price = ΔᵀWΣWΔ/ΔᵀWΔ` in mean (`Σ` year `T`'s noise table): a Rayleigh quotient
    of `W^½ΣW^½ = (σᵢσⱼρᵢⱼ)`, so at least `σ²(1 − ρ)` for equal `σⱼ`, *whatever the fits*. The study confirms
    the identity (realized 33 / 116 / 222 against predicted 36 / 104 / 241 at default / `ρ = 0.6` / `J = 20`,
    within 2 SE) and the bound (price/λmin ≥ 1 in every draw). The draw's possible gain over `θ = 1`,
    `S(1 − θ̃)²`, is 4–20 against a price of 36–241: 7–14 times smaller. The common shock also inflates the
    price beyond `λmin` (104 against 14.4): `Δ` lies largely along the shock's direction (the two fits differ
    mostly in their level). Same mechanism as the forecast combination puzzle (literature §10u).
    **Corrected 2026-12-23** (found at the rerun): "7–14 times the gain" holds for some worlds only. In the saved output the ratio is 4.8 at T = 5 and 1.9 to 4.8 with shocks that persist; rerun on today's
    engine: 5 to 15 with shocks independent over years, 2 to 5 when they persist. The conclusion (θ = 1) holds.
  *General:* partly: res:plugIn_proxy and res:heldOut_price.

**Consequence.** No θ̂ step in the app: the fitted BLUP stands (θ = 1), the path stays a display of `S`.
General targets (Lean, **lean** chat, `PlugInMix.lean`, moment layer):
1. *Done 2026-11-27* (`integral_heldOutTheta`, `integral_sq_heldOutTheta_sub`, `integral_wLoss_heldOutTheta`,
   `integral_wLoss_heldOutTheta_lt_iff`, `le_heldOutPrice`; handbook `res:heldOut_price`). *The price of one held-out year.* For fixed `e₀, Δ ∈ ℝᴶ`, `W = diag(w) ≻ 0`, `ΔᵀWΔ > 0` and a random
   `ε` with mean 0 and covariance table `Σ` (any distribution), `θ̂ = −ΔᵀW(e₀ − ε)/ΔᵀWΔ` has
   `E θ̂ = θ̃ = −ΔᵀWe₀/ΔᵀWΔ`, `Var θ̂ = ΔᵀWΣWΔ/(ΔᵀWΔ)²`, and
   `E[(e₀ + θ̂Δ)ᵀW(e₀ + θ̂Δ)] = (e₀ + θ̃Δ)ᵀW(e₀ + θ̃Δ) + ΔᵀWΣWΔ/ΔᵀWΔ`; hence `θ̂` beats a fixed `θ₀` in mean
   iff `ΔᵀWΔ(θ₀ − θ̃)² > ΔᵀWΣWΔ/ΔᵀWΔ`, and the price is ≥ `λmin(W^½ΣW^½)`. (Conditioning on the fit is
   the fixed `e₀, Δ`; `integral_quad_of_cov` gives the quadratic.) Clipping: `mixLoss_clip_le` per draw.
2. *Done 2026-11-27* (`FactorMoments.lean`: `Factor.HeldOut` with levels `μⱼ`, `ε = X_{(j,h)} − μⱼ`;
   `cov_X_noise`, `integral_wsum_noise`, `_eq_zero`, `_ar1`; handbook `res:heldOut_bias`). *The persistent-shock bias.* In `FactorMoments` with fixed weights: `E[Δε] = Σⱼ wⱼ Σᵢ (d − ŵ)ⱼᵢ
   cov(μ̂ᵢ, εⱼₜ)`, `cov(μ̂ᵢ, εⱼₜ) = λᵢλⱼ Σₛ aᵢₛ Γₛₜ` (0 iff the held-out month/year is uncorrelated with the
   fitted ones under `Γ`; AR(1): `Σₛ aᵢₛ φ^(T−s)`). A one-line corollary once the cross-covariance of
   `Cells` with a held-out cell is stated.

### Vector levels: which `Λ` to fit (2026-11-27, `studies/runs/vector-lambda.js`, owner's question)
Frequency × severity with a level and a slope per cohort (`P = 4`, Hachemeister centred as Bühlmann–Gisler),
independent cohorts, the matrix BLUP with three fitted structures for `Λ̂` (unbiased moment estimate,
projected PSD within the structure): diagonal, block per component, full. Grid: level–slope correlation
`rab ∈ {0, 0.7}`, frequency–severity correlation `rFY ∈ {0, −0.6}`, `J ∈ {10, 30}`, `T ∈ {5, 8}`, frequency
level credibility `z_F ∈ {0.5, 0.85}` (severity noise 4×); 2000 draws, MSE of next year's level in % above the
full oracle, ± 2 SE ≤ 6.
- S65. *[numerical]* **With known `Λ` every correlation pays; fitted, the diagonal wins almost everywhere.**
    Oracle: ignoring `rFY = −0.6` costs 1.5–3.3 (F) and 4–15 (Y), ignoring `rab = 0.7` 3–15 (F) and 1–9 (Y).
    Fitted: the diagonal `Λ̂` costs 9–69, the block one 9–92, the full one 13–115. Full is never better than
    block (full − block ≥ 0.3). Block beats diagonal only for the well-measured component with a level–slope
    correlation (`rab = 0.7`, F at `z_F = 0.85`: 1–15 points in 7 of those 8 worlds; Y only at `J = 30`, `T = 8`,
    by 3.5–4.6); everywhere else the off-diagonals' estimation noise exceeds their gain: block loses up to
    31 points to diagonal, full up to 59. The frequency–severity correlation never paid as fitted.
    Conditions: independent cohorts, normal levels, the unweighted moment estimator; a better `Λ̂` (weighted,
    REML, GEE) shrinks every price, and may move the edge. *Rerun 2026-11-27 with the app's generator: the
    first run's LCG had serially correlated draws (Λ̂'s slope variance biased about −100% at `T = 5`); the
    conclusions held, the numbers above are the rerun's.*

**Consequence (hypothesis).** The app's "cohort trend lines" step fits diagonal `Λ̂` by default (four
scalar credibilities after centring) and treats off-diagonal entries as an optional extra chosen by gain
against price (S57), not by their size. Candidates to test next: damp the off-diagonals of `Λ̂` with a
data-chosen θ (`OffDiagonal.lean` keeps PSD, `Damping.lean`'s `θ*`), a better `Λ̂`, and year shocks
(correlated cohorts, where `K` is not block diagonal). General target: with known moments the order
full ≤ block ≤ diagonal is a restricted-predictor statement (`blupW_optimal`); fitted, the plug-in
MSE `mse(d*) + E B² + 2E[AB]` (`PlugIn.lean`) is the place to state when an extra entry pays.
  *General:* partly: that a truly zero covariance does not pay against the best fit without it is Finding 148 (first order); with nonzero correlations there is no sign, and the borders seen are numerical.

### Vector levels, part 2: damped, weighted, year shocks (2026-11-27, `studies/runs/vector-lambda-damp.js`)
S65's world and fits plus year shocks `ρ ∈ {0, 0.3}` (cell noises of one year correlate across cohorts; the
fits still assume independent cohorts, the oracle is the joint BLUP with the true `K`), the exposure-weighted
unbiased moment `Λ̂` (`…W`), and damping: the diagonal fit plus `θ̂ ×` the off-diagonals, projected PSD, with
`θ̂ = max(0, 1 − ΣV̂/Σr̂²)` (the plug-in `θ*` of `Damping.lean` on the correlation scale; `θ̂ = 0` is the
diagonal fit). 64 worlds, 1500 draws; differences against the (unweighted) diagonal fit, paired ± 2 SE.
- S66. *[numerical]* **Weight the moment `Λ̂` by exposure and damp its off-diagonals.** The weighted
    diagonal fit beats the unweighted one in all 128 world × component cells (1–14 points). The weighted
    damped fit (`dampW`) is never significantly worse than the diagonal fit (worst +0.3, within 2 SE) and
    better in 62 of 64 worlds for F and 50 for Y, by up to 26 points (the largest gains with a strong
    level–slope correlation, high credibility and `J = 30`, where `θ̄` reaches 0.64). Against the weighted
    diagonal fit it costs up to 5 (F) and 8 (Y) points (unpaired difference) in the worlds with no
    correlation, and wins up to 21. Undamped block and full fits stay erratic (−28 to +54). With year shocks
    the off-diagonals pay more (block's mean −2.5 for F at `ρ = 0.3` against +6.5 at 0); S67 checks why.
    `θ̂` averages 0.07–0.64, and 0.07–0.15 where `Λ` is diagonal. *Rerun with the app's generator (see S65).*

**Consequence (hypothesis).** Default for the app's "cohort trend lines" step: exposure-weighted moment
`Λ̂`, off-diagonals damped by `θ̂` (from data, no hyperparameter), PSD by projection. It replaces S65's
"diagonal by default": it keeps the diagonal fit's safety and takes most of the gain where correlations
exist. Open: the fits that model the year shocks (a `ρ̂`, joint `K̂`), and a general statement for the
plug-in `θ̂` (when it is within ε of the better of `θ = 0` and `θ = θ*`).
  *General:* none; a ranking in 64 worlds, with one world where it loses 8 points.

### Vector levels, part 3: modelling the year shocks (2026-11-27, `studies/runs/vector-lambda-shocks.js`)
S66's world with `ρ ∈ {0, 0.3, 0.6}`, `rFY = −0.6`, the other axes as S65 (48 worlds, 1000 draws). The fit
estimates the shocks: `ρ̂ᶜ` from same-year residual products of different cohorts (a "same column" pair
estimator, as `CrossedEstimation.lean`), scaled by `tr(I − H) = T − 2`, exact here since all cohorts' exposures
have one shape; `N̂` the noise covariance of the stacked line estimates from `ŝ²`, `ρ̂`; and the moment `Λ̂`
corrected for any noise covariance `N` between cohorts: `E Σⱼ ωⱼ eⱼeⱼᵀ = (1 − Σω²)Λ + Σⱼ ωⱼNⱼⱼ − ΣᵢΣₖ ωᵢωₖNᵢₖ`
(`eⱼ = β̂ⱼ − Σωᵢβ̂ᵢ`, `Σω = 1`). Fits against S66's `dampW` (shocks ignored): `dampWc` (corrected `Λ̂`, still an
independent-cohort predictor), `jointDiag` / `jointDamp` (corrected `Λ̂` diagonal / damped, joint BLUP with
`K̂ = I ⊗ Λ̂ + N̂`); oracle: the joint BLUP with the truth.
- S67. *[numerical]* **Model the shocks: corrected `Λ̂` and the joint BLUP.** `ρ̂` is 0.25–0.29 at `ρ = 0.3` and
    0.51–0.56 at 0.6 (10–15% low). Ignoring the shocks biases `Λ̂` down: the level variance by −23 to −31% at
    `ρ = 0.3` and −46 to −54% at 0.6 when `z_F = 0.5` (−2 to −10% at `z_F = 0.85`), the slope variance by −33% to
    −1150% (common shocks tilt every line alike, so the cohorts' slopes look alike); corrected, within a few
    percent (slope within its noise). This is S66's guess, but for the variances: the cross terms vanish
    for level–slope entries by centring, so the shocks do not enter the off-diagonals here; why
    off-diagonals paid more under shocks stays open. The correction alone gains little (`dampWc`: −0.1 to +0.4
    at `ρ = 0`, to −14 at 0.6). The joint damped BLUP is the fit: at `ρ = 0` it costs −0.2 to +1.9 (F) and +3.2
    (Y), at `ρ = 0.3` it gains up to 27 (F) and 38 (Y) (means −11, −13; worst +1.5 / +6.9, within 2 SE but for
    one Y world), at `ρ = 0.6` 20–112 (F) and 22–147 (Y), cutting `dampW`'s excess over the oracle there (means 67, 93) by three quarters.
    The damped and diagonal joint fits are within a few points of each other.
  *General:* partly: res:lineResid and res:vecSpread.

**Consequence (hypothesis).** The "cohort trend lines" step fits the joint damped BLUP: `ρ̂` per component from
same-year residual pairs, `Λ̂` exposure-weighted and corrected for `N̂`, off-diagonals damped by `θ̂`, PSD by
projection. Without shocks it costs at most 2–3 points against S66's default; with shocks it is the only fit
near the oracle. General target (**lean** chat): the corrected moment identity above, for any `N` and weights
`ω` (a matrix version of §2.8's expectation under correlated noise, `Expectation.lean` / `UnequalEstimation`),
so the corrected `Λ̂` is unbiased for any noise covariance between cohorts. *Proved 2026-11-27:*
`CoreVector.integral_spread` (`CoreVectorMoments.lean`, blueprint `thm:CV_spread`, handbook `res:vecSpread`),
for any weights with `Σω = 1` and estimates with a common mean; the corrected `Λ̂` is unbiased for any
`N̂` with `E N̂ = N` (`CoreVector.integral_correctedLambda`). *Proved 2026-11-27 (`LineResiduals.lean`):* `E Σₜ ẽᵢₜẽⱼₜ = σ²cᵢⱼ(T − 2p + tr(PᵢPⱼ))` for
weighted lines of `p` coefficients, so `ŝ²` (divisor `T − p`) is unbiased for any volumes, and S67's
`ρ̂ŝ²` (divisor `T − 2`) exactly when the hat matrices agree, as in S67's world (`wⱼₜ = wⱼ·1.05ᵗ`,
`hat_eq_of_shape`). There `N̂` is linear in `ŝ²` and `ρ̂ŝ²`, so `E N̂ = N` and the corrected `Λ̂` is
unbiased: composed with random lines in `LineResidualsMoments.lean`
(`unbiasedMean_lambdaHat`; pooled SUR version `unbiasedMean_lambdaHat_pooled`). With unequal shapes S67's `ρ̂` is biased towards 0; the
divisor `T − 2p + tr(PᵢPⱼ)` (Zellner's SUR estimator, `unbiasedMean_cross`) fixes it.

### The winner's curse of merging a pair (2026-11-27, `studies/runs/pretest-merge.js`, Finding 43)
- S68. *[exact, numerical integration]* **Merging when the gap looks small loses to both rules.** Two cohorts,
    fixed gap `δ`, normal noise; each rule's excess is `a²R` with `R` the risk of estimating `δ` by `0`
    (merge) or `(1 − k)D` (separate), `D ~ N(δ, V)` (`PreTest.integral_sq_pretest`). Pre-test "merge iff
    `D² < c`", in units of `a²V`, at the tie of the fixed rules (`θ₀² = (1 − k)/(1 + k)`): positive for every
    `k ∈ {0, ¼, ½, ¾}` and every `t = √(c/V)` tried (largest `+0.26`, `k = 0`, `t = 2`; `+0.20` at `c = 2V`).
    It loses to both on 0–14% of the gaps `θ ∈ [0, 6]`, and its regret to the better rule reaches
    `0.65` (`k = 0`, `c = 2V`) and grows like `t²` for large thresholds. The plug-in threshold of
    `notes/merging-cohorts.md` §4 with the thesis blend: `+0.0004` (`τ²/V = 0.1`) to `+0.14` (`τ²/V = 5`) at
    the tie. **Consequence.** No threshold is safe (Finding 43, proved:
    `PreTest.lt_gapRisk_of_tie`); decide merges and cuts on held-out years (`CrossFit.integral_heldOutScore`).
  *General:* proved for normal noise: at the gap where merging and separate rates tie, every pre-test loses to both (`PreTest.lt_gapRisk_of_tie`); the regret's growth with the threshold is numerical.

### Fitting the group variance (2026-11-27, `studies/runs/group-fit.js`, PLAN G4)
- S69. *[numerical]* **Fit `φτ²` by one GLS pass on the pairs; groups or not matters more.** J = 12 cohorts in
    2 (8 + 4) or 4 (5 + 3 + 2 + 2) groups, T = 3 or 6, φ = 0.3 or 0.7, exponential or normal noise, volumes
    lognormal, 2000 draws per world. Fits of `θ = φτ²` and `λ = (1 − φ)τ²` from the pair estimators: volume
    weights (`phiTauPooled_unbiasedG`), Bühlmann–Gisler bottom-up, and Gauss–Markov on the pair table
    (`phiTauPool_blue_optimal`) with `V` from the volume-weighted pass under normal formulas (GLS1), once more
    (GLS2), or from the true parameters (GLS*). SD of `θ̂` in units of `θ`, mean over the 16 worlds: vol 4.25,
    BG 3.56, GLS1 3.58, GLS2 3.57, GLS* 3.45 (range 1.6–8.4): with 2–4 groups `φτ²` is barely identified.
    `λ̂`: GLS1 10–15% below vol and BG. Bias: BG's `θ̂` −0.1 to −0.85 (it clips `λ̂` in its noise term);
    the others within ±0.4 (Monte Carlo SE ≈ 0.1–0.2); GLS1's `λ̂` up to +0.8 in the hardest world
    (2 groups, T = 3, φ = 0.7, skewed). Blend MSE in % of the BLUP with true parameters: vol 128.5, BG 128.2,
    GLS1 127.3, GLS2 127.8, GLS* 125.2 (means; all within 1–4 points in each world). Ignoring the groups
    (one `τ̂²`): +6 to +19 at φ = 0.7 (but −3 with four small groups and T = 3), −3 to −11 at φ = 0.3, T = 3.
    (Rerun 2026-11-30 with a corrected random-number generator, S105: the first run's LCG overflowed double
    precision; the SDs and MSEs moved by up to 3 points, the ranking and the consequence did not.) **Consequence.** The app's group fit is
    GLS1 (one pass, no hand-set choices); a second pass does not pay. The weights move the blend little; the
    decision that matters is whether to fit groups at all, which belongs to a held-out score
    (`CrossFit.integral_heldOutScore_sub`), not to the in-sample fit.
  *General:* partly: res:groups_pool and res:est_groups.

### Small crossed tables (2026-11-27, `studies/runs/crossed-small.js`; paper, open directions)
- S70. *[numerical]* **Small crossed tables: REML on the cell means is never much worse than the default and
    often far better.** Tables 2×2, 3×2, 3×3, 4×3, T = 10, effect mixes both / row only / weak / none
    (α, β, γ as `crossed-fit.js`, plus all zero), ρ ∈ {0, 0.5}, volume spread 0 or 1, regimes app and
    thesis (128 worlds, 1000 draws, common random numbers). Fits: the default (inverse-variance pools, clip),
    **REML** on the cell means `μ̂ ~ N(μ1, Σ̂ + L(θ))` with the default's noise table, `θ ≥ 0` by projected
    Fisher scoring, and **shrink** (each clipped variance times the plug-in `θ̂²/(θ̂² + V̂)`, `V̂` the
    normal-theory variance of the raw estimate on `K̂`). The raw default estimates are negative in 20–65% of
    draws even with real effects (2×2: α̂² 0.3–0.5, γ̂² 0.3–0.65). Observed cells' error in % of the floor,
    paired against the default: REML worse in 17 of 128 worlds (by at most +5.3 points, 2×2 weak, ρ = 0.5,
    spread 1, thesis regime), better in 69 (down to −60 in 2×2, −181 in 4×3 with no effects), mean −16.
    Shrink: worse in 53 (up to +26: real effects at high credibility, where it shrinks a well-estimated
    variance), better in 56, mean −24. Means by mix (default / REML / shrink / thesis fit / best blend):
    both 117 / 117 / 125 / 126 / 119, row only 124 / 123 / 125 / 135 / 129, weak 144 / 136 / 131 / 133 / 109,
    none 285 / 230 / 193 / 188 / 100. The default's loss with weak effects is the clip: a positive-part
    estimate stays positive in half the draws when the truth is about 0, and the predictor then splits
    noise into rows and columns. **Consequence.** REML is a candidate default for crossed fits at every table
    size visited (not proved; the worst case is small and inside 2 SE of zero in most worlds); shrinking wins
    only where the effects are near zero and costs where they are real, so it is not a default. Whether to fit
    rows and columns at all when effects may be absent belongs to a held-out score
    (`CrossFit.integral_heldOutScore_sub`), as for groups (S69).
    **Updated 2026-12-23** (rerun on today's engine): REML worse in 27 of 128 (was 17), better in 72 (69), mean −19.5, worst +6.1 ± 2.7 (3×3, row effects only; was +5.3).
  *General:* partly: Finding 44 and res:crossed_est; REML's ranking is open.
- S71. *[numerical]* **REML holds on larger crossed tables: the app's crossed default.** `crossed-fit.js`'s
    grid (tables 3×2, 4×3, 6×4; mixes both / row only / no cell effect / weak; ρ ∈ {0, 0.5}; spread 0 or 1;
    regimes app and thesis; 96 worlds, 1000 draws, common random numbers), with REML as in S70 (now
    `app/crossed.js`, `method: 'reml'`, from the inverse-variance pools clipped at 0). Paired against those
    pools: REML worse in 9 of 96 worlds (at most +3.0 points of the floor, 6×4 with no cell effect, ρ = 0,
    equal volumes, where γ² = 0 and the pools' clip already sits on the truth), better in 48, even in 39;
    mean −3.9, down to −38.8. Mean over the grid: REML 125.9% of the floor, pools 129.7, thesis fit 157.0.
    The gain grows with unequal volumes (132.0 against 139.1) and with weak effects (136.7 against 144.8);
    at 6×4 the two are close (124.8 against 127.1). Variance RMSE after truncation 121% of τ² against 137.
    The rows of the earlier variants are unchanged (same seed). **Consequence.** With S70 (128 small-table
    worlds, worse by at most 5.3 points), REML is the app's crossed default from 2026-11-27, badge "not
    proved yet". A general target: a statement for REML's plug-in rates, or a bound on its loss against the
    pools, neither in hand.
    **Updated 2026-12-23** (rerun on today's engine): REML against the pools better in 49 of 96, worse in 16 (was 48 and 9), mean −4.8, worst +2.9 ± 2.3 (3×2, row effects only). Means REML / pools /
    thesis fit 117.6 / 122.4 / 151.9. REML stays the default. Saved as `crossed-fit-today.out.txt` (1000 draws, engine of its manifest row).
  *General:* partly: res:crossed_est; REML's ranking is open.
- S72. *[numerical]* **Balanced, no recommended fit wins everywhere: the BLUP gains with equal σⱼ and high ρ,
    loses with a wide σⱼ spread (no longer: by at most 0.5 points with today's corrBS, 2026-12-23), and g/p's variance verdict adds nothing.** S52's and S57's grids merged (regime
    app / thesis with σⱼ spread 0, 1, 2, thesisShape; ρ ∈ {0, 0.3, 0.6, 0.9}; T ∈ {5, 10}; J = 8; gamma noise;
    56 worlds, 600 draws), scored as the app prices: balance switch on (cross-fitted level). Fits: corrBS, corrBS
    g/p, the BLUP on corrBS's `K̂`, "BLUP g/p" (BLUP on the `K̂` g/p picks), and "held-out" (BLUP or corrBS by
    the leave-one-year-out score of the balanced fits). Paired against corrBS, in points of the floor:
    g/p worse in 5, better in 3, even in 48, range −3.7 to +1.2; BLUP g/p against BLUP the same (−3.6 to
    +1.2). The BLUP: worse in 16, better in 24, mean −0.6, range −15.5 to **+21.6**. By σⱼ spread: equal σⱼ
    never worse (better in 11 of 16, down to −15.5 at ρ = 0.9); spread 1 mixed (−5.6 to +3.6); spread 2
    worse in 14 of 24 (+15.8 and +21.6 at app volume, ρ = 0.3–0.6, T = 5; +3 to +5 in thesisShape at
    ρ = 0.3–0.6), better only at ρ = 0.9. Held-out: worse in 22, better in 24, range −13.6 to +10.1;
    regret against the better of corrBS and BLUP in each world: mean +1.7, at most +10.1 (it picks the BLUP
    in 23–86% of draws). Means over the grid are all 148.6–149.2% of the floor. **Without balancing** the
    BLUP wins broadly (mean −7.4, down to −65.4, worse in 10 of 56): S52 scored unbalanced fits and visited
    no app-volume world with σⱼ spread 2, so its "never much worse" does not carry over to the app's
    default (balance on). Portfolio bias before balancing: corrBS −56 bp, BLUP −72 bp (mean over worlds).
    **Consequence.** No switch of the recommended fit on this evidence: corrBS stays; the BLUP stays a choice
    with its watch-out (unequal noise variances); g/p is not worth a recommendation. General target: the
    price of the BLUP over the blend on the same `K̂`. `gainPrice` treats it as "none extra", but S72 shows
    it grows with the σⱼ spread at low volume (plug-in error of the off-diagonal `K̂` entries, which the
    BLUP uses and the blend does not).
    **Updated 2026-12-23** (rerun on today's engine; "loses with a wide σⱼ spread" no longer holds): BLUP − corrBS balanced: worse in 3 of 56 (was 16), better in 34 (24), mean −1.8,
    −14.9 to +0.5 (was up to +21.6). σⱼ spread 2: worse in 3 of 24 (was 14), better in 11. The region-variance choice g/p now costs: worse in 32, better in 0, mean +1.6, up to +9.5
    (S228 agrees). Not balanced, the BLUP is worse in 4, by at most 0.4, mean −4.9. S229's worlds (nearly equal volumes, variances over a factor 256) are where it still loses, to the full damped fit.
  *General:* partly: Finding 45 (no sign in general). A sufficient condition for the BLUP in every world: Finding 152; for two BLUPs on different tables: Finding 156.
- S73. *[numerical]* **The price of the BLUP over the blend on the same `K̂` (Finding 45).** Squared weight
    errors `(d̂ − d)ᵀK(d̂ − d)` of each family on corrBS's `K̂` against its own true-`K` weights (each fit's
    extra MSE over its oracle with the weights held fixed, `Core.predMse_eq_blupWeight_add`; no cross term),
    J = 8, T = 5, 300 draws, regimes app / thesis, σⱼ spread 0 / 2, ρ ∈ {0, 0.3, 0.6}. In points of the
    floor, BLUP − blend: app σⱼ×2 +32.1 ± 8.6 (ρ = 0.3) and +37.5 ± 7.7 (ρ = 0.6) against gains 2.9 and 11.8;
    app σⱼ×0 +0.6 to +3.9 against gains up to 9.2; thesis +0.0 to +5.4. At ρ = 0 (gain 0) +0.2 to +3.8: ρ̂ ≥ 0
    by clipping, so the BLUP's `K̂` is not diagonal. Part 2: random positive definite `K` and symmetric `ΔK`
    (J = 2–5, 20000 directions): the BLUP's first-order price is the lower one in 11.7%. **Consequence.** The
    first-order law (`Core.tendsto_blupPrice`, `tendsto_blendPrice`) is the general target S72 asked for;
    with a `Var θ̂` for corrBS it gives `gainPrice` a BLUP column (gain against price, as for the variances).
    **Updated 2026-12-23** (rerun on today's engine, same draws): app σⱼ×2 +15.2 ± 1.1 and +30.3 ± 1.9; thesis σⱼ×2 up to +15.1 ± 0.6 (was +5.4);
    equal σⱼ at most +0.9 (was +3.9). Same direction: with a spread the price still exceeds the gains 2.9 and 11.8.
  *General:* partly: res:blupPrice and Finding 45. *Correction 2026-12-23:* proved is the first-order formula and that the price has no sign; that it exceeds the gain with a spread of noise levels is numerical.
- S74. *[numerical]* **A data-side verdict for the BLUP by gain against bootstrapped price adds nothing, and
    S72's BLUP loss is the balance switch's.** S72's grid (56 worlds, 400 draws, gamma noise). Rule "price": the
    BLUP iff its exact gain on `K̂` exceeds its extra squared weight error over the blend, by a parametric
    bootstrap from the fit (60 normal draws from `K̂`, refit corrBS; Butar & Lahiri 2003; Finding 45's quantity
    with clipping and shrinkage kept). Balanced (cross-fitted level, as S72): price − corrBS mean −0.5, range
    −14.3 to +21.3, the same as always-BLUP (−0.5, −14.3 to +21.4); regret against the better of the two in each
    world 1.5 mean (held-out 1.6). It picks the BLUP in 38–99% of draws where the BLUP loses, so it does not
    find the draws that hurt. **Without balancing** the BLUP wins: raw BLUP − raw corrBS worse in 6 of 56, at
    most +6.2 (app ρ = 0.3, σⱼ×2, T = 5, ± 9.2), mean −8.0, down to −71.9. **The balance switch itself**:
    balanced corrBS − raw corrBS worse in 35 of 56, mean +21.8, up to +205.6 points (app ρ = 0.9, σⱼ×2, T = 5);
    +49.5 even at ρ = 0 (app σⱼ×2, T = 5); thesis volume +4 to +39; within ±12 with equal σⱼ. So S73's weight
    price (+32 at app ρ = 0.3, σⱼ×2) overstates the raw loss (+6): the cross term `2E[AB]` (gamma noise) is
    about −25 points there. **Consequence.** The BLUP-versus-corrBS question closes: unbalanced the BLUP is the
    better fit across the grid; balanced the comparison is dominated by the balance step's own cost, largest with
    unequal noise variances at low volume. Next general target: the MSE cost of balancing to the cross-fitted
    level (a common shift: its variance plus its bias, against the portfolio bias it removes).
    **Updated 2026-12-23** (rerun on today's engine, converted script, all 400 draws): raw BLUP − raw corrBS worse in 5 of 56 (at most +1.3, was +6.2), better in
    24, mean −5.1; balanced BLUP − corrBS worse in 2 (was 13), mean −1.7; price − corrBS mean −1.5, its regret against the better of the two 0.2 (always
    BLUP does as well), saved as `blup-verdict-today.out.txt` (`S74, seed 2026, engine f9e5b0a`); balance costs +23.1 on average, up to +209. The conclusions hold and the BLUP's case is stronger; the "+6" and "−25 points" above are the older fit's.
  *General:* partly: res:blupPrice, Finding 45 and Finding 46. A sufficient condition for the BLUP: Finding 152; the cost of deciding by an estimate: Finding 153.
- S75. *[numerical + exact]* **The cost of the balance switch is the target's portfolio error minus the fit's
    (Finding 46).** corrBS on S74's grid (56 worlds, 400 draws), balanced to the cross-fitted level. The identity
    `integral_sum_sq_shift` holds in every draw (gap ≤ 3.1e-14). `E(T − μ̄)²/E(r̄ − μ̄)²`: σⱼ×0 0.82–1.10,
    σⱼ×1 1.00–1.26, σⱼ×2 1.17–2.21; the plain exposure average `Σ uⱼμ̂ⱼ`: 0.86–1.60, 0.97–1.45, 1.14–2.01.
    Largest cost: app ρ = 0.9 σⱼ×2 T = 5, `E(T − μ̄)²` 375 against 169 points of the floor. (Rerun 2026-12-23, today's engine: 0.81–1.15, 1.07–1.27, 1.23–2.29; largest cost 209 points, was 206: same reading.) **Consequence.** The
    switch replaces a good estimate of the portfolio level by a worse one when noise variances differ; it pays
    (slightly) only with equal σⱼ and high ρ. Next: a data-side estimate of `E(T − μ̄)² − E(r̄ − μ̄)²`, e.g. on
    held-out years, to decide the switch per portfolio.
  *General:* partly: res:balanceCost and Finding 46. *Correction 2026-12-23:* proved is the identity; that the level estimate is worse when variances differ is numerical.
- S76. *[numerical]* **A per-portfolio rule for the balance switch.** corrBS on S75's grid (56 worlds, 400 draws),
    against the better of always-on (cross-fitted level) and always-off in each world, points of the floor:
    always on regret 22.2 mean / 205.6 max (worse in 35); always off 0.4 / 12.2 (2); held-out (balance iff the
    leave-one-year-out score of the balanced fit is lower) 10.3 / 99.2 (29); plug-in (balance iff
    `mse(c̄) − mse(c)` on `K̂`, τ̂² is negative, `balance_cost_portLin`, `c̄` the cross-fit's mean weights)
    0.5 / 6.9 (4). The plug-in rule never balances with σⱼ spread 2 (0% of draws) and mostly balances with
    equal σⱼ and ρ ≥ 0.3 (79–98%), where it gains up to 13 points over never (app ρ = 0.9, T = 10: 91 against
    104). The held-out score is too noisy: one portfolio-level number per fold. Portfolio bias, bp of the tariff:
    on −15 to +80, off down to −190 (app σⱼ×2). **Consequence.** In MSE the plug-in rule is never-balance with
    the upside kept; a pricing actuary who must not under-price cannot get that from MSE alone (the bias is
    small in MSE but not in premium). Owner decision: app default, and whether to show the bias next to it.
    **Updated 2026-12-23** (rerun on today's engine): plug-in rule 1.4 mean / 8.4 max (worse in 14), never 0.3 / 13.2 (1), held-out 10.1 / 82.9, always 23.4 / 209.4. The rule keeps a better worst case;
    on average never balancing is 1 point better (no paired error between the two printed). It now balances in 5–22 % of draws with the thesis's shape (was 0 %). The largest kept under-pricing is −213 bp (was −190).
  *General:* partly: res:balanceCost; the rule's regret is numerical. If the difference in mean squared error is estimated without bias from data the rates do not use, deciding by its sign costs at most half its standard deviation (Finding 153); on the same data only the weaker bound there.

### Groups or none (2026-11-27, `studies/runs/group-choice.js`; paper, open directions)
- S77. *[numerical]* **Groups or none on held-out years: low regret because little is at stake, not because the
    score sees φ.** The app's world with group levels (J = 8, regions j mod G), G ∈ {2, 4}, φ ∈ {0, 0.3, 0.7},
    T ∈ {5, 10}, ρ ∈ {0, 0.5}, regimes app / thesis; 48 worlds, 2000 draws. Rules: always groups
    (`fitGroupLevels`, S69's GLS pass), never (BLUP on corrBS's `K̂`), held-out (the app's `fitGroups`: groups iff
    the leave-one-year-out score is lower), and "θ̂ > 0" (groups iff the raw GLS `φτ²^` is positive, the plug-in
    gain on `K̂` with no price). Groups − none, points of the floor: −9.7 (app G = 2, φ = 0.7, T = 10) to +6.9
    (app G = 4, φ = 0, T = 5); with φ = 0 groups cost 0 to +7, at φ = 0.7 they gain up to 10 at app volume and
    0–4 at thesis volume. Regret against the better fixed rule in each world, mean / max (worse in): always
    1.4 / 6.9 (18 of 48), never 1.3 / 9.7 (11), held-out **0.9 / 4.0** (20), θ̂ > 0 1.4 / 4.7 (26). Held-out
    picks groups in 38–54% of draws whatever φ (φ = 0: 38–49%; φ = 0.7: 44–54%), so per draw it is close to a
    coin flip; it wins on regret by mixing the two rules, and in a few worlds lands below both. θ̂ > 0 follows φ
    (35–90%) but is too keen at φ = 0 (35–55%: a raw estimate is positive half the time when the truth is 0, as
    for the crossed clip, S70). **Consequence.** The app's rule stays: lowest mean and worst-case regret, no
    tuning. The stakes of the choice are small at J = 8 (at most 10 points of the floor either way), so a
    sharper rule is not worth chasing; parked. The general statement is the held-out score's unbiasedness
    (`CrossFit.integral_heldOutScore_sub`); its regret here holds only in these worlds.
    **Updated 2026-12-23** (rerun on today's engine, 2000 draws): weaker. Regret, mean / max (worse in): held-out 1.3 / 4.8
    (24 of 48), always 1.4 / 5.6 (23), never 1.5 / 10.3 (12), θ̂ > 0 1.4 / 4.3 (30). The held-out rule's lead in the mean is
    0.1 to 0.2 points (was 0.4 to 0.5) and θ̂ > 0 now has the smaller maximum: no clear winner, except that never using groups can cost
    10 points. Groups − none: −10.3 to +5.6; held-out picks groups in 34–54 % of draws. Keeping the app's rule is still
    reasonable, as little is at stake; "lowest worst-case regret" no longer holds.
  *General:* partly: res:heldout. The choice costs at most the difference of the scoring errors, also when the rules are refitted for each year (Finding 153).

- S78. *[numerical]* **The nearest PSD `Σ̂⁺` costs nothing and makes `K̂ ≻ 0` a theorem** (G2a, `studies/PLAN.md` §5
    step 1; 2026-11-28). The corr fits build `K̂` on `Σ̂⁺ = Σₖ max(λₖ, 0)uₖuₖᵀ`, the Frobenius projection of `Σ̂`
    onto the PSD tables (Higham 1988), never further from the true `Σ` (`ConeProjection.existsUnique_proj_posSemidef`);
    `τ̂²`, `ĉⱼ` and the rules for `θ̂`, `ρ̂` keep the unbiased `Σ̂`. Then `posDef_shrinkOffDiag` (θ < 1, positive
    diagonal) and `posDef_distTaper_hadamard` (τ̂² > 0) apply in every draw. **When Σ̂ is not PSD.** If every
    region's volumes have the same shape over the years (`wᵢₜ = aᵢgₜ`, as in all of the app's worlds), the divisor
    of eq. (37) is `dᵢⱼ = (T − 1)G√(aᵢaⱼ)`, rank one, so `Σ̂ = diag(c)·Q·diag(c)` with `Q` a Gram matrix: PSD by
    construction (a candidate lemma, not yet in Lean). With volumes of different shapes (each cell jittered,
    log-SD 0.1–0.3) and `T = 3`, `J ∈ {8, 12}`, `Σ̂` was not PSD in every draw (`Q` has rank `T − 1 = 2`); at `T = 5`
    in ≤ 2%; random panels: `J = 4, T = 3` about 27%, `T = 2` never. **Error.** Worlds `J ∈ {8, 12}`, `T ∈ {3, 5}`,
    `ρ ∈ {0, 0.3, 0.6}`, jitter 0.1, 0.3; 400 draws: damped and tapered fits on `Σ̂⁺` against the old fit on `Σ̂`
    differ by ≤ 0.5 points of the floor (`runs/psd-projection.out.txt`), and the old fit never had to lower `θ`:
    damping plus `τ̂²I` already gave `K̂ ≻ 0` numerically. **Consequence.** The app projects by default
    (`opts.project = false` is the old fit; not for one common covariance, whose closed-form `z` needs the common
    structure); the damped `K̂` badge is "proved" in every draw, the tapered one whenever `τ̂² > 0`. Seen on the
    side: at `T = 3` the corr fits score 145–177 (floor 100), worse than BS (117–122) at ρ ≤ 0.3; only at ρ = 0.6 does
    the damped fit beat BS (145–155 against 149–167): two degrees of freedom per covariance.
  *General:* partly: the projection and the positive definite damped table are proved (`ConeProjection.existsUnique_proj_posSemidef`, `posDef_distTaper_hadamard`); that it costs nothing is numerical.

- S79. *[numerical]* **Volumes that vary by year: the fits stand, the balance rule did not** (2026-11-28; owner: "in
    reality the weights are noisy and not always trending"). Until now every world had one volume shape,
    `wⱼₜ = aⱼ(1.03)^t`. The world switch "Volumes vary by year" gives each region its own growth (SD 5% a year around
    3%) and year-to-year log-normal noise (log-SD 0.2), fixed per world (`volSeed`). Grid: `T ∈ {5, 10}`,
    `ρ ∈ {0, 0.3, 0.6}`, σⱼ spread 0 or 2, J = 8, gamma noise, 600 draws; switch off, and on with two volume patterns;
    each world against its own floor. **Fits.** Unbalanced, the mean errors move by ≤ 3.4 points of the floor
    (corrBS 161 → 165, BLUP 160 → 163, corr 156 → 155, BS and pooled BLUP unchanged); the best fit is the same in
    all 12 settings; gain against price (corrBS g/p) keeps its regret (0.8 → 0.9, max 5.8); the damping rule S3 stays
    1.7 points from the best fixed θ (max 6.0). One volume pattern can matter: `T = 5`, `ρ = 0.6`, σ spread 2,
    corrBS and BLUP 220 → 281 with pattern 1, 233 with pattern 2 (the corr fit unchanged): a draw of volumes, not
    a trend. **Balance.** The rule of S76 was silently off: `crossFitLevel` needs one volume shape (with
    region-specific year weights the cross-fitted level is not a function of the region means, so its error cannot
    be priced on `K̂`; `RandomWeights.integral_crossFit_sub`), and `balanceAuto` then balanced on exposures in every
    draw, S74's "always on", costing corrBS up to +110 points (T = 5, ρ = 0.6, σ spread 2: 233 → 341). Fixed: without
    a cross-fitted level the rule prices the exposure-weighted level `a = u` (`balance_cost_portLin` takes any
    `Σ aᵢ = 1`), which it then picks in 0% of draws: balanced = unbalanced. **Consequence.** The app's conclusions
    hold for uneven volumes except what rests on the cross-fitted level: on such data the skew under-pricing
    (Finding 35) is no longer removed. General target (PLAN Pending "Realistic volumes"): the balance cost for a
    target linear in the cells, then a cross-fitted level for any volumes. The switch stays off by default until the
    page's quoted checks are rerun under it.
    **Updated 2026-12-23** (rerun on today's engine): the best fit is the same with constant and year-varying volumes in every world, as before; which fit that is changed in 6 of 12
    (corrBS or its BLUP now, where BS, the full fit or the pooled BLUP led).
  *General:* none; a defect of the app, since fixed.
- S80. *[numerical; the bias is exact]* **The unbiased `Wⱼ` worsens the rates.** Finding 47: the app's `Wⱼ` is
    low by a relative O(1/T) (`VcW.integral_vcW_equal`). `runs/vcw-corr.js`: J = 8, gamma noise, regimes app /
    thesis × σⱼ spread {0, 1, 2} × ρ {0, 0.6} × T {3, 5, 10}, 36 worlds, 600 paired draws. Mean W over the
    draws' Var σ̂ⱼ²: raw 0.40 / 0.66 / 0.84 (T = 3 / 5 / 10), corrected 0.79 (T = 3: only the normal part can
    be corrected) / 1.03 / 1.00. β̂²'s bias at ρ = 0 drops to about 0 from T = 5 (raw: +0.08 to +2.4 in units
    of β²); at ρ = 0.6 it stays low (−0.2 to −0.5 σ⁴ with equal σⱼ: the σ̂ⱼ² are correlated, so the cross
    terms are missing, `integral_betaHat`). corrBS's MSE, corrected − raw, points of the floor: mean +4.1,
    −9.0 to +43.7; 4 wins (equal σⱼ, app volume, T ≤ 5), 19 losses (every σⱼ spread with T ≤ 5, largest at
    T = 3). **Consequence.** The app keeps the raw `Wⱼ` (`opts.corrW` gives the corrected one)
    (*2026-12-23:* until S92, when the default became the volume-based `Wⱼ`; S227 repeats this comparison with every fit named, and it holds). The bias in
    `Wⱼ` shrinks the σ̂ⱼ² less towards the pool, which pays when the σⱼ² differ. Hypothesis, not chased: the
    rates' loss in `ζ` is asymmetric, so the best plug-in `ζ` is not `β²/(β² + Var σ̂²)`.
  *General:* partly: res:vcW and Finding 47 (the bias); that the correction worsens the rates is open. A weight below a cap, corrected or not, is never safe; a bounded pull is (Finding 155).
- S81. *[numerical; the mechanism is exact]* **ρ̂'s bias comes from σ̃'s level, and the rates ignore it** (G1c,
    Finding 48). `runs/rho-level.js`: app's world, gamma noise, J = 8; part A at ρ = 0.6, σⱼ spread {0, 1, 2},
    T {5, 10}; part B the 24 worlds regime × spread × ρ {0, 0.6} × T; 600 paired draws. E ρ̂ − ρ by the σ in ρ̂'s
    denominator: true σⱼ ≈ 0 (as proved), own σ̂ⱼ −0.03 to −0.06, the app's σ̃ⱼ −0.05 (no spread) to +0.13 (spread
    2), pooled σ̄ −0.05 to −0.35. Σσ̃²/Σσ̂² = 0.63–0.97; below 1 in 100% of draws, while Wⱼ is fully ordered like
    σ̂ⱼ² in only 2–42% (so `sum_shrink_le_iff`, not Chebyshev, is the operative statement). corrBS's MSE: ρ̂ from
    own σ̂ⱼ +0.4 mean (−1.1 to +5.1), σ̃ rescaled to σ̂'s level +0.3 (−39.4 to +13.7: large gain at app volume, σⱼ
    spread 2, ρ = 0, losses with equal σⱼ). **Consequence.** No change to the app. Like S80: the plug-in variances'
    biases are exact and large, but correcting them does not help the rates.
  *General:* partly: Finding 48.
- S82. *[numerical; the pricing is exact for fixed weights]* **Balancing with volumes that vary by year** (owner,
    2026-11-28: on uneven volumes nothing removed the skew under-pricing of Finding 35). `BalanceCost.balance_cost_cellLin`
    prices any target linear in the yearly cells, so `crossFitLevel` (common year shares πₛ, unbiased by
    `integral_crossFit_sub` for any volumes) no longer needs one volume shape, and `balanceAuto` prices it on the
    cells (`D̂ₛ` from `K̂ − L̂`; on one shape the fit's own term equals mse(c) on `K̂`, Node test).
    `runs/balance-volumes.js`: corrBS, volNoise 0.2, volTrend 0.05, σⱼ spread {0, 2} × ρ {0, 0.6} × T {5, 10},
    1500 draws. Portfolio bias raw −11 to −166 bp; always cross-fitted −3 to +39 (all within 2 SE of 0),
    exposures 0 to +45; MSE: cross-fitted ≈ raw with equal σⱼ (55.5 vs 55.9 at T = 5), +15 to
    +66% with σⱼ spread 2;15 to +57% with σⱼ spread 2 (corrected 2026-12-23: this said +66%, which the saved output does not show); `auto` follows the cheaper one (off with spread, partly on at ρ = 0.6: −70 → −48 bp,
    MSE 71.3 → 68.4).
    **Updated 2026-12-23** (rerun on today's engine): raw −12 to −216 bp, cross-fitted −3 to +38 (all within 2 SE of 0), MSE +27 to +67% with σⱼ
    spread 2; `auto` at ρ = 0.6, T = 5: −64 → −35 bp, MSE 67.3 → 65.8. With a σⱼ spread of 2 today's fits under-price more than those of the
    time (ρ = 0, T = 5: −216 ± 38 against −166 ± 41 bp) at a lower MSE (158 against 209); with equal σⱼ much less (−22 against −94). S79 rerun (`volume-noise.out.txt`): one shape, the exact cell pricing improves `auto`
    slightly (corrBS balanced 161.5 → 161.1, corr 155.9 → 155.5 % of the floor); varying volumes, balance on in
    18% of draws (was 0), MSE +0.1 to +0.4. S76's regret is unchanged (its rule is the script's own). **Consequence.**
    Varying volumes now behave as one shape: unbiased balance is available, at the Finding 46 price.
  *General:* partly: res:balanceCost and res:randomWeights.
- S83. *[numerical]* **Clipping an in-sample ẑ** (G3b, conjecture). `ClipHeldOut.integral_sq_blend_clip_le_iff`: a
    held-out `ẑ` can always be clipped when every `z* ∈ [0, 1]`. `runs/clip-insample.js`: corrBS's own `ẑⱼ` against
    the same fit with `ẑⱼ` clipped (b, μ̂ unchanged), regimes app / thesis × σⱼ spread {0, 1, 2} × ρ {0, 0.3, 0.6} ×
    T {3, 5, 10}, plus 16 extreme worlds (σⱼ spread {2, 3} × ρ {0.8, 0.95} × T {5, 10}), 1000 paired draws. `ẑ` leaves
    [0, 1] in 0–96% of draws, but by little. In the 48 worlds with every z* in [0, 1], clipping hurts beyond 2 SE in
    7 (all extreme: the in-sample counterexample, at most +0.1 points of the floor) and helps in 13. The largest z*
    in any world is 1.012: the app's worlds (one common shock over 8 regions) never put z* well above 1, even at
    ρ = 0.95, so they cannot show what clipping costs when z* > 1 (Finding 36's two-cohort example: +30%).
    **Consequence.** Not "clipping is irrelevant" but: the costs are lopsided, so the app keeps `ẑ` and warns; a
    held-out "clip or keep" choice is queued (PLAN Pending).
    **Updated 2026-12-23** (rerun on today's engine): this was corrBS with own-data Wⱼ. Today `ẑ` leaves [0, 1] in 0–76% of draws (never, rounded, in
    46 of 70 worlds); clipping hurts beyond 2 SE in 1 of 48 worlds (0.02 points) and helps in none. No effect seen either way with today's fit.
  *General:* partly: res:clipZ and Finding 36 for a held-out ẑ; in sample open.
- S84. *[numerical]* **Volumes that vary by year as the app's default** (PLAN Pending "Realistic volumes", step 3).
    `runs/volume-default.js`: one shape against varying volumes (volNoise 0.2, volTrend 0.05, patterns volSeed 1, 2;
    largest year share moved 0.09–0.16). **Noise readouts** (4000 draws; default, T = 5 shape 1, normal, ρ = 0.6):
    same-years power 2.08 → 2.04 (predicted 2.58 → 2.56), 3.97 → 3.89 (3.97 → 3.93), 0.71 → 0.69 at ρ = 0.6 (2.29 →
    2.25); fitted skew link against the world's 6.06 / 5.86 → 6.09 / 5.90; pooled ĝ 1.27 against 1.41 either way;
    γ̂N mean 2.73 / median 1.54 / SD 4.40 → 2.73 / 1.52 / 4.41 (pattern 2: SD 10.9 from one draw of 4000 at 638;
    a ratio of moment equations, its denominator rarely near 0; the one-shape tail is of the same kind, max 105).
    **Skew bias** (1500 draws, six worlds × vc, blup, blupPool): every simulated and predicted mean within 0.06
    points of one shape (default vc −0.31 / −0.35 → −0.29 / −0.32; T = 4 shape 1 −2.15 / −1.51 → −2.10 / −1.54).
    **S76's rule** (`balance-rule.js --vol`, 56 worlds, 400 draws, with `auto` = `Engine.balanceAuto` on the cells):
    auto regret mean 0.6, max 7.9, worse in 2 of 56 (one shape, the script's plug-in: 0.5 / 6.9 / 4); the old
    portLin plug-in 0.9 / 7.0 / 7; always on 20.8 / 112.9. **Consequence.** The switch is on by default in the app;
    the page quotes the varying-volume numbers. Under the new default `auto` keeps the skew under-pricing where
    removing it costs error (σⱼ spread: −60 to −202 bp kept), as S82; the balance readout shows it, D ± 2 SE.
    **Updated 2026-12-23** (`balance-rule.js --vol` rerun on today's engine): auto 1.0 / 9.2, worse in 6 of 56; never 0.4 / 15.3; always 25.6 / 209.3. `volume-default.js` too: volumes that vary still move every skew bias by at most 0.05 points and the noise readouts are unchanged, so the default stands. The bias itself is smaller with today's
    fits: default vc −0.21 (was −0.31), T = 4 shape 1 vc −0.64 (was −2.15), blup −0.66 (was −2.38); at ρ = 0.6 it moves little (T = 5: −0.64, was −0.79).
  *General:* none: a check of the app's default. When the average of the two fits beats both: Finding 147.
- S85. *[numerical]* **First real data: Hachemeister (1975)** (external review 2026-11-28, "one real-data
    illustration"). `runs/hachemeister.js`: bodily-injury average claim per state, 5 US states × 12 quarters
    (1970 Q3–1973 Q2), weights = numbers of claims, from R's `actuar` (`data(hachemeister)`). **Check.** `fitBS`
    reproduces the textbook numbers (actuar's `cm(~state, …)`): σ̂² = 1.391e8, τ̂² = 89 639, μ̂ = 1683.7, rates
    2055 1524 1793 1443 1603. **Raw corrBS.** ρ̂ = 0.50 (pairwise weighted residual correlations −0.03 to 0.70),
    σ̃ⱼ² from 25e6 to 335e6 (state 1 is the noisy one), z 0.96–1.00, b ≈ 0.2 each, rates 2054 1512 1801 1367 1600;
    the plug-in BLUP within $4. **What moves the rates.** Not ρ: with the same σ̃ⱼ² and ρ = 0 the rates move by
    ≤ $7 (z ≈ 1 everywhere, τ is large against the noise). It is the per-state variances: BS's pooled σ̂² is
    dominated by state 1, so it over-shrinks the small, quiet state 4 (BS 1443, corrBS 1367, own mean 1353).
    **ρ̂ is the trend.** A common log-linear trend (one slope, state intercepts, claim-weighted) is +2.30% a
    quarter; after removing it ρ̂ = 0.03, pooled σ̂² falls to 5.8e7, and corrBS = its ρ = 0 version to the dollar.
    **Held out** (fit on the first k = 4, 6, 8 quarters, target the claim-weighted mean of the rest; RMSE in $):
    raw, own 308/229/291, BS 315/236/296, corrBS 317/243/298; relativities only (common level matched) own
    137/78/118, BS 151/93/129, corrBS 142/87/124; detrended with the first k quarters' trend: own 232/228/95,
    BS 232/228/100, corrBS 227/225/98. Five states and overlapping cuts: an illustration, not evidence.
    **Consequence.** (i) On real data a common trend is read as cross-cohort correlation: detrend (or model the
    trend, `Trend`) before estimating ρ, or ρ̂ measures inflation, not shocks. (ii) The practical gain of corrBS
    here is the per-state variances, not ρ; with skewed claims Finding 35's under-pricing applies to that step.
    (iii) Credibility does little on this data set (τ̂ ≈ $300 against within-state noise per state-mean of
    $26–79): any fit is close to the states' own means. Hachemeister's own point, state-specific trends
    (regression credibility, `CoreVector`), is not tested here.
    **Updated 2026-12-23** (rerun on today's engine): ρ̂ = 0.33 raw (the variance step since S92), 0.03 detrended; z 0.87–0.99, rates
    2045 1515 1797 1394 1600. Held out, corrBS raw 318/244/303, relativities 147/91/129, detrended 230/227/100 against BS 315/236/296,
    151/93/129, 232/228/100. (i) stands; a held-out gain from the per-state variances (ii) is no longer visible.
  *General:* none: one data set; the fitted correlation as a common trend is res:trend.
- S86. *[numerical]* **Real data where credibility matters: workers' compensation** (Klugman 1992, from NCCI;
    `data/workerscomp.csv` from R's `insuranceData`; studied by Frees, Young and Luo 2001). `runs/workerscomp.js`:
    121 occupation classes × 7 years, ratio = losses per 100 of payroll, volume = payroll (0.4 to 34 000 $M per
    class over 7 years). **Full data.** BS: σ̂² = 75.4, τ̂² = 0.78, z from 0.00 to 1.00 (median 0.69). corrBS:
    ρ̂ = 0.17, σ̃ⱼ² from 0 to 205 (median 13.8), z median 0.95. Year index (payroll-weighted ratio over its mean)
    0.99 0.90 0.99 1.03 1.29 1.07 0.72; after dividing it out ρ̂ = −0.01: as in S85, ρ̂ is a common year effect.
    **Held out** (fit years 1..k, predict year k + 1, k = 3..6, payroll-weighted MSE, pool = 100, summed over k):
    own 46.2, BS 45.4, corrBS 44.9, BLUP 45.0, corrBS with ρ = 0 45.0, corrBS with one pooled σ 45.4. The large
    classes dominate this score and every fit trusts them. **Small classes** (below the median payroll): own 53.3,
    BS 50.9, corrBS 46.3, ρ = 0 45.9, pooled σ 51.1, BLUP 50.2 (k = 5: 61.1). So corrBS's gain, about 9% of BS's
    error, comes from per-class noise variances, not from ρ; the BLUP's extra weights cost more than they gain.
    **Edge case.** Three small classes (19, 23, 68) have no losses in any year: σ̂ⱼ² = 0 and its own noise
    estimate Wⱼ = 0, so ζⱼ = 1, σ̃ⱼ² = 0, z = 1 and the rate is 0 (BS: 1.5–1.7). Held out they stay at 0, so it
    scores well here, but a rate of 0 from three loss-free years of $0.3M payroll is not one an actuary would
    file: the variance credibility needs a floor on Wⱼ (or pooling of σ² for zero cells). **Consequence.**
    Two real data sets (S85, S86) agree: (i) the cross-cohort ρ̂ is a common time effect, ≈ 0 once it is
    removed; (ii) the gain over BS comes from cohort-specific noise variances, concentrated on small cohorts.
    Year 7's low index (0.72) may be undeveloped losses. Frees et al. (2001, checked 2026-11-29, literature §10ab)
    drop the 69 zero-loss class-years (778 cells; their Table 3 matches ours) and do not comment on year 7.
  *General:* none: one data set.
- S87. *[numerical]* **The variance blend on real data** (owner's question: corrBS already blends σ̂ⱼ² with a group
    value, S17; why does it not pool the small classes in S86?). `runs/workerscomp-varW.js`. With its own-data
    Wⱼ, ζⱼ ≥ 0.99 for most classes and = 1 for the loss-free ones (σ̂ⱼ² = Wⱼ = 0). Two alternatives, same ρ̂, τ̂²
    steps: (a) Wⱼ from the pooled model, σ̂⁴·2/(T − 1)·(1 + κ̂/w̄ⱼ), κ̂ the pooled excess kurtosis per unit volume:
    κ̂ = 0 (truncated; the own Wⱼ are low, Finding 47), β² = 2.8e5 against σ̂² = 75, ζⱼ = 0.99 for all; (b) a
    variance-function target gⱼ = φ̂ rⱼᵖ̂ (log σ̂ⱼ² on log μ̂ⱼ, payroll-weighted: p̂ = 1.09, φ̂ = 22.7): the relative
    spread of σ̂ⱼ²/gⱼ is 64 against a relative noise of 1/3, ζ = 0.99. So the moment equations say the classes'
    noise variances truly differ, by far more than their estimation noise, even given their means: no blend
    weight from moments pools them. The loss-free classes move only a little (rate 0 → 0.03–0.71). Held out
    (k = 3..6 summed, pool = 100; all | small): cBS 44.9 | 46.3, (a) 43.6 | 47.6, (b) 43.6 | 47.6, ρ = 0 versions
    within 0.4. **Consequence.** The variance blend works as designed; the loss-free case is not a weight problem
    but an estimate of 0 that no claim model with a positive mean allows. A guard is a rule, not a moment: treat
    σ̂ⱼ² = 0 (or a class with no claims) as missing and use the group value. Parked (PLAN Pending), since it moves
    held-out error by little; ζ from moments is dominated by the few classes with extreme σ̂ⱼ² (one β² for all).
  *General:* none: one data set; see Finding 51.
- S88. *[exact + numerical]* **How much the variance blend trusts few years** (owner, 2026-11-29: "with only 2
    observations the confidence in the cohort σ should be about 0, whatever the group σ"). corrBS's ζⱼ =
    β²/(β² + Wⱼ) takes Wⱼ, the noise of σ̂ⱼ², from the cohort's own yearly terms uⱼₜ = wⱼₜ(Xⱼₜ − μ̂ⱼ)²T/(T − 1).
    *[exact]* With T = 2 and equal volumes Xⱼ₁ − μ̂ⱼ = −(Xⱼ₂ − μ̂ⱼ), so uⱼ₁ = uⱼ₂, Wⱼ = 0 and ζⱼ = 1 for any data:
    full trust in a variance from two years, the opposite of the intuition. With volumes ×2 apart Wⱼ is small, not 0
    (ζⱼ 0.46–1.00). More generally Wⱼ scales like σ̂ⱼ⁴, so a cohort whose years happen to lie close together
    looks precise; under two-point noise (|Xⱼₜ − μⱼ| fixed) this is the rule, not the exception. (The loss-free
    classes of S86 are the extreme case: all seven years 0, so μ̂ⱼ = σ̂ⱼ² = Wⱼ = 0.) Finding 47's corrected Wⱼ adds
    a term in σ̂ⱼ⁴ too, so it inherits this. *[numerical]* `runs/vc-few-years.js`: a **model Wⱼ** = σ̂⁴·2/(T − 1)
    (normal-theory noise of a variance at the pooled level: the same relative noise for every cohort, falling with
    T) against own-data Wⱼ, the corrected Wⱼ and a blend on the log scale. App world, J = 8, noiseSpread 2,
    ρ = 0.3, 400 draws, MSE relative to the floor (own / corrW / model / log): T = 2 432 / 519 / 453 / 520, T = 3
    326 / 361 / 298 / 322, T = 5 234 / 249 / 206 / 216, T = 10 180 / 182 / 159 / 174. `runs/variance-credibility.js`
    (the 45 worlds the app's fit was chosen on, 600 draws, new column `model`): mean 116 against 121 for the
    default; better in 27, worse in 13 (at most +6 points: σⱼ spread with ρ = 0.6), and it removes the default's
    two large failures, both under two-point noise (253 → 171, 182 → 117). Workers' comp held out (k = 2..6,
    pool = 100; all | small): own 42.3 | 54.4, model 40.9 | 54.5, log 40.7 | 54.0, BS 42.4 | 55.7. At k = 2, own Wⱼ
    = 0 for 6 of 121 classes and ζⱼ = 1.00 at the 10% quantile. **Consequence.** The owner's intuition is right
    and the default is wrong in kind: a variance's precision should come from T and the noise law, not from its
    own spread. Candidate default: model Wⱼ (PLAN Pending); it still leaves σ̂ⱼ² = 0 a valid value, so the
    loss-free guard (S87) is separate. Under skew the normal-theory 2/(T − 1) is too small; a pooled kurtosis
    (S87's κ̂ attempt truncated at 0 on workers' comp) is the next refinement.
    **Note 2026-12-23** (rerun): S88's rows are the variance step of the time and reproduce when it is named (corrBS/1). In its simulated world (J = 8, σⱼ spread 2, ρ = 0.3)
    today's corrBS/3 is worse at T = 2 (505 against 432 % of the floor, paired +73 ± 38), even at T = 3 and 5 (−1 ± 18, −5 ± 13) and better at T = 10 (144 against 180, −35 ± 15); a separate check
    with named fits, seed 11, 400 draws, post hoc, 2 SE.
    The small lines printed NaN today ("model", workers' compensation) are the script's own helper, which sums over a class with one observed year.
  *General:* partly: Finding 51 and res:vcW. *Correction 2026-12-23:* proved is the cap on the weight and the bias; that the default is wrong for the rates is numerical.
- S89. *[exact + numerical]* **The variance blend with a volume-aware noise** (PLAN "The variance blend's root
    issue"; owner 2026-11-29: the intuitions (i)–(iii) are hypotheses, follow what the math proves). `runs/vc-kappa.js`.
    *[exact]* Cells with Var Xⱼₜ = σⱼ²/wⱼₜ and fourth cumulant κⱼ/wⱼₜ³ (a compound-Poisson cell: a sum over
    wⱼₜ independent units; κⱼ = λⱼE[Y⁴] per unit volume). `VcW.variance_sigHat` gives Var(σ̂ⱼ² | σⱼ², κⱼ) = Aⱼσⱼ⁴ +
    Cⱼκⱼ, with Aⱼ = 2Σ Gₛᵣ²/(wₛwᵣ), Cⱼ = Σ Gₜₜ²/wₜ³ from the volumes alone (equal volumes: 2/(n − 1) and 1/(nw)). With
    exchangeable classes, Bühlmann one level up gives ζⱼ = β²/(β² + Wⱼ), Wⱼ = Aⱼ(σ̄⁴ + β²) + Cⱼκ̄. The volume
    enters through Cⱼκ̄: a small class gets a small ζⱼ whatever its own σ̂ⱼ², and that comes from the moments, with
    no floor or zero rule. With a common severity law (κⱼ ∝ σⱼ²) the relative noise of σ̂ⱼ² is 2/(T − 1) +
    (E Y⁴/(E Y²)²)/nⱼ, and that of μ̂ⱼ is (E Y²/(E Y)²)/nⱼ, nⱼ the expected claim count. So both blends are driven
    by the claim count (intuition (ii)), but a variance needs far more claims (fourth against second severity
    moment). Estimation: E(σ̂ⱼ² − σ̄²)² = β²(1 + Aⱼ) + Aⱼσ̄⁴ + Cⱼκ̄ is linear in (β², κ̄): a weighted regression
    across classes (weights 1/(β² + Wⱼ)², iterated, truncated at 0 as eq. (40)). Variant "rel": target
    gⱼ = φ̂·(BS rate), the compound-Poisson variance function p = 1 (S87: p̂ = 1.09). *[numerical]* App claim
    worlds, spread 2, volume 200, ρ = 0, 200 draws, rate MSE against the true levels relative to BS (BS = 100);
    Lomax α = 5 or the shrink gamma (κ₄ ∝ 1/w); J = 20, 40; T = 3, 5; σⱼ equal or ×0.5–2. Own-data Wⱼ (corrBS
    default) 131–329; pooled σ 100–101; model Wⱼ (S88) 93–111; κ abs 92–101; κ rel 93–124; **oracle** (true σ̄²,
    β², κ̄ in the same form) 93–106 (above 100 only with equal σⱼ, where β² = 0). κ̄ estimated: median 0, truncated
    at 0 in 36–86% of draws (true κ̄ 6e5 to 1e7). Workers' comp: κ̄ = 0 in both variants, ζⱼ ≈ 0.7 for every class
    (own Wⱼ: 0.99–1.00); held out (k = 2..6, relative to BS; all | small): cBS 99.9 | 97.7, model W 96.5 | 97.9,
    κ abs 96.3 | 98.2, κ rel 97.9 | 104.9; loss-free classes get σ̃² 19 (abs) or 36 (rel) in place of 0.
    **Consequence.** The form is right: it has the volume term in theory, and with known κ̄ it is safe. The
    obstacle is estimating κ̄. It is a fourth-cumulant mean, and its moment equation has an eighth-moment noise
    driven by rare large claims, which a sample of 20–121 classes usually lacks; so the classes' σ̂ⱼ² look no
    noisier for small volumes than for large ones. Aggregate loss data cannot fix this. Claim-level data can:
    κ̄ = λE[Y⁴] per unit volume from claim counts and claim sizes, pooled over the portfolio, is a far more
    stable estimate (open: a study with claim-level data). The second result is that the own-data Wⱼ default is
    1.3–3.3× BS's error in every claim world: small classes with few or no claims get ζⱼ ≈ 1 and a near-zero
    σ̃ⱼ² (S87–S88 in general). Engine fix in the same commit: `rng().gamma` for shape < 1 (it returned NaN, so
    the shrink world failed for cells below 250 units).
    **Note 2026-12-23** (rerun): the 1.3–3.3× is the default of the time, own-data Wⱼ with eq. (39)'s τ̂²; with MINQUE's τ̂² the same Wⱼ gives 1.2–1.9×, and today's
    default 91–102 % of BS's error in the same worlds (200 draws, no paired error).
  *General:* partly: res:vcKappa. *Correction 2026-12-23:* proved is the weight; the sizes against Bühlmann–Straub are numerical.
- S90. *[numerical]* **Is the workers' comp gain beyond chance?** (owner, 2026-11-29). `runs/workerscomp-signif.js`
    (the S89 fits, now in `runs/vc-kappa-lib.js`). Held out as S89 (k = 2..6), paired bootstrap over the 121
    classes with the rates held fixed, 4000 resamples. Score relative to BS, 90% interval, P(beats BS), per-fold
    ratios. **All:** cBS 99.9 [97.3, 103.1] P 0.56; model W 96.5 [94.8, 103.6] 0.81; κ abs 96.3 [95.1, 101.3]
    0.88; κ rel 97.9 [95.8, 106.5]; pooled σ 100.0. **Small classes:** cBS 97.7 [91.4, 103.7] 0.72; model W 97.9
    [91.6, 103.3]; κ abs 98.2 [94.2, 101.3] 0.82; κ rel 104.9 [100.9, 108.4] (worse than BS, P 0.02). Per fold
    (κ abs, all): 97 106 101 82 73. The gain is in predicting years 6 and 7, the year with the index 0.72 (S86:
    possibly undeveloped), and in years 3–4 every variant is at or above BS. Five classes give 110–129% of the
    total gain (37, 41, 81, 111, and 34 or 89). **Consequence.** On this data set no variant of class-specific
    variances is distinguishable from Bühlmann–Straub; S86's "9% on the small classes" (k = 3..6) and S89's
    4% are within noise. The case for the safe variance blend rests on the simulated claim worlds (S89: own-data
    Wⱼ 1.3–3.3× BS), not on this data set. The relative target (σ² ∝ μ) is the one variant that is reliably
    worse.
    **Updated 2026-12-23** (S86, S90, S91; rerun on today's engine): cBS over BS 96.2 [95.0, 101.0], P 0.89 for all classes (was 99.9), 98.4 [94.7, 101.2] for the small ones: still not
    distinguishable. S86's held-out gain on the small classes is 3 % (49.4 against 50.9), not 9 %, and ρ̂ = 0.07, not 0.17. Classes without losses no longer get the rate 0 (held out 1.16–1.49, S92). S91's variance function is now worse than cBS beyond its interval, 104.8
    [102.7, 106.7] (was 101.0 [99.6, 106.2]). "model W" prints NaN today: the scripts' own helper sums over a class with one observed year.
  *General:* none: one data set.
- S91. *[numerical]* **A variance function for the class variances** (owner, 2026-11-29; Frees et al. 2001, literature
    §10ab; S87). `runs/workerscomp-varfn.js`. Two parameters in place of 121 variances: σⱼ² = φ·rⱼᵖ, rⱼ the BS rate
    (never 0, so the loss-free classes get σⱼ² > 0 and no zero rate), Var Xⱼₜ = σⱼ²/payroll. (φ̂, p̂) from the
    estimating equations of a log-link gamma GLM of σ̂ⱼ² on log rⱼ, weights nⱼ − 1 (McCullagh & Nelder §10.5; only
    E σ̂ⱼ² = σⱼ² is used, and the 69 zero cells and the zero σ̂ⱼ² enter as they are). **Fit.** p̂ = 1.75, φ̂ = 21.6
    (folds 1.57–1.85); S87's 1.09 came from log σ̂ⱼ² on log μ̂ⱼ without the zero classes (a median-type fit,
    E log σ̂² < log E σ̂²). Cross-fitted (σ̂² from even years against the rate from odd ones) −1.21 / 1.23: too few
    years to say. The law explains little: σ̂ⱼ²/gⱼ has median 0.33, 10–90% 0.08–1.34, max 49; payroll-weighted
    mean square of σ̂ⱼ²/gⱼ − 1 is 22.8 against a noise of 0.33. Loss-free classes: σ² 44–50, rate 1.04–1.19 (BS
    1.50–1.62, cBS 0). **Held out** (k = 2..6, relative to BS, 90% paired class bootstrap, P(beats BS); all |
    small): VF 100.9 [99.6, 106.2] P 0.17 | 104.7 [100.5, 109.2] P 0.03; VF with p = 1, 100.2 | 101.0 [98.7,
    102.7]; VF as the target of the S89 blend (ζⱼ ≈ 0.74, κ̄ = 0), 97.2 [95.4, 104.5] | 100.8 [97.4, 103.4]; VF
    against cBS on small classes 107.2 [98.9, 117.7]. **Mechanism** (holds in every world, not only here): a
    small class's credibility rate rⱼ is close to the collective mean, so gⱼ = φ̂rⱼᵖ is close to the pooled
    σ̂², and the variance function treats small classes alike; it moves σⱼ² only where the rate is already
    credible (large classes, z ≈ 1, where σⱼ² barely matters). On workers' comp the small low-loss classes
    have truly low variances (the median ratio 0.33), so VF gives them too little credibility and pulls their
    rates up. **Consequence.** The small-class gain does not survive: a mean-driven variance cannot carry
    it, and on this data no variant beats BS beyond chance (S90). A variance function would need the class's
    own mean as covariate, which brings back the zero rate for loss-free classes; that is the S89 problem (a
    variance's credibility needs a volume term), not a variance-function one.
  *General:* none; one data set. *Correction 2026-12-23:* the text says that its mechanism holds in every world; nothing here proves that.
- S92. *[numerical]* **The variance blend's default: from the volumes** (PLAN "The variance blend's root issue" (a);
    owner, 2026-11-29). Candidates against the app's own-data Wⱼ (`cred`): S88's model Wⱼ = σ̂⁴·2/(T − 1) and S89's
    Wⱼ = Aⱼ(σ̄⁴ + β²) + Cⱼκ̄ with σ̄² held at the plain mean σ̂² (so with β² = 0 corrBS is BS exactly) and (β², κ̄) ≥ 0
    by the weighted regression (`kappa`). **45 worlds** (`runs/variance-credibility.js`, 600 draws, relative to the
    floor): mean cred 121.3, model 116.0, kappa 117.4; kappa against cred better in 25, worse in 17 (worst +12,
    best −89); against model better in 8, worse in 25 (worst +7). **Claim worlds** (S89, 12 worlds, relative to BS):
    κ abs 92–101 against model Wⱼ 93–111, κ better in all 12 (up to 10 points). Chosen: the κ form (worst regret
    +7 over both sets, against +10 for model Wⱼ; it is the form with the volume term, `VcKappa`). **App effects**
    (`app/engine.js`, `opts.vcW = 'own'` keeps the old step): Finding 35's world (T = 4, shape 1, 2000 draws)
    corrBS bias −0.0214 → −0.0053 and MSE 6.67e-3 → 5.61e-3 (BS 5.81e-3: corrBS was worse, now better), BLUP
    −0.0234 → −0.0054, now more accurate than the pooled BLUP; S19's world (σⱼ ×0.5–2, ρ = 0.6) corrBS MSE
    5.96e-3 → 6.27e-3 (BS 7.72e-3, damped full fit 6.25e-3) and its jackknife MSEP ratio 0.85 → 0.99 (S19's
    "understates by 10–15%" was a property of the old step). Tests restated with the new values and the old
    ones in comments. Workers' comp: the κ abs fit of S89–S91 up to the level (weighted there): held-out gain
    within chance either way (S90). **Consequence.** The loss-free and few-year cases no longer get ζⱼ = 1 by
    construction; what is left of the root issue is estimating κ̄, which needs claim-level data (PLAN (b)).
  *General:* partly: res:vcKappa; the default is numerical. Its variance step has unbounded regret against the own variance in the one-cohort problem (Finding 155).
- S93. *[numerical]* **Claim-size layers on real property data** (Finding 52, PLAN (b); owner, 2026-11-29: layers
    taken as given). Wisconsin Local Government Property Insurance Fund (Frees, *Loss Data Analytics*): 1,227
    entities (cohorts: experience rating of single risks), 2006–2010, coverage as volume (median $46M over five
    years, 10–90% 1.8–417), 6,257 claims; layers [0, 25k), [25k, 250k), [250k, ∞) (given, not fitted): 6,257 /
    433 / 45 claims, $29.9M / 26.1M / 41.5M. Multidimensional BS with one set of moments for every blend (Ŝ
    within, from the years or from the claims as ΣY_ℓY_m/Σw; Λ̂ between, B&G's matrix (4.26), projected to PSD;
    collective = coverage-weighted mean, since B&G's (ΣZ)⁻¹ΣZⱼX̄ⱼ was ill-conditioned and gave a top-layer
    collective 30× too high). **Moments.** Λ̂'s raw eigenvalues 1.3e4, −1.2e4, −8.8e5: between-entity spread is
    detectable only in the lowest layer; the upper layers' Λ̂ is ≈ 0 against noise. The years-based Ŝ₁₁ is 2.3×
    the claims-based one (year-to-year variation beyond the compound-Poisson profile). Z at the 90% coverage
    entity: 0.59 on layer 1, ≈ 0 elsewhere. **Held out** (leave one year out, coverage-weighted, pool = 100):
    MSE all within 0.1 of 100 except own 128 and freq×sev 101.9; paired differences to unsplit (entity-clustered
    SE): MSE split −0.03 ± 0.03, matrix −0.01 ± 0.03: squared error is dominated by the held-out year's large
    claims and separates nothing. MAE: split −2.30 ± 0.79 (years) / −2.36 ± 1.17 (claims), matrix −1.65 ± 0.85 /
    −1.69 ± 1.51. Freq×sev (BS on frequency, BS on mean severity by claim counts, product): MAE 93.5 but
    pred/act 0.907, a 9% under-pricing (the product of two shrunk estimates; Finding 33's bias). **Consequence.**
    Here split beats unsplit (Finding 52's case (ii): heterogeneity in the low layer, noise in the top one), and
    the matrix blend adds nothing because the estimated cross-layer Λ is ≈ 0; its guarantee is for known
    moments, and with estimated ones it pays plug-in noise. MAE is not the criterion the blends optimize; on MSE
    nothing is detectable on one portfolio of this size. General targets: when does the plug-in matrix blend
    beat the plug-in split (Λ̂ near diagonal)? and a bias-corrected freq×sev.
    **Freq×sev bias, tested (owner, same day).** With the collective known and count and mean size uncorrelated
    within an entity, the product's bias is −(1 − z_F z_Y)·L_FY (derivation from the handbook's product-bias
    result). Adding (1 − z_F z_Y)·L̂_FY fails: L̂_FY = −2,281 (−492% of f̄ȳ; small entities have many claims per $M
    and the size cross-product is heavy-tailed noise), held-out MSE 115.3, MAE 288, pred/act −2.7. Rescaling to the
    training years' losses (factor 1.253) fixes the level (pred/act 1.004) but then freq×sev is no better than
    unsplit (MSE +2.2 ± 1.1, MAE +0.2 ± 6.4) and behind the layer split. So on this data the layers beat freq×sev:
    the layer blends are linear in the losses, the product is not and needs a level correction.
    **Size bands (Finding 53, 2026-11-30).** Claims by size band ([0, 25k), [25k, 250k), [250k, ∞)). Equidispersion
    check: within-entity year-to-year variance of band counts per $M is 3.09 / 1.86 / 2.10 times the Poisson
    value f̄_b, so counts are overdispersed; yet the bands' noise correlations are 0.019 / −0.004 / −0.005 (band
    pure premiums 0.019 / 0.005 / −0.006). A common overdispersed count (sizes independent of it) would give
    `(φ − 1)√(p_a p_b)/φ` ≈ 0.16 between bands 1 and 2 (Finding 53's term); so the overdispersion here is band-
    specific (e.g. events with many small claims), and the noise condition of `bestZ_bands_of_equidispersed`
    (uncorrelated bands) holds empirically although its sufficient condition (`Var N = E N`) does not. Λ̂ per
    band 1.0e4 / 634 / 0.1: heterogeneity in the two lower bands only. Held out: band split (each band's pure
    premium on its own, linear) MSE −0.04 ± 0.03, MAE −2.15 ± 0.77 against unsplit, the same as the layer split
    (−2.30 ± 0.79); band f×s (frequency × mean size per band, rescaled, factor in the out file) MAE −1.18 ± 1.28,
    no gain. So the band coordinates of Finding 53 are as good as the layers here, and the extra frequency ×
    severity split adds nothing beyond a level correction. Target: the condition actually needed is
    uncorrelated band noise; *done* as Finding 54 (`covariance_csum_streams`): with a stream per band it is
    exactly uncorrelated band counts, which the 0.019 / −0.004 / −0.005 above confirm.
  *General:* none: one data set; the guarantees it tests are Finding 52 (known moments) and Finding 54.

- S94. *[exact + numerical]* **How much a fitted Bühlmann–Straub lowers τ² in the app's worlds** (Finding 49, PLAN
    Pending). τ̂² of eq. (13) is quadratic in the data, so its mean is exact: `E τ̂² = (Σⱼ wⱼKⱼⱼ − Σᵢⱼ wᵢwⱼKᵢⱼ/w −
    (J − 1)/J·Σⱼ σⱼ²)/D` (`Engine.bsTauBias`), split into −c̄ (noise covariance of the means,
    `Model.tauHatBS_unbiased_corr`), the same channel for shared group levels, and the σⱼ-spread term
    (`tauHatBS_unbiased_general`). Monte Carlo means of the engine's τ̂² agree (2000 draws per world, within 2 SE;
    a Node test pins one world with all three channels). **Sizes** (E τ̂² in % of τ²): ρ = 0.3: 87; ρ = 0.6: 74;
    ρ = 0.6, T = 5: 48; J = 20: 77; ordered regions: 86; σⱼ spread 1: 54 (of which 6 from the spread); groups
    φ = 0.5: 54 (20 from the groups); 4400 vehicle-years: 99; τ = 0.05: −1 (c̄ ≈ τ², τ̂² ≤ 0 in 55% of draws).
    Without correlation the σⱼ spread alone gives 94. **Cost** (MSE in % of the floor, BS fitted / BS given the true
    τ² with its own σ̂²): ρ = 0: 110 / 100; ρ = 0.6: 130 / 116; T = 5: 142 / 125; J = 20: 144 / 127; τ = 0.05: 155 /
    142. Knowing τ² saves 10–17 points; about 10 of them are the price of estimating τ² at all (ρ = 0), the rest (up to 7)
    is the bias plus the extra noise of correlated data (not separated here). Smaller than ignoring the correlation
    itself, the gap to the floor that remains.
    **App:** the τ̂² step's note and a line "BS also lowers τ²" with this world's exact numbers in the card "Is
    correlation worth modelling?".
  *General:* partly: `E τ̂² = τ²` minus the average noise covariance is proved for equal noise variances (`Model.tauHatBS_unbiased_corr`, Finding 49); the cost in points is numerical.
- S95. *[numerical]* **Clip or keep ẑ, chosen on held-out years** (PLAN Pending; Finding 36, S83; owner 2026-11-28).
    `runs/clip-heldout.js`: corrBS with ẑⱼ kept (the app), clipped to [0, 1] (b, μ̂ unchanged), and chosen per data set by
    the lower leave-one-year-out score (`Engine.loyoLoss`; `CrossFit.integral_heldOutScore`), 300 paired draws. Worlds:
    the only ones where the app's model puts z* well above 1 (J = 2–4, equal volumes, τ ∈ {0.05, 0.1}, ρ 0.6–0.95, σⱼ
    spread 1–2, T 5 / 10: z* up to 3.72; with J = 8 the largest z* in a broad scan is 1.03) and 8 app worlds. **Result.**
    Clipping and the held-out choice change nothing: clip − keep ≤ 0.12 points of the floor (worse beyond 2 SE in 5 of
    80 worlds), choose − keep ≤ 0.04, regret of the choice ≤ 0.04. Even the floor (true K) loses only up to 4.8 points
    by clipping (z* = 3.72 for the quiet region, J = 2, ρ = 0.95, τ = 0.05, T = 5): g(z* − 1)² is small because g, the
    variance of the quiet region's contrast with the collective, is. **Why ẑ never follows z*.** corrBS's ẑ leaves [0, 1]
    in no draw at all in about two thirds of the 30 worlds with z* > 1.05 (at most 22% of draws, and by little): with two regions its credibility-weighted
    variances are fully pooled (σ̃₁ = σ̃₂ against true 3.0 and 4.8) and ρ̂ is shrunk (0.62 against 0.95), so its K̂ never
    shows σ₁ < σ₂ρ (Finding 3's condition for z* > 1); with own-data variances (`vcW: 'own'`) ẑ₁ > 1 in 27% of draws.
    **Consequence.** No held-out "clip or keep" step: the app keeps ẑ and its "z > 1" warning. The large clip cost of
    Finding 36 (+30%) needs a fit that can see a quiet region's variance, which corrBS's pooling deliberately gives up.
    *Side note (logged, not chased):* with σⱼ² spread ×1/16–16, τ = 0.05 and T = 5, every fit, the pool included, is at
    5–13× the floor (J = 4, ρ = 0.6: corrBS 1032, BS 1279, pool 1027, BLUP 1016; J = 8, ρ = 0: 752 / 982 / 482 / 751):
    the floor knows σⱼ and leans on the quiet regions' means; no fit can estimate that from five years. A corner of the
    parameter space (tiny τ against a 16-fold variance spread).
  *General:* partly: res:clipZ for a held-out ẑ (clip when every z* is in [0, 1]); that the choice makes no difference is a ranking in the 80 worlds visited (rerun 2026-12-23 on today's engine: the same).
- S96. *[numerical]* **Grouping cohorts by a cut chosen on held-out years** (PLAN G5a; S61; `CrossFit.integral_heldOutScore`).
    `runs/group-crossfit.js`, 400 paired draws per world, against one group (BS), own group means and one common τ̂²
    (`group_optimal_contiguous`). Worlds: S61's (app / thesis regime, J 8 / 20, T 3 / 5 / 10, a level trend in volume
    β ∈ {0, 1, 2}·τ) and two-cluster worlds (random halves at ±κτ, κ ∈ {1, 2, 3}): 72. **G-CV** (one group or each cut
    of the sorted estimates, the lowest leave-one-year-out score, refit on all years): worse than one group in 56, better
    in 7 (only clusters, κ ≥ 2–3); without structure +10 to +64%, and it splits in 59–100% of draws. The score is
    unbiased for every candidate, but the minimum over J − 2 noisy scores is not (`integral_min_score_le`): with
    one-year noise in each score, a split nearly always wins somewhere. **G-CVp** (one group against the whole
    procedure "two groups, SURE cut", re-run inside each fold: two candidates, the selection inside the procedure is
    scored too): mean +9.2% without structure (range +2.8 to +20.0), +5.6% under a trend, +1.4% in clusters (−11.7 to
    +15.8), splitting in 12–69% of draws. S61's SURE cut: +44 / +30 / +12. **Reference:** the SURE cut of the *true*
    level order is −1.0 / +2.8 / −7.0: even a perfect sort gains little unless the cohorts really form separated
    groups. **Consequence.** No app step "group the cohorts" (G5b): the gain is confined to two clusters ≥ 3τ apart,
    where the cohort means are visibly bimodal and a label usually exists; groups come from known labels (the app's
    "BLUP groups"). The 2-D spatial version (literature §10n) is parked with it.
  *General:* partly: res:heldout and res:pool_intervals; that held-out cuts lose to one group is open.

- S97. *[numerical]* **Credibility against a GLM with covariates on real property data** (PLAN "The variance blend's
    root issue" (c); owner, 2026-11-30: does it beat the standard approach?). `runs/lgpif-glm.js`, reusing the data,
    layers and moment code of `lgpif-layers.js` (S93). **Standard approach:** Tweedie GLM, log link, pure premium per
    $M of coverage with coverage as prior weight (= offset log coverage), refitted in every fold; covariates entity type,
    log coverage (not in the plan's list, added since Frees and Shi & Zhao use it: elasticity −0.28, pure premium falls
    with size), log deductible, Fire5, alarm credit, no-claim credit; Tweedie power by profile likelihood per fold
    (p̂ = 1.70–1.74; a fitting device only, the credibility step is distribution-free). **Credibility on top**
    (Ohlsson 2008): relativity loss / (w·μ̂), volume w·μ̂ (expected loss), S93's moments and blends; the collective
    relativity also rebalances the GLM ("GLM rebalanced", the base below). Scored leave one year out (5,591
    entity-years, coverage-weighted); the 2011 hold-out used by Shi & Zhao is not in the textbook repo (searched
    2026-11-30: `Data/` has only the in-sample and claim files). Literature §10ag.
    **The GLM is weak out of sample.** Held out it is no better than the pool: MSE 100.1, Poisson deviance 101.9,
    MAE 100.0 (pool = 100); Gini (within year, coverage as base) 11.3 ± 4.2. Its top quintile by prediction is
    over-priced 2.8× held out (0.91 in sample): the covariate relativities are too spread for new years (heavy-tailed
    claims drive the coefficients). The quasi-Poisson GLM (p = 1, balance property) is no better (deviance 102.5,
    Gini 7.6). Against the fund's own premium (rescaled to the training losses) the GLM ranks better (Gini 28.8 ± 9.1
    with the fund's rates as base, as in Frees et al.); the fund premium is the worst predictor here (deviance 109.8).
    **Credibility on the GLM's relativities.** Λ̂ again only in layer 1: z at the 90% entity (by expected loss)
    0.40 in layer 1, ≈ 0 above, 0.004 unsplit. Paired against the rebalanced GLM (% of pool, entity-clustered SE):
    split: deviance −1.39 ± 0.65, MAE −2.45 ± 0.65, Gini +4.6 ± 2.6; unsplit −0.55 ± 0.51, −0.59 ± 0.44, +2.4 ± 1.6;
    matrix in between (−0.81, −1.71, +3.1); claims-based Ŝ: split −2.07 ± 1.33, −3.76 ± 1.08, +7.5 ± 4.6; size bands
    as layers. MSE separates nothing (|Δ| ≤ 0.12). Without the no-claim credit (itself an experience variable) the
    GLM is worse and the credibility step gains more, ending at the same place (split: deviance 100.7 vs 100.6).
    **Without covariates.** S93's BS split: deviance 98.2 (−3.75 ± 1.95 against the GLM), Gini 23.3 ± 7.9
    (+12.0 ± 7.8), and 24.9 ± 4.4 as challenger with the GLM as base: here the entities' own experience ranks and
    prices better than the covariates, and adding the GLM does not help.
    **Scores.** MAE is not consistent for the mean on zero-heavy data (its minimizer is the median, here 0): pool × c
    has MAE 100 / 89.1 / 79.9 / 72.1 at c = 1 / 0.75 / 0.5 / 0, while the Poisson deviance (consistent, Gneiting
    2011) rises to 108 at c = 0.5. Blends with pred/act 0.98 gain on MAE partly by under-pricing; S93's ranking
    (split over unsplit) survives on deviance, smaller (98.2 vs 99.0 without the GLM). Gini is rank-only and needs
    auto-calibration to be consistent (Wüthrich 2023); held out no method is auto-calibrated (quintile pred/act
    0.5–2.8), so Gini differences are read with the quintile table. **Consequence.** Credibility beats the standard
    GLM on LGPIF, but mainly because the unregularized GLM over-fits new years; among the blends, per-layer (split)
    credibility is best on every score but MSE, and only split's gains on MAE and deviance exceed 2 SE. One
    portfolio of 1,227 entities. Targets: (1) the fair standard is a regularized GLM (covariate effects shrunk:
    GLMM / credibility for the coefficients, Ohlsson 2008; or the GLM's relativities blended toward 1, which is a
    credibility question in the `K` framework); (2) deviance rather than MAE in later real-data studies.
  *General:* none: one data set.

- S98. *[numerical]* **A fair standard approach: the GLM shrunk** (PLAN root issue (c), after S97; owner, 2026-11-30).
    `runs/lgpif-glm-shrink.js`, reusing S97's GLM, relativity blends and scores. S97's Tweedie GLM over-spread its
    relativities for new years; here its covariate part (centred) is multiplied by a factor fitted from data, the
    intercept reset for balance, then credibility on top as in S97. Factors (literature §10ah): **γ sandwich** =
    (χ² − k)/χ², χ² = β̂ᵀV̂⁻¹β̂ with the entity-clustered sandwich V̂ (Copas 1983, van Houwelingen & le Cessie 1990;
    the 1 − 1/F̄ form of a Bühlmann factor); **γ model**, the same with φ̂_Pearson·A⁻¹; **γ CV**, minimizing the Poisson
    deviance in an inner leave-one-year-out; **z per coef**, (β̂_k² − V̂_kk)⁺/β̂_k² per coefficient. All years: χ²
    sandwich 84.0 on 12 df (γ 0.86), model 22.8 (γ 0.47), CV γ 0.35; per fold CV γ 0.10–0.40. The sandwich SEs are
    *smaller* than the model ones for 9 of 12 coefficients (Pearson φ̂ is blown up by the large claims), so the
    sandwich γ shrinks least, yet held out it is the one that shrinks too little: the sandwich measures noise within
    the training years, not the instability for a new year. **Held out** (pool = 100, Δ to S97's unshrunk GLM,
    entity-clustered SE): Poisson deviance γ sandwich 101.1 (−0.85 ± 0.24), γ model 100.7, γ CV 99.8 (−2.19 ± 1.35,
    the only GLM better than the pool); with split credibility on top 99.7 / 99.3 / **98.4** (−3.53 ± 1.66), as good
    as experience credibility without covariates (BS split 98.2); Gini 16.5 / 17.4 / 18.9 against 23.3 for BS split
    (all ± 5–8); top-quintile pred/act falls from 2.82 (unshrunk) to 1.84 (CV), 1.32 with split on top. Per-coefficient
    z is worse than no shrinking (103.3): shrinking dummies separately toward the average distorts the tariff. MSE
    separates nothing (99.9–100.1). **Item 5, shared year shocks.** Covariance of the GLM residual relativities of
    distinct entities in the same group and year, minus the same in different years (cancels a group's permanent
    misfit), jackknife over years; county from the claim file (759 entities with a claim, so selected). Total losses:
    portfolio c = 0.11 ± 0.13, entity type 0.21 ± 0.29, county 5.0 ± 4.6 against a noise variance 36.5 at the 90%
    entity (ρ 0.003 / 0.006 / 0.14); losses capped at 25k per claim: ρ 0.004 / 0.007 / 0.010, all within 1.3 SE of 0.
    No detectable cross-entity correlation, so the correlated blend has nothing to use here: item 5 parked.
    **Consequence.** On LGPIF the covariates carry little that a new year confirms: the best GLM keeps a third of its
    fitted spread, and then GLM + split credibility only ties experience credibility alone on deviance and ranks
    worse. For practice: shrink the tariff's relativities by a held-out γ before experience rating, and price per
    layer. General target: γ CV and the credibility z are both "trust in a fitted spread"; S98 does not show which
    order of shrinking (tariff first, experience second) is optimal, a question for the `K` framework (a two-level
    blend: covariate effects as one random level, the entity as the next).
  *General:* none: one data set; why the tariff is shrunk first is Finding 55.
  *Nesting (third review, 2026-12-01):* γ CV first held the Tweedie power at the outer fit's p̂; it now refits the GLM
    with its own p̂ in each inner fold. The output (S98 and S99) is unchanged to the digit: every inner fold picks the
    same p̂ = 1.74.

- S99. *[exact + numerical]* **Year-to-year spread of the tariff, and the two-level blend** (PLAN root issue (c) step 6;
    owner, 2026-11-30). **Exact** (`runs/two-level-exact.js`, Finding 55): in 200 random worlds the joint BLUP of
    entity mean = tariff + entity level equals ridge GLS in credibility weights followed by Bühlmann's `z_j` (max
    difference 3e−15); under Zellner's prior the ridge is γ·GLS; `E χ² = k(1 + g)` (Copas' γ is the moment
    estimator); a tariff fitted in volume weights costs 0.6% (median) to 4.8% (max) of MSE. **LGPIF**
    (`runs/lgpif-glm-years.js`): per-year Tweedie fits (11 covariates; the no-claim credit is 0 for everyone in
    2006–2007, so it is left out of the per-year fits) with per-year sandwich SEs. The entity-type slopes jump
    together (≈ 3 in 2006 and 2008, ≈ 0 in 2010): the base type Misc's pure premium is 44 / 151 / 14 / 126 / 687 per
    $M. Heterogeneity `Q` 136.7 on 44 df (types 71.9 on 20, the rest 33.2 on 24, p ≈ 0.1): the effects that a new
    year sees are not the pooled ones, which is why S98's sandwich γ (0.86) shrank far too little. Year-aware factor
    `γ_Q = (1 − Q/((T − 1)χ²))⁺`: 0.55 on all years, 0.36–0.75 per fold (CV 0.10–0.40); per block types 0.00, rest
    0.37. A cross-year moment estimator (mean of `δ̂_tᵀMδ̂_s`, t ≠ s) gave γ > 1 with five years (the shared jumps of
    2006 and 2008 look like signal), so it is not used. **Held out** (pool = 100, Δ to the unshrunk GLM): γ_Q
    deviance 100.2 (−1.71 ± 0.72), × split 98.9 (−3.05 ± 1.17), Gini 18.7 ± 6.4; γ CV 99.8 / 98.4; per-block γ_Q
    100.9 alone (Gini 1.2: with the types switched off, the rest ranks little) and 99.0 × split. **Consequence.**
    A closed-form γ from per-year refits gets most of the way from Copas' sandwich γ to cross-validation, without
    refitting on held-out years; the remaining gap to CV is within 1 SE. Caveat: Q over a block of type dummies
    depends on which type is the base (the intercept is outside the block); a sum-to-zero coding would remove that.
    For practice: before experience rating on top of a tariff, refit the tariff per year; if `Q` is well above
    `(T − 1)k`, shrink its relativities by `γ_Q`. *Correction 2026-12-29:* `γ_Q` counts the entities' own levels, which do not change between
    years, as signal and is somewhat too large (Finding 55 (D)); the numbers here are as run, and with this fund's small levels should move little (not recomputed). *Recomputed (S269):* the factors do not move.
  *General:* partly: Finding 55 (the order, Copas' factor as a moment estimator, the year-aware factor; proved in `TariffBlend.lean`, handbook `res:tariffThenExperience`); the sizes are one data set.

- S100. *[theory + numerical]* **The Fay–Herriot moment τ̂² in corrBS** (PLAN Pending "Gain against price", the last
    open part; literature §10o, Datta–Lahiri 2000). Candidate: τ̂² solving `rᵀ(Σ̂ + τ²I)⁻¹r = J − 1`, `r` the GLS
    residuals of the region means, on corrBS's common-ρ table Σ̂ (`Engine.fhTau`, `fitVC(data, { tau: 'fh' })`, Node
    test). With the true Σ its expectation is exact for any distribution; it weights regions by precision, where
    eq. (39) weights by exposure. 48 worlds (`runs/fh-tau.js`, 2000 draws, app / thesis regime, ρ 0–0.6, σⱼ spread
    0 or 2, volume spread 1 or 2, T = 5, 10), no balancing, paired against eq. (39). **Thesis regime** (z ≈ 0.2–1):
    FH better in 19 of 24 worlds (BLUP −1.0 to −5.5 points of the floor), worse in 2 (σⱼ spread with volume spread
    2, T = 5: +2.1 and +2.4). **App regime**
    (z down to 0.03): better with a σⱼ spread at volume spread 1 (−7.5 to −16, where eq. (39)'s τ̂² is 1.5–2.1× too
    high), worse with equal σⱼ or a wide volume spread (+0.8 to +8.2), where FH's τ̂² runs 1.2–1.6× too high. The
    mechanism: FH plugs the estimated vⱼ into the weights 1/(τ² + v̂ⱼ); for a small region v̂ⱼ is noisy and
    `E 1/(τ² + v̂ⱼ) > 1/(τ² + vⱼ)` (Jensen), so the equation's left side is too large at the true τ² and the root
    too high; it bites when small regions carry much of the precision sum. Over all 48: BLUP mean −1.7, range −16.2
    to +8.2. **Consequence.** No uniform winner: eq. (39) stays the default (no fit gets hand-picked worlds), FH stays
    an engine option for studies.
    **Corrected 2026-12-23** (rerun on today's engine, same worlds and draws; the script's label "eq. (39)" then means the default of the day):
    against today's MINQUE τ̂² (S167) FH is worse in 32 of 48 worlds and better in 10 (BLUP: mean +3.3, −1.0 to +13.6); thesis regime better by at
    most 1.0 and worse by up to 7.8, app regime never better. So the advice in the next sentence no longer holds: keep the default in both regimes. For practice: with few, large cohorts (z ≥ 0.6, the thesis regime), the
    precision-weighted τ̂² is the better choice; with many small cohorts keep the exposure-weighted one.
  *General:* proved for unbiased variances from other data or normal noise: FH's τ̂² is on average at least the one on the true variances, truncation included (Finding 145, Lean). For skewed claims with variances from the same cells the sign can reverse at small τ² (simulated there). The ranking of FH and MINQUE is this study's; what holds for all portfolios is a ceiling: FH's total error stays below four times own experience's, one-step MINQUE's has none (Finding 164, Lean; one common σ̂² that is not too large on average, no fitted correlations). *2026-12-24:* with own noise variances, as in this study's σⱼ-spread worlds, that ceiling is broken for the total (Finding 170: 6.8 times at 10 cohorts, computed); per cohort, in the fit's own units, it stands.
- S101. *[numerical]* **At ρ = 0 corrBS no longer loses to Bühlmann–Straub; S50's gap was the old Wⱼ.** (Lean
    target follow-up of Finding 57: which part of corrBS costs at ρ = 0?) J = 8, ρ = 0, equal σⱼ, app and thesis
    volume, equal or spread volumes, T = 5, 10, 4000 draws; corrBS split into variances pooled or σ̃ⱼ², ρ̂ fitted
    (clipped at 0) or forced to 0 (`perturb.q`). Against BS, in points of the floor: pooled with ρ̂ −0.4 to +0.4
    (the ρ̂ alone; Finding 57 says one part in JT − 1 to first order); σ̃ⱼ² with the current Wⱼ (S89) −0.7 to −1.7,
    ρ̂ or not; σ̃ⱼ² with the old own-data Wⱼ +11.3 ± 1.3 (app, equal volumes, T = 5), +8.2 with spread volumes,
    +1 to +2 at T = 10, −0.5 to −2 at thesis volume, and forcing ρ̂ = 0 there changes it by ≤ 1.3. So S50's (corrected 2026-12-23: S6 was listed here too, but its fit is the full one without Wⱼ, and its gap is still there)
    "BS is better at ρ = 0" was the variance blend of the time: today corrBS is safe without correlation.
    **Updated 2026-12-23** (rerun on today's engine): corrBS better than BS by 0.8 to 2.8 points in all 8 worlds; with ρ̂ forced to 0 within 0.6 of that. The conclusion holds.
  *General:* partly: Finding 57 prices ρ̂ to first order (equal volumes, pooled variance); why σ̃ⱼ² beats the pooled σ̂² at equal σⱼ is open (second order). When the average of the two fits beats both: Finding 147.
- S102. *[derived + numerical]* **The price of a zero correlation with unequal volumes is no longer 1/(JT − 1) of
    Bühlmann–Straub's.** (Owner, 2026-11-30: does Finding 57 survive a volume spread?) Normal cells, ρ = 0, one
    pooled variance, volumes of a common shape over the years. Derived: Var ρ̂ = 2/(J(J − 1)(T − 1)) whatever the
    volumes (the √(wᵢwⱼ) weights cancel), so only the rates' sensitivity d rateⱼ/dρ changes; first-order prices
    computed exactly (`zero-corr-unequal.py`, part 1 reproduces CorrPrice's 1/(JT − 1) at equal volumes). Worst
    multiple of BS/(JT − 1) over "k cohorts R times the rest", J ≤ 20, τ² from 10⁻⁴ to 10: ≈ 3.3 at R ≤ 10, 9 at
    R ≤ 100, 15 at R ≤ 1000 (T = 5 to 10; T = 2: 3.5, 12, 23), up to 94 at R = 10⁶ where both prices are below
    0.3 points. As a share of BS's price: ≤ 0.2 up to R = 1000; first order puts ρ̂ above BS only at T = 2 and
    R ≈ 10⁵ (1.08 against 0.63 points), Monte Carlo does not (1.29 ± 0.15 against 2.36). Monte Carlo (unclipped ρ̂,
    τ̂² truncated at 0, 40 000 draws) at J = 20, T = 5, three cohorts ×100, τ² = 0.001 (z 0.07 small, 0.87 big):
    ρ̂ costs 1.61 ± 0.13 points against BS's 18.3, 9× the balanced share. Why: a big–small covariance
    ρ√(v_big v_small) is far above v_big (Finding 56's mechanism), so ρ̂ moves the big cohorts' z, whose floor is
    small and whose exposure weight is large; BS's τ̂² barely moves a z near 1. The app's fit (ρ̂ clipped at 0) costs
    0.0 ± 0.1 in those worlds (`zero-corr-unequal.js`): the clip removes it.
  *General:* refuted in general: Finding 57's 1/(JT − 1) holds for equal volumes only (Finding 58); a closed form of the unequal-volume price is open. The evidence against it is an exact computation (Finding 58), not a Lean proof.
- S103. *[derived + numerical]* **Held-out years rarely choose between two credibility fits.** (App restructure,
    2026-11-30: the Decide tool `app/holdout.js` compares two fits on held-out years; how often does it decide?)
    Rolling origin, one year ahead, burn-in 3 years (2 for Layers), paired test (DM–HLN at horizon 1), 400 draws
    per case, the app's worlds. The test picks the truly better fit in: Regions BLUP vs BS 1% (BLUP 1.6% better),
    ρ = 0.5 3% (19.8% better), BLUP vs own means 10% (48% better), T = 20 15% (42%), thesis volume 4% (14%); Table
    crossed vs thesis 4% (15%); Layers split vs unsplit 10% (18%, 3 held-out years); Trend lines joint vs shocks
    ignored at T = 10, ρ = 0.5 6% (23%). Wrong calls ≤ 1%. Per-year effect size 0.06–0.46; 80% power would need
    ≈ 37 (Layers) to 2300 (BLUP vs BS) held-out years. The bound of Finding 60, √(M̄/(cσ²/W)), holds at every origin
    (measured δ at most 0.43 of it) but is loose: it allows 1–11 years. For practice: the history does not choose
    the fit; the recommended fit is the default, and the Decide tool says so.
  *General:* partly: Finding 60 bounds one year's effect size for every distribution (proved:
    `CrossFit.abs_integral_heldOutDiff_le`); the measured sizes are a ranking in the worlds visited. What the choice can cost: Finding 153.

- S104. *[numerical]* **The price of fitted layer moments on real data** (Finding 61; 2026-11-30; *corrected
    2026-11-30 (S105)*: the first run's random-number generator overflowed double precision, so its bootstrap
    was poorly mixed and its standard errors far too small; numbers below are the rerun, 2000 refits). Wisconsin
    LGPIF (S93's data and moment code). "Truth" = the full-data fit (years-based Ŝ, B&G's Λ̂ projected to PSD;
    the projection leaves Λ̂ of rank 1, so its correlations are ±1 while its upper-layer entries are tiny).
    Entity bootstrap (1,227 entities resampled with their five years) as the sampling law of (Λ̂, Ŝ). Per entity,
    the exact extra MSE of a fitted `Z` for the total over the truth's `Zⱼ*` (`Layers.excess_eq`),
    coverage-weighted, in % of the truth's floor. **Layers:** with known moments split loses 11.8 (the layers'
    noise is correlated, 0.46 / 0.14 / 0.50) and unsplit 160; fitted: matrix 49 ± 12, split 44 ± 6, unsplit
    234 ± 9. Paired matrix − split: mean +5.4 ± 6.1 (a tie), but median −10.6 (quartiles −11.7 / −7.2) and the
    matrix blend better in 92% of refits: it usually removes split's bias for less, and a heavy tail of refits
    where its fitted cross-layer entries go wrong eats the gain in the mean. **Size bands** (noise uncorrelated,
    0.02 / 0.01 / −0.01, but levels correlated 0.93–0.99, so the truth is not diagonal either): split's bias 6.4;
    matrix − split mean +4.0 ± 2.6, median −3.7, matrix better in 86%. **Finding 61's terms**, first order at
    the truth's diagonal: fitted zeros 10.2 (layers) / 6.2 (bands), cross term +6.2 / +4.9: positive, 0.6–0.8
    times the fitted-zeros term, so the diagonal and off-diagonal errors raise the matrix blend's price rather
    than lower it. S93's held-out MSE could not separate the blends (Finding 60). **For practice:** with
    correlated layer noise the matrix blend is the usual winner but carries a tail risk on 1,227 entities with
    heavy-tailed top layers; split is the safe choice when the top layers carry little signal. Never unsplit.
  *General:* partly: Finding 62 (split biased for layer slices), Finding 63 (price and break-even rule).

### When the fitted matrix blend beats split for layer slices (2026-11-30, `studies/runs/layer-breakeven.js`)
- S105. *[numerical]* **For layer slices the fitted matrix blend beats split once there are about 15–25 cohorts
    (five years), and the first-order rule `J* = 1 + (P + 1)q/β` is a conservative threshold** (Finding 63).
    World: per cohort a frequency level (Gamma, CV 0.3) shared by the layers and a severity level per layer (CV
    0.15); per cell a Poisson count (0.1 claims per policy, `v` = 200 or 2000 policies per year), lognormal sizes
    (mean 10k, σ = 1.5) cut into layer slices 0–25k, 25k–100k, 100k+ (cell noise correlations 0.52 / 0.13 / 0.35,
    Finding 53); `T = 5`, `J` = 5–80, 2000 draws. Fits: `Ŝ` pooled within, `Λ̂ = B − Ŝ/T` projected to PSD; exact
    extra MSE for the total over the true `Z*`, % of the floor. Split's bias with known moments 23 (`v` = 200) and
    30 (`v` = 2000). Fitted, matrix against split: `v` = 200: 89 vs 57 at `J` = 10, 47 vs 42 at 20, 24 vs 34 at 40,
    14 vs 30 at 80; `v` = 2000: 62 vs 48 at 10, 28 vs 39 at 20, 15 vs 35 at 40, 8 vs 33 at 80. The first-order
    price of `integral_plugInPrice_closed` (normal-theory part) is 93 / 45 / 22 at `v` = 200 and 35 / 17 / 8 at
    `v` = 2000 for `J` = 20 / 40 / 80: close to the Monte Carlo at the larger volume, about twice it at the smaller,
    where the PSD projection removes much of the unprojected Λ̂'s error (unprojected: median 100 / 41 / 20 there).
    Split pays more than its bias (it fits its own diagonals too), so the rule
    `J* = 1 + (P + 1)q/β` (63 and 20 here) is conservative: the matrix blend wins from it on, and in practice
    earlier. The fourth-cumulant terms (lognormal claims) did not visibly raise the price at these volumes.
    **Also fixed here:** `layer-breakeven.js` first used the linear congruential generator of `group-fit.js` and
    `lgpif-layer-price.js`, whose product overflows double precision in JavaScript; its draws were badly
    dependent (a gamma's variance came out seven times too small). All three now use mulberry32; S69 and S104
    are rerun (S69 unchanged in substance; S104 corrected).
  *General:* partly: the price formula and the rule are Finding 63; the crossing at 15–25 cohorts is this world's.

- S106. *[numerical]* **Crop insurance: correlated noise between counties that a year effect does not remove,
    and no existing fit that gains from it** (owner, 2026-12-01: does public crop data show the thesis's
    cross-cohort case?). Data: USDA RMA Summary of Business, state/county/crop files 2001–2024, corn, summed over
    plans and coverage levels (`runs/rma-prep.js`; sources, fields and centroids there; raw files gitignored in
    `data/rma/`). Ratio = loss cost, 100 · indemnity / liability; volume = liability ($M). 977 counties with
    ≥ $1M liability in every year (94% of corn liability), 36 states; national loss cost 2.0 (2016) to 22.4 (2012).
    **Part 1** (`runs/rma-corn.js`): the thesis's pair estimator `ρ̂ᵢⱼ` (as `Unequal.qHat_unbiasedMean`), averaged over
    pairs by distance between county centroids, against a baseline with each county's years permuted (keeps the
    mechanical effect of removing a year index), SE with years as replicates. No year effect: 0.83 (< 50 km),
    0.34 (300–500), 0.01 (> 1200), the 2012 drought 40% of the near bin. National index divided out: 0.73, 0.55
    (50–100), 0.29 (150–200), 0.06 (300–500), −0.02 to −0.06 beyond. **Per-state index divided out: 0.48 ± 0.04
    (< 50 km), 0.23 ± 0.02 (50–100), 0.09 ± 0.01 (100–150), 0.01 (150–200), ≈ 0 beyond**; no single year dominates
    (largest 0.04 of 0.48). The decay is by distance, not by state: at 50–100 km, same-state 0.24 and across a
    state border 0.21. Within a state the mean over all pairs is −0.000 (baseline −0.008): far pairs in the same
    state are negative (−0.13 to −0.26), because a year index estimated from the same counties forces the mean
    residual covariance to about `−1/(J − 1)` of the variance whatever the structure (with equal volumes,
    additive index: `1ᵀ(PΣP)1 = 0`, `P = I − 11ᵀ/J`, exact). So a pooled ρ̂ near 0 after removing a year effect
    does not show the absence of local correlation: S85's and S86's "ρ̂ ≈ 0 detrended" (S86: −0.01, J = 121) is
    this forced value. Additive year effects give the same picture (0.56 / 0.29 / 0.10). Levels (24-year loss
    cost minus the state's) also correlate by distance: 0.42 (< 50 km), 0.28, 0.14, 0.02 (150–200); this is what
    RMA's spatial smoothing targets (literature §10ai).
    **Part 2** (`runs/rma-corn-loyo.js`): existing fits per state (12 states with ≥ 30 counties), liability-
    weighted error of the held-out year's loss cost, pool = 100, paired SE against BS with years as replicates.
    Leave one year out, data with the state index divided out (fit years only), relativities: squared error BS
    96.9, corrBS 95.3 (±1.2), its BLUP 95.4, full damped Σ̂ 95.0 (±1.2), corrBS with ρ = 0 95.3; deviance BS
    93.4, all others 93.6–93.9 (±0.3). The common ρ̂ is 0.00 ± 0.03 in every state, so corrBS is its ρ = 0
    version: its gain over BS is per-county variances (as S86). Fit on the 5 years before each held-out year
    (2006–2024): BS ≈ pool (99–106); correlated fits within ±2 of BS, the full Σ̂ worse on deviance (107.7).
    On raw data (the year effect read as a common correlation, ρ̂ 0.23–0.78 with 23 years) corrBS and its BLUP
    break down with 5–10 years (deviance 278 / 814 with 5): a year effect is not a common correlation to fit
    by one ρ when T is short. **Consequence.** The thesis's cross-cohort case exists in real data (weather is a
    local shock, ~100 km), but none of the fits we have uses it: the common ρ is the wrong shape (after the year
    index it is 0 by construction), and the unstructured Σ̂ (J = 30–99 counties, T ≤ 23) is too noisy. What
    would: a structured shock covariance, `C` in `Shock.lean` (Finding 23) as a function of distance (as Poon &
    Lu 2015 do for the thesis's `Σ`, by distance classes), and correlated levels for RMA's smoothing. Whether that
    gains over BS is the open question: with z = 0.3–0.95 at 23 years, the noise covariance moves the blend little.
    **Updated 2026-12-23** (rerun on today's engine): with the state index removed nothing changes beyond the error. On raw data the breakdown is worse: see S144.
  *General:* partly: (a) the forced `−1/(J − 1)` after removing a year effect from the same cohorts is proved, Finding 64
  (`YearEffect.lean`; weighted version for the pair estimator with volumes `w_jt = v_j u_t`); (b) the gain of a
  distance-structured `C` over BS is S107 (none held out; at `K̂` the price of ignoring it is ≤ 0.5 % of the held-out error).

- S107. *[numerical]* **A distance-structured noise correlation on the crop data: real, fitted, and worth nothing
    held out** (S106's open (b); `runs/rma-corn-dist.js`, outputs `rma-corn-dist.out.txt` (leave one year out) and
    `rma-corn-dist-w10.out.txt` (10 years before)). Same data and held-out frame as S106 part 2 (12 states with ≥ 30
    counties, liability-weighted, pool = 100, SE against BS with years as replicates). New fits: **dist**, the thesis
    model with per-county `σ̃ⱼ²` (corrBS's) and `ρᵢⱼ = r∞ + r₀·exp(−dᵢⱼ/R)`, fitted by least squares on the pair
    estimates `ρ̂ᵢⱼ` (Poon & Lu 2015 fit an exponential covariogram to binned `ρ̂` by WLS; here per pair, no bins,
    no hand-set parameter: `R` on a 10–2000 km grid), `r∞, r₀ ≥ 0`, `r∞ + r₀ ≤ 1`, so `ρ ⪰ 0` (the exponential is a
    valid correlation on the sphere, Gneiting 2013) and `K̂ ≻ 0` without projection; scored as the blend (eq. (26))
    and the plug-in BLUP. **RMA**: RMA's county rule (literature §10ai), `Z = w/(w + v/a)` with the county's own `v`,
    `a` the variance of the means in its circle (county plus counties bordering or cornering it, any state; median
    6 neighbours), complement the circle's loss cost (no loss cap, liability for acres). **Fitted correlation:**
    raw, `r∞` 0–0.5 (the year effect) plus `r₀` 0.3–1 with `R` 80–400 km; after the per-state index, `r∞ = 0` and
    `r₀ ≈ 1`, `R` 30–120 km (median 49) in every state: S106's binned decay as a function. **Held out, leave one
    year out** (squared error; deviance alike): adj rel BS 96.9, cBS ρ = 0 95.3, dist 95.5 (±1.1), dist BLUP 96.1
    (±2.1), RMA 102.0 (±2.4); raw rel BS 91.8, dist 91.8, RMA 92.9, dist BLUP 99.5 (±5.0). **10 years before:** dist
    within ±2 of BS; RMA 119 (adj rel, ±7) and 105.5 (raw rel); the dist BLUP breaks down on raw data (deviance
    388). **Why nothing gains:** if the fitted `K̂` (dist, all 24 years) were the truth, the best blend's level MSE is
    1.03–1.16 times the BLUP's and BS with the true variances ("ignore") 1.03–1.17 times (adj; raw 1.3–3.0, the year
    effect), but the BLUP's level MSE is only 2.5–3.3 % (adj) of one year's noise variance `σ̃ⱼ²/wⱼ`. A held-out
    year's error is that year's noise plus the level error (the new noise is independent of the fitted years), so
    the best possible gain of modelling the correlation is about 0.17 × 3 % ≈ 0.5 % of the held-out error: below
    the ±1 SE of 23 held-out years (Finding 60). **Consequence for practice:** with long histories (z high), a
    noise correlation between cohorts, even a strong local one, does not move next year's rates enough to show or
    to matter; RMA's local complement does not beat the state complement here either (it borrows from neighbours
    whose noise is correlated with the county's own, which a circle rule does not discount). Where it could matter:
    short histories or small cohorts (level MSE a large share of the noise), and portfolio aggregates over
    neighbours (the correlation adds up in a sum, not in one county's rate).
  *General:* proved, Finding 65 (`CrossFit.heldOut_gain_div_le`): any fit's held-out gain is at most its level-MSE
  gain times the level share; for modelling correlation (Finding 19) at most `δ²` times the share. Thread S106 →
  Finding 64 → S107 → Finding 65.

- S108. *[numerical]* **Thin crop data: Finding 65's gate says nothing to gain from the correlation, and held out
    nothing is gained** (exploration, owner 2026-12-01: S107 on the counties it dropped and on short histories).
    `runs/rma-corn-thin.js` (reuses S107's fits from `rma-corn-dist.js`), output `rma-corn-thin-w5.out.txt`.
    Counties with positive corn liability in every year down to $1000 (`RMA_MIN`): 1,657, of which 680 "small"
    (< $1M in some year, the ones S106/S107 dropped; 4% of the liability in the 20 states with ≥ 30 counties).
    Per state, fit on the 5 years before each held-out year (2006–2024), as S107. **Gate first** (Finding 65 on
    dist's `K̂` as if true, one inverse of `K̂`): level share `M/(M + N)` (median over windows) 0.3–11% for small
    counties and 1–14% for large; the bound on the held-out gain of modelling the correlation, `(M_ign − M)/(M_ign
    + N)`, ≤ 1.7% with the state index divided out and ≤ 5.6% raw (where `r∞` carries the year effect). Small
    counties do not have larger shares than large ones: their `σ̃ⱼ²/wⱼ` grows with their thinness as fast as the
    level error. 136 of 760 state-windows have share ≥ 10% (GA, MS, PA, IN, TN mostly). **Held out** (liability-
    weighted, pool = 100, SE against BS with years as replicates): small counties, year index removed,
    relativities: squared error BS 106.5, corrBS ρ = 0 101.5 (±2.7), dist 101.9 (±3.2), RMA 191 (±26); deviance BS
    93.2, ρ = 0 92.2 (±1.2), dist 93.4 (±1.5), RMA 114.2 (±6.5). Large counties: dist within ±2 of BS. In the
    gated state-windows only: small, adj rel, deviance BS 82.8, ρ = 0 82.1, dist 82.4, RMA 99.7; dist never
    better than ρ = 0 by more than its SE. So the gain over BS on small counties is per-county variances (as S86,
    S106), not the correlation. On raw data dist breaks down on deviance (140, ±13): with 5 years `r∞` absorbs the
    year effect, as corrBS did in S106. **RMA's circle rule** (literature §10ai; no loss cap, liability for acres)
    loses most on small counties: its `a` is a variance of about 6 circle means, so `Z` is noisy, and the
    complement is the neighbours, whose noise is the county's own (S106). **Consequence.** The thread S106 →
    Finding 64 → S107 → Finding 65 → S108 ends here: crop data have the thesis's cross-cohort noise correlation,
    but neither long nor short histories, large nor small counties, leave a level share large enough for it to pay
    on next year's county rates; the gate computed it in advance in every state. Not tried: totals over
    neighbouring counties (reinsurance or fund allocation), where the correlation adds up rather than averages out.
  *General:* proved, Finding 65 (`CrossFit.heldOut_gain_div_le`) is the gate; that its bound is small here is this
  data set's (level share ≤ 14%).


- S109. *[numerical]* **The property fund by coverage: Finding 65's gate leaves nothing for cross-coverage
    correlation on an entity's package** (exploration, owner 2026-12-02: does correlation within an entity, across
    its coverages, pay held out? The matrix blend with real component volumes). `runs/lgpif-coverage.js` (data:
    `runs/lgpif-coverage-data.py`), output `lgpif-coverage.out.txt`. **Data.** S93's files carry building and
    contents (BC) only (`CLAIMLEVEL.csv`: every claim `CoverageGroup = BC`; its peril flags, which Shi & Zhao 2018
    §5 group as water/fire/other, share one volume). The CRAN package `assessor` ships the full fund: 1,234
    entities, 2006–2010, six coverages with amounts ($M) and yearly claims: BC (held by 1,231 entities, $97.3M of
    losses), inland marine IM (1,016, $4.4M), comprehensive new/old vehicles PN/PO (448/515, $2.6M/$2.9M),
    collision new/old CN/CO (423/490, $4.2M/$5.4M). BC is 83% of losses; a coverage not bought is a missing
    component (2,611 entity-years hold BC and IM only). **Model.** Per $M of the coverage's own amount, levels
    `Λ` (6 × 6) and cell noise `Cov = S_kl/√(v_k v_l)`, so an entity's mean has noise `D_j` from its own amounts;
    split = per-coverage `z`, matrix = the BLUP over the coverages it holds (which also prices one it never held).
    **Fitted moments.** Noise correlations across coverages are small: 0.15 (PN–CN, same new vehicles), 0.14
    (IM–CO), ≤ 0.03 between BC and anything. Level variances are mostly negative after subtracting `D_j` (IM, PN,
    CO under a common premium weight; BC, CN, CO under volume weights): an entity's own year-to-year noise does not
    shrink like 1/amount, so the moment estimator cannot see the levels. With pair-specific weights `√(W_jk W_jl)`
    the cross-moments exceed the diagonals (implied correlations 2.3–2.5), and the PSD projection leaves a rank-1
    `Λ̂` with spurious ±1 correlations; a common weight per entity (its pool premium) is the default. **Gate**
    (Finding 65 on `K̂` as truth, 2010's amounts, premium-weighted like a deviance): bound on what the matrix blend
    can gain over split on the package total 0.01% (common weight; bootstrap 95% ≤ 0.08%) or 0.07% (volume weights;
    ≤ 0.21%); level share 3.5% or 0.3%. Per coverage the bound is ≤ 0.5% except PN and PO under the rank-1 `Λ̂`
    (1.4%, 1.2%), the artefact above. Finding 63's break-even `J* = 1 + (P + 1)q/β` on the total is 2,400–12,700
    against 1,115 entities. Below 1 point, so the held-out fits were not run. **Consequence.** On a package dominated
    by one coverage, with cross-coverage noise correlation ≤ 0.15, the matrix blend has nothing to gain over
    per-coverage credibility for the entity's total, whatever the fit; it could matter only for a small coverage
    priced from a large one (PN, PO), and there the levels are not identified on five years. Not covered: the
    noise scaling (a per-coverage variance function would identify the levels, cf. `VarianceFunction`), and a peril
    split of BC (same volume, Shi & Zhao's case).
  *General:* proved, Finding 65 (`CrossFit.heldOut_gain_div_le`) is the gate and Finding 63 the break-even; per-coverage volumes and missing coverages are `Blup`'s general target over the observed cells with per-entity blocks (`CoreVector.moments_bestZ_of_blockDiag`), no new Lean result needed; the small bound is this portfolio's (one coverage carries 83% of losses).

- S110. *[numerical]* **The property fund by coverage: noise per dollar insured shrinks more slowly than
    1/amount, and S109's gate holds for every scaling** (exploration, follow-up to S109 in the same chat, 2026-12-02). Part 1b of
    `runs/lgpif-coverage.js`, output `lgpif-coverage.out.txt`. S109's level variances came out negative; was it the
    Bühlmann–Straub scaling (cell noise ∝ 1/amount)? **Scaling.** Credibility volume `v^α` per coverage (noise per $M
    `∝ v^−α`; distribution-free, it only changes each entity's `D_j`). `α_k` fitted from the slope of the log mean
    within-entity variance on log amount (10 equal-count bins), refitted in each of 200 entity-bootstrap draws:
    BC 0.73 [0.19, 1.04], IM 0.00 [0.00, 0.18], PN 0.33 [0.00, 0.58], PO 0.62 [0.13, 0.98], CN 0.96 [0.33, 1.24],
    CO 0.23 [0.00, 0.50]. Only new-vehicle collision looks like 1/amount; equipment (IM) noise per $M does not shrink
    with the amount at all. **Levels.** Not identified at any scaling: over a common `α ∈ {0, ¼, ½, ¾, 1}` and at the
    fitted `α_k`, the raw `Λ̂_kk/μ_k²` swings from −850 to +60 (BC 20 at the fitted `α`, i.e. a level sd 4.5× the
    mean): a few large claims in small entities drive the moment estimator, not the volume scaling. **Gate**
    (Finding 65, as S109): on the package total the bound on matrix over split is 0.000–0.011% for every common
    `α`, and 0.01% (bootstrap 95% ≤ 0.12%) at the fitted `α_k`, with a level share of 6.5%; per coverage ≤ 0.3%
    (95% ≤ 0.8%). Finding 63's `J*` 11,600 on the total. **Consequence.** S109's verdict does not depend on the noise
    scaling. For practice the scaling itself is the finding: on commercial property the amount insured is a poor
    credibility volume (noise per $M shrinks like `v^−0.7` for buildings, not at all for equipment), so
    Bühlmann–Straub on amounts gives large accounts too much credibility. Whether `v^α` (or capping large claims, the
    other way to tame the tail) pays held out for per-coverage credibility is open; it is per-entity noise variances
    again, the gain S86 and S106 found.
  *General:* proved, Finding 65 is the gate, and per-entity noise (any `D_j`) is Core (`CoreVector` with cohort blocks); the fitted power and the unidentified levels are this portfolio's.

- S111. *[numerical]* **The property fund by coverage, held out: a portfolio cap helps the small covers, a volume
    power does not, and the package total cannot gain** (practice, owner 2026-12-02: does a better credibility volume pay?).
    `runs/lgpif-volume.js` (reuses `lgpif-coverage.js`), output `lgpif-volume.out.txt`. Per-coverage (split)
    Bühlmann–Straub, four volume rules, every value fitted inside each training fold: amounts; `v^α` (α per coverage,
    S110's fit); a cap on each cell's yearly loss with the excess spread per $M (Gisler 1980's portfolio truncation),
    the cap a quantile {50…99, 100}% of positive cell losses chosen by inner leave-one-year-out; cap + `v^α`. Leave one
    year out, Poisson deviance on dollars, pool = 100; entity bootstrap of the whole procedure (200 draws, every fit
    redone). **Gate first** (Finding 65, scalar fits as truth): level share on the package total 0.0% under either
    volume; per coverage ≤ 2.8%. Bühlmann–Gisler's between estimator gives `λ̂ = 0` for BC (83% of losses) in every
    fold, so nothing can move the total. **Held out:** total: amounts 100.0, `v^α` 99.9, cap 100.2, cap + `v^α` 100.2
    (all within ± 0.4 of amounts). Small coverages, cap against amounts (points of pool, bootstrap median, share of
    draws better): IM −1.5 (81%), PN −4.2 (92%), PO −4.2 (86%), CO −1.9 (96%), CN −0.1 (62%); `v^α` against amounts:
    IM −1.2 (56%), PN +5.9 (7%), PO −1.8 (79%), CN/CO 0. The caps chosen are low ($5k–$50k on a cell's year for
    the vehicle and equipment covers). **Consequence.** S110's `α < 1` is real but does not pay: changing the
    volume moves the weights in Bühlmann–Gisler's `λ̂` too, and on these coverages it as often removes the little
    heterogeneity seen (PN: `λ̂` 0 under `v^α`). Capping the tail pays where the tail is the noise: a small cover
    with a few large claims. BC's experience cannot be seen in yearly totals; it pays only with claim sizes (S93's
    low layer, S97). So for practice on multi-cover accounts: per-coverage credibility, a portfolio cap per coverage
    fitted by cross-validation (Gisler), amounts as volume; claim-level layers where claim sizes exist.
  *General:* partly: Finding 65 (the gate) predicted the total's null in advance; the cap's gain is this portfolio's ranking. Gisler's cap is classical (studies/literature.md); a volume power is per-entity noise, Core, with nothing new to prove.

- S112. *[numerical]* **Choosing the large-loss cap by the first-order condition on real claims** (exploration →
    general target, owner 2026-12-02; Finding 66). `runs/lgpif-cap.js` (S93's data and claims), output
    `lgpif-cap.out.txt`. Each claim capped at `c` on a grid 5k…5M, ∞; per cell the capped loss, the total and the
    count above `c` per $M; raw multidimensional Bühlmann–Straub moments (B&G ch. 7, no PSD projection, so the fitted
    curve is a bilinear form whose slope in `c` is Finding 66's identity). Premium `μ_X + z(x̄_L − μ_L)`, `z` Gisler's
    or the split cap's (clipped to [0, 1], `λ_L⁺`). Cut rules on the training years: the rule (argmin of the fitted
    MSE, raw or with `λ_L⁺`), given 25k / 250k (S93's bounds), inner leave-one-year-out (S111's rule, here a claim
    cap), none. Leave one year out, coverage-weighted MSE and Poisson deviance, pool = 100. **Identity:** fitted
    `dMSE_G/dc` against finite differences, e.g. 25k −0.5024/−0.5025, 100k −6.642/−6.643. **Moments:** `λ̂_L`
    positive up to 100k (peak 1.3e4 at 40k), negative above 150k; `λ̂_LE` negative from 10k; `λ̂` of the total
    −1.3e6 (unidentified, as in S93). The raw rule picks 100k…∞ across folds; with `λ_L⁺` it picks 5k (the only
    cuts with `C > 0`). **Held out:** MSE: every rule 99.9–100.0 (none = pool, since `λ̂ < 0`); deviance, split cap:
    CV 97.9, given 25k 98.3, given 250k 98.8, rule 99.4–99.6; Gisler's `z` gains less (99.2–100), pulled down by the
    negative `λ̂_LE`. **Consequence.** The condition is exact but needs `Cov(μⱼ, N̄_c)`, which five years of a heavy
    tail do not identify; the data say only that heterogeneity lives below ~100k (S93's lowest layer). Cap where
    `λ̂_L` is still clearly positive; held-out scores do not choose between reasonable cuts (Finding 60).
  *General:* partly: Finding 66 (the first-order condition and break-even) holds in every world; the cut it picks here is this portfolio's, and its moments are not identified in five years.

- S113. *[numerical]* **Totals over neighbouring counties: the correlation is the main term of their risk, not of
    their rates** (external review, lead 4; the crop entry parked after S108). `runs/rma-corn-totals.js` (S107's
    data, fits and held-out frame: 12 states with ≥ 30 counties, fits on the data with each state's year index
    divided out), outputs `rma-corn-totals.out.txt` (leave one year out) and `rma-corn-totals-w10.out.txt` (10
    years before). Clusters: each county with its same-state neighbours (border or corner; RMA's circle): 789,
    median 6 counties (2–10). Dollar errors `eⱼ = wⱼ(p̂ⱼ − yⱼ)/100` with that year's liability `w`. **Inflation**
    `A = Σ_c(Σ_{j∈c} eⱼ)²/Σ_cΣ_{j∈c} eⱼ²` (1 for uncorrelated errors), jackknife SE over years: raw 4.79 ± 0.30
    (BS), 4.81 (dist BLUP); given the state's year level (predictions rescaled to the state's actual total) 3.11 ±
    0.10 and 3.08; 10-year window 4.85 and 3.00. **Model:** the fitted distance correlation predicts 2.48 for next
    year's noise (cluster `r̄` 0.32, `n_eff` 5.4; `1 + r̄(n_eff − 1)` = 2.39): it understates the realized 3.1.
    **Point prediction:** dist BLUP against BS, squared dollar error, BS = 100: county rates 97.6 ± 2.2, cluster
    totals 96.8 ± 4.0 (state year); raw 100.2 and 100.6; 10-year window 95.6 ± 2.9 and 93.4 ± 4.8.
    **Consequence.** A correlation that Finding 65 shows cannot pay on rates triples the variance of a six-county
    total; independence understates the risk of a treaty or fund over neighbours about threefold, fivefold with
    the state's year effect. Model the correlation for the risk of totals, not for the rates.
  *General:* partly: the identity `Var(Σ) = (1 + r(n_eff − 1)) Σ Var` is proved for any variables (Finding 67); the 3× is
    this portfolio's number.

- S114. *[numerical]* **The joint (μⱼ, σⱼ²) blend, estimated** (exploration → general target; owner 2026-12-03; notes/variance-blend.md
    §3–4). `runs/vc-joint.js`, `jointFit` in `runs/vc-kappa-lib.js`, output `vc-joint.out.txt` (300 draws). The blend
    θ̃ⱼ = θ̄ + Λ(Λ + Nⱼ)⁻¹(Sⱼ − θ̄) with Λ = [[τ², γ], [γ, β²]], Nⱼ = [[σ̄²/Wⱼ, κ̄₃/Wⱼ], [κ̄₃/Wⱼ, Aⱼ(σ̄⁴ + β²) + Cⱼκ̄₄]].
    σ̄², β², κ̄₄ as S89's κ abs; μ̄, τ² by E(X̄ⱼ − μ̂)² = τ² + σ̄²/Wⱼ − 1/Σπ; (γ, κ̄₃) by the linear moment equation
    E[(X̄ⱼ − μ̂)(σ̂ⱼ² − σ̄²)] = γ + κ̄₃/Wⱼ, weighted by the inverse variance of the product, iterated, κ̄₃ ≥ 0, |γ| ≤ τ̂β̂. σ̃ⱼ²
    goes into corrBS as in S89. **Needed repair:** the linear predictor can be ≤ 0 (a low-mean class when γ̂ > 0, or
    through the κ̄₃ cross term); with σ̃ⱼ² cut at ≈ 0 corrBS blows up (one draw 24× κ abs; the mean over 100 draws 28× BS in one world).
    Such a class now gets the scalar κ-abs value (B1: the scalar blend is the joint blend with the X̄ coefficient 0):
    0.0–1.6 classes per draw. *Rate MSE against the true levels, BS = 100* (columns: κ abs, joint σ̃², joint μ̃):
    **(a) S89's worlds** (γ = 0), 12 worlds: κ abs 93–101, joint 100–109 (per-draw median 100–105 against κ abs, P90
    109–152), joint μ̃ 103–141. **(b) frequency worlds** (λⱼ gamma, common Lomax severity, σⱼ² ∝ μⱼ, ρ = 1; built in
    the script, not in the engine), 7 worlds: κ abs 100–115, joint 104–130, joint μ̃ 104–110. The σⱼ² themselves
    improve: MSE of σ̃ⱼ² against σⱼ² is 98–63% of κ abs (more with larger CV(λ), more years: 98% at J = 20, T = 3,
    71% at J = 40, T = 8); with the true parameters 17–24%. γ̂/γ (10/50/90%) ≈ 0.0/0.7/1.9, κ̄̂₃/κ̄₃ ≈ 0.0/0.2/2.4:
    biased low and noisy; κ̄̂₃ = 0 in 5–31%. In (a) γ̂ is spurious (ρ̂ median 0.2–0.66, clipped at ±1 in many
    draws) because τ² is small against the volume noise (τ̂² = 0 in up to 23%). **Oracle for the mean** (true μ̄, τ²,
    σ̄², β², γ, κ̄₃, κ̄₄) against BS with the same true μ̄, τ², σ̄²: μ̃ gains 1–11 points in (a) (68–89 against 70–91) and
    2–5 in (b) (89–94 against 93–96), which is the κ̄₃ link (a low X̄ makes a low σ̂²
    expected) acting as a control variate; estimated, μ̃ loses it (104–141). The oracle σ̃² is not an oracle for the
    rates: with it corrBS is 98–141 (b), because σⱼ² ∝ μⱼ makes the weights depend on the level they predict
    (Finding 35's channel). **Workers' comp** (all 7 years): μ̄ 1.63, τ̂² 0.77, β̂² 2.0e5, κ̄̂₄ 0, γ̂ 99, κ̄̂₃ 0,
    ρ̂ 0.25; 17 of 121 classes (the large low-mean ones) fall back to the scalar value. γ̂ and κ̄̂₃ by fit window (k = 2..6):
    γ̂ 29, 12, 15, 246, 150, κ̄̂₃ 496, 1003, 807, 0, 0: not stable. Held out (k = 2..6, BS = 100; all | small): κ abs
    96.3 | 98.2, joint 97.6 | 106.2, joint μ̃ 101.6 | 100.4.
    **Consequence.** The joint blend's variance predictions are better where variances follow means, as B2/B3 say,
    but the rates gain nothing from them, and with estimated γ, κ̄₃ it is no safer than the scalar κ form. Three
    obstacles: (1) γ is a covariance of two small things (τ² against volume noise) and its moment estimate is
    noisier than τ̂β̂ allows; (2) the linear form leaves the positive cone where σⱼ² is convex in μⱼ (workers' comp,
    S91: p̂ = 1.75), so a repair is needed, and a form on the log scale or with the power p is the natural next one
    (parked: it imposes ρ = 1 in another guise); (3) corrBS is the wrong consumer of a σ̃ⱼ² that depends on the level
    (the plug-in bias of Finding 35). What holds: B1 is untested in its own right (the fallback is the scalar value);
    the oracle gain for the mean (1–11 points) is a statement about known parameters only.
  *General:* proved: none new (B1–B3 are in `VarianceBlend.lean`); the simulations check the form, not the estimate.
- S115. *[numerical]* **A fitted variance function as the target of the κ form, where σⱼ² depends on the level** (exploration; owner
    2026-12-04; third chat of the variance-blend thread S89 → S114 → S115; notes/variance-blend.md §7). `runs/vc-varfn.js`
    (`powerFit`, `vfTarget` moved to `runs/vc-kappa-lib.js`), output `vc-varfn.out.txt` (300 draws). Worlds built in the script, not
    the engine: μⱼ gamma (mean 1, CV c), σⱼ² = 20 μⱼᵖ, Lomax α = 5 claims at rate λⱼ = μⱼ²(m₂/m₁²)/σⱼ² per unit volume, the app's
    unequal volumes (middle 200, spread 2); (J, T, c) = (20, 3, 0.3), (40, 5, 0.3), (40, 5, 0.6), (40, 8, 0.3) × p ∈ {0, 1, 1.75, 2}.
    The target gⱼ = φ̂·rⱼᵖ̂ (BS rate, S91's gamma estimating equations) goes into `kappaFit` (S89) as in S91's "VF κ". *Rate MSE
    against the true levels, BS = 100* (columns: κ abs, VF, VF κ, VF κ with the true p, true σⱼ² into corrBS, VF κ cross-fitted).
    p = 0: 99.2–100, 102.8–107.7, 102.6–107.1, 99.3–100.1, 99.7–100.5. p = 1: 99.0–103.3, 107.5–118.3, 107.2–117.9, 100.7–108.6,
    101.4–115.5. p = 1.75: 99.6–110.7, 112.0–139.9, 112.0–139.6, 103.3–120.9, 109.9–136.4. p = 2: 99.3–116.5, 111.6–148.9,
    111.7–147.9, 103.8–126.4, 113.6–146.1. Losses grow with p and with CV(μ) (the level spread). Cross-fitted consumer (each half of
    the years blended with the other half's target, averaged, T ≥ 4): 115.6–203.7, worse everywhere (half the data per estimate).
    **The variances themselves improve:** MSE of σ̃ⱼ² against σⱼ², relative to κ abs: VF 31–260%, VF κ 63–454% (the large values
    are p = 0, where there is no law to find), VF κ with the true p 46–166%; for p ≥ 1.75 VF κ is 63–108%, the true p 46–67%.
    p̂ (10/50/90%) for p = 2 at T = 5: 2.1 / 2.8 / 3.9, p = 1: 1.0 / 1.7 / 2.8, p = 0: 0.0 / 0.7 / 1.7: biased up, wide (T = 3 spans −0.4–4).
    **Why the rates lose (argued, matches the table).** (1) The best *linear* predictor of μⱼ from the class's own data
    depends on the noise only through its collective expectation E σⱼ² (B&G (4.23), notes §0): Var Xⱼₜ = τ² + σ̄²/wₜ unconditionally,
    Cov(Xⱼₜ, Xⱼₛ) = τ². So with σⱼ² = f(μⱼ) a linear credibility weight built on σ̃ⱼ² is not the best linear one, and the optimum
    is BS's. (2) Even the true σⱼ² as input to corrBS loses (1–46): it treats σⱼ² as a design variable (a known property of the
    class that does not carry information about μⱼ), but σⱼ² = φμⱼᵖ *is* information about μⱼ, and the weight uses it the wrong way
    (a high-level class has a high σⱼ², hence a low weight, hence is pulled to the collective: under-pricing the high classes,
    over-pricing the low ones: Finding 35's channel, now in the oracle). Where p = 0 the variance function has nothing to find,
    and the loss is the estimation of p̂ (2.6–7.1). (3) κ abs, which ignores the level, also loses where p ≥ 1.75 (up to 116.5):
    S89's gain (93–101) belongs to worlds with σⱼ ⟂ μⱼ.
    **Consequence.** The dead end is not a better p̂ but the consumer: a variance function is information about the *level*, to be
    used as a signal (the joint blend of S114, whose oracle gain was 1–11 points, or the Bayes posterior in an exponential family),
    not as a noise weight. Hypothesis, not simulated: the information about μⱼ in σ̂ⱼ² is (p/μⱼ)²(T − 1)/2 per class (log σ̂² has
    noise 2/(T − 1) and slope p/μⱼ) against W/σⱼ² in X̄ⱼ, a ratio p²(T − 1)σⱼ²/(2μⱼ²W) = ½p²(T − 1)·CV²(X̄ⱼ): material only where the
    class's own mean is noisy (CV ≳ 0.3), which is where credibility matters, and cut by the fourth-cumulant term of S89 (Cⱼκ̄₄ against
    2σ⁴/(T − 1)). On workers' comp (S91, S114) γ̂ is unstable, so it would not be seen there. Parked: a log-scale joint blend with p̂.
  *General:* proved (Finding 69, `VarianceBlend.bsZ_mse_optimal_of_levelNoise`): the linear weights depend on E σⱼ² only.

- S116. *[exact]* **Split pricing against BS on the totals in conjugate count families** (2026-12-04; Finding 72).
    `runs/freqsev-conjugate.js`, output `freqsev-conjugate.out.txt`. Exact sums over `N`, quadrature over the prior (3000-point
    log grid). Severity: ψ mean 1, CV(ψ) ∈ {0.25, 1}, claims sd σ ∈ {0.3, 1, 3} given ψ, BS severity given `N` claims; frequency
    λ̄ ∈ {0.05, 0.2, 0.5}, CV(φ) ∈ {0.25, 0.5, 1}, `W` ∈ {1, 10, 100}. MSE ratio split/totals: Poisson–gamma 0.389–1.00000,
    binomial–beta (W trials) 0.363–1.00000, NB–beta (size r₀W, r₀ ∈ {0.5, 2}, beta prior on p) 0.334–1.00000; none above 1,
    and BS frequency equals E[φ | N] to quadrature error (≤ 5·10⁻⁸ of Var φ). Non-conjugate NB(size 2) given φ with a gamma prior
    on φ: 0.210–1.0024, 2 of 162 above 1 (the 1.003 of Finding 72). The owner's first sweep reported worst ratios 0.99994
    (NB–beta) and 0.9994 (binomial–beta) on another grid; this grid reaches 1 at equality-type points.
  *General:* proved (Finding 72, `FreqSev.split_le_affine_of_condExp_affine`), up to the conjugacy (Diaconis–Ylvisaker).
- S117. *[numerical]* **Zero-inflated counts: two-statistic frequency credibility in split pricing** (exploration; owner
    2026-12-04; Finding 72). `runs/freqsev-zm.js`, output `freqsev-zm.out.txt`; exact sums over (N, Z), quadrature over λ.
    A cohort of W ∈ {1, 5, 20} policies, each claim-free with probability π + (1 − π)e^{−λ}, else zero-truncated Poisson(λ);
    π ∈ {0, 0.3, 0.6, 0.9} known, λ gamma (mean 0.2, 0.5, 2; CV 0.5, 1), rate φ = (1 − π)λ; severity as S116. The posterior
    mean E[φ | N, Z] (Z = claim-free policies) is not affine, so the hypothesis of Finding 72 fails for every credibility.
    **Split against BS on the totals** (432 worlds): with the two-statistic credibility on (N, Z) (best affine, Boucher &
    Denuit 2008) 0.369–1.0000, never above 1; with BS on N alone 0.369–1.0001, above 1 once (π 0.6, λ̄ 2, CV 0.5, W 1);
    with the Bayes frequency always ≤ 1 (the theorem with n = σ(N, Z)). Gains of Z over N alone are small except at λ̄ = 2
    (split ratio down by up to 0.08). **Distance to Bayes** (frequency MSE, excess of two-statistic over E[φ | N, Z]):
    0 at π = 0 and at W = 1 (then Z = 1{N = 0} is a function of N and two values pin it); ≤ 1.1% for λ̄ = 0.2; ≤ 10.5% for
    λ̄ = 0.5; up to 118% for λ̄ = 2, CV 1, W = 20 (MSE 16.5% against 7.6% of Var φ). There the claiming policies' mean
    N/(W − Z) estimates λ almost exactly and the Bayes premium uses that ratio, which no affine rule can. The Z coefficient is
    positive given N (fewer claiming policies for the same N means a higher λ). For typical motor frequencies (λ̄ ≤ 0.5)
    the two-statistic credibility is near Bayes and the split pricer does not lose.
    **Same form elsewhere (not simulated):** COM-Poisson with ν uncertain has sufficient statistics (Σx, Σ log x!) (Kadane et
    al. 2006), so its posterior mean also needs two statistics and the same comparison applies.
  *General:* settled in S118 (it can lose; the ratio statistic N/(W − Z) as third statistic did not).
- S118. *[numerical]* **Can split pricing with affine frequency in (N, Z) lose to the totals?** (owner 2026-12-04;
    Finding 72). `runs/freqsev-zm-bound.js`, output `freqsev-zm-bound.out.txt`; S117's model and exact sums. Identity
    (instance of `FreqSev.integral_sq_sub_eq_add_of_condMean`): `MSE(φ̂ψ̂) = MSE(E[φ | N, Z]ψ̂) + E[ψ̂²(E[φ | N, Z] − φ̂)²]`,
    `E[ψ̂² | N] = m_Y² + τ_Y² z_Y(N)`: the frequency's miss counts most in cohorts with many claims. Grid π {0.6, 0.9},
    λ̄ {0.5, 1, 2}, CV(λ) {1, 2, 3}, W {5, 20, 40}, CV(ψ) {1, 2, 4}, σ/m_Y {1, 3, 10} (486 worlds). Max ratio and
    worlds above 1: BS on N 1.0221 (73); BS on N fitted with weight E[ψ̂² | N] 1.0097 (47); two-statistic (N, Z)
    1.0160 (26); two-statistic weighted 1.0001 (1); three-statistic (N, Z, N/(W − Z)) 0.9973 (0); Bayes 0.9973 (0).
    Worst two-statistic world: π 0.9, λ̄ 1, CV(λ) 3, W 40, CV(ψ) 4, σ/m_Y 10 (two 1.0160, three 0.6036, Bayes 0.5975).
    A wider scratch sweep (π 0–0.95, λ̄ 0.2–5, CV(λ) 0.5–3, W 1–40, CV(ψ) 0.25–4, σ/m_Y 0.3–10; 6400 worlds): two-statistic
    above 1 in 86, all at CV(λ) ≥ 2; weighted up to 1.0040 (11); three-statistic never; BS on N up to 1.035 (W 1,
    λ̄ 5, CV(ψ) 4). The three-statistic credibility is within 1% of Bayes throughout the grid.
  *General:* partly: with the Bayes frequency of (N, Z) the split never loses (Finding 72, `FreqSev.split_le_affine_of_zeroModified`, zero-modified counts of fixed shape); for an affine frequency there is no ≤ 1 theorem outside affine posterior means; the identity says the loss is at most
  `(m_Y² + τ_Y²)·(frequency MSE excess over Bayes)` minus the Bayes margin. Whether the ratio statistic's success has a
  reason (it is the claiming policies' MLE of λ) is open, exploration.
- S119. *[numerical]* **Credibility on a span containing both pricers** (owner 2026-12-05; Finding 72, fix for S118).
    `runs/freqsev-zm-span.js`, output `freqsev-zm-span.out.txt`; S117's model, S118's grid (486 worlds), exact sums.
    Best linear predictor of φψ in span{1, T, ψ̂, Nψ̂, Zψ̂} from the raw Gram matrix (given N = n, ψ̂ = (k + T)/(n + k)
    and all moments of (1, T, ψ̂) with ψ are closed-form). **The Gram matrix is singular:** BS severity has
    (N + k)ψ̂ = k m_Y + T, so Nψ̂ = k + T − kψ̂ lies in the span already; it is solved on {1, T, ψ̂, Zψ̂}. Checks: split
    and totals MSE reproduce S118 to 2e-12; normal equations of all five regressors hold to 1e-11. Max ratio to the
    totals and worlds above 1: split (N, Z) 1.0160 (26); best α-blend α·split + (1 − α)·totals 0.9996 (0); span 0.9984 (0);
    Bayes 0.9973 (0). Span ≤ min(split, blend, totals) in all 486 worlds (the projection, Lean
    `FreqSev.span_le_split_and_totals`); its gain over the better of split and totals up to 11.05% (π 0.9, λ̄ 2, CV(λ) 3,
    W 40), under 1% at CV(λ) 1 with W ≤ 5. Optimal α ranges 0.15–7 (not a convex weight in general). S118 counterexample
    (π 0.9, λ̄ 1, CV(λ) 3, W 40, CV(ψ) 4, σ/m_Y 10): split 1.0160, blend 0.9972 (α 0.28), span 0.9269, Bayes 0.5975.
    S118's weighted-fit world at λ̄ 0.2: split 0.9722, blend 0.9622, span 0.9504, Bayes 0.8735.
  *General:* proved (`Core.integral_sq_portLin_sub_le_of_normal`): any predictor solving the normal equations of a span
  beats everything in it, for every law with these second moments. The gap to Bayes in skewed worlds (0.93 vs 0.60)
  is the nonlinearity in N/(W − Z) (S118), which no fixed span of this kind closes.
- S120. *[numerical]* **Can the span pricer's coefficients be estimated from a portfolio?** (owner 2026-12-05; Finding 72's
    fix, S119.) `runs/span-fitted.js`, output `span-fitted.out.txt`; the app's layers world (`app/layers.js`), 200 draws
    per world, paired errors. New in the app: zero-inflated policies (`pi`, preset `ZI_WORLD`: π 0.9, rate 0.2 per
    policy, CV(λ) 3, 8 policies a year, equal volumes, J 200, T 5), so the table carries Z; and `spanFit`: totals +
    α(product − totals) + β·z_F(Z/W − Z̄/W̄)ψ̂, α, β by weighted regression of year t's loss rate on the pricers fitted
    on the other years (stacking). With equal volumes span{1, totals, product} = span{1, T, ψ̂}, so with the Z column
    this is S119's span. MSE / totals: default world (Poisson, CV 0.3, J 30) product 0.938, span 0.928 (Δ −0.010 ±
    0.014). Zero-inflated, severity CV 1 / 2 / 4 / 4 with α 2.05: product 0.93 / 0.80 / 0.72 / 0.74, fitted span
    1.03 / 1.01 / 1.22 / 1.23 (Δ +0.10 ± 0.03 … +0.49 ± 0.20); all five coefficients free is worse (1.13–1.27). Mean α
    2.2–3.2 with sd 2.7–3.5: the fit extrapolates past the product. Oracle (coefficients regressed on the true levels
    over 40 000 cohorts): in sample 2–27% below the product, out of sample above it in 3 of 4 worlds (1.02, 0.86, 0.90,
    0.99 against 0.97, 0.88, 0.84, 0.86). A few extreme cohorts (gamma shapes 1/9 and 1/16) drive the projection: the
    forecast-combination puzzle (literature §10u). And S118's loss of the split pricer does not appear with fitted
    pricers: the product beats the totals in every zero-inflated world here.
  *General:* partly: the span's guarantee is for known coefficients; where it pays (heavy-tailed heterogeneity) they are not
  estimable at portfolio sizes, so for practice the product stands. Not tried: the closed form (Finding 72) with
  `E[φ g(N, Z)]` from held-out counts, which keeps severity noise out of the target. Tried in S121.
- S121. *[numerical]* **The span pricer by its closed form: counts-only targets** (owner 2026-12-05; Finding 72 "Closed
    form of the span pricer", S120's open item.) `runs/span-fitted.js` (column `closed`), output `span-fitted.out.txt`;
    the same worlds and draws as S120, plus ZI severity CV 4 at T 10 and at J 1000, T 10. Equal volumes only. Per held-out
    year t: the severity numbers (m_Y, τ_Y², σ²) from `freqSevFit` on the other years (now returns `mY`), the regressors
    r = (1, T/W, ψ̂, (N/W)ψ̂, (Z/W)ψ̂) per unit of volume on those years, G = Σⱼ L M(Nⱼ) Lᵀ in closed form (no
    squared losses), h = Σⱼ (N_jt/w_jt)·g(Nⱼ, Zⱼ), g = (m_Y, μ₂N/W, a(N), (N/W)a(N), (Z/W)a(N)); the fold's
    coefficients price the fold's regressors, and the T fold prices are averaged. (Stacking G, h over folds and
    applying them to the all-year regressors mixes T − 1 and T years: 5–8 points worse in a 100-draw check.) Diagnostic
    `h true`: the same with the cohorts' true rates in h (regression on the truth, not a fit). MSE / totals, Δ to the
    product ± SE:
    | world | product | stacking (S120) | closed | Δ closed | h true |
    |---|---|---|---|---|---|
    | ZI, severity CV 1 | 0.931 | 1.027 | 0.951 | +0.021 ± 0.021 | 0.779 |
    | ZI, CV 2 | 0.802 | 1.010 | 1.293 | +0.490 ± 0.334 | 0.782 |
    | ZI, CV 4 | 0.717 | 1.222 | 0.778 | +0.061 ± 0.098 | 0.716 |
    | ZI, CV 4, α 2.05 | 0.738 | 1.226 | 0.876 | +0.139 ± 0.135 | 0.807 |
    | ZI, CV 4, T 10 | 0.863 | 1.042 | 0.724 | −0.139 ± 0.120 | 0.692 |
    | ZI, CV 4, J 1000, T 10 | 0.902 | 1.118 | 0.819 | −0.084 ± 0.022 | 0.833 |
    The closed form removes most of stacking's loss in 3 of 4 S120 worlds (the squared losses no longer enter; at CV 2 a
    few draws blow up), and with the true rates in
    h it beats the product by up to 22%, so what remains is the noise of the counts target: about 1.6 claims per
    cohort-year. At J 200, T 5 it does not beat the product (no Δ beyond 1.5 SE, CV 2 with a few draws that blow up);
    with 10 years it is ahead, at J 1000 by 3.7 SE, where even S120's oracle coefficients lose out of sample (0.999
    vs 0.968).
  *General:* partly: the span's coefficients are estimable, but only through the closed form (moments from the severity fit,
  counts-only targets), and only on large portfolios (here 1000 cohorts × 10 years × 8 policies). At typical sizes
  the product stands. Not tried: shrinking h towards its value under the product (a blend of the two pricers).
- S122. *[numerical]* **Split vs totals under mixed Poisson counts** (2026-12-06; Finding 73.) `runs/freqsev-mixed-poisson.py`,
    output `freqsev-mixed-poisson.out.txt`. One cohort, known collectives, rate mean 1, exact sums over `N` (Finding 71's
    formula), lognormal mixing by Gauss–Hermite nodes. Columns: ratio split/totals, excess, Finding 73's bound
    `τ_Y² E[z_Y(φ̂ − φ̄)²]`, the frequency credibility's relative excess over Bayes, and the ratio cap. Two-point (5% at
    5.4×): 1.0278 (bound 0.160 against excess 0.034), 1.0863 at CV(ψ) 4. Poisson–lognormal, worst over `λ̄W` 0.2–20:
    with CV(ψ) ≤ 1 and per-claim CV ≥ 1 at most 1.0000 (equality near Poisson–gamma's `k = 1/CV(φ)²`); in the corner
    CV(ψ) 1–4, σ/m_Y 0.1–0.3: 0.98 (CV(φ) 0.5), 1.003 (1), 1.027 (1.25), 1.040 (1.5), 1.045 (2; also 1.034 at CV(φ) 3 in a scratch run).
  *General:* proved: the loss bound holds for every count law (`FreqSev.split_le_totals_add`, res:splitLoss); the lognormal numbers only place the losses in a corner (heavy rate heterogeneity, cohorts' mean severities far more spread than claims within a cohort).

- S123. *[numerical]* **Finding 72's product and S119's blend on LGPIF** (owner 2026-12-06; exploration). `runs/lgpif-freqsev.js`
    (reuses S93's data and moments; run takes 4 s). Same held-out design as S93 (leave one year out, coverage-weighted,
    pool = 100; entity-clustered SE). **Counts:** 70.2% of 5,639 entity-years have no claim; Poisson at the pooled rate gives
    62.2%, at each entity's own rate 69.0%, so the excess zeros are entity heterogeneity (38% of entities claim-free in five
    years), not a zero-inflated mixture; claim counts are overdispersed ×1.9–3.1 per band (S93). One policy per entity-year, so
    there is no `Z` (claim-free policies) statistic: S119's span reduces to blends of candidate prices. **Blends:** weights from
    an inner leave-one-year-out in the training years, sum to one. blend2 (totals, rescaled product): weight on the product
    0.00–0.13, MSE −0.00 ± 0.02 and MAE −0.36 ± 0.49 against the totals, so it never loses (S119's guarantee) and gains nothing.
    blend3 (adds the layer split): weights totals −0.96…−0.08, split 1.08–1.92, product ≈ 0: an extrapolation of the split,
    MAE −3.56 ± 1.40 against the totals but −1.26 ± 0.62 against the split alone, pred/act 0.960 (MAE rewards under-pricing
    here, S97), MSE no different. Product alone: MSE +2.2 ± 1.1 against the totals (S93). **Reading.** On LGPIF the product's
    level bias and noisy cross-moments dominate, and the claim-count signal the product would add is small
    (Λ̂ only in the lowest layer); the span guard behaves as designed (never worse than the totals) but there is nothing to gain
    from frequency × severity here. The split on layers remains the only gain, and it is on MAE. No finding: nothing
    contradicts Finding 72 or S119 (their worlds have Z and a rate-heterogeneous cohort of many policies).
    *Not tested:* a dataset with policy-level counts and `Z` (PLAN.md:400 stays open).
  *General:* none; one portfolio.

- S124. *[numerical]* **The (N, Z) span pricer on policy-level data: euMTPL held out by year** (owner 2026-12-06; PLAN.md:400's open item after
    S123; candidates and licences in literature §10at). `runs/eumtpl-span.js` (data builder `runs/eumtpl-data.py`, derived cells
    `data/eumtpl-cells.csv`), output `eumtpl-span.out.txt`; run takes 0.2 s. euMTPL: 2,373,197 policy-years of a European MTPL
    portfolio, calendar years 7–9, four claim types (the policies of one year are not followed into the next). Cohorts: provinces
    (108, median 5,242 policies per province-year) and province × gender × fuel (862, median 405). `all` = the four types'
    records summed (heavy severity: mean 2,459, CV 4.6), `cd` = one type (Poisson-like). Per cohort and year: exposure `W`,
    claims `N`, claim-free policies `Z`, loss `L`. **Design.** Leave one year out (three folds, two training years), target
    the cell's `L/W`, weight `W`, paired differences against the totals clustered by cohort; level-matched (each price list scaled
    to the held-out portfolio's loss rate, so relativities are scored; the raw numbers differ by under 2 points). Pricers as in
    S123 and the app (`app/layers.js`): pool, own, totals (BS on `L/W`), product (BS frequency × BS mean severity, rescaled to the
    training loss), blend2 (totals + a(product − totals)), span (+ b z_F(ζ̂ − ζ̄)ψ̂, S119's regressors with `Z`). Two training years
    leave no cohort-year replication to stack on, so the noise per unit exposure comes from the policies (s² = Σ(Σx²/e − X²/W)/Σ(n − 1),
    severity noise per claim likewise) and the stack coefficients from fitting on one training year and scoring the other.
    **Counts.** `all`: 92.26% zeros against 87.5% for Poisson at the pooled rate and at each cohort's rate (so not entity
    heterogeneity, unlike LGPIF in S123): the claim types overlap, N = 2 is more frequent than N = 1, and `Z` is not a function of `N`. `cd`: 96.73% against 96.62%.
    **Result** (Δ against the totals, % of its MSE, ± clustered SE; level-matched):
    | cohorts / claims | product | blend2 | span (with Z) | in-sample ceilings blend2* / span* |
    |---|---|---|---|---|
    | province, `all` | −5.5 ± 2.6 | −6.4 ± 1.7 | **+4.1 ± 4.1** | −6.5 ± 2.4 / −13.1 ± 5.7 |
    | province, `cd` | +0.04 ± 0.39 | +0.37 ± 0.41 | +7.4 ± 2.1 | +0.3 ± 1.6 / −10.4 ± 9.3 |
    | province×gender×fuel, `all` | −7.7 ± 1.7 | −8.3 ± 1.4 | −7.7 ± 1.5 | −8.6 ± 1.4 / −8.7 ± 1.4 |
    | province×gender×fuel, `cd` | −1.0 ± 0.4 | −0.2 ± 0.4 | −1.3 ± 0.7 | −0.2 ± 0.9 / −1.5 ± 1.1 |
    Own and pool lose to the totals everywhere (own +2 to +25%, pool +16 to +196%). **Reading.** (1) The gain over BS on the totals
    comes from splitting frequency from severity, not from `Z`: frequency is credible (z_F 0.93–0.98) while the severity factor
    shrinks the cohorts' big claims (z_Y 0.61 by province, 0.07 by the fine cells), the S123/Finding 71 mechanism in a skewed
    portfolio; the α-blend gets it with a guarantee (never above 1.004 in these four rows). (2) The `Z` column adds nothing out of sample.
    At the fine cohorts the ceiling with `Z` equals the ceiling without (−8.7 against −8.6): no signal. By province the in-sample
    ceiling with `Z` is −13.1 ± 5.7, but its coefficient is −1.16…+1.87 across the three folds (stack: −0.30, 1.39, 1.18), and the
    stacked span loses by 4.1 ± 4.1: S120's story (108 cohorts cannot pin the coefficient down), with the sign flip as the mark. (3) With Poisson-like `cd` counts
    (where N is sufficient, Finding 72) the product ties the totals and the span loses by 7% by province (coefficient noise).
    No finding: nothing contradicts S119 (the guarantee holds for known coefficients) or S120–S121 (estimated coefficients cost
    more than `Z` brings). **Caveats.** Three years, one portfolio, policies not followed (no policy-level persistence); the
    between-cohort variance absorbs any cohort × year effect (the noise is policy-level only), which over-credits; the inner stack
    is fitted on one year and applied to two; claim records, not accidents. *General:* a ranking on one portfolio; PLAN.md's parked
    span-with-`Z` item stays parked. *Not tested:* pg15training (2 years, 471 cohorts of about 90 policies, two coverages;
    feasible now that noise comes from the policies), the French motor panel `fremotor2freq9907b` for a counts-only `Z` test (9 years but no severity key).

- S125. *[numerical]* **The (N, Z) span pricer on pg15training, held out by year** (owner 2026-12-06; the untried item of S124).
    `runs/eumtpl-span.js` run as `node studies/runs/eumtpl-span.js ../data/pg15-cells.csv subgroup2:all` (S124's script, now taking
    a csv and a cohort:type list; its S124 output is unchanged), data builder `runs/pg15-data.py`, cells `data/pg15-cells.csv`,
    output `pg15-span.out.txt`. pg15training (CASdatasets, open): 100,021 policies, CalYear 2009 (50,021) and 2010 (50,000) with
    different policies; cohorts SubGroup2 (471, median 89 policies per cohort-year, minimum 42). N = Numtppd + Numtpbi, L = Indtppd +
    Indtpbi, `Z` = claim-free policies, exposure Exppdays/365. Zeros 84.09% against Poisson 82.43% at the pooled rate and 82.76% at
    each cohort's rate (a little excess; 19 claims with zero loss). **Design** as S124 with two changes: a fold has one
    training year, so the inner stack (a, b) fits on a random half of the training policies and targets the other half (and back; seed 125,
    `part` column), and each direction is reported alone (train 2009 → predict 2010, and train 2010 → predict 2009) as well as pooled.
    The noise per exposure comes from the policies, severity noise per claim likewise. Level-matched, paired differences against the totals,
    clustered by cohort (471).
    **Result** (Δ against the totals, % of its MSE, level-matched; raw in the output file):
    | held out | product | blend2 | span (with Z) | span − blend2 | ceilings blend2* / span* |
    |---|---|---|---|---|---|
    | both (train the other year) | −15.3 ± 4.1 | −15.5 ± 3.8 | −14.8 ± 3.7 | +0.7 ± 1.3 | −15.8 ± 4.0 / −15.6 ± 3.9 |
    | 2009 (train 2010) | −10.7 ± 5.1 | −11.0 ± 5.0 | −11.6 ± 4.7 | −0.6 ± 1.0 | −12.1 / −12.2 |
    | 2010 (train 2009) | −18.8 ± 5.8 | −18.9 ± 5.2 | −17.2 ± 5.4 | +1.7 ± 1.7 | −18.5 / −18.2 |
    Own +47%, pool +17% against the totals. **Reading.** (1) Again the gain over BS on the totals is the frequency × severity split, and it
    is large here (−15%): frequency is credible (z_F 0.76) while the severity between-cohort variance is estimated as 0 (z_Y = 0, so the
    product is BS frequency × the collective mean severity), whereas BS on the totals gives z = 0.26 because heavy claims inflate its noise.
    Both directions agree in sign (−10.7 and −18.8). The α-blend ties the product (a 0.85–0.98), so it costs nothing. (2) `Z` adds nothing
    again: span − blend2 is +0.7 ± 1.3 (stacked) and +0.2 ± 0.4 (in-sample ceilings, where `Z` is free to help), and the sign changes by
    direction (−0.6, +1.7); the in-sample coefficient on `Z` is +0.60 (hold out 2009) and −0.28 (hold out 2010), the stacked one +0.53 and +0.97:
    S124's sign flip in a second portfolio. No finding. **Caveats.** Two years, one portfolio, policies not followed; the half-split stack is fitted
    on half-size fits and applied to full ones (the stacked a is 1.3–1.5 for the span, partly compensating); the between-cohort variance absorbs any
    cohort × year effect; cohort size (~90) is the thin case, 471 cohorts is more than S124's province run. *General:* a ranking on a
    second portfolio, but now two real portfolios (euMTPL, pg15training) with policy-level `Z` agree: the `Z` column adds nothing out of sample. The span-with-`Z`
    thread stops here (PLAN.md Parked); `fremotor2freq9907b` stays untried, as a counts-only check with no severity key.

- S126. *[numerical]* **Is the between-company correlation real? CAS Schedule P, other liability** (owner 2026-12-06).
    `runs/cas-schedulep.js` (data `data/cas-othliab.csv` from `cas-schedulep-data.py`; output `runs/cas-schedulep.out.txt`).
    Company = cohort, accident year (AY) 1988-97 = period, response = incurred loss ratio at development lag 10 (net of reinsurance),
    volume = net earned premium. A cell counts only with premium ≥ $0.1M and loss ≥ 0 (one $10k-premium cell has ratio 241 and doubles
    the pooled σ²); companies need ≥ 4 valid years in 1988-96 and a valid 1997 cell: 131 of 239, 1084 cells. **z first.** Premium
    over 9 years: median $11M, 10-90% 1.5-67, max 2014. BS (σ̂² 0.57, τ̂² 0.097): z 0.07 / 0.20 / 0.30 / 0.65 / 0.83 / 0.92 / 1.00
    (min/10/25/50/75/90/max), median 0.25 / 0.65 / 0.87 by premium third. corrBS: ρ̂ 0.024, z median 0.84, because σ̃ⱼ² is
    typically 0.16 against a pooled 0.57 (a few companies up to 39 inflate the pooled σ²). **Shape.** Pair-product regression
    (exact centering factors, weights 1/(VᵢVⱼ), SE bootstrap over companies): shock c = 3.0e-3 ± 3.4e-3, eq. (16) h = 5.2e-3 ± 5.1e-3,
    both weighted R² ≈ 0.1%; neither is separated from 0. Correlation by pair volume: -0.00 / 0.00 / 0.05 / 0.05 / 0.25 / 0.28
    (bins <1, 1-3, 3-10, 10-30, 30-100, ≥100 $M; SE 0.00-0.03 up to 10M, 0.12, 0.24, 1.1 above): rising, the shock's sign (eq. (16)
    predicts flat), but only the last two bins differ from 0 by eye and they hold 293 pair-years. Year effect (premium-weighted
    mean residual): sd 0.032 / 0.052 / 0.073 over years in the small / middle / large third, test Q ≈ χ²₈: p 0.9999 / 0.65 / 0.013,
    so a year effect is real only among the largest third (and that third's median premium is just $4M a year); AY 1994-95 carry
    it (ρ for two $100M companies about 0.6-0.7, c_t SE as large as the estimate). The engine's ρ̂ is 0.024, -0.009 after dividing
    the year index out (S85, S86 again). **Held out** (fit 1988..k-1, predict AY k, k = 5..9; premium-weighted MSE, BS = 100,
    Δ ± SE from paired company differences, stacked over k): small half pool +48.8 ± 6.8, own +7.6 ± 8.5, corrBS -6.8 ± 1.8, corrBS
    with ρ = 0 -6.7 ± 1.8, thesis σσρ -9.1 ± 3.0, shock (pooled s²) -1.2 ± 0.4, shock with σ̃ⱼ² -6.7 ± 1.8; all companies: every
    difference within ±1 SE of 0 (SE 28 points: a few $100M companies carry the score); AY 1997 alone: corrBS -24 ± 25 overall, -0.9 ± 3.5
    small half. By premium third (stacked) corrBS: small -7.5 ± 1.4, middle -3.7 ± 2.7, large +0.8 ± 29. The thesis table
    has θ̂ = 0 (damping removes every off-diagonal), so "thesis σσρ" here is independence with the unshrunk own variances;
    against corrBS it gains another -4.9 ± 1.8 in the small third and loses +3 ± 3.6 in the large one. **Reading.** The gain
    over BS is per-company noise variances on the small companies, as in S86 (and not ρ, not the shock).
    **Corrected 2026-12-23** (rerun on today's engine; post hoc): this gain needs τ̂² by eq. (39), the default until 2026-12-13. With today's
    one-step MINQUE τ̂² goes 0.098 → 0.026, the median z 0.84 → 0.58, and corrBS against BS is +1.4 ± 3.3 in the small half (was -6.8 ± 1.8) and
    +4.1 ± 2.4 in the small third (was -7.5 ± 1.4). `fitVC(d, { tau: 'thesis' })` gives the old numbers back, so τ̂² is the whole cause: the
    per-company variances alone do not carry the gain. Against today's default eq. (39) has 8.0 ± 4.1 % less error in the small half and
    11.1 ± 2.5 % in the small third (optimistic SEs, one line of business). The correlation results do not change.
    The correlation
    that exists is a year effect among the larger companies, flat in covariance, which is where z ≈ 1 and credibility changes little.
    **Caveats.** Lag-10 values of late AYs are not known in real time (this is a cross-section design, not reserving); 131
    companies is the part of the file with ≥ 4 clean years; "large third" is large only relative to this data; the shock
    form uses one pooled shock c for all pairs (no loadings) and years independent; the heavy-tailed σⱼ² make all pooled-σ
    fits worse. Prior use: Meyers-Shi data on dependence is between *lines* (Avanzi-Taylor-Wong 2016 call such correlation partly illusory,
    literature §10au); across-company credibility on it is new here.
  *General:* none: one line of business, one holdout ranking. Candidate target in PLAN.md Pending.
- S127. *[numerical]* **Does S126 repeat? CAS Schedule P, workers' compensation and commercial auto** (owner 2026-12-06).
    Same script and cell rules as S126 (`runs/cas-schedulep.js wkcomp|comauto`, data `data/cas-wkcomp.csv`, `data/cas-comauto.csv` from
    `cas-schedulep-data.py <html> <csv> <lob>`; outputs `runs/cas-schedulep-wkcomp.out.txt`, `-comauto.out.txt`; the S126 output reproduces
    byte for byte). Workers' comp: 132 companies, 80 used, 655 cells, premium over 9 years median $55M (10-90% 3-628); commercial auto:
    158, 103 used, 859 cells, median $15M (2-217). **z first.** Workers' comp, BS (σ̂² 0.67, τ̂² 0.0075): z 0.01 / 0.04 / 0.11 / 0.38 /
    0.69 / 0.88 / 0.97 (min/10/25/50/75/90/max), median 0.07 / 0.37 / 0.79 by premium third; corrBS (ρ̂ 0.30) median 0.58 (0.17 / 0.54 /
    0.83); shock form median 0.80 (0.35 / 0.80 / 0.96). Commercial auto, BS (σ̂² 0.127, τ̂² 0.0095): z 0.05 / 0.14 / 0.25 / 0.52 / 0.78 /
    0.94 / 1.00, median 0.18 / 0.52 / 0.89; corrBS (ρ̂ -0.003) median 0.63 (0.29 / 0.63 / 0.88); the shock fit is c = 0, so its z is BS's.
    As in S126 the pooled σ² is inflated by a few companies (σ̃ⱼ² median 0.33 against 0.67 in workers' comp, 0.08 against 0.127 in
    commercial auto), which is why corrBS lifts z on the small companies. **Shape.** Workers' comp: shock c = 10.8e-3 ± 2.4e-3 (weighted R² 10.8%),
    eq. (16) h = 48.7e-3 ± 16.0e-3 (3.7%); with both, c = 10.5e-3 ± 2.7e-3 and h = 4.9e-3 ± 11.0e-3: the shock form wins, eq. (16) adds
    nothing. ρ̂ by pair volume (bins <1 ... ≥100 $M) 0.06 / 0.13 / 0.39 / 0.54 / 0.62 / 0.89 (SE 0.03 / 0.05 / 0.07 / 0.09 / 0.12 / 0.27): rising
    steeply, the shock's shape and not eq. (16)'s. Year effect (premium-weighted mean residual): sd 0.112 / 0.096 / 0.111 over years in
    the small / middle / large third, test p 0.46 / < 1e-4 / < 1e-4; the large third alone: c = 10.3e-3 ± 3.0e-3, implied ρ 0.46 at
    its median $38M. The year index runs 0.805 0.806 0.833 0.784 0.720 0.586 0.566 0.547 0.577 (AY 1988-96): a trend, not independent
    shocks (c_t is small in AY 1992 where the index crosses its mean, and the engine's ρ̂ 0.30 falls to -0.002 once the index is divided
    out, S85/S86 again). Commercial auto: c = -0.02e-3 ± 0.30e-3, h = -0.28e-3 ± 1.26e-3, ρ̂ by volume 0.01 / 0.01 / -0.03 / -0.04 /
    0.19 ± 0.17 / -0.5 ± 2.3, year-effect sd 0.053 / 0.051 / 0.021 and p 0.90 / 0.18 / 0.099, engine ρ̂ -0.003: no between-company
    correlation at any size. **Held out** (fit 1988..k-1, predict AY k, k = 5..9; premium-weighted MSE, BS = 100, Δ ± SE stacked over k).
    Workers' comp, small third: corrBS -5.0 ± 3.3, corrBS ρ = 0 -4.6 ± 2.8, thesis σσρ -13.0 ± 8.7, shock -3.9 ± 13.0; small half: corrBS
    -2.7 ± 0.8, ρ = 0 -2.7 ± 0.7, thesis -5.3 ± 1.9, shock -2.1 ± 2.8; middle third: corrBS -3.4 ± 0.9, thesis -6.6 ± 1.5, shock -1.8 ± 1.8;
    large third: corrBS -4.8 ± 1.2, ρ = 0 -6.0 ± 1.4, thesis -10.8 ± 2.0, shock +1.7 ± 0.6; all: corrBS -4.5 ± 0.9, ρ = 0 -5.4 ± 1.1,
    thesis -10.1 ± 1.6, shock +0.8 ± 0.7. Commercial auto, small third: corrBS -7.9 ± 1.7 (ρ = 0 the same), thesis -15.6 ± 4.6, shock
    -0.5 ± 0.2; small half: corrBS -2.8 ± 1.4, thesis -5.2 ± 3.1; middle third: corrBS +6.2 ± 5.6, thesis +11.9 ± 8.0; large third:
    corrBS -0.4 ± 2.3, thesis +0.3 ± 3.1; all: +0.2 ± 2.0. Pooled estimates lose everywhere (+7 to +48). SEs treat the five folds as
    independent and are optimistic; AY 1997 alone is noisy (one own-mean outlier in the small third). **Reading.** (1) *The year effect among
    larger companies repeats in workers' comp, stronger than in other liability, and is absent in commercial auto*: it is a
    line-of-business feature, flat in covariance (shock-shaped), not a general law. (2) *It still does not pay out of sample.* The shock
    form (independent years) ties BS or loses on the large third (+1.7 ± 0.6), because the common effect of the target year is a trend and
    not predictable from independent shocks; corrBS with ρ̂ = 0.30 gains no more than with ρ = 0. (3) *The small-company gain repeats*
    (sign in all three lines, 3-8% by third) and is per-company noise variances σ̃ⱼ², as in S86 and S126; it is the part usable on
    real data now. (Corrected 2026-12-23, today's MINQUE τ̂²: it repeats in two of the three lines. Small
    third: workers' comp -4.6 ± 4.1, commercial auto -12.0 ± 2.8, other liability +4.1 ± 2.4. The gain depends on τ̂² too, in both directions.) (4) The thesis σσρ table gains most in workers' comp (θ̂ ≈ 0.18 on a slightly larger set, so some off-diagonal survives:
    here it is not independence, unlike S126) and is the worst in the commercial-auto middle third (+11.9 ± 8.0): not a stable ranking
    over three lines. **Caveats.** Same as S126 (lag-10 values of late AYs not known in real time, one pooled shock, years independent, "large"
    is relative to the data), plus: a time-trend or autocorrelated year effect (AR(1) on c_t) is not tried, so "shock does not help
    held out" is about the independent-years form only; two further lines are three lines, not a population of data sets; the other
    two Schedule P lines (private passenger auto, product liability) are not run.
  *General:* none: three lines of business, one holdout ranking each. A target worth stating in general: a common year effect that is a
  *trend* (autocorrelated) cannot be learned by a shock form with independent years; what a credibility estimator can use of it is the
  trend, not ρ. Not added to PLAN.md Pending.
- S128. *[numerical]* **Is the year effect an AR(1)? CAS Schedule P workers' compensation, held out** (owner 2026-12-06).
    Section 4 of `runs/cas-schedulep.js` (S126/S127 output unchanged above it; `.out.txt` of all three lines regenerated, the first 112 lines
    identical). **Literature first** (literature §10c, §10d, §10av): a *common* AR(1) factor across risks in a credibility blend was not found
    (Rao-Yu 1994 and Pinquet have AR(1) per area or risk, areas independent; Ledolter-Klugman-Lee name the common trend as future work; Zehnwirth
    1985 gives the Kalman form), so the pieces are Goldberger's BLUP and a dynamic-factor covariance. **Model.** cov(eₛ, eₜ) = c φ^|s−t| for the common
    shock; for companies i ≠ j and *any* two years s (of i), t (of j) the exact centered product is
    E rᵢₛ rⱼₜ = C(s,t) − Σᵥ C(s,v) aⱼᵥ − Σᵤ aᵢᵤ C(u,t) + Σ aᵢᵤ aⱼᵥ C(u,v), linear in C, so each product carries nine numbers (one per lag) and
    (A, B, Q) suffice: c(φ) by weighted LS, profile over φ ∈ [-0.4, 0.98], weights 1/(VᵢₛVⱼₜ) as before, SE by bootstrap over companies (B = 100).
    A constant shock is annihilated by the centering, so the lag profile is a variogram γ(ℓ) = c(1 − φˡ). **Fit, AY 1988-96.** Independent years
    (φ = 0): c = 11.3e-3 ± 2.3e-3, weighted R² 1.7% (0.9% in the profile at φ = 0); AR(1): φ̂ = 0.98 ± 0.01 *at the grid edge*, ĉ = 268e-3 ± 70e-3
    (not identified apart from c(1 − φ) = 5.4e-3 ± 1.0e-3: a random walk, R² 6.1%; fixed φ = 0.9 gives 5.9%, 0.5 gives 3.7%); free variogram R² 6.5%.
    γ̂(ℓ) in 1e-3, ℓ = 1..8: -0.4 / 2.9 / 9.2 / 16.6 / 23.6 / 29.0 / 32.1 / 31.8 (SE 0.2 to 8.7), against 11.3 flat for independent years: a rising
    variogram (a trend), with a lag-1 value of zero that independent shocks cannot give. **Held out** (fit 1988..k-1, predict AY k, k = 5..9, Δ in %
    of BS MSE, stacked, premium-weighted, SE optimistic). Predictors: *cell AR* = cell-level BLUP over all companies' cells (levels τ², common AR(1)
    shock, per-company noise σ̃ⱼ² less the shock's share), target μ + uᵢ + e_k, so it forecasts e_k from the past shocks; *cell φ=0* the same with
    independent years; *AR blend* the mean blend with the AR covariance (no forecast); *BS+η* naive: BS plus η, the premium-weighted mean residual of
    the last training year. All companies: corrBS -4.5 ± 0.9, shock+sig -1.5 ± 0.7, AR blend -2.7 ± 0.7, cell φ=0 +4.2 ± 1.4, **cell AR -36.3 ± 6.5**,
    cell AR at φ = 0.9 -34.7 ± 6.4, **BS+η -41.4 ± 6.7**, corrBS+η -41.6 ± 7.1. Large third: cell AR -41.8 ± 8.3, BS+η -48.5 ± 8.6 (cell AR worse
    than BS+η by 13.1 ± 3.1 against corrBS); small half: cell AR -4.8 ± 3.5, BS+η -3.0 ± 4.0 (cell AR better by 1.8 ± 0.8); small third -8.6 ± 11.3
    against -4.0 ± 12.8. By year: all-company Δ for cell AR / BS+η is -30.5 / -44.6 (AY 1993), -80.7 / -85.4 (1994), -57.9 / -62.8 (1995), -24.4 /
    -27.2 (1996), **+9.2 / +12.4 (1997)**: the gain is the 1991-93 fall in loss ratios continuing, and it is gone in the one year the trend flattens
    (0.547 to 0.577). Other liability: ĉ = 3.7e-3 ± 3.9e-3, φ̂ 0.32 ± 0.29, R² 0.02%; all AR variants equal corrBS within 1 SE (cell AR -6.4 vs corrBS
    -6.8 in the small half); commercial auto: ĉ = 0, all AR variants equal corrBS (BS+η does no harm there either but gains nothing, +0.4 ± 0.6
    small half).
    (2026-12-23: true of corrBS with eq. (39)'s τ̂², which the AR variants also use; against today's default they differ by the τ̂² step alone,
    small half -7.7 ± 4.2 in other liability and +2.7 ± 0.9 in commercial auto. Still no gain from AR.) **Reading.** (1) The common year effect in workers' comp *is* autocorrelated, and the AR(1) form is the right shape for it:
    variogram rising, 4.4 points of weighted R² over independent years, so S127's "independent years" caveat is confirmed as the reason the shock
    form did not pay. (2) The held-out gain is large (cell AR -36%, 80% in AY 1994) but it is a *trend carry-forward*: a one-line recipe, BS plus last
    year's portfolio residual, does as well or better (-41%), so the AR(1) machinery (φ, c, K over cells) adds nothing to the large and middle
    thirds and only about 2 points in the small half. φ is not identified apart from c(1 − φ), so the fitted model is a random walk with the
    common shock carried at weight ≈ 1. (3) What it needs is the *last year's lag-10 loss ratios* (η is the mean residual of AY k-1 at development
    lag 10): in real time AY k-1 is immature, so this is the same cross-section design caveat as S126/S127, and now it decides the result: the
    forecast uses exactly the cells that are not yet available. (4) Where the common effect is a trend the gain is not a credibility gain
    (per-company levels): the cell φ=0 predictor, which removes year effects without forecasting, loses to BS (+4.2 ± 1.4); the AR part and
    the level part are separate. **Caveats.** One line of business with a trend that fits 1993-96 well; AY 1997 is the single out-of-trend
    year; φ at the grid edge; the same company recurs across folds (SE optimistic); BS+η is a stylized benchmark, not a recommendation (no
    shrinkage of η, no check that it survives a regime change); the cell BLUP has τ², c, φ plugged in, no uncertainty of them.
  *General:* partly: a common year effect that is a trend is not learned by independent-years K (confirmed here by the variogram),
  and the gain from forecasting it is carried by the *most recent common shock*, not by the covariance form. Open: the Goldberger
  form with Cov(x, e_k) = c φ^(k-s) (Step 3 of `notes/card-data.md`), where a negative per-period weight is the expected finding.
- S129. *[numerical]* **BS plus η in real time: workers' compensation, η from immature diagonals** (owner 2026-12-06).
    `runs/cas-realtime.js` (output `.out.txt`); `cas-schedulep-data.py … wkcomp lags` now also writes `data/cas-wkcomp-lags.csv` (every development
    lag 1-10, 132 companies x 10 AYs x 10 lags; the lag-10 file is unchanged). No literature search (none needed: same design as S128).
    **Design.** Pricing AY k at the end of calendar year k-1, AY s ≤ k-1 is known only at lag (k-1-s)+1. A diagonal-only η cannot be formed without
    development factors (the ten AYs give no estimate of the late ones), so η_a is the S128 residual on the lag-a *column* of the triangle:
    premium-weighted mean over companies of (loss ratio of AY k-a at lag a) − (company's premium-weighted mean of its lag-a ratios over AYs ≤ k-a);
    a = 1 is AY k-1 at its first lag (the newest information), a = 2, 3 are staler and more mature. Baseline BS unchanged from S128 (company means from
    lag-10 ratios of AYs 0..k-1; so BS keeps mature history it would not have for k-9..k-1, only η is made real-time). Scalings to lag-10 units:
    raw, ×f (pooled ratio of lag-10 to lag-a level), ×b (through-origin slope of the lag-10 residual on the lag-a residual over AYs 1..k-a). Held out
    as S128 (k = 5..9, stacked, Δ vs BS in % of BS MSE, SE optimistic).
    **Does the immature residual carry the year effect?** Yes. On the 59 companies valid in all ten AYs, the portfolio residual by AY at lag 10 is
    .111 .117 .148 .106 .043 -.085 -.104 -.120 -.085 -.009 (1988-97) and at lag 1 .017 .038 .064 .062 .027 -.024 -.029 -.048 -.045 -.025: correlation
    0.93, but the lag-1 swings are 1/2.3 of the lag-10 swings (slope through origin 2.29; lag 2: 1.33, lag 3: 1.25, lag 4: 1.11, lag 5: 1.17; correlation
    0.95 to 1.00). The level ratio lag 10 / lag a is 0.92-0.98 (incurred includes IBNR), so a *level* development factor does nothing; what is missing is
    the *amplitude* of the year effect, which incurred reserves understate early (the trend develops after the first year-end).
    **Held out, all companies / large third / small half.** S128's BS + η10: -41.4 ± 6.7 / -48.5 ± 8.6 / -3.0 ± 4.0. Real time: η₁ raw
    **-20.3 ± 2.8** / -23.5 ± 3.6 / -2.3 ± 1.7; η₁ ×f -20.1 (no change); η₁ ×b **-29.4 ± 6.8** / -34.4 ± 8.6 / +0.1 ± 4.1; η₂ raw -13.1 ± 5.3 / -15.4 / +2.8;
    η₃ raw +3.8 ± 5.3 / +4.5 / +6.7. So real-time BS + η still beats BS clearly (half of S128's gain unscaled, about 70% scaled), but only through the
    newest column. **Staleness vs immaturity** (η10 of AY k-a, infeasible, lag-10 values of older AYs): a = 2: -15.4 ± 6.4, a = 3: +19.2 ± 5.1; so most of the
    loss from η₂, η₃ is age of the information, not its immaturity (η₂ raw -13.1 vs infeasible -15.4); η₁'s loss against S128 (-20 vs -41) is the
    immaturity. By AY (all, Δ in %; S128 η10 / η₁ raw / η₁ ×b): 1993 -44.6 / -9.6 / -10.5; 1994 -85.4 / -43.7 / -78.1; 1995 -62.8 / -31.7 / -60.1;
    1996 -27.2 / -24.9 / -25.5; **1997 +12.4 / +3.2 / +19.9**. The scaled version tracks S128 in 1994-95 and amplifies the one out-of-trend year.
    **Caveats.** (1) b is estimated on lag-10 residuals of AYs up to k-1, not available in real time (fold b for a = 1: 1.09 (4 points), 2.3, 2.6, 2.5, 2.3);
    a real-time b would need the late development factors the ten AYs cannot give, so the scaled row is an upper bound for a recipe with factors
    from outside. (2) The BS baseline is the same optimistic one for all rows. (3) One line, one trend (1988-97), one out-of-trend year; SE optimistic
    (companies recur across folds). (4) The gain is still a trend carry-forward (S128), now of the first-year signal, i.e. an assumption that the year
    effect persists and that early incurred under-reports its size by a stable factor.
  *General:* partly: in the AR(1) / trend reading of S128 the usable real-time statistic is the most recent *immature* year effect scaled by an amplitude
  factor (here about 2.3 at lag 1), not the mature one; the Goldberger forecast Cov(x, e_k) = c φ^(k-s) then needs the covariance of the lag-a
  cell with the lag-10 shock (a loading λ_a on e_s, λ_1 ≈ 1/2.3), a development-dependent factor model. The cell model with loadings per cell is proved (Findings 74, 75); the gain itself is one triangle. Not added to PLAN.md Pending.
- S130. *[numerical]* **S129's amplitude scale without lag-10 values** (owner 2026-12-06). Section 3 of `runs/cas-realtime.js` (sections 1-2 and their
    output unchanged). **Design.** b_m = through-origin slope of the lag-m portfolio residual on the lag-1 residual over AYs s = 1..k-m (lag m of AY s
    is seen when s ≤ k-m; company means over AYs ≤ k-m in both columns): the amplitude of the year effect at lag m relative to lag 1, estimated only from
    cells known at the end of AY k-1. η₁ (S129) is multiplied by b_m, i.e. lag m stands in for lag 10 (a lower bound for it, since amplitude grows with lag).
    **Fitted b.** b₂ by fold k = 5..9: 1.11, 1.14, 1.74, 1.78, 1.75; b₃: 1.32, 0.88, 1.67, 2.03, 2.15; the lag-10 slope S129 used: 1.09, 2.32, 2.62, 2.46, 2.32.
    The slope on the mature column 'latest' (m = k-3, 3 points from the early, small-swing AYs 1988-91) collapses: 1.11, 0.88, 0.73, 0.35, 0.44.
    **Held out** (stacked, Δ vs BS in % of BS MSE, all / large third / small half): η₁ raw -20.3 ± 2.8 / -23.5 ± 3.6 / -2.3 ± 1.7; ×b₂ **-24.2 ± 4.6** /
    -28.1 ± 5.9 / -0.9 ± 2.9; ×b₃ -21.3 ± 4.9 / -24.8 ± 6.3 / +0.5 ± 3.4; ×b latest -16.5 ± 1.9 / -19.2 ± 2.5 / -2.8 ± 0.9; lag-10 slope (not available)
    -29.4 ± 6.8 / -34.4 ± 8.6 / +0.1 ± 4.1. By AY (all): ×b₂ -10.6 -48.6 -48.2 -30.5 +11.0 (1993-97), ×b₃ -12.5 -39.3 -47.0 -29.7 +17.0, raw -9.6 -43.7 -31.7
    -24.9 +3.2, lag-10 slope -10.5 -78.1 -60.1 -25.5 +19.9. **Reading.** (1) A leak-free scale recovers only about 4 of the 9 points between raw η₁ and the lag-10
    scale, and the difference to raw (a few points, SE 3-5, not tested paired) is not clearly separated from noise; the scale also costs in AY 1997 (+11 to +17
    against +3). (2) The amplitude gap (2.3 at lag 1) is only seen in full from lag-10 values that are not known when it is needed; the lag-2/3 slopes are
    biased low and grow as the trend years enter the fit. (3) So the real-time recipe that survives is the simple one: BS plus the raw lag-1 portfolio
    residual (-20 ± 3, with the smallest SE, large third -24 ± 4), with the amplitude correction left as an upside needing outside development factors.
    **Caveats.** As S129 (one line, one trend, one out-of-trend year, BS keeps mature history, SE optimistic); b_m is fitted on 1-8 points.
  *General:* none: nothing new: it supports S129's reading that the real-time gain is a trend carry-forward whose amplitude needs mature development information.
    Not added to PLAN.md Pending.

- S131. *[numerical]* **Chain ladder, Bornhuetter-Ferguson and Benktander with a fitted prior** (owner 2026-12-06; `notes/card-data.md`, "Bornhuetter-Ferguson and the
    unearned part"). `runs/cas-bf.js` (outputs `cas-bf.out.txt` incurred, `cas-bf-paid.out.txt` paid); workers' comp, `data/cas-wkcomp-lags.csv`. No new literature
    search (Benktander, Neuhaus, Mack 2000, Gisler 2006 are still to be checked and logged in `literature.md`).
    **Design.** Reserving backtest at the end of calendar year 1997: AY 1988+s is seen at lag a = 10-s; target the lag-10 loss ratio of each open AY s = 3..9
    (lags 7..1, 560 company-AYs), which the file holds. All inputs use only cells known at the cutoff. CL = X_a·F_a with pooled premium-weighted link ratios;
    BF = X_a + (1 - 1/F_a)·prior; GB = X_a + (1 - 1/F_a)·BF. Priors: A = company BS (`E.fitBS`) on the CL-developed ultimates of its earlier AYs 0..s-1
    (no hand-set loss ratio); B = portfolio mean of the same (classical market loss ratio); C = company BS on all other AYs. Premium-weighted squared error,
    Δ vs CL in % of CL MSE ± SE (optimistic: companies recur across AYs; AY 1997 is the single out-of-trend year of S128).
    **Incurred is degenerate.** Pooled F_a is 0.94-1.0 (incurred carries IBNR; S129's level ratio 0.92-0.98), so the unreported share 1-1/F_a is about 0 or negative:
    CL = BF = GB = reported (Δ within ±1.5%), and the CL weight Z* is not identified. Incurred ratios cannot say anything about BF; use paid.
    **Paid** (F_a 4.11, 1.87, 1.42, 1.23, 1.14, 1.09, 1.06 for a = 1..7; p_a 0.24, 0.54, 0.71, 0.81, 0.88, 0.92, 0.95). Held out, Δ vs CL (CL MSE x1e4 in brackets):
    a = 1 (375): BF(A) **-41 ± 26**, BF(B) -34 ± 27, GB -41 ± 22; a = 2-3 (107): BF(A) +4 ± 16, GB(A) -9 ± 7; a = 4-6 (15): BF(A) **+39 ± 14**, BF(B) +39 ± 11,
    BF(C) +31 ± 14, GB(A) +1 ± 2; a = 7-9 (4): all within ±7. All lags (MSE dominated by lag 1): BF(A) -18 ± 15, GB(A) **-26 ± 12**, 50/50 CL-BF(A) -21 ± 9.
    By AY (BF(A)): 1991 +4, 1992 +9, 1993 +58, 1994 +40, 1995 +25, 1996 -5, 1997 -41. **Reading.** (1) The classical trade-off shows: BF wins where little is
    developed (CL multiplies a noisy first-year value by 4.1) and loses where most is developed and the prior is wrong. (2) The company prior (A, C) is not
    better than the market mean (B) here (-41 vs -34 at lag 1, 39 vs 39 at lags 4-6; differences inside the SE), because the BS prior from older years
    lags the 1993-95 downturn; the credibility of the prior is not the weak spot, its time level is (S128). (3) GB, a fixed BF/CL mix with weight p_a on CL, is never
    clearly worse than CL and takes most of BF's lag-1 gain; the ex post best CL weight is Z* = 0.13, 0.44, 0.76, 0.97, 1.08, 0.96, 0.78 at a = 1..7, i.e.
    close to p_a at lags 1-3 and about 1 at lags 4-6: the BF/CL weight rises with the developed share, as the BLUP structure predicts, but Z* is ex post and
    not a forecast. **Caveats.** One line, one cutoff, one out-of-trend year; paid at lag 10 is the target (tail factor 1, no tail development); pooled link
    ratios, no company-specific development; the BF prior is a plain BS of CL ultimates, not the joint fit of the S131 plan (levels m_a, amplitudes λ_a, τ², σ², φ),
    which is not built; unearned premium not touched (no monthly premium in the file).
  *General:* partly: BF, CL and GB are points of one linear family indexed by the weight on the observed development, and the best weight is a covariance ratio (proved, Finding 76, `Benktander.bestZ_eq`, and in the cell model `Factor.benktander_bestZ`); that the data's best weight rises with the developed
    share is one triangle, ex post, not a forecast. Not added to PLAN.md Pending.

- S132. *[numerical]* **Finding 78's rank-one forms against pooled MINQUE, on simulated triangles** (owner 2026-12-06; *exploration*: no practitioner has asked for it, it
    tests which of two proved estimators one would use). `runs/pooled-minque.js` (output `pooled-minque.out.txt`, 4000 draws, common random numbers). No new literature search.
    **World** = the pooled model of Finding 78: X_jt = μⱼpₜ + λⱼFₜ + uⱼ + e_jt on the cells j + t ≤ N, F an AR(1) path (Γ₀ = φ^|t-s|, φ known) times γ = 1.5, Var u = τ² = 0.5,
    Var e = c + s²/wⱼ with c = 0.8, s² = 100; exposure eⱼ = 100(1.05)^j, λⱼ = eⱼ/100, wⱼ = eⱼ (one volume per accident year), μⱼ = 0.7 eⱼ, pₜ ∝ (t+1)·0.6^t summing to 1 (p₀ = 0.16-0.19);
    normal noise (the estimators are distribution-free, the simulation is not). **Estimators**: (a) Finding 78's four rank-one forms (`Factor.triForms`), (b) MINQUE with prior W = I
    on the observed cells, (c) MINQUE with W = the true table (an oracle, what REML would approach); all three Henderson III, θ̂ = H⁻¹(XᵀQₖX). The plug-in Ẑ = p·Ĉov(V,R)/((1-p)·V̂ar R)
    reads the fitted table (row N: one seen cell, p = p₀; row N-1: two). Exact variances of θ̂ use Cov(qₖ,q_l) = 2 tr(QₖΣQ_lΣ) + 4 mᵀQₖΣQ_l m (symmetrized Q); the Monte Carlo sd agrees to
    1.00 ± 0.03 and the means to within noise (all three unbiased, as proved).
    **1. The four estimates (relative RMSE = sd / true value, exact).** N = 7: rank-one 23, 122, 104, 361 for (γ, c, s², τ²); MINQUE(I) 1.05, 11.7, 10.3, 9.4; MINQUE(true) 0.79, 8.2, 7.3, 5.3.
    N = 5: 27 / 200 / 171 / 399, 1.3 / 21 / 18 / 26, 1.1 / 16 / 14 / 18; N = 10: 20 / 81 / 68 / 341, 0.88 / 6.8 / 6.2 / 4.2, 0.60 / 3.9 / 3.6 / 1.9. The order rank-one ≫ MINQUE(I) > MINQUE(true)
    holds for every parameter, every N and every one of 7 variations (g = 1-15%, φ = 0, 0.9, noise ×0.25, ×4). Only MINQUE is free of the level: scaling all four variances by κ
    leaves its RMSE unchanged (κ = 0.25 and 4 give the same numbers), while the rank-one forms get 2 x worse at κ = 0.25 (γ 46, c 239) and 2 x better at κ = 4 (12, 66): their
    variance carries a term m_x² Var(contrast) from the cell's own mean (`QD = 0` but `DᵀQ ≠ 0`). Even MINQUE is poor at N ≤ 7: ĉ and ŝ² are 7-20 x their size (c and s²/w differ only through
    the volumes, 5% apart), 36-50% of them are negative; γ̂ is the one that works (RMSE about 1, φ = 0.9: 1.2-1.6 since the factor is then harder to separate from the level). At g = 1% (volumes nearly
    equal) the MINQUE RMSE of c and s² is 54 / 44 (N = 7), 5 x worse than at g = 5%; at g = 15% it is 5.5 / 5.4.
    **2. The denominator** (newest year N, P(V̂ar R ≤ 0)): rank-one 49-52% at every N (the estimate is a coin flip: its noise is the level times the contrast), MINQUE(I) 38 / 25 / 12 / 4.8 / 1.9 / 0.7%
    for N = 5..10, MINQUE(true) 33 / 16 / 6.2 / 1.9 / 0.7 / 0.3%; year N-1: MINQUE(I) 46 / 36 / 21 / 8.1 / 3.1 / 0.8%, true prior 42 / 26 / 9.9 / 3.2 / 1.0 / 0.4%, above the newest year up to N = 9. P(Ĉov ≤ 0) is 40-55% for MINQUE(I) at every N
    (and 17-26% for the true prior at N ≥ 9): the covariance is the weak part, not the variance. g = 1-2% raises P(den ≤ 0) at N = 7 to 17 / 15% (from 12%), g = 15% lowers it to 1.6%.
    **3. The plug-in Ẑ against fixed weights** (excess MSE of the blend at Ẑ clipped to [0,1] over the best blend, `r((1-p)/p)²(Z-Z*)²` against `v - c²/r`; a non-positive V̂ar R falls back to BF).
    Newest year, N = 7: Z* = 0.269, p = 0.172; BF 10.8%, CL 80%, **Benktander Z = p 1.4%**, rank-one 38%, MINQUE(I) 23%, MINQUE(true) 16-17%. The same ordering at every N (N = 10: BF 8.9%, Z = p 1.8%,
    MINQUE(I) 12.6%, MINQUE(true) 6.9%) and for year N-1. **The plug-in never beats the best fixed weight in the worlds visited**: Z* is close to p here (Mack's scaling is nearly true when
    the factor is only moderately autocorrelated), so Benktander is almost optimal; with φ = 0.9, Z* = 0.73 / 1.10 and the best fixed weight is CL (9.4% / 0.7%), the plug-in
    23-31% (newest) and 26-36% (N-1) beats BF and Benktander (68 / 86% and 40 / 37%) but not CL. The median of Ẑ given V̂ar R > 0 is low for MINQUE at N ≥ 7 (0.1-0.2 against Z* 0.27-0.30; the ratio is biased) and 1.1-1.6 for the rank-one forms.
    **Caveats.** One world family: the signal-to-noise (cell mean 11 against noise sd about 1.4), the 5% volume spread and Z* ≈ p are choices, not data; the loadings, the pattern and φ are given;
    normal noise; every variation changes one setting at N = 7. The "true table" prior is an oracle. The rank-one forms of Finding 78 are not translation invariant on the left; a better hand-picked set
    (invariant on both sides, e.g. products of two contrasts) is not tried. No clipping or shrinkage of Ẑ towards p (the obvious practical fix) is studied.
  *General:* partly (Finding 80). The level dependence of the rank-one forms and the level freedom of MINQUE are statements for every world (Lean targets in Finding 80); the sizes
    (RMSE multiples, P(den ≤ 0), plug-in against Z = p) are a ranking in the worlds visited. Not added to PLAN.md Pending beyond one line on the reserving view.

- S133. *[numerical]* **The plug-in Ẑ in worlds with Z* far from p** (2026-12-06; *exploration*, the open test of Finding 80: "Ẑ never beats Z = p" was seen only in worlds with Z* ≈ p).
    `runs/pooled-zhat-far.js` (output `pooled-zhat-far.out.txt`, 4000 draws), the S132 machinery (`runs/pooled-minque.js`, now also a module; its own output unchanged) with the four moments
    (γ, c, s², τ²) set per world, φ = 0.5 unless said, g = 5%. No new literature search.
    **Worlds** (Z* for the newest year / year N−1 at N = 7; p = 0.17 / 0.38): noise-dominated c = 10 (Z* 0.07 / 0.16), volume-noise s² = 1000 (0.09 / 0.20), level-dominated τ² = 20 with weak
    factor γ = 0.1 (1.34 / 1.75), persistent strong factor γ = 20, φ = 0.9 (0.96 / 1.28).
    **Z* ≪ p:** Ẑ (MINQUE, either prior) has excess 16-42% (N = 7) and 10-22% (N = 10) of the best blend's MSE, against BF 1.2-4.8% and Z = p 0.1-3.7%: the claim holds; its median is near 0
    (it finds the right side) but its spread is large (q10 of −1 to −5) and P(Ĉov ≤ 0) is 50-58%.
    **Z* ≥ 1:** MINQUE(I) Ẑ clipped to [0, 1] has excess 15-629% against Z = p 53-1318% (in every case lower): **it beats Benktander by far**, so Finding 80's claim is false here. It never beats CL, and cannot:
    a weight clipped at 1 is never closer to a Z* > 1 than 1 is. With the upper clip removed, MINQUE(I) Ẑ beats every fixed weight in the level-dominated world at N = 10
    (58 / 75% against CL 624 / 214%) and for year N−1 at N = 7 (146% against CL 306%), not for the newest year at N = 7 (149% against 67%; with the true prior 552%: a rare huge Ẑ from a small
    V̂ar R); in the persistent-factor world CL (0.2-11%) stays best against MINQUE(I) 15-40%, while the oracle prior gets 0-1%.
    **Caveats.** Four worlds, chosen to put Z* far from p; normal noise; the level-dominated world has a level variance 40 x S132's; "unclipped above" is not a rule a practitioner would use
    blindly.
  *General:* partly: the clip statement is general (projection onto [0, 1]: if the best weight lies outside [0, 1] the clipped weight is never better than the nearest end, BF or CL; if inside, clipping never hurts);
    the rest is a ranking in four worlds. Finding 80 updated. *Correction 2026-12-23:* this holds for a fixed Ẑ or one independent of the two rates; for a Ẑ from the same data there is no statement.

- S134. *[numerical]* **Shrinking the pooled plug-in Ẑ towards Benktander's p** (2026-12-06; *exploration*, the "shrink or clip Ẑ" left open by Finding 80 and S133).
    `runs/pooled-zhat-shrink.js` (output `pooled-zhat-shrink.out.txt`, 4000 draws; REML step 1000), the S132 machinery with MINQUE W = I, N = 5..10, rows N (one seen cell) and N−1. Worlds: S132 base
    (Z* ≈ p) and φ = 0.9 (Z* 0.4-1.1 above p), S133's noise-, volume-noise-, level-dominated and persistent-factor worlds. Z_k = p + k(Ẑ − p), k on a grid 0..1 step 0.05; a non-positive V̂ar R gives
    Ẑ := p (the S133 convention, BF fallback, is printed at k = 1 as a check: it reproduces S132's 23.0% at N = 7). Excess MSE of the blend over the best blend, `r((1−p)/p)² E(Z_k − Z*)² / (v − c²/r)`.
    Three versions: clipped to [0, 1], clipped to [0, 2], unclipped. No new literature search.
    **1. Best k per world** (clipped grid): **0** in the base world and in the two noise-dominated worlds (every N, both rows; a few 0.05); **1** in the level-dominated world (N ≥ 5, both rows) and the persistent-factor
    world (N ≥ 5, newest year and N−1); **0.5-0.7** for N = 5-7 and **1** for N ≥ 8 when φ = 0.9 (Z* − p = 0.4-1.0). It is a switch, not a slope: the grid minimum sits at an end except where Z* − p ≈ 0.4-0.8.
    Unclipped: best k is 0 almost everywhere (the mean square is dominated by rare huge Ẑ: ratio of two noisy estimates; `5·10⁴ %` at k = 1) and only 0.75-1 in the level-dominated world at N ≥ 8 (Z* − p ≥ 1.3);
    the [0, 2] clip behaves like [0, 1] below k = 0.5 and is worse at k = 1. The unclipped numbers are not a rule one could use.
    **2. A single k (say 0.5)**: where Z* ≈ p, 2.1-4.9% (base, both rows, all N) against Z = p 0.0-1.8%: at most 3 absolute points but 2-10 x the ratio; k = 0.1 gives 2.5-3.2 at N = 7. Where Z* ≪ p (noise-dominated):
    3.2-13% against Z = p 0.1-7.7%. Where Z* ≥ 1 (level-dominated): 462-784% against Z = p 647-1318% and k = 1 186-630%: k = 0.5 keeps 25-40% of the gain over Z = p (N = 7 newest: Z = p 777, k = 0.5 501, k = 1 189).
    **No single k is good at both ends**: the shrinkage line pays Ẑ's noise in proportion to k² and its gain in proportion to k, so the interior is dominated by the better end.
    **3. Dependence on N and on Z* − p**: the best k is a function of the signal Z* − p (≈ 0 for |Z* − p| ≤ 0.15, ≈ 1 for Z* − p ≥ 0.9), with N entering through the spread of Ẑ (shrinking with N: P(V̂ar R ≤ 0) 38 → 0.7%): in the φ = 0.9 world the best k
    rises from 0.5 (N = 5, Z* − p = 0.4) to 1 (N ≥ 8, 0.6-1.0). It is not the same k for the newest year and N−1 (larger signal in N−1, smaller spread in V̂).
    **4. Data-driven k̂ = d²/(d² + V̂)** (d = Ẑ − p, V̂ delta method from the same MINQUE fit: gradient of p Ĉ/((1−p)R̂) times Cov(θ̂) = H⁻¹ C H⁻ᵀ, C_kl = 2 tr(Q_k Ŝ Q_l Ŝ); exact normal theory; no level term because Q m = 0): **available and stable** on all 72 world × N × row
    cells (V̂ never < 0; no extra failures beyond V̂ar R ≤ 0), but it is blind to the tail: its median (1.15 at N = 7 base) matches the IQR-based variance of Ẑ (1.28), the Monte Carlo variance is 387 (rare huge Ẑ). Median k̂ 0.1-0.15 (newest) and 0.1-0.4 (N−1) where Z* ≲ p,
    0.9-0.97 where Z* ≥ 1, 0.6-0.75 in the persistent world: it moves in the right direction. Excess (clipped, newest year, N = 7): base 11.3 (positive-part version 7.3) against Z = p 1.4 and k = 1 16.2; level-dominated 211 (247) against Z = p 777, k = 1 189;
    persistent 37.7 against 83.5 / 36.7. So k̂ ≈ k = 1 where Ẑ pays, and 4-8 x Z = p's excess where it does not: it is the James-Stein compromise, never the best of the two ends. A pretest (use Ẑ only if |d| > t √V̂, else Z = p) with t = 2 is better in the null worlds (base N = 7 newest 5.7, noise 9.1 against Z = p 1.4 / 2.8) and worse where Ẑ pays (level N = 7 312, persistent 51 against k = 1 189 / 37); t = 1 sits in between.
    **5. One REML-style step** (MINQUE re-run with W = fitted table, parameters floored at 1% of the largest): P(V̂ar R ≤ 0) falls in the base world at N ≥ 7 (10.3 → 5.7%, 0.9 → 0.1% at N = 10) and k = 1 excess 22.8 → 16.9, 12.1 → 7.0; it rises slightly in the noise-dominated world (18.0 → 20.3%, excess 37.1 → 44.0) and does nothing in the level-dominated one (153-234 → 155-222). Small and
    mixed: not part of any recommendation; the iteration to convergence is not tried.
    **What is proved / numerical.** Nothing new is proved. A clean statement emerges (Lean target T3, not proved here): for any Ẑ with `E(Ẑ − p)² < ∞`, the MSE of the blend over `k` is a parabola with minimum at `k_opt = (Z* − p) E(Ẑ − p) / E(Ẑ − p)²`; if Ẑ is unbiased for Z* with variance V, `k_opt = δ²/(δ² + V)`, `δ = Z* − p` (the James-Stein factor, with the true δ in place of d). Here Ẑ is a ratio of two estimated quadratic forms, biased towards 0 (median 0.13 for Z* 0.27 at N = 7) and heavy-tailed, so `E(Ẑ − p)²` is dominated by the tail and the unbiased form does not apply; that `E(Ẑ − Z*)² = ∞` for the unclipped plug-in (the density of R̂ at 0 is positive) is expected, not shown.
    **Caveats.** Six worlds, normal noise, one MINQUE prior (W = I), the pooled model with given loadings; the grid minima in the null worlds are k = 0 by a wide margin, in the interior worlds (φ = 0.9) flat within 2-5 points; the REML step is one iteration. The Z* ≥ 1 gain of k = 1 over Z = p is large but CL (Z = 1) is still better at N ≤ 7 for the newest year there (5-67% against 189-237%), so a practitioner who can tell Z* ≥ 1 would take CL.
  *General:* the k_opt formula is for every Ẑ with second moment (T3); the best-k pattern (end points) and the sizes are a ranking in six worlds. The formula needs a Ẑ independent of the blended pair. *Correction 2026-12-23:* for an unbiased Ẑ with noise it gives `δ²/(δ² + V)`, `δ = Z* − p`, strictly between 0 and 1 unless `δ = 0`. So "the best k is 0 or 1" (Finding 81's title) is a pattern of these worlds, not a law.
- S135. *[numerical]* **Is γ̂ stable? The gate of the joint (μⱼ, σⱼ²) blend as an app option** (2026-12-06; *exploration*, PLAN Pending "Finding 68 proved",
  notes/variance-blend.md §7; Finding 82). `runs/gamma-stability.js`, output `gamma-stability.out.txt` (1000 draws per cell). γ̂, κ̄̂₃ from `jointFit`
  (S114: the linear moment equation E[(X̄ⱼ − μ̂)(σ̂ⱼ² − σ̄²)] = γ + κ̄₃/Wⱼ, κ̄₃ ≥ 0, |γ| ≤ τ̂β̂). Rule set by the owner: unstable if sd(γ̂) > mean(γ̂) at J ≤ 20.
  **(R-f) Regions world where variances follow means** (the best case for γ̂: λⱼ gamma CV 0.5, common Lomax(5) severity, λ̄ = 0.05 per unit volume,
  engine volumes with spread 1; true γ = m₁m₂Vλ, τ² 3.9e-5, γ 2.6e-5, about 0.05 × volume expected claims per region-year), J = 10, 20, 30, 50, T = 3, 5,
  volume 50, 200, 1000: **sd(γ̂)/mean(γ̂) is 1.27–2.71 at J ≤ 20 (all 12 cells above 1)** and 0.91–1.95 at J = 30–50 (only T = 5, J = 50, volume 200 and 1000 reach
  0.95 and 0.91); **P(γ̂ ≤ 0) 35–69% at J ≤ 20**, 27–47% at J ≥ 30; median γ̂/γ 0.00–0.71 (J ≤ 20), 0–0.90 (J ≥ 30), 10–90% range up to 1.3–2.9: biased low and wide.
  More volume does not help (J = 50, T = 3: sd/mean 1.95 at volume 50, 1.20 at 1000; the mean of γ̂ falls from 1.2γ to 0.56γ). κ̄̂₃ = 0 in 1–26%. τ̂² = 0 in
  up to 15% (J = 10, volume 50).
  **(R-0) the engine's own Regions world** (levels and noise drawn separately, γ = 0): P(γ̂ ≤ 0) 48–75% (a coin flip around zero, as it should be), τ̂² = 0 in up to 38% (T = 3, volume 200, J = 10).
  **(D) Development world** (`app/development.js`; cohort = accident month, J = S = 10–50, observations = the three covers at the latest lag as ratios to the expected pattern): the world has
  no cohort-level mean or variance heterogeneity (μₛ = 1, level shocks iid per month and cover), so γ = 0, τ² = 0 and nothing is there to estimate; γ̂ ≤ 0 in 75–86%, τ̂² = 0 in 39–47%,
  κ̄̂₃ fills the covariance with noise. A cohort in this world is better a slice (cover × layer), only nine of them.
  **Verdict.** γ̂ is not stable at typical J in any cell visited, even where the model is exactly right (variances follow means). No app option "Joint level and variance blend" and no Decide-panel
  entry; the S86/S126 gain on small cohorts (−7 ± 2%) is per-company variances, which the app's existing κ and own-variance fits already deliver. (Corrected 2026-12-23: not in S126's data with today's default τ̂², +1.4 ± 3.3 % instead of −6.8 ± 1.8.) **Caveats.** One true γ > 0 world family (frequency
  heterogeneity, CV(λ) 0.5, α = 5); J = 50 is the largest tried, so the cutoff for stability is between J = 50 and larger; a log or power form (S114's parked step) or a prior on ρ = γ/(τβ)
  might stabilise it and is not tested here.
  *General:* a ranking in the worlds visited: the plug-in's instability at J ≤ 20 is not a statement about every world. A closed form for the relative noise of γ̂ (from the variance of the product (X̄ⱼ − μ̂)(σ̂ⱼ² − σ̄²)) is the general target, not derived here.
- S136. *[numerical]* **A standard error for every ultimate, and its calibration** (owner 2026-12-07; PLAN-ultimates U4, first half; `notes/ultimate-se.md`,
  Finding 88). `runs/ultimate-se.js`, output `ultimate-se.out.txt` (1000 draws per simulated case, 250 at S = 36). Methods: `mack` (Mack 1993, raw σ_k², tail rule),
  `macks` (σ_k² log-linear in k), and one delta method for `cl`, `bf`, `gb` (Development.estimate's CL, Cape Cod BF, Benktander Z = p) under the additive model
  E[X_sk | U_s] = U_s y_k, Var = w_s σ²|y_k|, Var U_s = ν² w_s² (σ², ν² fitted from the triangle; no hand-set number). Cells: share of |error| ≤ 1 SE / ≤ 2 SE
  (normal 68/95%) and rms(error/SE).
  **(a) Development world, target the realized cumulative at month S** (future increments drawn from the same model).
  One cover (Liability; and Liability · Excess, noisy and slow): `cl`, `bf`, `gb` 65–68% / 93–95% at ages 1–3, 4–9 and 10+, 64–69% / 94–95% per accident
  year (sum of months, SE from the full covariance), rms z 1.03–1.22. `mack` 67–69% / 94–95% up to age 9, **56–57% / 82–83% at age 10+** (σ_k² of the last
  ages from one or two pairs; rms z explodes), `macks` worse there (50% / 81%). Same picture without level shocks (levelSd 0).
  Total of the three covers (one triangle): `mack`, `macks`, `cl` 41–49% / 73–80%, `gb` 44–58%, `bf` 60–67% / 89–94%; S = 36 the same (CL-type 35–54%);
  level-dominated world (levelSd 0.4, noise 0.1) CL-type 23–42%, `bf` 59–68% / 90–95%. **The total as the sum of the three covers, each fitted with its own
  SE** (ultimates and covariances added, covers independent): every method 65–69% / 94–95% except Mack's tail (58% / 85%).
  Correlation of errors of neighbouring months, model (mean over draws) / realized (over draws): months 6–7 0.22–0.28 / 0.24–0.28 (CL-type), BF 0.07–0.25 /
  0.08–0.23; months 12–13 0.10–0.15 / 0.11–0.20; newest two 0.03–0.09 / 0.04–0.11. The correlation is parameter error (shared pattern and ρ̂), small for the
  newest periods and about 0.2–0.3 for the middle ones.
  **(b) CAS Schedule P workers' comp, 65 usable companies cut at the 1997 diagonal, target the lag-10 value** (not final; 3 companies skipped for incurred, 7 for
  paid: a non-positive lag-1 value). Incurred (barely develops): delta methods 73–74% / 92–94% at lags 1–3, then too wide (90% / 97% at lags 4–6, 97–98% / 99–100%
  at 7–9), company totals 71–72% / 94%; Mack 45–54% / 72–79%. Paid: delta methods 43–47% / 75–80% at lags 1–3, 53–57% / 82–87% at 4–6, 69–70% / 88–89% at 7–9,
  rms z 1.7–1.9; Mack 39–47% / 63–72%; company totals 23–39% / 61–65%. Realized correlation of neighbouring years' z-scores 0.47–0.61 against the model's 0.18–0.32
  (Mack incurred −0.20, dominated by its tail outliers).
  **Verdict.** The delta SE is calibrated on its own assumptions for all three methods, per period and per accident year, with the correlation right; Mack's
  raw tail is not. Two ways to fail: a slice mixing parts with different patterns and independent shocks (fit the parts, Finding 88), and real data with a common
  factor across accident years (CAS paid: SE about 1.8 x too small, correlation about twice the model's). **For the display (U4 second half):** show the delta SE
  for CL, BF, Benktander on simulated slices fitted per cover (or finer); on public data show it with the CAS coverage beside it, not as calibrated. **Caveats.**
  One simulated family (lognormal level, normal noise, variance ∝ pattern: the delta model's own form, so (a) tests the estimation, not the model); the CAS target
  is the lag-10 value; the per-company Pearson correlations pool companies of very different sizes.
  *General:* partly: the closed form of the process + prior error (proved in Lean: `Benktander.errVar_noise_add`) holds in every world with those moments; the coverages are
    a ranking in the worlds and data visited.

- S137. *[numerical]* **Estimated ultimates as pricing data: Finding 89's table by simulation, fitted, and a CAS hold-out** (owner 2026-12-07; PLAN-ultimates U5 study;
  `notes/ultimates-pricing.md` §6, Finding 89). `runs/ultimates-pricing.js`, output `ultimates-pricing.out.txt` (2000 draws per case, 8 s).
  **World:** R = 20 portfolios (R = 6 as a check), the §6 patterns (10 years incurred/paid, 3 years incurred/paid; the oldest year's maturity is the known tail
  anchor), increments U·y + √(σ²y)·z, U = Θ + δ, Θ ~ (1, 0.1²), κ = σ²/τ² = 1, 3, 10, w = 1; δ ~ (0, ν²) with ν = 0 (§6) or 0.15 (the Development world's levelSd, additive
  instead of lognormal). Target Θ of each portfolio, MSE of the price over portfolios and draws, ratio to the oracle (CL loss ratios, volume w·p, true parameters).
  Treatments (all credibility-weighted with the assumed covariance diag(v) + τ²11′): `cl` (volume w·p, v = ν² + σ²/(wp)), `exact` (the same ultimates, v = ν² + σ²/w),
  `exactR` (as exact, ν², σ², τ² refitted from the ultimates), `bfExt` (BF with an external prior, v = ν² + σ²/w + MSE_BF), `bfCC` (BF with the portfolio's own Cape Cod prior,
  MSE_BF plus (1 − p)²σ²/Σwp), `mature` (years with p ≥ 0.99 only), `coll` (collective mean). Modes: *closed* (formulas), *known* (Monte Carlo, true parameters), *fit*
  (pattern: pooled chain-ladder factors of all R triangles; ν², σ² by moments from the within-portfolio spread, τ² and m by DerSimonian–Laird on the portfolio means; the
  external prior is the fitted collective mean), *own* (pattern from the portfolio's own triangle).
  **(1) Known parameters reproduce §6.** The closed form gives the note's "as exact" and "BF external prior" columns to two decimals in all 12 rows; the Monte Carlo is within 0.01
  of it. Cape Cod: my reading of §6 (parameter error (1 − p)²σ²/Σwp added to MSE_BF) gives 1.00–1.03, the note's column 1.00–1.04 (3 years paid κ = 1: 1.02 against 1.04; no
  variant of the formula matched all rows; the note's script was not kept). As exact 1.05–1.99, BF external prior 1.01–1.54 (ν = 0); with the year shock ν = 0.15 they shrink
  to 1.01–1.45 and 1.01–1.29 (the year effect is common noise to every treatment), the order stays.
  **(2) Estimation costs more than the treatment choice, and removes the clean order.** Fitted (pooled pattern, κ̂), the CL w·p price is 1.03–1.30 of the oracle for 10-year
  histories (κ̂ median 0.9× the true one, pattern error < 1% at every age: the pooled pattern is not the problem) and **1.4–2.1 for 3-year histories** (1.4–2.3 with the year shock): with three
  years per portfolio and R = 20, τ̂² = 0 in 25–47% of draws for incurred and 70–77% for paid (ν = 0; 33–44% and 65–70% with the year shock). Among the four treatments CL w·p is best in 11 of
  30 fitted cases, BF with an external prior in 11, Cape Cod BF in 6, as exact in 2: the order of the known case survives only for long histories (10 years) at κ ≤ 3, and BF's fitted
  advantage at short histories and high κ is the collective prior doing the shrinking that τ̂² fails to do (at 3 years with κ = 10 the collective mean alone beats the fitted CL w·p,
  1.5 and 1.9 against 1.6 and 2.1 (ν = 0), and BF with an external prior beats both). Refitting κ from the ultimates (`exactR`) lands within 0.15 of `exact` at 10 years, up to 0.35 at 3 years, in
  either direction. Pattern from the portfolio's own triangle (10 years, κ = 3, ν = 0): CL w·p 1.20 (incurred), 1.45 (paid), as exact 1.38, 2.93 against 1.08, 1.13 and 1.18, 1.82 with the pooled
  pattern: the pattern should be pooled. R = 6 portfolios: fitted CL w·p 1.13–2.4 (10 years 1.13–1.37): κ̂ is the weak part, not the treatment.
  Mature years only (throwing the young years away) is 1.6–3.6 of the oracle at 10 years, never better than CL w·p there, and is the collective mean at 3 years (no year is mature).
  **(3) CAS Schedule P workers' comp** (57 paid / 61 incurred companies with positive cells; cuts c = 6–9 accident years, ultimate := the lag-6 value, price accident year c+1,
  premium-weighted MSE of the loss ratio; lag 8 with c = 8, 9 the same picture). *Incurred* (p̂ of the newest year 0.92–0.97): CL w·p, as exact, BF all within 0.4%;
  mature only +3.7 ± 3.4 (×10⁻³, MSE 48.9); the collective mean alone is not distinguishable (−3.6 ± 8.1). *Paid* (p̂ of the newest year 0.25): MSE (×10⁻³) CL w·p 32.4, **as exact 31.9
  (−0.43 ± 0.18), as exact refitted 31.7 (−0.65 ± 0.22)**, BF Cape Cod 38.0 (+5.7 ± 1.7), BF with the collective prior 39.1 (+6.8 ± 2.1), mature only 47.5 (+15.2 ± 4.7),
  collective only 44.0 (+11.7 ± 5.5). So on real paid data BF double-shrinking costs 17–21%, as in §6's direction, but treating the ultimates as exact is not the costly mistake:
  it is 1–2% *better* than the exact-volume rule, by 2.4–3 paired s.e.
  **(4) The reversal has a closed-form mechanism: persistent year effects.** Closed form (`closedAR`, ν = 1.5τ): year effects AR(1) with correlation φ between neighbouring
  accident years, target the next year's level Θ + δ_next, the same exchangeable pricing step, ratio to the BLUP that knows φ. At φ = 0 the §6 order (CL w·p 1.00, as exact 1.00–1.13); at φ = 0.9 as exact beats CL w·p in 7 of 9 cases (two ties; paid 10, κ = 1: 1.07 against 1.19; incurred 10, κ = 1: 1.27 against 1.35),
  both exchangeable prices lose 4–35% to the oracle, and BF is 1.04–1.86. At 10 years the oracle puts 0.19–0.69 of its weight on the newest 3 accident years (0.11–0.25 without persistence). The volume w·p is a statement about *noise* and stays exact for every
  covariance of the levels (Finding 89 (ii)); what an exchangeable pricing step misses is the **recency tilt** of K_level, and treating young years as exact tilts towards recent
  years by accident. Whether the CAS paid reversal is this effect (and not a calendar-year or trend factor, or the lag-6 target) is a hypothesis, not tested here.
  **Verdict.** Finding 89's exact statements stand (known pattern and parameters; the Monte Carlo is the same Core formula). Its numerical reading ("as exact costs 61–99% on
  paid, never treat young years as exact") holds in the exchangeable world with known parameters; it is **not** a ranking that survives fitted parameters, short histories, or
  persistent year effects. **Caveats.** One simulated family (normal noise, additive year shocks, equal volumes, variance ∝ pattern: the model's own form, so the fit tests estimation, not the
  model); CAS companies differ by 100× in premium and the "ultimate" is lag 6 or 8, not final; 4 cuts overlap in data (paired s.e. over companies, not over years); the external prior of
  BF is the collective's fitted mean in the fits and the CAS run, the true mean in the known runs.
  *General:* partly: the known-parameter statements are proved (Core, Finding 89); the fitted and CAS orderings are rankings in the worlds visited. Open: price with the Core BLUP whose covariance has a fitted year-persistence (no hand-set number); state its excess over
    the oracle as a quadratic form in the weight error for the fitted weights (`Core.predMse_sub_blup_le_of_misspec`) and test on CAS paid whether it beats both the exchangeable chain ladder and as exact.

- S138. *[numerical]* **A fitted year-persistence in the pricing step: simulation with AR(1) year effects and the S137 CAS hold-out** (owner 2026-12-07; PLAN-ultimates U5 target T7;
  Finding 89, S137). `runs/ultimates-persist.js`, output `ultimates-persist.out.txt` (1000 draws per case, 100 s; imports `closedAR`, `fitHier`, `treatments` from S137).
  **Method.** Price = the Core BLUP `m + ℓᵀK⁻¹(L − m)` of *next year's* level from the portfolio's CL loss ratios `L`, `K = τ²11ᵀ + ν²Φ(φ) + diag(σ²/(w p))`,
  `Φ_ij = φ^|i−j|`, `ℓ_i = τ² + ν²φ^(J−i)`. Parameters from the triangles only: (ν², σ², φ) by weighted least squares on the within-portfolio **variogram**
  `E(L_s − L_t)² = 2ν²(1 − φ^|s−t|) + σ²(1/V_s + 1/V_t)` (the level Θ cancels, so no centring bias; φ on a 0–0.98 grid, (ν², σ²) by non-negative 2×2 least squares, weights 1/prediction², three passes),
  then τ², m by DerSimonian–Laird on the GLS portfolio means under the same AR covariance. Treatments (ratio to the **oracle** = same BLUP, true φ, ν², σ², τ², m, true pattern):
  `cl` (S137's exchangeable CL w·p), `exact` (as exact), `ar0` (the new fit with φ := 0: isolates the fit procedure), `ar` (φ̂, T7), `arTrue` (φ known, rest fitted), `arExact` (ar's parameters, volume w).
  **World.** S137's world A with δ an AR(1) along accident years (ν = 0.15 = 1.5τ, stationary), target Θ + δ_next; R = 20; incurred 10, paid 10, paid 3 × κ = 1, 3, 10 × φ = 0, 0.5, 0.9; pattern pooled-fitted.
  **(1) Known parameters reproduce S137's closed form** (`closedAR`): cl 1.00/1.11/1.34 and exact 1.00/1.08/1.27 at φ = 0/0.5/0.9 (incurred 10, κ = 1), MC within 0.02; `ar` with true parameters *is* the oracle (1.00 by construction), `ar0` = `cl`, and treating
  young years as exact in the AR price (`arExact`) is as bad as 1.4–2.3 on paid. The excess of a misspecified price over the oracle is the quadratic form (c − c*)ᵀΣ(c − c*) (Core), and the table is its value for the exchangeable weights.
  **(2) Fitted, the persistence price wins in a corner.** φ̂ recovers φ at ten years and low κ (median 0.48 at φ = 0.5; 0.86–0.88 at φ = 0.9; κ = 1), drifts down at κ = 10 (0.06–0.28) and is 0 at three years (τ̂² = 0 in 27–67% of paid-3 draws).
  Ratios to the oracle (fit): `ar` is below both `cl` and `exact` by more than 0.005 in **5 of 27** cases: incurred 10 κ = 1 φ = 0.5 (1.05 vs 1.14 / 1.10), φ = 0.9 (1.09 vs 1.45 / 1.29), paid 10 κ = 1 φ = 0.9 (1.12 vs 1.33 / 1.14), paid 10 κ = 3 φ = 0.9 (1.14 vs 1.17 / 1.16), paid 3 κ = 1 φ = 0.9 (1.32 vs 1.34 / 1.34).
  It ties (within 0.02) at κ ≤ 3 with ten years, and **loses** at κ = 10 (incurred 10: 1.12–1.18 vs 1.05–1.10) and at three years (paid 3 κ = 10: 2.75–3.06 vs 1.38–1.86): estimating (ν², φ) from R = 20 short, noisy histories costs more than it saves.
  At φ = 0 the cost of fitting φ is 0–0.04 at ten years and κ ≤ 3. With φ *known* (`arTrue`) the loss shrinks to 1.04–1.11 where φ̂ gives 1.05–1.14 (ten years, κ ≤ 3, φ ≥ 0.5): the estimation of φ is a large part of the gap to the oracle. Pricing as exact in the AR step (`arExact`) is the worst row on paid everywhere.
  **(3) CAS workers' comp, same hold-out as S137** (premium-weighted MSE ×10³; cl → ar; paired s.e. over companies in brackets): paid lag 6 32.36 → **21.67** (−10.7 ± 8.0; exact 31.92, ar0 32.40), paid lag 8 29.82 → 21.08 (−8.7 ± 9.1),
  incurred lag 6 48.88 → **28.48** (−20.4 ± 6.9), incurred lag 8 48.13 → 29.73 (−18.4 ± 7.1). So the S137 gap (as exact 1–2% better than cl) is **more than closed**, on point estimates by 33–42%. Cut by cut the AR price wins at c = 6, 7, 8 and loses at c = 9 for paid (21.1 vs 19.7) and
  wins at every cut on incurred. **φ̂ = 0.98 (the grid ceiling) in all 12 fits** (ν̂ = 0.38–0.64 in loss-ratio units): the fit is a random-walk year effect (recency weighting), not an AR(1) with moderate φ. `ar0` = `cl` to 0.05: the new fit procedure itself changes nothing; the gain is φ̂.
  **(4) φ̂ or a calendar/market effect?** The CAS loss ratios of accident years 1..c *fall* by about 15–20 points over the window (market level g_s by accident year, volume-weighted over companies, centred: +2…+10 points in years 1–3 to −10 in the newest) and the next year sits 14–21 points below the grand mean m.
  The CL price's error is mostly this common shift: bias² share of the MSE (paid lag 6, cuts 6–9) cl 89 / 73 / 53 / 26%, ar 39 / 26 / 6 / 4% (incurred cl 93 / 78 / 58 / 22%, ar 87 / 66 / 52 / 10%). Decomposition (`cal*`: remove the market level g, price the rest, add a forecast of g):
  removing g without forecasting it gains nothing (`calMean`: paid 36.30 vs cl 32.36, incurred 47.89 vs 48.88); adding the last market level (`calLast0`, φ := 0 on L − g): paid lag 6 **15.87** (−16.5 ± 4.3, better than ar 21.67), paid lag 8 20.90 (ar 21.08), incurred lag 6 30.32 (ar 28.48), incurred lag 8 37.09 (ar 29.73);
  also fitting φ̂ on L − g (`calLast`) gives paid 20.19 / 20.87, incurred 27.64 / 29.11, a trend forecast (`calTrend`) 21.35 / 21.97 and 26.68 / 25.54. **Reading:** on paid, *all* of the gain is a common market movement that the last market level forecasts as well as φ̂ does (15.9 ≤ 21.7; adding φ̂ on top makes it worse, 20.2);
  on incurred the market level gets most of it (−18.6 of −20.4) and company-level φ̂ adds a little (cut 8, 9 of lag 8: 37.1 → 29.1), not separable from noise here. φ̂ = 0.98 on the pooled fit is the portfolio-level AR(1) following the market's trend. So: **a calendar/market effect did it, φ̂ is how the exchangeable-free BLUP happens to track it**; the simulation's mechanism (independent company-level AR(1) shocks) is not what the data show.
  **Caveats.** (i) The four cuts overlap and the market shock is *one* path (falling workers' comp loss ratios of the 1990s): the paired s.e. over companies ignores that the target errors share it (paid: −10.7 ± 8.0 is 1.3 s.e.), so a trend-follower wins here and would lose at a reversal (c = 9 paid already loses: market level +0.1 in year 9 against −10 before). (ii) g is a common *accident-year* factor; a
  calendar-year (diagonal) effect is not separated from it, because a young year's ultimate extrapolates the latest diagonal. (iii) φ̂ at the ceiling means AR(1) is the wrong family for the data; a local-level / trend term would be the honest model (not built). (iv) One simulated family (normal noise, equal volumes, variance ∝ pattern: the model's form), R = 20.
  *General:* partly: the exact statements are those already proved (the BLUP's excess over the oracle is the quadratic form for fixed weights, `Core.predMse_sub_blup_le_of_misspec`); with data-dependent φ̂ the weights are random and the excess is not a quadratic form of a fixed difference (not stated; the simulation is a ranking in the worlds visited). Verdict for the pricing actuary: with ten years of history and low κ a fitted persistence is worth fitting, and on CAS it is worth a lot, but what it buys there is following the market's level; do not report φ̂ as a company-level persistence. *Correction 2026-12-23:* the equality is `Core.predMse_eq_blup_add`; the lemma cited is an upper bound.

- S139. *[numerical]* **A market factor (local level / trend) in the pricing BLUP: simulation with drifting, cyclical and turning markets, and the S138 CAS hold-out** (2026-12-07; PLAN-ultimates U5 / T7 follow-up; Finding 90, S138, Finding 89).
  `runs/ultimates-market.js`, output `ultimates-market.out.txt` (400 draws per case, 3 min; imports `fitHier`, `treatments` from S137, `fitAR`, `priceAR` from S138). Literature §10bc (Ledolter & Lee 1993: common random-walk level + group offset; Venezian 1985).
  **Model.** `L_{r,s} = x_s'β + Θ_r + g_s + δ_{r,s} + ε_{r,s}`: CL loss ratios (volume `w·p̂`), company level Θ (τ²), iid year shock δ (ν²; variant `mkLar`: AR(1) φ̂ as S138), noise `s²/(w p̂)`, and a **market** `g` common to all companies of an accident year: local level (random walk, `q_η`) or local linear trend (plus a random-walk slope `q_ζ`, the initial slope a fixed effect). Price = `Core.blup` (universal kriging) of next year's level with
  `K = τ²(I ⊗ 11ᵀ) + (11ᵀ ⊗ G) + ν²I + diag(s²/V) + C_pat`, `C_pat` the pooled pattern's error (Mack link-ratio variances; common to every company of a year, so it looks like a market move), computed through J × J matrices (Woodbury; checked against the dense BLUP to 1e-6).
  **Fit, no hand-set number:** company part by S137's exchangeable fit on `L − ĝ` (ĝ the precision-weighted cross-section mean; two passes), then `(q_η, q_ζ)` by REML on the series ĝ with its known sampling variance and `C_pat` (log grid with 0, refined).
  **World.** S137's world A (τ = 0.1, ν = 0.15, m = 1, R = 20, J = 10, pooled CL pattern) plus a market path per draw: none; level (random walk, sd 0.05); trend (initial slope N(0, 0.02²), slope random walk 0.01, level noise 0.02); cycle (0.10 sin(2πs/8 + random phase)); turn (falls 2 points a year, then next year +8 points, which lands near the history's mean). Incurred 10, paid 10 × κ = 1, 3.
  **(1) Simulation, MSE of next year's level / MSE of exchangeable CL `w·p`** (se ≤ 0.07): (ranges over the 4 pattern × κ cases)
  *General:* partly: with the variances known, the price is `Core.blup` with the `K` above (`K ≻ 0`: a PSD sum plus a positive diagonal), optimal for every world with those moments (`Core.blup_optimal`), and a wrong `G` costs the quadratic form (`Core.predMse_sub_blup_le_of_misspec`): no new Lean. With fitted variances there is no ranking for every world: Finding 90 (counterexample: the cycle world; the limit argument there). Verdict for the pricing actuary: with peers' (or segments') triangles, add the market as a fitted **local level**; it is the robust choice (−12…−56% where the market drifts, +1…+3% where it does not, +4…+23% in an 8-year cycle). Add a company φ̂ when it fits at the ceiling (CAS incurred). Do not fit a market trend from ten years: it pays only in a trend world and loses up to 84% when the market turns. *Correction 2026-12-23:* the exact cost is `Core.predMse_eq_blup_add`; the lemma cited is an upper bound.

  | market | AR φ̂ (S138) | last g (S138) | local level | level + φ̂ | local trend | true params | floor (g known) |
  |---|---|---|---|---|---|---|---|
  | none | 1.01–1.03 | 1.12–1.77 | 1.01–1.03 | 1.02–1.05 | 1.06–1.22 | 0.99 | 1.00 |
  | level | 0.93–0.99 | 0.84–1.23 | **0.81–0.88** | 0.82–0.89 | 0.88–1.02 | 0.79–0.85 | 0.65–0.70 |
  | trend | 0.62–0.83 | 0.44–0.69 | 0.44–0.57 | 0.45–0.57 | **0.42–0.54** | 0.41–0.50 | 0.38–0.44 |
  | cycle | **1.02–1.04** | 1.03–1.63 | 1.04–1.23 | 1.05–1.25 | 1.18–1.84 | – | 0.84–0.87 |
  | turn | **1.02–1.06** | 1.30–1.97 | 1.07–1.14 | 1.07–1.17 | 1.36–1.54 | – | 0.94–0.97 |

  The fitted local level is within 0.01–0.03 of the true-parameter BLUP where its family is right, never worse than S138's "last g" rule (which forces a noise-free random walk), and the best fitted treatment when the market drifts.
  A fitted trend wins only in the trend world (by 0.01–0.03 over the level) and is the worst market treatment in the cycle and at the turn. In the cycle, REML sees a random walk (`q_η = 0` in 0–3%) and all market treatments lose to the exchangeable price, whose market error (mean over companies, squared ×10³) is 5–6 against 7–13 (level) and 12–32 (trend);
  the floor shows what the market costs CL (13–16%) and that ten years of one path cannot recover it. Company φ̂ fitted after the market is removed is ≈ 0 (median 0.00–0.04) in every simulated world, which has no company persistence.
  **(2) CAS workers' comp (S138's cuts; premium-weighted MSE ×10³; ± paired s.e. over company-cuts):** paid lag 6: cl 32.36, AR 21.67, last g 15.87, **level 18.17** (−14.2 ± 2.7 vs cl), level + φ̂ 20.73, trend 19.23; paid lag 8: 29.82 / 21.08 / 20.90 / **22.16** / 20.87 / 33.25;
  incurred lag 6: 48.88 / 28.48 / 30.32 / 36.24 / **28.32** / 34.86; incurred lag 8: 48.13 / 29.73 / 37.09 / 40.90 / **29.32** / 47.39. Fitted market sd per year 0.022–0.051 (level); the trend fit puts the variance on the slope (`sd_ζ` 0.014–0.045).
  **Company φ̂ on `L − ĝ` is 0.98 (the ceiling) in all 12 fits**, as in S138's `L − g`: with the simulation's φ̂ ≈ 0 when there is none, this is a feature of the data (company loss ratios drifting on their own), not the market leaking into φ̂. So S138's reading ("the market did it, φ̂ is how the BLUP tracks it") holds for **paid** (the market level alone is the best BLUP; company φ̂ adds +2.6 on lag 6) but not for **incurred**, where company drift carries the extra gain (level 36.2 → level + φ̂ 28.3 = AR alone 28.5).
  **The CAS turn:** at paid cut 9 the youngest year's market point jumps (ĝ 54.3 → 64.5 ×10⁻²; the next year's target 52.3): the trend follows it (bias +16 points, MSE 40.6 against cl 19.7, lag 8: 49.3 vs 23.7), the level half-follows (20.4). The pattern-error term changes nothing visible (0.0–0.4 ×10³; 57–61 companies make Mack's link-ratio variances small), so the jump is in the data (or a calendar effect on the latest diagonal, Finding 88; not separated).
  **Caveats.** (i) The market error is common to all companies of a cut: the paired s.e. over companies (here and S138) treats it as independent and is too small for the market part; the CAS market is **one path** (four overlapping cuts of falling 1990s loss ratios with one turn), a draw, not a ranking. (ii) The turn world lands near the history mean, which favours the exchangeable price by construction; a turn that overshoots would favour no one. (iii) One simulated family (normal noise, equal volumes, iid company year shocks), R = 20, ten years; three-year histories not run (REML on three points has nothing to fit). (iv) The CL target years overlap the fitted ones' calendar diagonals (Finding 88's caveat).

- S140. *[numerical]* **The current year's ultimate in the Monthly world: conditional BLUP vs the unconditional expected loss cost** (2026-12-07; PLAN-ultimates U5, Monthly; derivation `notes/current-year-ultimate.md`).
  `runs/current-year-ultimate.js`, output `current-year-ultimate.out.txt` (200 draws per row, 4 min; `app/monthly-ultimates.js` `drawCurrentYear`, `fitCurrentYear`, `currentYearExact`).
  **Setting.** Default Monthly world (J = 4, Y = 2, φ = 0.6, skewed draws), data ending k = 1, 4, 8, 11 months into the year, every accident month in its own triangle (bridge development noise, pattern θ = 3, 6, 12 months). Target: each cohort's year loss ratio `Σᵤ bᵤ X_{T+u}`, `bᵤ` the year's volume shares. Predictors: BLUP from every cell with the fitted tables (ideal / as exact / estimated data as in the next-12-month stream) and the unconditional predictor (earned months at their CL ratio, unearned at the plain mean of the same calendar month in the two earlier years; no table, no φ). Exact references under the true tables: fully developed data, and CL data with the pattern known (volume `w·P`).
  **Exact (MSE ×10⁴, BLUP / unconditional):** full data 135.7 / 138.1 (k = 1), 100.1 / 105.1 (4), 36.6 / 41.3 (8), 5.1 / 5.8 (11): conditioning gains 2%, 5%, 11–12%. Known pattern: gains 2–8% at k = 1 up to 18–43% at k = 11 (θ = 3 → 12), mostly from shrinking the young earned months.
  **Fitted (estimated treatment vs unconditional on the same CL data):** k = 1: +44% / +41% / +38% (θ = 3, 6, 12); k = 4: +14% / +17% / +19%; k = 8: +6% / +3% / +1%; k = 11: −4% / −3% / −4% (paired s.e. of the k ≥ 8 gaps larger than the gaps). As exact is worse still (+21…+91% at k ≤ 4). With φ given its true value (A, C, s² still fitted): −3…+3% at k ≤ 4, −5…−13% at k = 8–11. φ̂ by profiling on 25 months: quartiles 0.31 / 0.64 / 0.96 (k = 1). Estimated beats as exact in every row. No fallbacks.
  **Reading.** The value of conditioning on the earned months through φ is small in the exact sense and is eaten by φ̂ from two years of data; what pays is the volume `w·p̂` for the young months (late in the year) and a pinned φ. In practice: unearned months at the season mean from earlier years unless φ comes from elsewhere (index, longer history).
  *General:* partly. The exact gap between the unconditional predictor's MSE and the BLUP's is a nonnegative quadratic form in every world with these moments (`Blup.predMse_eq_blup_add`); the loss of the fitted BLUP is this world's (Y = 2, φ = 0.6), open whether it persists with φ from the index or Y = 3. Answered by S141.
- S141. *[numerical]* **The current year's ultimate: BLUP with φ̂ from the index, and a middle predictor; also at Y = 3** (2026-12-07; PLAN-ultimates U5, Monthly; S140 follow-up; derivation `notes/current-year-ultimate.md` §5–6).
  `runs/current-year-index-middle.js [Y] [draws]`, outputs `current-year-index-middle-Y2.out.txt`, `-Y3.out.txt` (200 draws per row, about 12 and 20 min; `app/monthly-ultimates.js` `fitCurrentYear` keys `estimatedIndex`, `middle`; `middleWeights`, `predictMiddle`, `currentYearExact` `middle`).
  **Setting.** S140's grid (k = 1, 4, 8, 11; θ = 3, 6, 12) at Y = 2 and Y = 3, default Monthly world plus an external index of 5 years before the data (noise γ; ends with the last full data year), so the draws are not S140's. New predictors on the estimated data: **index** = the estimated BLUP with φ̂ from `Monthly.fit` phiMethod 'index'; **middle** = unearned months at the plain mean of the earlier years' same month, earned months by the BLUP that sees only the earned calendar months (earned cells and earlier years' same months, all cohorts) under the working covariance "months uncorrelated" `B + δ s²/(w p̂) + Σ̂`, `B = Â + Ĉ`. Any working covariance gives an unbiased predictor (season columns constrained), so its exact MSE is `dᵀKd − 2dᵀℓ + v` under the true tables; exact middle ≥ BLUP, and = unconditional on fully developed data (an exact observation is not shrunk).
  **Exact (known pattern, ×10⁴ BLUP / middle / unconditional, Y = 2):** k = 1: 143.0 / 145.4 / 149.5 (θ = 6), k = 4: 112.8 / 117.4 / 123.5, k = 11: 16.3 / 17.4 / 23.1 (θ = 6), 24.9 / 26.8 / 43.4 (θ = 12): the middle predictor takes about 33% (k = 1), 57% (k = 4) and 85–90% (k = 11) of the BLUP's exact gain.
  **Fitted, Y = 2 (gap to unconditional, % of its MSE; profile / index / middle):** k = 1: −29…−37% / ±1.5% / +1…+5%; k = 4: −11…−18% / −1…+3% (tie) / 0…+7%; k = 8: −3…+4% / +4…+9% / 0…+9%; k = 11: +2…+8% / +4…+11% / +5…+14%. φ̂ median: profile 0.63–0.69, index 0.50–0.61 (true 0.6).
  **Fitted, Y = 3:** profile −11…−14% at k = 1, ties at k = 4–8, +10…+13% at k = 11; index +1…+4% at k = 1, +5…+13% at k = 4, +1…+6% at k = 8, +5…+15% at k = 11; middle +1…+7% / +1…+14% / 0…+5% / +9…+18%. Paired s.e. of the individual gaps are often as large as the gaps (about 1–4% of the MSE): read the pattern across rows, not single cells.
  **Middle and φ:** tables fitted at the true φ instead of φ̂ (column mid φ) change its MSE by at most 3% (θ = 12, k = 4–8: 4–7%): its weights need no φ, and the tables it uses (Â + Ĉ lag-0, ŝ²) are barely sensitive to φ̂.
  **Reading.** The S140 loss was φ̂: with the index (5 years, noise γ) the BLUP is never worse than unconditional beyond noise and wins late, the same as with φ given; a third year of data does the same from k = 4. The middle predictor needs neither and is safe at every k (no row loses beyond noise), gaining most late and with a slow pattern, but it leaves the factor's information on the table: at k ≥ 8 with an index the BLUP is as good or better. In practice: index or ≥ 3 years → BLUP; otherwise the middle predictor, not the plain unconditional one.
  *General:* partly. Exact: middle ≥ BLUP ≥ 0-gap order holds for any unbiased linear predictor (`Blup.predMse_eq_blup_add`); middle = unconditional on fully developed data; middle = BLUP when φ = 0, volumes are flat and the earlier years are developed (tested). The rankings with fitted φ̂ are this world's (J = 4, φ = 0.6, index noise γ); not run: weaker or longer index, φ near 1, other volume patterns.
- S142. *[numerical]* **Diagonal and drift diagnostics from the cut triangle, against where the delta SE fails** (owner 2026-12-07; PLAN-ultimates U7, first slice, exploration).
  `runs/diagnostics-diagonal.js`, output `diagnostics-diagonal.out.txt` (400 draws, under 1 s). S136 left CAS paid's SE about 1.8× too small with a realized year-to-year error correlation twice the model's; U7 asks whether a flag from the triangle alone shows where that happens.
  **Diagnostics (no hand-set number).** Standardized link-ratio residuals `z_{s,a} = √C_{s,a}(r_{s,a} − f_a)/σ_a` (Mack's column `σ_a²`, columns with ≥ 3 ratios). `Q` = mean over diagonals `d = s + a + 1` (≥ 2 cells) of `m_d · mean_d(z)²` (about 1 without a diagonal effect); `Tr` = pooled within-column correlation of `z` with the accident-year index, times √n (about N(0,1) without drift).
  **(a) False alarms, simulated Development world** (total, 10 × 10, no diagonal effect or drift by construction): `Q` quantiles 10/50/90/95% 0.34 / 0.73 / 1.28 / 1.46 (below 1: the column means are fitted); `|Tr|` 50/90/95% 0.80 / 1.99 / 2.26.
  **(b) CAS wkcomp** (Benktander ultimate against the lag-10 value). Incurred, 61 companies: `Q` median 1.29, 46% above the simulated 95%; `|Tr|` median 1.18, 20% above. Paid, 57 companies: `Q` median 1.32, 44% above; `|Tr|` median 1.10, 25% above. By tercile of `Q` (low / mid / high): incurred coverage ±1 SE 83 / 91 / 86%, rms z 0.99 / 0.57 / 0.91; paid 57 / 54 / 51%, rms z 1.64 / 2.30 / 1.53. By `|Tr|`: no pattern either. Spearman of the statistic with each company's rms z: `Q` −0.10 (incurred), −0.05 (paid); `|Tr|` −0.04, −0.12.
  **Reading.** CAS has a strong calendar effect (companies share the diagonals), and `Q` sees it against the simulated null: as a portfolio-level fact it agrees with S136's correlated errors. But it does not say *which* company's SE fails: incurred and paid have the same `Q` (1.29 / 1.32) while only paid's SE is too narrow, and inside each measure `Q` does not rank companies. So the paid failure is not the diagonal effect measured this way (more likely the open lag-10 target and case-reserve development, S136 / S138). A flag "diagonal effect present" is a statement about the portfolio, not a repair for a company's SE; no page change.
  *General:* no; one data set, one simulated null. The null for `Q` is a ranking in this world (its level moves with the number of diagonals); Tr's null is conservative. Parked: calendar effect as a market factor in the SE (S139's market-level fit is the pricing counterpart); tail-factor sensitivity (a tail factor scales every ultimate one for one, nothing to learn there) and the "not yet seen" share (= 1 − p̂, a column on the Accident years card) are display items, not studies.
- S143. *[numerical]* **A pooled development pattern as a common shock across cohorts** (2026-12-07; Finding 91; paper "What is not settled").
  `runs/pattern-shock.js [draws]`, output `pattern-shock.out.txt` (40000 draws per row, 2 s). Additive model with variance proportional to the pattern, fixed levels `m_j`, `w = 1000` per cohort and year, `s² = 1`, normal draws (only to simulate; the claim is about moments), no shock (`C = 0`), cohorts independent.
  **Checks.** (a) Cross-cohort covariance of the CL loss ratios' errors (centred) against the first-order `m_i m_j Γ_{ts}`, `Γ_{ts} = v_{min(t,s)}` (Finding 91 (i)): newest year paid 7.44 vs 7.58, incurred 1.67 vs 1.54, two ages 7.41 vs 7.50 ×10⁻⁴; older entries within about ±0.5 ×10⁻⁴ (Monte Carlo s.e. about 0.6 ×10⁻⁴ for paid; at `J = 10` the s.e. is of the size of the entries). (b) `E Ĉ₁₂` (equal weights unless stated) against `m_i m_j Σ_t (e_t − a)ᵀΓ(e_t − a)/Σ_t d_t`: two ages 3.83 ± 0.11 vs 3.75; paid `J = 2` 1.09 ± 0.08 vs 1.14, weights `∝ p` 1.17 ± 0.08 vs 1.26, unequal levels (0.6, 0.8) 1.10 ± 0.08 vs 1.11; incurred 0.21 ± 0.03 vs 0.23; paid `J = 10` 0.29 ± 0.08 vs 0.23 (×10⁻⁴). (c) Per-cohort patterns: cross covariance −0.11, `E Ĉ₁₂` 0.01 ± 0.08 (first order 0).
  **Size.** The spurious `Ĉ₁₂` as a share of a developed year's noise `s²/w`: 0.38 (two ages), 0.11 (paid, `J = 2`), 0.02 (paid `J = 10`; incurred). The shock table `(aᵀa)Ĉ` books 14% of the pattern's true covariance of the cohort means `m² aᵀΓa` over ten years (paid and incurred, equal weights), 100% with two ages (closed form, same script's formulas).
  **Reading.** The first-order factor term is right in these worlds, so Finding 91 (ii) (exact given (i), `Factor.crossHat_factor_unbiased`) applies: a fitted `Ĉ` or `ρ̂` on CL ratios from a pooled pattern is positive with no shock at all; the effect is small at many cohorts, visible at two or three on paid data, and most of the pattern's covariance is not in `Ĉ` at all (absorbed with each cohort's mean).
  *General:* partly. (i) is a first-order derivation, (ii) is proved given (i), (iii) (BLUP unchanged under equal loadings) is a proof sketch; the sizes are this world's (equal volumes, ten-year triangles, `w = 1000`). Since then in Lean: (iii) as `Core.blup_add_rankOne_of_mem_range`, and the pooled pattern's mean as `Factor.integral_crossHat_pooled`; left are (i) and the sizes.

- S144. *[numerical]* **Crop breakdown on raw data, refitted with the shock model** (2026-12-08; Deep Review lead 1, `paper/reviews/2026-12-07-deep-review.md`; paper §9.4 "A year effect is not a common correlation to fit").
  `runs/rma-corn-shock.js [MINJ=30] [WIN]`, outputs `rma-corn-shock-w5.out.txt`, `-w10.out.txt`, `-w0.out.txt` (leave one year out, 23 years in the fit). Same data, states (12 with ≥ 30 counties), hold-out and scoring as S106 (fit on the 5 or 10 years before each held-out year, liability-weighted, pool = 100, SE by years), raw data and with the state index divided out. Paper §9.4 read the breakdown of the one-ρ fit as "a year effect loads by the year's index, not by `σ̂ⱼ`, and over five years it does not average out; not tested". Test: refit with the shock model, `K = (Σₜ aᵢₜaⱼₜ) Cᵢⱼ + δᵢⱼ(sᵢ²/wᵢ* + τ²)` (Handbook res:shock), estimated by res:shock_est with no hand-set number: `Ĉᵢⱼ = Σₜ rᵢₜrⱼₜ / Σₜ dᵢⱼₜ` pooled over all pairs into one loading (`const`: `C = c·11ᵀ`; `level`: `C = κ·m mᵀ`, a county loads in proportion to its own level, a multiplicative year index), `sⱼ²` from the weighted sum of squared residuals given `Cⱼⱼ` (`/cty`: one per county, truncated at 0; `/pool`: their pooled value), `τ̂²` from eq. (39).
  **Poisson deviance, raw data, absolute rates, 5 years before** (10 years): BS 99.3 (99.0), one-ρ fit corrBS **278 ± 49** (127 ± 17), corrBS with one pooled `σ̂²` 151 ± 30 (107 ± 13), its BLUP 814 (723); **shock const/pool 100.0 ± 0.6 (98.9 ± 0.8)**, const/cty 168 ± 40 (128 ± 17), level/pool 152 ± 18 (126 ± 17), level/cty 518 ± 92 (274 ± 74); shock BLUP const/cty 170 (129), level/cty 646 (405). Relativities (rates rescaled to the held-out year's state total): shock const/pool 99.5 ± 1.4 (98.4 ± 2.2) against BS 98.2 (97.7); corrBS 315 (110). Squared error, raw absolute: shock const/pool 99.4 ± 0.5 (98.4 ± 0.5), BS 98.9 (98.7); the per-county shock fit is 100.1 ± 3.5 with 5 years but 200 ± 97 with 10, the BLUPs 108–120. With the state index divided out (adj) every fit is within 1.5 of BS on squared error and the shock fits with per-county `s_j²` lose 8–14 points of deviance with 5 years (const/pool 100.2).
  **Fitted shock (5 years, raw):** loading sd `√c` 2.4 (IA) to 9.8 (KS) loss-cost points, against `τ̂` 0.8–8.5; after the state index is removed `√c` is 0–2.6 (it books the index). Ohio's `level` fit has `τ̂² = 0` (no credibility).
  **Reading.** (1) The breakdown is not a property of raw data over short histories: a model with a shock that does not shrink and constant loading does not break down (deviance 100.0, inside BS ± 0.6), and a constant shock is the direction `11ᵀ` that the GLS portfolio mean removes, while the one-ρ fit puts it into `ρσσᵀ`, loaded by the `σ̂ⱼ` (our reading; the comparison that supports it is const/pool against corrBS with pooled `σ̂²`, 100 against 151: the loading is the only difference left). (2) The paper's "loads by the year's index" is only half right: loading in proportion to the county's level (the natural reading of a year index) does *not* repair it (152, 518); what repairs it is a constant loading together with one pooled process variance. Per-county variances from five raw years are the other half of the damage: the pooled-`σ̂²` one-ρ fit already halves it (278 → 151) and the shock fit with per-county `s_j²` is as bad (168). (3) The shock model buys nothing over BS with 5 or 10 years: within ± 1 of BS on deviance, relativities and squared error, as Finding 65 says it must (the level share bounds any gain). Leave one year out (23 years, raw, absolute rates): shock const/pool deviance 96.5 ± 0.5 against BS 97.5 (relativities 92.9 ± 0.9 against 94.0; squared error 97.2 ± 0.3 against 97.8), about two SE out of 24 comparisons: flagged, not a finding; corrBS is 107 ± 10 there (so even 23 raw years hurt it), const/cty 97.3, level/pool 113, level/cty 115, BLUPs 97.4 (shock const) to 345 (corrBS).
    **Updated 2026-12-23** (rerun on today's engine): in absolute deviance the one-ρ fit breaks down *worse* on raw data than this entry says. Absolute deviance (pool = 100) of corrBS / with pooled σ̂² / BLUP: 5 years 897 ± 214 / 304 /
    1106 (was 278 / 151 / 814), 10 years 769 / 151 / 1033 (127 / 107 / 723), leave one year out of 24 352 ± 89 / 104 / 554 (107 / 101 / 345); 1 SE. The jump from 278 comes with S167's MINQUE τ̂² (named fits,
    post hoc: corrBS/1 110, /2 278, /3 897; no paired error). As relativities the raw-data deviance goes both ways: 5 years corrBS 315 → 242 and BLUP 807 → 372, 10 years corrBS 110 → 140, 24 years 94 → 112. With the year index removed first: 102, no change. The shock model with constant loading stays at 100. S167 chose MINQUE in worlds without a year effect. The general statement that would settle it: `notes/roadmap.md` §2i.
  *General:* partly. The ranking is one data set, one crop, 12 states, 19 held-out years (10: 14; leave one year out: 24). The general part: if the noise table is a diagonal D plus a constant c in every entry, the GLS weights and the credibilities z equal those of D alone (Sherman-Morrison: the GLS weights stay proportional to D's, and the diagonal minus the GLS variance is unchanged), so a constant shock costs nothing; the shock table here is c times the overlap of the volume shares, so it holds only approximately (derived by hand, not in Lean; candidate Core result). **Settled 2026-12-23** (Finding 143, Lean): exact for every `K ≻ 0`; which fits are immune to a year effect, why the one-`ρ̂` fit with own variances breaks down, why Bühlmann–Straub falls back on the pool, and why loading by the level does not repair the fit. Not run: the shock fit with loading by distance (S107's distance decay), a different crop, the thin set.

- S145. *[numerical + algebra]* **`b ≥ 0` against damping `K̂` in short, near-singular histories** (2026-12-08; Deep Review lead 3, `paper/reviews/2026-12-07-deep-review.md`; Findings 19–20, `Damping.lean`, `OffDiagonal.lean`).
  `runs/nonneg-b.js [draws=2000]`, output `nonneg-b.out.txt`. App world (volume 500, spread 1, τ = 0.1, σ = 6, gamma noise), 27 worlds `J ∈ {5,10,20} × T ∈ {3,4,5} × ρ ∈ {.3,.6,.9}`, the same 2000 draws for every fit. `K̂ = Σ̂⁺(θ) + τ̂²I` as `fitCorr` (θ = 1, ½, or θ̂ by the corr rule; a draw whose `K̂` is not PD falls back to θ = 0, 1–11%). Per `K̂`: GLS weights (unconstrained), GLS with `b ≥ 0` (active set, KKT-checked), `z` the best `z` for those `b` (general formula `(B−C)/(A+B−2C)`, `L = τ̂²I`), the same with `z` clipped to [0,1], and the BLUP on `K̂`; BS and the oracle BLUP (true `K`, `τ²`) as references.
  **Algebra (true K).** With `b` minimising `bᵀKb` over `b ≥ 0, Σb = 1`: `Kb = s²1 + λ`, `λ ≥ 0`, `λⱼbⱼ = 0`. Then `B − C = τ²(1 − bⱼ) − λⱼ` and `zⱼ = (τ²(1−bⱼ) − λⱼ)/g`, `g = Var(μ̂ⱼ − μ̂) > 0`. So **`zⱼ ≥ 0` for every cohort the constraint keeps** (`bⱼ > 0` gives `λⱼ = 0`, `bⱼ ≤ 1`), and **`zⱼ < 0` iff the cohort is excluded and `λⱼ = (Kb)ⱼ − bᵀKb > τ²`**: its noise is more correlated with the portfolio than the portfolio is with itself, by more than the level spread. Checked on 16000 random true `K` (J = 3–20, equicorrelated and block noise, unequal variances): identity to 1e−10, no `z < 0` with `b > 0`, but 68–80% of the excluded cohorts have `z < 0`; in the app's worlds (162 worlds, true `K`) 84 and 81 negative `z`, all excluded, and `z > 1` 53 and 76 times (the constraint does not bound `z` above).
  **Fits, MSE in % of the oracle BLUP (J, T, ρ; 2000 draws):**
  - *`z < 0` is not removed, it is moved:* `b ≥ 0` gives some `z < 0` in 14–52% of draws (θ̂; `z > 1` in 3–85%, rising with ρ); GLS on the same `K̂` ≤ 2% (θ̂), BLUP and BS 0. Excluded cohorts (`b = 0`) are 10–56% of all (more with ρ and J).
  - *It cures the singular `K̂`:* J = 5, T = 4–5, undamped: GLS 475 / 1041 / 20992% (T = 4, ρ .3/.6/.9) and 1505–7631% (T = 5), `b ≥ 0` 127–203%, damped θ = ½ 122–189%.
  - *It loses to GLS where `K̂` is usable:* on the same θ̂-damped `K̂`, `b ≥ 0` minus GLS is −1…+161 points (θ = ½: 0…+59; better than GLS in 2 of 27 worlds, by 1 point); J = 20, ρ .9: GLS θ̂ 306–404 vs `b ≥ 0` 390–565; J = 10, ρ .9: 222–265 vs 280–359; at ρ = .3 within 0–10 points. Undamped, `b ≥ 0` beats GLS in 8 worlds, all the singular ones.
  - *Damping wins:* of the 12 fits (columns of the table), BLUP on θ̂-damped `K̂` is within 6 points of the best in all 27 worlds (25 within 5); GLS θ̂ / θ = ½ are within 15 in 15 worlds, the `b ≥ 0` variants in 11–13. Clipping `z` of the `b ≥ 0` fit never raised its MSE (−75…0 points).
  - Oracle blend (true `K`, blend form) is 100–243% of the oracle BLUP (J = 20, ρ .9: 243%), BS 117–655%: the blend form, not only the weights, is the cost at high ρ (Finding 18).
  **Reading.** `b ≥ 0` is a hedge against a singular `K̂`, not a sign guarantee: it guards `b`, `z` is a second step and it breaks exactly there. Damping (Finding 20, `θ̂`) removes the blow-up and the sign problem together at no fitting cost beyond θ̂, and the BLUP form (Finding 18) removes the `z` step. If the owner wants a hard sign rule in a fitted blend, clip `z` to [0,1] (it never raised the MSE of the `b ≥ 0` fits here) rather than constrain `b`.
  *General:* partly: the algebra holds for every world (any PSD `K ≻ 0`, `L = τ²I`); the sizes are one world family (equicorrelated noise, 27 worlds, common ρ, volume 500). That fitted portfolio weights `b ≥ 0` do not prevent a negative z is Finding 93.

- S146. *[numerical + algebra]* **The plug-in cross term `E[AB]` against the damping θ, equicorrelated cohorts with a common shock** (2026-12-08; Deep Review lead 4, `paper/reviews/2026-12-07-deep-review.md`; hypothesis H4 of S13; `Core.Target.integral_sq_plugIn`, `E.simulate`'s `split`; Finding 94).
  `runs/shock-cross-term.js [draws=200000]`, output `shock-cross-term.out.txt`. **World:** J cohorts, equal volumes and σ, T = 10 years; cohort j's noise in year t is `√(Tv)(√ρ ηₜ + √(1−ρ) ξⱼₜ)` (so the mean's variance is `v = σ²/(wT)`, the engine's 0.0072, correlation ρ), levels `μⱼ = 1 + τuⱼ` (τ = 0.1); `η`, `ξ`, `u` independent, unit variance, laws set apart (normal, standardized gamma 4 / 2 / ½: excess kurtosis 1.5 / 3 / 12). **Fit (pooled, as `fitCorr({common})` with the diagonal pooled too):** `Ŝ` the per-year sample covariances, `v̂' = (avg diag − avg off-diag)Ŝ/T`, `ĉ = (avg off-diag)Ŝ/T`, `τ̂² = D/(J−1) − v̂'` (eq. (39) for equal volumes; `D = Σⱼ dⱼ²`, `dⱼ = mⱼ − m̄`), `ẑ(θ) = τ̂²/(τ̂² + v̂' + (1−θ)ĉ)`, rate `m̄ + ẑdⱼ`; oracle `m̄ + zdⱼ`, `z = τ²/(τ² + v')`, `v' = (1−ρ)v`. A = oracle − μⱼ, B = fit − oracle, `E[AB]` per cohort (`split.cross` is twice it).
  **Algebra (exact, any laws).** Σⱼ dⱼ = 0 removes `m̄`, which carries the shock, so `J·Ê[AB] = (ẑ − z)Q`, `Q = Σⱼ dⱼ(zdⱼ − (μⱼ − μ̄))`. `Q` and `v̂'` are free of η (in pooled `v̂'` the shock terms cancel pair by pair); only `ĉ` carries it, and only at θ < 1. So `E[AB] = E[(E_η ẑ − z)Q]/J`: **this history's shock does not covary with the cross term at any θ**; the shock's law moves only the average of ẑ. Under normal ξ and u, `zdⱼ` is the conditional mean of `μⱼ − μ̄` given the data and η, so `E[AB] = 0` for every θ and every shock law.
  **First order** (delta method in `(D/(J−1), v̂', ĉ)`, fourth cumulants; `κₑ = κ_ξ/T` of the noise means, `κᵤ` of the levels; `Cov(ĉ, Q) = 0`, `Cov(D, Q) = (J−1)²τ²v'(κₑv' − κᵤτ²)/(J(τ²+v'))`, `Cov(v̂', Q) = (J−1)zκₑv'²/J`): `E[AB] ≈ −(J−1)τ⁴v'[κₑv' + κᵤ(v' + h)] / (J²(τ²+v')(τ²+v'+h)²)`, `h = (1−θ)ρv`. Negative for every θ ∈ [0,1] when `κₑ, κᵤ ≥ 0`; ρ enters only through `h`, the bias damping puts into ẑ. The noise term shrinks with damping, the level term has factor `(v'+h)/(τ²+v'+h)²`.
  **Monte Carlo (×10⁻⁶, 200000 draws, θ = 0 / .5 / .9 / 1):** all normal −1.8 … −0.9 ± 0.6–0.8 (three more seeds: within 1 se of 0); gamma-½ shock, rest normal +1.2 … +0.6 ± 0.6–0.9 (0); gamma-½ noise only −36.0 / −43.8 / −52.5 / −55.3 (formula −34.8 / −43.4 / −52.8 / −55.6); gamma-½ levels only −361 / −355 / −346 / −343 (formula −696 … −556: the level term converges slowly, J·E[AB] at θ = 1 is .57 / .69 / .83 / .91 / .93 of the formula at J = 5 / 10 / 20 / 50 / 100); engine laws (shock and noise gamma 2, levels gamma 4), ρ .5: −68.0 … −65.1 (formula −96 … −83), the same with a normal shock −67.6 … −64.9; ρ .9: −14.1 / −12.3 / −7.8 / −5.5, while `E B²` is 1109 / 523 / 78 / 21. Clipping τ̂² at 0 changed nothing (ρ .9).
  **Engine check** (`E.draw` with spread 0, growth 0; `fitCorr({common: true, theta})`, which keeps per-cohort diagonals; 20000 draws): ρ .5 −103 / −119 / −120 / −137 ± 5–12, ρ .9 −13 / −13 / −5 / +35 ± 2–30, consistent with Part 1 where the fit is regular; at θ ≥ .9 `K̂` is not PD in 1–2% of draws (ρ .5: 282, 487 of 20000) and `E B²` has outliers (θ = 1: 28855 and 345119 ×10⁻⁶): the common off-diagonal against unequal sampled diagonals. Logged, not chased.
  **Reading.** H4 is false where volumes are equal: the common shock moves every mean alike, and both the oracle and any translation-invariant fit move with it, so the shock is cancelled by `Σ dⱼ = 0` before Σ̂ is used; the in-sample Σ̂ does not "measure this history's shock" in a way the rates exploit. The cross term is a small *help* to the fit (negative), set by the kurtoses of the idiosyncratic noise and the levels. Damping's cost in this world is `E B²`: ĉ moves into the denominator of ẑ and biases it down by `h`, which is why the rates want θ near 1 (S12). What remains of H4 is the unequal-volume case: there cohort j's mean loads the shock by `√(ρvⱼ)`, so `B` can carry it.
  *General:* partly: the exact part holds for every law and every θ in this world (equal volumes, pooled fit); the formula is first order (exact as J → ∞ for the level term, close at J = 10 for the noise term). Not in Lean; candidate target in Finding 94.

- S147. *[numerical + algebra]* **The plug-in cross term `2E[AB]` with unequal volumes and a common shock** (2026-12-08; H4 of S13 after S146; `Core.Target.integral_sq_plugIn`, `E.simulate`'s `split`; Finding 94).
  `runs/shock-cross-unequal.js [draws=20000]`, output `shock-cross-unequal.out.txt` (100000 draws). **World:** the app default (`E.makeWorld`, spread 1, growth .03), J = 10, T = 10, ρ ∈ {.5, .9}; an own copy of `E.draw` with the laws of shock η, region part ξ and levels set apart (with the engine's laws it reproduces `E.draw` exactly, checked). **Fits:** `E.fitCorr(data, {common: true, theta})` and `E.fitCorr(data, {theta})` (full Σ̂, projected), θ = 0 / .5 / .9 / 1. **Split** as `E.simulate`: A = oracle (BLUP with true K) − μⱼ, B = fit − oracle, exposure weights ωⱼ, cross = 2E[AB].
  **Algebra.** With volumes `wⱼₜ = aⱼgₜ` (one growth for all), cohort j's mean is `mⱼ = m°ⱼ + sⱼη̃`, `sⱼ = √(ρvⱼ)`, `η̃ = Σₜ αₜηₜ`, `αₜ = √(gₜ/G)`, `Σαₜ² = 1`, and the shock's part of Σ̂ (`E.sigmaHat`) is exactly `Ŝ_η ssᵀ` with `Ŝ_η = Σₜ(ηₜ − αₜη̃)²/(T−1)`. With `Δ = d̂ − d*` (rows sum to 0, so a common shift drops, as `Σ dⱼ = 0` in S146): `E[AB] = E[Σⱼ ωⱼAⱼ(Δm°)ⱼ] + E[η̃ Σⱼ ωⱼAⱼ(Δs)ⱼ]`; the second (shock channel) is 0 when s ∝ 1 and reduces the first to S146's `J·E[AB] = E[(ẑ − z)Q]`. The shock enters the fit through two statistics: `q = η̃²` (its share of the dispersion of the means, in τ̂²) and `λ = Ŝ_η` (in Σ̂). With `aⱼ = (d*s)ⱼ`, `gⱼ(q, λ) = (Δ(q, λ)s)ⱼ` (the fit on the population moments with those two statistics), and `Cov(η̃², η̃²) ∋ κ_ηΣαₜ⁴`, `Cov(η̃², Ŝ_η) = κ_η(1 − Σαₜ⁴)/(T−1)`, the shock law's own term is, to first order,
  `2E[AB]_κη ≈ 2κ_η Σⱼ ωⱼaⱼ[Σαₜ⁴ ∂_q gⱼ + (1 − Σαₜ⁴)/(T−1) ∂_λ gⱼ]`.
  Per unit κ_η (×10⁻⁶, θ = 0 / .5 / .9 / 1): ρ .5 common −2.3 / −11.0 / −21.9 / −25.5, full −3.8 / −18.4 / −25.2 / −26.7; ρ .9 common −6.3 / −19.7 / −43.3 / −53.2, full −9.9 / −37.5 / −57.7 / −65.6. The λ-part carries it (ρ .9 full θ = .9: λ −63.4, q +5.7): a heavy-tailed shock year inflates both η̃ and Ŝ_η, and a fit that keeps ĉ (θ → 1) hedges the cohorts that load it most; damping scales that out. With normal everything the cross term is 0 (`plugIn_mse_of_normal`).
  **Monte Carlo (2E[AB] ×10⁻⁶, full fit, θ = 0 / .5 / .9; se 6–13):** all normal ρ .5 +6 / +4 / +3, ρ .9 +2 / −1 / −3 (0). Shock only gamma 2 (κ 3): ρ .5 −18 / −48 / −67 (formula −11 / −55 / −76), ρ .9 −20 / −67 / −103 (−30 / −113 / −173). Shock only gamma ½ (κ 12): ρ .5 −19 / −128 / −197 (−46 / −221 / −302), ρ .9 −45 / −209 / −320 (−119 / −450 / −692). Engine laws vs the same with a normal shock: ρ .5 −101 / −144 / −167 vs −118 / −132 / −139; ρ .9 −34 / −92 / −128 vs −29 / −47 / −57. The common fit agrees where it is regular (ρ .9 gamma ½: −24 / −93 / −446). `E B²` (full, engine laws): ρ .5 1178 / 964 / 957, ρ .9 2942 / 2169 / 1942; oracle MSE 3142 (ρ .5), 2096 (ρ .9).
  **Side issue (logged, not chased):** θ = 1 and the common fit at θ ≥ .9 are not PD in 1–9% of draws (common at ρ .9, θ = 1: 9297 of 100000; the common covariance is misspecified here, the true one is `ρ√(vᵢvⱼ)`), and those cells' `E B²` and cross term are dominated by outliers: read θ = 1 rows as unreliable.
  **Reading.** H4 is true in sign for unequal volumes, and only through the shock's law: the in-sample Σ̂ does carry this history's shock (`Ŝ_η`), and with a heavy-tailed shock the rates exploit it, more so the less they are damped. The first-order term has the right sign and θ-shape and .4–.9 of the size (the level term of S146 converged as slowly). For practice it is small: in the default world at ρ .9 a gamma-2 shock adds about −70 ×10⁻⁶ to the cross term from θ = 0 to .9, about 3% of the floor, while `E B²` falls by 1000 over the same range. So damping's cost is still mainly the bias in `E B²` (S12, S146); the shock term pushes the same way (θ near 1) and adds roughly 7% to that case.
  *General:* partly: the channel identity and the shock's two statistics are exact for any laws when all cohorts' volumes grow alike; the shock-kurtosis term is first order and its derivatives are numeric for this world; the sign (≤ 0, growing with θ) held in both ρ and both fits. Not in Lean.

- S148. *[numerical]* **Handbook (30), the multiplicative blend with volumes `w m^(2−p)`, on the Wisconsin fund** (2026-12-08; Deep Review lead 5, `paper/reviews/2026-12-07-deep-review.md`; paper §9.3 "We have not run it on the fund"; S97–S99, Finding 55, handbook `res:ratioUnits`).
  `runs/lgpif-mult.js`, output `lgpif-mult.out.txt` (about a minute); reuses S97's data, GLM and moment code (`lgpif-glm.js`), S98's shrinking and scores, and S99's per-year fits (`lgpif-glm-years.js` now exports `yearSpread`; its output is unchanged).
  **How S98–S99 combined γ_Q with the multiplicative GLM.** The tariff is `m = exp(c + γ·(x − x̄)ᵀβ̂)`: the log-link effects (relativities) are *raised to the power γ* (Zellner's ridge on the log scale), the intercept `c` reset so that `Σ w m = Σ` training losses (`shrunk` in `lgpif-glm-shrink.js`). Step 3 (`credOnGLM` in `lgpif-glm.js`) is then Handbook (30) at **p = 1**: ratios `loss/(w m)` with volume `w m` (expected claims), one z per layer (split) or on the total, collective = volume-weighted mean ratio. So (30) *had* been run, at p = 1; what §9.3 means (and what was not run) is the volume with the GLM's own p̂ (1.74, exponent 0.26) and with p = 2 (exposure), which this study adds.
  **Design.** Tariff: GLM as fitted (intercept reset) and γ_Q-shrunk, both refitted per fold (p̂ by profile likelihood, γ_Q from the per-year fits). Step 3: ratios `R = loss/(w m)` blended with volume `ṽ = w m^e`, e ∈ {1, 2 − p̂, 0}, split and unsplit; also an additive step 3 on `y − m` with volume w ("the steps are additive", §9.3). Scores as S98 (coverage-weighted, leave one year out, 5,591 entity-years, pool = 100, paired Δ to S99's γ_Q split with entity-clustered SE).
  **Full data.** p̂ 1.74, γ_Q 0.553 (S99). m per $M at the 5 / 50 / 95 / 99.9 % of entity-years: GLM 170 / 496 / 1840 / 4267, γ_Q 274 / 496 / 1023 / 1628. Between-entity variance of the ratio λ̂ (total) 0.040 / 0.050 / 0.056 (γ_Q; e = 1 / 0.26 / 0) against 0.032 / 0.059 / 0.084 (GLM): small. z for the 99% entity by exposure: γ_Q 0.015 / 0.025 / 0.031, GLM 0.011 / 0.034 / 0.056; the 90% entity ≤ 0.016. The exponent moves z by at most a factor 2 in a range where z is below 0.06. **Balance identity (exact):** the Tweedie score at the intercept is `Σ w m^(1−p)(y − m) = Σ w m^(2−p)(R − 1) = 0`, so the *raw* GLM at p̂ has volume-weighted mean ratio 1 in exactly the volumes of (30) (checked: 1.000 at e = 0.26; 0.993 at e = 1, 0.999 at e = 0, as the fit is not at those p). S98's intercept reset balances total losses (e = 1) instead: for the γ_Q tariff the collective ratio is then 1.000 / 0.963 / 0.949 (e = 1 / 0.26 / 0), for the unshrunk GLM 1.000 / 1.007 / 1.006.
  **Held out** (pool = 100; deviance, MAE, pred/act, Gini ± bootstrap SE ≈ 6): γ_Q tariff alone 100.2, MAE 99.4, Gini 11.3. **Split:** e = 1 (= S99) **98.9**, 96.5, .975, 18.7; e = 0.26 99.0 (Δ +0.06 ± 0.32), 94.7, .936, 19.2 (+0.4 ± 0.3); e = 0 99.1 (+0.17 ± 0.48), 94.0, .921, 19.2 (+0.5 ± 0.4). **Divided by the collective ratio** (restores balance in the volume used): e = 0.26 98.9 (−0.02 ± 0.09), MAE 96.4, .974; e = 0 98.9 (−0.01 ± 0.13), 96.4, .973. Unsplit: 99.6 / 99.4 / 99.4 (balanced 99.4 / 99.3). Unshrunk GLM: tariff 101.9, split 100.6 / 100.5 / 100.4, unsplit 101.4 / 101.1 / 100.9. MSE separates nothing (99.9–100.1). Experience credibility with no tariff (S97) 98.2, Gini 23.3. **Additive step 3** with volume w: Λ̂ = 0 (the noise per $M of coverage, 9.9·10⁸, is dominated by the high-m entities: the variance grows like `m^p`, which volume w ignores), so z = 0 and the price is the rebalanced tariff (100.2, Gini 11.3).
  **Reading.** (1) On this fund the volume exponent does not matter once the level is balanced: ≤ 0.2 points of deviance, inside one SE, because z is tiny at every exponent (the fund's own entity effect is weak, S93, S97). (2) The lower MAE of e < 1 (−2 to −2.5 points) is under-pricing, not skill: the shrunk tariff compresses high-m entities whose ratios are above 1, and the e < 1 collective weights low-m entities more, so the level drops 2.5–8%; MAE rewards that on zero-heavy data (S97), the deviance does not, and balanced MAE is 96.4 against 96.5. (3) For practice: after shrinking or rebalancing a tariff, reset its level in the *credibility* volume `w m^(2−p)` (the GLM's own score balances exactly there), not in total losses, or (30) at p ≠ 1 inherits a level error. (4) The additive step fails here, the multiplicative one is what lets the moment fit see any heterogeneity: the ratio form removes the `m^p` heteroscedasticity.
  *General:* partly: the balance identity is exact for any Tweedie fit at its own p; the sizes (z ≤ 0.06, no gain from p̂ volumes) are one data set. No gap in the theory, so no Finding. Not in Lean.

- S149. *[numerical]* **Tilting the blend's `σ̃ⱼ²` by the fitted `z` (Finding 95), in S80's worlds** (2026-12-08; Finding 95, `Credibility/NoiseMisstated.lean`; Finding 47's open hypothesis "the rates' loss is asymmetric in ζ"; `studies/PLAN.md` Pending). Exploration.
  `runs/tilt-sigma.js [draws=2000]`, output `tilt-sigma.out.txt` (seconds); engine option `opts.tilt` of `fitVC`/`vcEstimate`, off by default.
  **Idea.** Finding 95 compares plugs against a fixed truth; in a fit the plug `σ̃ⱼ²` is the centre and the truth is uncertain around it. `z = τ²/(τ² + v)` is a sigmoid in `log v` (`z'' = (1 − 2z)z(1 − z)` in `log v`), so with a log-symmetric error the best plug for `z` is the mean of `z` over the error: it raises `v` where the fitted `z > ½` and lowers it where `z < ½` (the direction asked for). The size is the fit's own: `eⱼ = √(ζⱼWⱼ)/σ̃ⱼ²` (the relative sd of `σⱼ²` given `σ̂ⱼ²`, Bühlmann one level up, 0 when `β² = 0` so corrBS stays BS); `v'` solves `z(v') = ½[z(ve^{eⱼ}) + z(ve^{−eⱼ})]`, using the τ̂² of the untilted fit. Only the blend's diagonal moves; `ρ̂`, the off-diagonals and `τ̂²` keep the untilted `σ̃ⱼ²` (Finding 48: the level goes into the diagonal anyway).
  **Design.** S80's grid: regime (app, thesis) × σⱼ spread (0, 1, 2) × ρ (0, 0.6) × T (3, 5, 10), J = 8, gamma noise, 2000 paired draws, MSE in % of the floor; columns default (the volume-based `Wⱼ`, S92), tilt, reversed tilt (control), and the two sides alone (z < ½ only, z > ½ only).
  **Result.** Tilt − default: mean **−0.43** points, 15 wins and 7 losses of 36 (beyond 2 SE), range −4.7 (app, σⱼ ×2, ρ 0, T = 3: 329 → 324) to +3.2 (app, σⱼ ×1, ρ .6, T = 10: ± 2.7, outliers). Reversed shift: +0.91, 4 wins, 24 losses, up to +5.9: the direction is right. Equal σⱼ: ≤ 0.2 either way (the tilt is tiny, |Δz| ≤ 0.003). Where it gains: short histories with spread-out σⱼ (T = 3: −1.4 to −4.7 at ρ = 0; −1 to −2.8 at ρ .6), mostly through the cohorts with `z > ½` in the app regime (up-only −4.3 at T = 3, σⱼ ×2) and through those with `z < ½` in the thesis regime (down-only −0.4 to −1.0). Where it loses: thesis regime, T = 10, `z > ½` for 80–96% of cohorts: the up side costs +0.5 to +0.8 (down side −0.1 to −0.4). Down-only: mean −0.14, 22 wins, 4 losses; up-only: −0.29, 16 wins, 11 losses.
  **Reading.** Finding 95's asymmetry is visible in the rates, in the right direction, but small: 0.4 points on average, and the gains come where the default is already poor (hundreds of percent of the floor at T = 3, σⱼ spread 2), not in the regime a pricing actuary with ten years of data sits in, where the tilt is neutral or costs half a point. No default change. The z < ½ side alone is nearly free (22 wins, 4 losses, ≤ 1.1 points), the z > ½ side is where the sign of the effect depends on the world. The first-order target stays open: the best plug is a function of the whole law of `σ̂ⱼ²` (Finding 95: not claimed), and the lognormal two-point average used here is one choice among many.
  *General:* no: a ranking in 36 worlds of one family (J = 8, gamma noise, ρ ≤ 0.6). The sigmoid curvature step is exact (any law of log v symmetric about the plug); the gain is not.

- S150. *[numerical]* **A cross-cohort block in `T` (multivariate Hertig lognormal) against Finding 91's pooled-pattern factor** (2026-12-09; Finding 91, S143; `studies/literature.md` §10bn, Merz–Wüthrich–Hashorva 2012 as used by Delong–Szatkowski 2025). Exploration.
  `runs/mwh-shared-T.js [draws=20000]`, output `mwh-shared-T.out.txt` (200 000 draws, 75 s).
  **Question.** §10bn: their `T` is diagonal (independent across lines); F91 is "`T` with non-zero cross-line blocks". Does a cross-cohort block reproduce S143's common factor, and does a fitted `Ĉ₁₂` / `ρ̂` read it?
  **Design.** J cohorts of one-line triangles (S143's paid and incurred patterns, `m = 0.7`, `w = 1000`, `s² = 1`, T = 10): `C_{j,t,k} = C_{j,t,k−1} e^{ξ}`, `C_{j,t,−1} = w`, `ξ | Θ ~ N(θ_{j,k}, σ_k²)`, cells independent given `Θ`; `Θ` the log link ratios of cohort `j`, **shared by all its accident years**, `Θ ~ N(μ, T)`, `T_k = τ_k²(I + r(11ᵀ − I))`. `σ_k²` set so the pooled CL pattern error has S143's variance; `τ_k²` = that variance (J = 2 pooled), so the block has S143's size. `r ∈ {0, ½, 1}` × CL pattern per cohort / pooled over cohorts; J = 4; control `τ = 0` (pooled). Measured across draws, per accident year: the CL loss ratios `μ̂` (what a fit sees), the realised ultimate `L` (truth), the prediction error `μ̂ − L`; then the shock fit `Ĉ₁₂` (Handbook "Estimating shock and process noise", equal weights) and `ρ̂ = Ĉ₁₂/√(Ĉ₁₁Ĉ₂₂)` (diagonals by the two-weighting system, weights 1 and `p̂`; undefined in 3% (paid) to 18% (incurred) of draws, then not counted). First-order predictions = linear form in `Θ` plus pooled estimation noise.
  **Result** (paid, J = 2, cross-cohort covariance ×10⁻⁴, oldest | middle | newest year; first order agrees within noise unless said).
  *T diagonal, pattern per cohort:* `μ̂`, `L`, error all ≈ 0 (newest 0.22, 0.97, 0.44, noise ±0.5): nothing common.
  *T diagonal, pooled:* `μ̂` −0.08 | 1.86 | **11.89** (first order 11.37 = S143's `m²Γ` 7.58 + 3.79: pooling also replaces each cohort's own pattern by the average, which adds half the parameter variance); `L` ≈ 0 (0.28 newest); error 3.65 (first order 3.79). Nested, zero for developed years, **all of it in the prediction error**.
  *`r = 1`, pattern per cohort:* `μ̂` 8.80 | 7.86 | 7.12 and `L` 8.80 | 8.03 | 7.16 (first order 7.58 flat; noise ±0.7); error −0.26 (≈ 0). **Flat in accident year, in the truth, no prediction error.** `r = ½` halves it (3.45 | 4.16 | 3.46). Cohort means (over years) correlate 0.00 / 0.11 / 0.21 across draws for `r` = 0, ½, 1; the single-year correlation is only 0.01–0.05 (own noise dominates). Incurred: 1.56 | 1.76 | 1.70 vs 1.54.
  *`r = 1`, pooled:* `μ̂` 8.96 | 9.24 | 15.54, `L` 8.96 | 7.84 | 7.60, error 0 | 1.25 | 8.16 (first order 7.58): the flat block plus the nested pooled term, additive; the error is again only the nested part. J = 4 the same (pooled, `r = 0`, newest 5.69 vs 5.68).
  *Fits:* `Ĉ₁₂` for per-cohort patterns is 0.11, −0.04, 0.08 (± 0.17) for `r` = 0, ½, 1: **the flat block is not read** (first order exactly 0: `(e_t − a)ᵀ1 = 0`, centring removes it). `ρ̂` is within ±0.01 of 0 in every row, the raw residual correlation too. For pooled patterns `Ĉ₁₂` is **negative**: −1.66, −1.60, −0.93 (± 0.17) for `r` = 0, ½, 1 (first order +0.57, +0.85, +1.14); incurred −0.33, −0.26, −0.20 (± 0.04; first order +0.12, +0.17, +0.23); J = 4 −0.94. **Control `τ = 0`** (fixed pattern, lognormal noise, pooled): `Ĉ₁₂` −1.05 ± 0.17 vs first order +1.14, newest-year `μ̂` 8.39 vs 7.58, mean off-diagonal entry of the year-by-year cross-covariance matrix 3.04 vs 0.69.
  **Reading.** (1) *No: a cross-cohort `T` block is not S143's factor.* Same size, different object: the block is a **cohort-level** co-movement (every accident year of a cohort carries the same `Σ_k θ_{j,k}`), flat in `t`, in the realised ultimates, with no prediction error; it is the thesis's correlated-`Θ` extension (a cross term in the level covariance), identified only from the spread of cohort means, one draw per portfolio. S143's factor is **estimation error** of a pooled pattern: nested, newest-heavy, none in the truth, all in the prediction error. They add when both are present. (2) *A fitted `ρ̂` reads neither as a market shock:* the flat block is exactly what centring removes (`Ĉ₁₂` 0.08 ± 0.17 at `r = 1`), and `ρ̂` stays below 0.01 because own noise dominates the diagonal. (3) *New, against F91 (ii)'s sign:* with **multiplicative noise** the pooled pattern's `Ĉ₁₂` is biased **down**, not up, even with no parameter variance (control). The first-order derivation of F91 (i) uses `Cov(N_k, C_latest) = 0`, true under additive proportional variance (S143) but not when a cell's noise scales its own cumulative: the pooled `f̂_k` then co-moves with other years' observed levels, which adds a positive off-diagonal mass (3.04 vs 0.69, ×10⁻⁴) that centring subtracts. That mechanism is a hypothesis (the off-diagonal gap is measured; its cause is not isolated). F91 (iv) (pattern from independent data) has no own-cell coupling and is not touched; (i)–(ii) with the pattern fitted on the pricing cells hold for additive noise. The diagonal (variance) part of the first order is confirmed in the multiplicative world (newest year within 5%).
  *General:* partly. The flat/nested distinction is exact in the first-order linear form (`Θ` loads every year of a cohort equally; pooled estimation error loads only the unobserved links), a statement about the model class; the signs of `Ĉ₁₂` are numerical in one world family (J ≤ 4, `r ≤ 1`, `κ = 1`, S143's patterns). Open: the exact off-diagonal covariance of pooled-pattern CL ratios under multiplicative noise. *Settled in S151 / Finding 91 (v):* the newer year's `Γ`, sign of `Ĉ₁₂` flipped.

- S151. *[numerical]* **The exact first-order cross-cohort covariance of pooled-pattern CL loss ratios under chain-ladder-mean noise** (2026-12-09; Finding 91 (v), S150).
  `runs/pattern-shock-mult.js [draws=20000]`, output `pattern-shock-mult.out.txt` (200 000 draws, 30 s).
  **Question.** S150's control (lognormal cells, fixed pattern, pooled) found the off-diagonal (`t ≠ s`) cross-cohort covariance of `μ̂` at 3.04 vs Finding 91 (i)'s 0.69 ×10⁻⁴ and `E Ĉ₁₂` negative. Hypothesis: (i)(b)'s `Cov(N_k, C_latest) = 0` holds for additive increments only.
  **Derivation** (Finding 91 (v)). Under `E[C_{k+1} | C_k] = f_kC_k` the CL residual is a martingale difference, so `Cov(N_k, C_{s,latest}) = Π f·E Var(C_{s,k+1} | C_{s,k}) > 0` for every row in `f̂_k`; this adds `m_im_j(v_t − v_s)` for `s` older than `t`, turning `Γ_ts = v_{min(t,s)}` (older year's) into `v_{max(t,s)}` (newer year's). The truth `L` carries the same term, so the error keeps `v_{min}`; and since `Γ^CL + Γ^add = v1ᵀ + 1vᵀ` is removed by centring, `E Ĉ_ij` flips sign exactly.
  **Design.** J cohorts of one-line triangles (S143's paid / incurred patterns and a two-age pattern `p = 0.4`; `m = 0.7`, `w = 1000`, `s² = 1`), pooled CL pattern. *Additive:* `X_k ~ N(wmy_k, ws²y_k)` independent (Finding 89, S143). *Multiplicative:* S150's lognormal chain with `τ = 0`, `v_k = (e^{σ_k²} − 1)Π_{l<k}e^{σ_l²}/(J n_k)`. Full year-by-year cross-cohort matrices of `μ̂` and of `μ̂ − L`, and `E Ĉ₁₂` (equal weights), against both `Γ`.
  **Result** (×10⁻⁴). *Additive*, paid J = 2: off-diagonal mean 0.69 (older 0.69, newer 2.96; mean abs. error 0.04 vs 2.27); `E Ĉ₁₂` 1.19 ± 0.03 (older 1.14, newer −1.14). Incurred and two ages the same (two ages: 3.83 ± 0.05 vs 3.75). *Lognormal*, paid J = 2: off-diagonal mean 3.02 (older 0.73, **newer 3.09**; mean abs. error 2.34 vs **0.44**), newest year against oldest 7.81 (older 0.00, newer 7.88); `E Ĉ₁₂` **−1.32 ± 0.17** (newer −1.18); incurred −0.22 ± 0.04 (−0.23); two ages −3.79 ± 0.07 (−3.77), off-diagonal 7.61 vs 7.55; J = 4 −0.71 ± 0.17 (−0.59). *Prediction error* `μ̂ − L`, off-diagonal mean: 0.73 vs older 0.73 (paid lognormal), 0.00 vs 0.00 (two ages), in every row the older year's `Γ` (mean abs. error ≤ 0.02).
  **Reading.** S150's gap is explained: the newer-year `Γ` fits the off-diagonal mass (3.02 vs 3.09) and the two-age case exactly. A residual of about 10% remains in single lognormal entries (paid, newest against middle 6.97 vs 7.88; diagonal mean 1.69 vs 1.91; S150's newest year 8.39 vs 7.58), absent in the additive world (mean abs. error 0.04): second order, not isolated. Which `Γ` applies depends on how increments depend on the past (testable in a triangle: within-column slope of the increment on `C_k`), and with it the **sign** of the pooled pattern's bias in `Ĉ`. The extra covariance is shared with the realised ultimates (a real co-movement through the pattern), not prediction error.
  *General:* partly. First-order statement for every world with the chain-ladder conditional mean and variance shares equal to volume shares (Finding 91 (v)); not in Lean; the exact remainder is the named `inSampleRem` of `Factor.integral_crossHat_inSample`.

- S152. *[numerical]* **The stated MSE of a next-year price with a pooled chain-ladder pattern** (2026-12-09; Finding 91 (vi), S151).
  `runs/pattern-shock-mult.js [draws=20000] next`, output `pattern-shock-mult-next.out.txt` (200 000 draws, 25 s).
  **Question.** Under the chain-ladder mean the cohort means' cross-covariance is `m²aᵀΓ^CLa` but the error `μ̂ − L` keeps `m²aᵀΓ^adda` (S151). Which constant does the BLUP's stated MSE carry (Finding 91 (iii)); and what do unequal row sizes (`φ ≠ 1`) do?
  **Derivation** (Finding 91 (vi)). For a target independent of the triangles, extra MSE = `Var(cᵀΔ) + 2Cov(cᵀΔ, cᵀX̄⁰)` = `m²(aᵀΓ^adda + 2Bφᵀc)`, `B = Σ_{s older than t} a_ta_s(v_t − v_s)`: `m²aᵀΓ^CLa` at `φ = 1` under the chain-ladder mean, `m²aᵀΓ^adda` under additive increments (no covariance part).
  **Design.** S151's worlds (paid / incurred / two-age patterns, `m = 0.7`, base row size 1000, `s² = 1`), levels `m + 0.07·N(0,1)` per cohort, equal period weights, rule `c = ½e_k + ½·1/J` for each target cohort `k`, target the next accident year's ultimate loss ratio of cohort `k` (simulated fresh). Each draw computes the rule with the pooled pattern and with the true pattern; reported: mean difference of squared errors (± s.e.), and its two parts. Unequal sizes 500/2500 under lognormal cells of one CV (`φ = W_jΣW/ΣW²` = 0.23/1.15).
  **Result** (×10⁻⁴). *Additive* paid: 0.81 ± 0.02 / 0.83 vs `Γ^add` 0.81 (`Γ^CL` 2.85), covariance part −0.03; two ages 1.88 / 1.87 vs 1.88. *Lognormal* paid `J = 2`: 2.96 / 2.88 ± 0.07 vs `Γ^CL` 2.98 (`Γ^add` 0.85), variance part 0.85, covariance part 2.17 / 2.19 vs `2m²B` 2.13; two ages 5.63 / 5.69 ± 0.05 vs 5.66; incurred 0.60 / 0.59 ± 0.02 vs 0.59; `J = 4` 1.45–1.56 ± 0.05 vs 1.49. *Unequal sizes*: paid small / big target 2.57 / 4.11 ± 0.08 vs 2.64 / 4.06; two ages 5.31 / 7.95 ± 0.06 vs 5.24 / 7.76.
  **Reading.** The stated MSE carries the cohort means' own off-diagonal constant, never the prediction error's when the two differ: under the chain-ladder mean 3.5× the reserving parameter error on the paid pattern. The variance part is always `Γ^add`; the covariance part (rows that drive `f̂` also drive their own estimate) is the whole difference. With unequal sizes the cost depends on the rule through `φᵀc`, so the BLUP tilts (by `m²B(φ_j − φ_i)` in `ℓ`; small here). One entry 2.5% off (two ages, big cohort, 3 s.e.): second order, like S151's residual.
  *General:* partly. First-order statement for every world with additive increments or the chain-ladder mean and `φ` constant over a cohort's years (Finding 91 (vi)); the weight identity `blup(D + u1ᵀ + 1uᵀ + c11ᵀ) = blup(D, ℓ − u)` is exact algebra, a Lean target; not in Lean. *Since then in Lean:* the weight identity is `Core.blup_add_rankTwo_one`.
- S153. *[numerical]* **Does a low-rank between-cohort layer covariance pay? Rank-1/2 PSD `Λ̂` against the free fit** (2026-12-09; exploration, Finding 98's conjecture; Finding 59, 63).
  `runs/layers-lowrank.js [R=300]`, output `layers-lowrank.out.txt` (215 s).
  **Question.** Cohorts that differ by a severity scale `s_j` (claims `s_jY`, the exposure-curve assumption) and a frequency level `θ_j` have layer means `fθ_j h(s_j)`, `h(s) = E g(sY)`, so to first order `Λ ≈ f²(cθ² uuᵀ + cs² vvᵀ)`, `u = h(1)`, `v = h'(1)`: rank 2 (1 without frequency spread). Fitting that rank from the same `B − Ŝ/T` should cut Finding 63's price `(P + 1)q/(J − 1)`. Does it, and what does a false scale assumption cost?
  **Design.** `P = 3` layers `[0, 25k], (25k, 100k], > 100k`, `T = 5`, `f = 0.1`, mean claim 10 000 at `s = 1`, one volume `v ∈ {200, 2000}` policies per cell; lognormal (σ = 1.5) and Lomax (α = 3) severities; cohorts nested `J = 10 … 200` from one draw of 200, 300 draws. Worlds: *scale* (`s` CV 0.3), *scale+freq* (`θ` CV 0.3), *+shape* (also σⱼ = 1.5 + 0.3z, αⱼ = 3 + 0.6z, mean fixed), *shape only* (`s = 1`, spread doubled, `θ` CV 0.3). Fits through `Layers.mbs` (`Λ̂ = B − Ŝ/T`): free (PSD projection), rank k = 1, 2 as the Frobenius-best PSD part (F) or after whitening by `Ŝ̄` (W); split, unsplit (scalar BS on the total), oracle `Z = Λ(Λ + S̄)⁻¹` with the true `Λ` (10 000 cohorts, quadrature) and cohort-average noise. Error: `aᵀ(μ̂ + Ẑ(mⱼ − μ̂))` against the true `aᵀfθⱼhⱼ` (exact by quadrature), for the total `a = 1` and the top layer `a = e₃`; excess over the oracle, same draws.
  **Result** (total premium, excess over the oracle in %, `J = 60` / `J = 200`). *Scale, lognormal, v = 200*: free 9.8 / 4.1, rank-1 W 8.4 / 3.2 (F 9.4 / 3.5), split 19.8 / 18.9, unsplit 42 / 44; top layer 47.5 / 26.5 against 36.6 / 16.6. *v = 2000*: free 5.8 / 2.3, rank-1 6.8 / 4.4 (the 1.2% second eigenvalue is now a bias). Lomax scale, v = 200: 6.2 / 2.2 against 6.5 / 2.0, top layer 108 / 48.5 against 65 / 22; v = 2000: 2.3 / 0.9 against 5.6 / 4.7. *With a frequency spread (rank 2)*: v = 200 rank-1 12.6 / 7.7 against free 12.0 / 4.6; v = 2000 **97.8 / 114.6 against 2.6** (Lomax 146 / 151 against 0.9). *Shape worlds*: lognormal +shape, v = 2000 rank-1 489 / 505 against free 5.5 / 1.9, rank-2 12.7 / 10.8; shape only, 324 / 322 against 4.1 / −0.5 (the oracle's common noise is not exact when σⱼ varies). The first-order formula misses 3–5% of ‖Λ‖ in the scale worlds, 27% (lognormal +shape), 71% (lognormal shape only); in the Lomax shape worlds shape moves the top layer along `v`, so it misses 4% (a weak misspecification). Rank 2 = free within 0.3 points at `P = 3` (5 against 6 parameters) except where the third eigenvalue (1–3%) matters (+shape at v = 2000: 10.8 against 1.9). Crossing `J` of the free matrix above split (total premium), empirical against Finding 63's `J*` (true moments), v = 200 / 2000: lognormal scale 20 / 10 against 47 / 9; scale+freq ≤ 10 / ≤ 10 against 30 / 9; +shape 200 / 10 against 194 / 14; shape only 60 / 20 against 324 / 26; Lomax scale 60 / 10 against 44 / 10; scale+freq 20 / 15 against 30 / 10; +shape 15 / 10 against 43 / 13; shape only 20 / 20 against 58 / 35 (grid 10, 15, 20, 30, 40, 60, …). **Rank 1 does not cross earlier than free** (lognormal scale v = 200: 30 against 20; Lomax 60 against 60); top layer 15 against 15 (lognormal), 20 against 30 (Lomax v = 200).
  **Reading.** (1) The scale idea holds as geometry (rank ≤ 2 to within 3–5%), but at `P = 3` the free `Λ̂` has only 6 parameters and one noisy direction already dominates it, so truncating gains little: 0.5–1.5 points of the total's excess, more only for the top layer in thin data (−26 points, Lomax, `J = 200`, v = 200). (2) The price is bias: the small second direction (1–5% of `Λ`) costs more than the variance it saves once volumes are large, and an omitted frequency direction is catastrophic (×5–50, worse than split) because the blend then pools that direction completely. Rank 1 is only safe when the frequency spread is truly absent, which is not a typical portfolio. (3) Rank 2 is free at `P = 3`; low rank can only matter with more layers (free `P(P+1)/2` against `r(2P − r + 1)/2`; at `P = 6`: 21 against 6 / 11). (4) Finding 63's `J*` for the free fit is above the empirical crossing by a factor 1.7–6 in 6 of 16 cases, within a grid step in 8, below in 2 (Lomax scale v = 200: 44 against 60; scale+freq v = 2000: 10 against 15): conservative, not exact. Whitened (W) against Frobenius (F): no consistent winner (W better at `J ≥ 60` in thin data, worse at small `J` for the top layer).
  *General:* open (candidate, not for Lean yet): a rank-`r` price, whether the first-order excess of the truncated fit is `(P r − r(r−1)/2 + 1)q/(J−1)`-like with an added bias term `‖Λ − Λ_r‖`-weighted. It does not pay at `P = 3`, so no Lean target (Finding 98 updated).

- S154. *[numerical]* **Does low rank pay at more layers? Rank 1/2/3 and a data-chosen rank against the free fit at `P = 6`** (2026-12-09; exploration, S153's open question and Finding 98's closing line; Finding 59, 63).
  `runs/layers-lowrank-P6.js [R=300]`, output `layers-lowrank-P6.out.txt` (199 s).
  **Question.** S153 (`P = 3`) found rank ≤ 2 geometry but no robust gain, with only 6 free parameters to save from. Free `Λ̂` has `P(P+1)/2` parameters, rank `r` has `r(2P − r + 1)/2`: at `P = 6`, 21 against 6 / 11 / 15 (r = 1 / 2 / 3). Does a low-rank fit pay now, and can the rank be chosen from the data?
  **Design.** As S153 with `P = 6` layers whose cuts give each layer an equal share (1/6) of the expected claim amount at the baseline (`s = 1`; lognormal cuts 2116 / 5738 / 12267 / 25590 / 62457, Lomax 1909 / 4495 / 8284 / 14641 / 28989), mean claim 10 000, `T = 5`, `f = 0.1`, `J = 10 … 200` nested, `v ∈ {200, 2000}`, 300 draws; worlds *scale+freq* (`s`, `θ` CV 0.3) and *+shape* (also σⱼ = 1.5 + 0.3z, αⱼ = 3 + 0.6z). Fits: split, free (PSD projection), rank 1, 2, 3 (whitened by `Ŝ̄ = Ŝ/(vT)`, S153's "W"; F not rerun), and **rule**: rank = number of eigenvalues of `Ŝ̄^-½(B − Ŝ/T)Ŝ̄^-½` above the noise edge `(1 + √(P/J))² − 1` (the top eigenvalue of a pure-noise whitened sample covariance, less the identity subtracted), at least 1. Oracle `Z = Λ(Λ + S̄)⁻¹` (true `Λ` from 10 000 cohorts by quadrature). Errors for the total (`a = 1`) and the top layer (`a = e₆`), excess over the oracle on the same draws.
  **Result** (excess over the oracle, %, total premium; top layer in brackets; `J = 60` / `J = 200`). *Right rank, thin data (v = 200)*: lognormal scale+freq free 17.4 / 7.2 (79 / 39), rank 2 15.9 / 4.7 (70 / 24), rule 17.6 / 5.5 (85 / 30), split 44 / 43 (188 / 200); Lomax scale+freq free 7.8 / 3.1 (31 / 14), rank 2 7.3 / 3.1 (24 / 11), rule 8.1 / 3.4 (29 / 14). *Right rank, large volume (v = 2000)*: lognormal free 12.7 / 4.9, rank 2 11.4 / 8.1 (top 40 / 25 against 53 / 21), rule 12.4 / 5.9; **Lomax free 3.3 / 1.4, rank 2 32.0 / 33.3**, rule 3.3 / 1.2: the 0.5% third eigenvalue is bias once the noise is small. *+shape (4 directions in the lognormal)*: v = 200 lognormal free 17.7 / 8.4, rank 3 20.7 / 7.5, rule 23.6 / 8.9, rank 2 80 / 87 (the 29% second and 2% third directions); v = 2000 free 5.5 / 1.6, rule 10.1 / 2.7, **rank 3 32 / 35** (the 0.6% fourth direction), rank 2 613 / 686; Lomax +shape v = 2000 free 3.5 / 0.7, rule 4.8 / 1.4, rank 3 5.4 / 2.9, rank 2 67 / 68. **Rank 1 is ×10–1000 off in every world** (Lomax v = 2000 scale+freq 1731 / 1760; lognormal v = 200 112 / 113): the frequency direction is always missing. *Rule*: mean chosen rank 1.6–2.6 in scale+freq (true 2 + a tail of tiny directions), 3.0–4.6 in lognormal +shape v = 2000, 1.9–3.6 in Lomax +shape; at `J = 10–30` it is 10–28 points worse than free (lognormal v = 200 `J = 10`: 50 against 28), for `J ≥ 60` within 0–6 points of free and never better than free by more than 1.7 on the total (top layer up to 9 at `J = 200`, lognormal v = 200). *Crossing `J` against split (total, grid 10, 15, 20, 30, 40, 60, 80, 120, 200), Finding 63's `J*` in brackets*, in the order lognormal sf v = 200 / 2000, +shape 200 / 2000, Lomax sf 200 / 2000, +shape 200 / 2000: free 10 / 10 / 80 / 15 / 10 / 10 / 10 / 10 (`J*` 38 / 11 / 140 / 18 / 23 / 10 / 27 / 11); rank 2 20 / 10 / >200 / >200 / 15 / >200 / 20 / >200; rule 20 / 10 / 120 / 30 / 15 / 10 / 20 / 20. Top layer: free 10 / 10 / 20 / 10 / 10 / 10 / 10 / 10 (`J*` 52 / 12 / 109 / 17 / 21 / 9 / 26 / 10). The first-order `f²(cθ²uuᵀ + cs²vvᵀ)` misses 10–14% of ‖Λ‖ in the scale+freq and Lomax worlds (S153: 3–5% at `P = 3`), 43% in lognormal +shape; the top eigenvalue shares are 91–94% / 6–9% in scale+freq.
  **Reading.** (1) At `P = 6` the picture is S153's, not a new one: the right rank gains 1.5–3.3 points of the total's excess in thin data (lognormal; ≤ 0.6 Lomax; both at `J ≥ 60`) and up to 19 for the top layer, the same order as at `P = 3` although 21 parameters become 11, because the free fit's excess is already small at `J ≥ 60` (7% at `J = 200`, `v = 200`), and with large volumes the 0.2–0.6% trailing directions turn the saving into bias (Lomax 32 against 3.3, lognormal +shape 35 against 1.6). (2) A rank that is too low is a catastrophe (rank 1 everywhere, rank 2 when the world has 4 directions) and one that is right but not exact is bias at large volume; so a fixed rank has to be checked against the data. (3) The data rule needs no hand-set number and avoids the worst, but does not beat the free fit: it is the safe form of low rank, and the free fit with PSD projection is already as safe. Its noise edge is the Gaussian one; claims are skewed, and at `J = 10–30` it keeps a spurious direction or drops a real one (mean rank 1.6–2.1 in scale+freq against the true 2). (4) Finding 63's `J*` for the free fit stays conservative: at or above the empirical crossing in all 8 worlds (the grid floor is 10, so 6 are only bounds), 1.7–4× above it at `v = 200` (140 against 80; 38 against 10; 23 against 10; 27 against 10), equal at `v = 2000` except lognormal +shape (18 against 15). (5) Whitened (W) only; F not rerun.
  *General:* a rank-`r` price with a bias term `‖Λ − Λ_r‖`-weighted is not worth stating: the bias term dominates exactly where the saving would be (large volume, `J ≥ 60`), and the noise-edge rule is no gain over the PSD projection. Parked (Finding 98 updated; no Lean target).

- S155. *[theory]* **The floor of a data-chosen cut** (2026-12-09; exploration, review lead L1; Finding 99, 43, 60; S61, S96).
  `runs/cut-floor.js [R=5000]`, output `cut-floor.out.txt` (seconds).
  **Question.** Does the best two-group cut of the sorted estimates always gain at least `(Σw|x − x̄|)²/W` (the cut at the mean), how close is the floor, and what does the cut do to a hierarchical credibility fit when there are no groups?
  **Design.** `n` = 5, 10, 20, 50, 100 cohorts; volumes 1 or `exp(1.5 Z)`; noise variance 1 per unit volume, normal, Laplace or centred `χ²₁/√2` (skewed); null world (all levels equal) and, for normal, two halves `3σ` apart. Best cut over the `n − 1` cuts of the sorted estimates, its gain `B*`, the floor, the total `T`, and `Z_G = W_g t/(W_g t + 1)` with the ANOVA group variance `t = max(0, (B* − 1)/(W − ΣW_g²/W))`.
  **Result.** No violation of the floor in any draw. Null, equal volumes, normal: `E B*` 3.29 / 13.0 / 64.0 at `n` = 5 / 20 / 100, floor 2.90 / 12.4 / 63.4 (`(2/π)(n − 1)²/n` = 2.04 / 11.5 / 62.4), a fixed cut 1; share `B*/T` 0.82 / 0.69 / 0.65; Laplace and skewed alike (skewed `B*` 69 at `n = 100`); unequal volumes lower (normal 42.8 at `n = 100`). Group credibility at the null 0.58 / 0.92 / 0.984 (`n` = 5 / 20 / 100), with clusters `3σ` apart 0.96 / 0.98 / 0.996; share with clusters 0.81 / 0.78 / 0.75.
  **Reading.** A data-chosen cut costs about `(2/π)(n − 1)` noise units of optimism at the null, not one; its fitted group credibility and its explained share barely distinguish noise from real clusters. *General* (Finding 99: the floor is proved pathwise and, at the null, for any independent noise); the numbers for unequal volumes and the clusters are this design's.
  *General:* proved (Finding 99): the floor (squared mean absolute deviation over the total volume) holds for every data set, and at the null for any independent noise; the numbers for unequal volumes and the clusters are this design's.

- S156. *[exploration]* **Soft membership against a data-chosen hard cut** (2026-12-09; review lead L1 step 2; Finding 100, 99).
  `runs/soft-vs-cut.js [R=4000]`, output `soft-vs-cut.out.txt` (seconds).
  **Question.** Does Bühlmann–Straub on the cohorts, or a hierarchical blend with the group level shrunk, beat the group means of a data-chosen two-group cut in every world?
  **Design.** `n` = 20, 100 cohorts, equal volumes, normal noise of variance 1 (known). Worlds: normal levels `τ²` = 0, 0.25, 1, 4, 9; two equal clusters `Δ` = 1, 2, 3, 4, 6, 10 noise units apart with within spread `τ_w²` = 0 or 1. Fitted: BS (`Ẑ = max(0, 1 − 1/S²)`), median cut, best cut (S155), hierarchical blend on the best cut (S155's `Ẑ_G`, `Ẑ_w` from the pooled within variance), the same in Jewell's form with Finding 99's null floor `(2/π)(n − 1)²/n` subtracted from the gain; loss per cohort, mean over draws; large-`n` theory for normal levels.
  **Result.** Theory and simulation agree (`n = 100`, median cut 0.64 / 1.00 / 2.09 / 3.86 against 0.64 / 1.00 / 2.09 / 3.91 at `Z` = 0 / ½ / 0.8 / 0.9). Normal levels: BS 0.02 / 0.52 / 0.81 / 0.90 (`n = 100`) beats every other rule; hier 0.63 / 0.99 / 1.17 / 1.09, floor-corrected 0.28 / 0.98 / 1.17 / 1.09. Tight clusters (`τ_w² = 0`, `n = 100`): BS wins up to 2σ (0.52 against 0.77), the cut from 3σ (0.64 against 0.71), 0.035 against 0.90 at 6σ. Clusters with `τ_w² = 1`: BS wins against the cut at every gap; hier beats both from 6σ (0.69 against 0.91). `min(BS, best cut)` is far below every fitted rule in the clustered worlds.
  **Reading.** Neither rule wins in every world: the cut is a step function and wins only on step-shaped levels; on a continuous spread it loses at least 23% of the total variance per cohort. *General* only as the large-`n` normal formula (Finding 100); the cluster numbers are this design's.
  *General:* partly. The large-`n` normal-levels excess of the cut over Bühlmann–Straub is a derivation (Finding 100), not in Lean; the cluster counterexample and the rankings are this design's. Listed as a target in `notes/general-map.md`.

- S157. *[exploration]* **Choosing between pooling and a data-chosen cut** (2026-12-09; review lead L1 step 3; Finding 101, 100, 99).
  `runs/cut-select.js [R=2000] [B=40]`, output `cut-select.out.txt` (about 5 minutes).
  **Question.** Can a fitted rule with no hand-set number choose between Bühlmann–Straub and a data-chosen two-group cut (or a hierarchical blend on it) and come close to the oracle `min` in S156's worlds?
  **Design.** S156's worlds (`n` = 20, 100; normal levels `τ²` = 0–9; two clusters 1–10σ apart, within spread 0 or 1), the data as two years of half volume (noise variance 2 each, mean of the two has variance 1). Candidates BS, best cut, hier (S156), hierD (group credibility `1 − σ²(df̂ − 1)/B*`, within `1 − σ²(n − df̂)/W`, `df̂` the cut's degrees of freedom by parametric bootstrap, `B = 40`, centre `x̄ + √Ẑ(x − x̄)`). Choice rules: EH (share `B*/T` above the simulated normal-null 95% point → hier, else BS), CP (in-sample loss plus `2σ²df̂/n`, minimum over the four), HO (fit on one year, score on the other, both folds, minimum over the four, then refit on both years). Reference: NPMLE empirical Bayes (40-point grid, 100 EM steps, normal noise). Oracles `min(BS, best)`, `min(BS, best, hier)`.
  **Result.** `n = 100`, mean / worst excess over `min(BS, best, hier)`: HO 0.012 / 0.06, NPEB 0.020 / 0.10, CP 0.032 / 0.29 (misses tight clusters 4σ apart), hierD 0.032 / 0.08, EH 0.040 / 0.17, `min(BS, best)` 0.038 / 0.38, BS 0.18 / 0.94, hier 0.26 / 0.61. `n = 20`: EH 0.061 / 0.17, CP 0.069 / 0.30, hierD 0.077 / 0.14, HO 0.080 / 0.21, NPEB 0.120 / 0.24, BS 0.18 / 0.87. Null share of the best cut: mean 0.6865 / 0.6467, 95% point 0.7920 / 0.7000 at `n` = 20 / 100. Bootstrap df of the cut: 14.0 (`n = 20`) and 65.0 (`n = 100`) at the null, 2–3 for tight clusters 10σ apart. hierD at normal levels, excess over BS 0.02 / 0.04 / 0.08 / 0.08 / 0.05 at `Z` = 0 / 0.2 / ½ / 0.8 / 0.9 (large-`n` theory 0 / 0.02 / 0.08 / 0.08 / 0.05).
  **Reading.** The open item of Finding 100 has fitted answers: a held-out year chooses well when the candidates differ a lot (unlike Finding 60's close credibility fits), and the cut's degrees of freedom, used inside the group credibility, turn the hierarchical blend into a rule that is never far from the best. *General* only as the identity `E B* = signal + σ²(df − 1)` and the large-`n` normal formula (Finding 101); the rankings are this design's (equal volumes, known `σ²`, two groups).
  *General:* partly. The mean identity `E B* = signal + σ²(df − 1)` and the unbiasedness of the adjusted between sum of squares for known `df` are proved for any noise law (Finding 101); the rankings of the choice rules are this design's.

- S158. *[exploration]* **Structured noise covariance `K = L + C + S` judged by the premium of cohorts and of their total** (2026-12-10; review lead L2, first step; after S107, S113, S33–S35, S144–S146; literature §10br).
  `runs/struct-k-totals.js [J=30] [R=300] [T list] [worlds]`, outputs `struct-k-totals.out.txt` (J = 30, 300 draws per cell, about 3 minutes per T) and `struct-k-totals-J80.out.txt` (J = 80, 60 draws, T = 5, worlds W1, W5).
  **Question.** S107 judged a distance-structured noise correlation only on per-county rates (a tie with BS, level share ≈ 3%). Does a structured `K̂` change the premium of a TOTAL, where off-diagonal covariance counts most, and which structure (distance decay, low rank, taper, unstructured) is worth fitting from 3–10 years?
  **Design.** J = 30 cohorts at fixed random points of the unit square, levels `θⱼ ~ N(0, 1)`, volumes `V_j` lognormal (sd 1) with a year wobble, noise of the cohort-year mean with covariance `Kⱼₖ/√(wⱼₜwₖₜ)`, `K = D^½ρD^½`, `σⱼ² = 3·exp(0.6 z)`, `ρ = (1 − c_L − hⱼ)I + c_L·exp(−d/0.3) + ΛΛᵀ`. Worlds: W0 none; W1 decay (`c_L` .4); W2 one same-sign factor (h .3); W3 two random-sign factors; W4 decay .25 + one factor .2; W5 decay + two factors. Every rule shares `σ̂ⱼ²` and the unbiased pair estimates `ρ̂ⱼₖ` (thesis §2.8) and differs in `R̂`: `diag` (BS), `unstr` (clipped, PSD-projected), `taper` (Wendland, range by leave-one-year-out loss on the held-out cross products), `dist` (S107's `(1 − r∞ − r₀)I + r∞11ᵀ + r₀e^{−d/R}`), `rank` (principal-axis factor, k ≤ 3 by the same loss), `rank1`/`rank2` (k known), `dist+rank`, `diagT` (`R̂ = I`, true `σⱼ`), `oracle` (true `ρ`, `σ`). Premium: `τ̂²` by moments, GLS mean, BLUP; also with `τ²` given (`levK`, `totK`). Scores next year (shares `vⱼ`, τ² units), paired differences against `diag` over draws: `lev` `Σ vⱼ(μ̂ⱼ − θⱼ)²`, `tot` `(Σ vⱼ(μ̂ⱼ − θⱼ))²`, `rlz` the same total against the realized next year, `risk` `log` of `K̂`'s variance of next year's noise total over the true one.
  **Result** (T = 10; % change of `lev` / `tot` against `diag`, SE 1–8 points; `levK`, `totK` agree within a few points). *Value of the structure alone* (oracle against `diagT`): W1 −5 / −14, W2 −20 / −44, W3 −14 / −18, W4 −18 / −37, W5 −10 / −12 points: about twice as much on the total as on a cohort, except where the factor signs are random (W3, W5), where the total's noise cancels. *Fitted:* `dist` −3.7 / −6.8 (W1), −17.5 / −32.8 (W2), −0.2 / +1.4 (W3), −14.4 / −29.7 (W4), −1.8 / +0.1 (W5), +0.1 / +1.3 (W0); `taper` −0.5 / −1.7, −7.0 / −16.1, ≈ 0, −6.1 / −14.9, −0.4 / +1.7, 0 / 0; `rank` by loss −13 / −20 in W2, −9 / −20 in W4, ≈ 0 elsewhere, and 0 at T ≤ 3 in every world (the loss never finds the factor in 2–4 training years); `rank1` (k known) −16 / −29 in W2 and −4 / −10 in W3; `unstr` +13 to +29 on `lev` in four worlds (W0, W1, W3, W5; +1 in W4, −4 in W2) and on `tot` −30 (W2), −23 (W4), but +34 (W0), +37 (W1), +19 (W5), +7 (W3). *Risk statement:* the mean `log(K̂-variance / true)` of the total's noise is for `diag` −1.09 (W1), −2.01 (W2), −1.88 (W4), −0.82 (W5), ≈ 0 (W0, W3): 3–7 times too low where the shock is same-sign; `dist` −0.09, −0.18, −0.15, −0.05, with rms 0.3–0.5. *Realized total* (`rlz`): `dist` −1.8 (W2), −3.1 (W4) at T = 10, −6.9 at T = 5; next year's noise (0.55 τ² against a level error 0.05) dominates, the same dilution as S107, S113. *T = 3:* `diag` against `diagT` costs +15–19% on `lev` and +90% on `tot` (the noise in `σ̂ⱼ²` of the large cohorts), more than any structure gains; `dist` −13.5 / −14.1 (W2), −10.7 / −10.8 (W4). *Artifact logged:* with the moment `τ̂²` and T = 3 the `unstr` total looks 40% better than `diag` in W0 (no correlation at all); with `τ²` given (`totK`) it is −2% (`τ̂²`'s noise, not `K̂`); read `levK`/`totK` for `K̂`. *J = 80, T = 5, 60 draws:* oracle against `diagT` is −15 / −34 (W1) and −18 / −34 (W5); `dist` gets −8.9 / −5.4 and −5.8 / −24.0 (SE up to 12).
  **Reading.** For rates the S107 conclusion stands (the structure is worth ≤ 0.5% of a year's error). For a total it is worth about twice as much on the premium and an order of magnitude on the *risk statement*, but (i) only a one-parameter, distance-based fit gets there from 3–10 years, (ii) it is worth fitting only where the shock is same-sign (common year, weather) since random-sign factors cancel in the sum, (iii) the realized error of next year's total barely moves, so on data the benefit shows as a calibrated total risk, not a lower point error, (iv) at T ≤ 5 per-cohort variances `σ̂ⱼ²` matter more for a total than any structure. Crop step (3) not run: the sim's realized-total gain (≤ 7%, SE 2–3) is what S113 measured with the distance BLUP (96.8 ± 4.0), and the premium's level error of a total is not observable on data; the crop question left is the calibration of `risk` for taper/rank, parked in `studies/PLAN.md`.
  **General target** (proved 2026-12-12, `Credibility/CoreTotal.lean`, Finding 102: exact as stated; the gate with `ℓ*_v` is first order only, exact with `ℓ̂_v`; the ratio ≤ J is open). For a linear target `t = vᵀθ` (`Σv = 1`) and the plug-in BLUP under a working `K̂`, with `Ω = τ²I + M(K)`: the excess MSE is *exactly* `(ℓ̂ − ℓ*)ᵀΩ(ℓ̂ − ℓ*)` (cohort case: `Core.predMse_eq_blupWeight_add`; the total by linearity in `v`, to check against `CoreVector`), and to first order `ℓ̂ − ℓ* = −Ω⁻¹P(ΔΩ·ℓ*_v − Δτ²v)` with `ℓ*_v = Σ vⱼℓ*ⱼ` and `P` the projection off the unbiasedness constraint. So `K̂` enters only through its action on the target's own weight vector (the analogue of Fonseca 2026's `Ew` for the GMV portfolio, §10br): a cohort uses one row of `ΔM`, a total the share-weighted sum of rows, which adds coherently when the errors share a sign; blind directions: `ΔΩ ∝ Ω`, and (S144, Sherman–Morrison) a constant shock on a diagonal `K̂` for the premium, though not for the risk `vᵀKₙv`. Consequences to prove: a gate for totals in the style of Finding 65 (`excess ≤ ‖ΔΩℓ*_v‖²` in the `Ω⁻¹`-norm, observable from `K̂`), and the ratio total : cohort of the first-order excess for equal-sign errors (≤ J).
  *General:* partly. The ranking of the fits and every number are this design's six worlds, one set of locations, normal draws and T ≤ 10; the excess identity and the first-order form are derived by hand (not in Lean) and hold for every world. *Since then in Lean:* the excess identity (`Core.predMse_eq_totalWeight_add`) and the first-order price of a total, at most the sum of the cohorts' prices (`Core.totalPrice_le_sum_blupPrice`).

- S159. *[exploration → general target]* **Per-cohort intervals for the credibility blend: coverage by the cohort's own level** (2026-12-12; review lead L4, first step; after Reluga et al. 2026 (§10bs), literature §10bt; Finding 105).
  `runs/cohort-intervals.js [R=1000] [B=200]`, output `cohort-intervals.out.txt` (about 1 minute).
  **Question.** Every MSE in the core averages over the collective's levels, so `blend ± 1.96√MSE` is right on average, not for a given cohort. How far from 95% does a cohort land by its own level, volume and T, under skewed claims, and does a bias-aware, bootstrap or conformal interval fix it? How often is a cohort underpriced?
  **Design.** `J = 30` cohorts, volumes `w = exp(N(0,1) − ½)`, levels `θⱼ` lognormal (mean 1, variance `τ² = 0.5`), `T` years, `X_jt = θⱼ + e_jt`, `Var e = σ²/w`, `σ² = 2`; `e` normal, lognormal (`s = 1`, skewness about 6) or compound Poisson-gamma (Poisson(`w`) claims of Exp(1), exact mean and variance). The fit is Bühlmann–Straub with `σ²`, `τ²` estimated (truncated at 0). Intervals: `naive` (`z D + (1 − z)²τ²/Σz`), `cond` (noncentral critical value, bias from the SURE term `max(0, (x̄ⱼ − μ̂)² − D)`), `pboot` (parametric bootstrap of `blend* − θ*ⱼ`, normal levels and noise, B = 200), `rboot` (same, noise resampled from pooled standardized residuals), `csi` (Zhang–Tuoto split-conformal shrinkage interval, scores standardized by `√Dⱼ`, 10 training and 19 calibration cohorts per cohort). Bins by `ξ = (θ − 1)/τ`: low `< −0.5`, central `±0.5`, upper `(0.5, 1.5]`, extreme `> 1.5`.
  **Result** (T = 5, normal / lognormal / cpg; coverage of 95%): *overall* naive 89.5 / 90.1 / 88.9, cond 82.6 / 84.4 / 82.1, pboot 90.4 / 90.8 / 89.6, rboot 90.3 / 90.4 / 89.4, csi 94.9 / 94.7 / 94.7; T = 3: 86–89 for the model-based, T = 10: 91–93. *By level* (naive, normal): low 91.0, **central 96.2, upper 84.2, extreme 53.4**; lognormal 91.3 / 96.3 / 86.6 / 56.0; cpg 89.8 / 96.4 / 83.7 / 50.2; pboot and rboot within 3 points of naive in every bin; cond 67.5 / 65.8 / 58.9 in the extreme bin (better) and 77–82 in the low bin (worse); csi 71–74 in the extreme bin and about 95 in the low and upper. *By volume* (normal): small cohorts (`w < 0.4`) naive 89.3, csi 98.3 (half-width 2.8 against 1.1); large (`w > 1.2`) naive 90.4, **csi 88.8**. Misses are almost all on the underpricing side (`θ` above the interval): 98% of the misses in the upper bin, 100% in the extreme bin. *Underpricing by the blend itself* (T = 5, normal): blend `< 0.9θ` for 37% of cohorts (central 37, extreme 81), `< 0.75θ` for 25% (extreme 64); T = 10: extreme 73 and 47; lognormal and cpg 2–4 points worse overall.
  **Reading.** (i) The per-cohort failure is the *level*, not the noise law: central cohorts are over-covered (96%), extreme ones fall to 50–56%, in all three noise worlds (the noise law moves coverage ≤ 4 points). This is exactly what Finding 105's identity predicts, not an estimation artefact. (ii) The bootstrap line (pboot, rboot) removes about a sixth of the *marginal* shortfall (89.5 → 90.4) and none of the per-level one; `J = 30` and `T ≤ 5` leave the estimated `τ̂²` too noisy. (iii) The SURE-bias plug-in (`cond`) helps the extreme cohorts and hurts the rest (the plug-in bias is noisy and truncated), so it is worse on average: not a fix. (iv) Conformal CSI reaches 95% marginally under skew, at about twice the width; it is wide where the volume is small and short where it is large (88.8%), so it is not conditional on volume either, and the extreme cohorts stay at 71–74%. (v) Reluga et al.'s 2–4% is not reproduced here: it needs the shrinkage bias to be large relative to the noise (their learner's bias is not a random effect with the fitted `τ²`); with a matched `τ²` the worst bin is about 50%.
  **General target** (Finding 105; hand-derived, not in Lean): for `E x̄ⱼ = θⱼ`, `Var x̄ⱼ = Dⱼ`, `z = τ²/(τ² + D)`, fixed `μ`, `ξ = (θⱼ − μ)/τ`: `E(blend − θⱼ)² = (z + (1 − z)ξ²)·E_unc(blend − θⱼ)²` (second moments only; follows from `Core.integral_sq_blend_given_level` and `zD = (1 − z)τ²`). Under normal noise the naive interval's coverage given `θⱼ` is `Φ(1.96/√z − b) − Φ(−1.96/√z − b)`, `b = √((1 − z)/z)·|ξ|` (checked against 200 000 draws: ξ = 0, 1, 2, 2.5 at z = 0.38 give 0.998, 0.971, 0.736, 0.499 exactly), which averages to 95% over `ξ ~ N(0, 1)`.
  *General:* partly. The identity is for every world (second moments); the normal coverage formula is for normal noise and known parameters; every number in the table is this design's lognormal levels, `J = 30`, `σ² = 2`, `τ² = 0.5`. In Lean: `Core.integral_sq_blend_given_level_ratio`, `ObservedBestNormal.prob_abs_blend_sub_le`.
- S160. *[exploration → general target]* **The LINEX premium of the blend by the cohort's level: average-case loading against a loading that grows with `|x̄ⱼ − μ̂|`** (2026-12-12; review lead L4, second step; Finding 106, `Credibility/LinexNormal.lean`; after S159).
  `runs/cohort-linex.js [R=2000] [a=2]`, output `cohort-linex.out.txt` (a few seconds).
  **Question.** S159 found the blend underprices 81–85% of the extreme cohorts and suggested a loading that grows with `|x̄ⱼ − μ̂|`. Under an asymmetric loss, does such a loading beat the average-case loading `(a/2)·MSE`, overall and by level?
  **Design.** S159's worlds (`J = 30`, volumes `exp(N(0,1) − ½)`, `σ² = 2`, `τ² = 0.5`, `T = 3, 5, 10`; normal, lognormal (`s = 1`) and compound Poisson-gamma noise; Bühlmann–Straub fit, parameters estimated), with levels lognormal (as in S159) or normal `N(1, τ²)` (the theorem's assumption). Loss: LINEX `e^{2e} − 2e − 1` on `e = θ − premium`. Premiums: `avg` blend `+ (a/2)(zD + (1 − z)²τ̂²/Σz)`; `grow` blend `+ (a/2)(z²D + (1 − z)² max(0, (x̄ − μ̂)² − D) + (1 − z)²τ̂²/Σz)` (SURE estimate of the error given the level); `raw` `x̄ + (a/2)D`; `oracle` blend `+ (1 − z)(θ − μ̂) + (a/2)z²D` (uses `θ`). Bins by `ξ = (θ − 1)/τ` as in S159. First section: Monte Carlo of the Lean formulas with known parameters (`D = 0.8`, 400 000 draws).
  **Result.** *Check:* expected loss at `ℓ*` 0.236–0.237 against `(a²/2)z²D = 0.2367`; excess of the average-case loading at `ξ = −1, 0, 1, 2, 3`: 0.535, 0.063, 0.143, 1.544, 6.09 against the formula's 0.536, 0.064, 0.143, 1.542, 6.09; average over normal levels 0.614 against `(a²/2)zD = 0.615`. *Normal levels, T = 5* (mean loss | underpricing rate; normal / lognormal / cpg noise): avg 0.67 / 0.57 / 0.60 (32–36%), grow 1.29 / 1.38 / 1.47 (33–40%), raw 2.40 / 1.75 / 1.74 (20–24%), oracle 0.16–0.22; extreme bin avg 2.4 / 2.0 / 2.1 (81–83%) against grow 3.6 / 3.7 / 4.0 (60–70%); central bin avg 0.29–0.34 against grow 0.70–1.00. Same ranking at T = 3 and 10. *Lognormal levels* (S159): avg mean 54 / 41 / 4.8 (normal noise, T = 3, 5, 10), 5–160 across worlds, carried by the extreme bin (173–557 at T = 5) while its median (0.15–0.37) equals grow's; grow 0.7–2.8, raw 0.9–3.6. Mean overpricing in the central bin at T = 5: avg +0.25 to +0.27, grow +0.41 to +0.60.
  **Reading.** (i) The Lean formulas hold (Monte Carlo agrees to the third decimal). (ii) With normal levels the average-case loading is best on average, as `linex_average_le` says for known parameters, and it stays best with fitted parameters and skewed noise; the growing loading lowers the extreme cohorts' underpricing rate but not their expected LINEX loss (its noisy quadratic loading overprices), and it costs the central and low cohorts. (iii) With lognormal levels the posterior is not normal: the extreme cohorts sit far above where a normal prior puts them, the exponential loss blows up, and a loading that grows with the distance from the collective (or no shrinkage) is much better on average. The gain comes from the level law, not from the asymmetric loss. (iv) The oracle's loss (0.15–0.24, flat across bins) is the value of knowing the level; no feasible premium reaches it.
  **General target** (Finding 106, proved in `LinexNormal`): under normal noise the best loading given the level is `(1 − z)(θ − μ) + (a/2)z²D`, the excess of the average-case loading is `linex₁(a(1 − z)(θ − μ − (a/2)zD))`, and under normal levels `blend + (a/2)zD` is best among linear premiums on average. Open: a statement for skewed levels (Finding 105 "Next").
  *General:* partly. The formulas are for every normal world with known parameters; the ranking under lognormal levels is this design's (`τ² = 0.5`, `a = 2`, `J = 30`).
- S161. *[exploration → general target]* **Bayes LINEX premiums for skewed levels: a closed form under gamma levels and Poisson-type noise, a fitted lognormal-level Bayes premium, and why S160's means exploded** (2026-12-12; review lead L4, third step; Finding 107; after S160; literature §10bu).
  `runs/cohort-linex.js [R=2000] [a=2]` (S160's script, extended), output `cohort-linex.out.txt` (about 15 s); `a = 1` run with `R = 1000`, not saved.
  **Question.** S160 found the average-case loading's mean LINEX loss exploding under lognormal levels. Does a Bayes LINEX premium for a skewed level law, fitted without hand-set hyperparameters, do better, and what is the general reason for the explosion?
  **Derivation** (by hand, Finding 107). The Bayes LINEX premium is `(1/a) log E[e^{aθ} | data]` (Zellner 1986; the exponential premium principle applied to the posterior). (i) Gamma levels with over-dispersed Poisson noise (`Var(x̄ | θ) = φθ/W`, Tweedie `p = 1`): the posterior is gamma with mean the blend and rate `B = μ/(zD)`, so the posterior variance is `zD·blend/μ` (grows with `x̄`) and the premium is **`blend · g(c)`, `g(c) = −log(1 − c)/c`, `c = a zD/μ`**, Bayes risk `aμ(g(c) − 1)` (finite only for `c < 1`). It uses only the fitted `z`, `D`, `μ̂`. (ii) For any level law and noise independent of the level, a linear premium `w x̄ + (1 − w)μ + ℓ` has `E e^{a(θ − premium)} = e^{−a((1 − w)μ + ℓ)}·M_θ(a(1 − w))·M_ε(−aw)`: the expected LINEX loss is finite iff the level law has an exponential moment at `a(1 − w)` (and the noise one at `−aw`).
  **Design.** S160's six worlds (lognormal or normal levels, mean 1, `τ² = 0.5`; normal, lognormal and compound Poisson-gamma noise; `J = 30`, `T = 3, 5, 10`, fitted Bühlmann–Straub) plus one where the gamma rule is right: gamma levels (mean 1, `τ² = 0.5`) with over-dispersed Poisson noise `σ²·Poisson(wθ/σ²)/w` (`Var = σ²θ/w`). Premiums: S160's four plus `gamma` = blend `+ (g(c) − 1)·max(0, blend)` with `c = a zD/μ̂` capped at 0.9 (fitted `c ≥ 0.9` for 11% of cohorts at `a = 2`, 1% at `a = 1`; at `c ≥ 1` the gamma model gives every premium infinite risk; a negative blend is outside the model and gets no loading), and `lnB` = `(1/a) log E[e^{aθ} | x̄]` by quadrature under a lognormal law with the fitted mean `μ̂` and variance `τ̂²` and normal noise `N(θ, D)` (the right family in the lognormal-level worlds: an upper bound on what fitting the family buys). First a Monte Carlo check of (i) with known parameters (`D = 0.8`, `z = 0.385`). The extra random draws shift S160's stream: its columns are rerun, not reproduced.
  **Result.** *Check* (400 000 draws): `a = 2`, `c = 0.615`, `g = 1.553`: mean loss of `blend·g` 1.091 against the formula's 1.105; `blend + (a/2)zD` 1.444; first order `blend(1 + c/2)` 1.258. `a = 1`: 0.196 against 0.195; average-case 0.201. *Mean LINEX loss at `a = 2`, T = 5* (avg / grow / raw / gamma / lnB): normal levels 0.57–0.67 / 1.29–1.55 / 1.78–2.15 / 0.79–0.98 / 0.80–0.83; gamma levels, ODP noise 1.68 / 2.15 / 1.96 / 1.62 / 1.56 (T = 10: 1.03 / 1.39 / 0.98 / 0.92 / 0.95); lognormal levels, all T: avg 2.4–1700, gamma 0.9–72, lnB 0.5–12, grow 0.69–2.7, raw 0.85–3.7, with medians avg 0.14–0.37, lnB 0.13–0.35, grow 0.14–0.38. *At `a = 1`, T = 5*: lognormal levels avg 0.21–0.30, grow 0.24–0.33, gamma 0.20–0.30, lnB 0.18–0.20; normal levels avg 0.14–0.16, gamma 0.16–0.17, lnB 0.17–0.19; gamma levels avg 0.216, gamma 0.227, lnB 0.239.
  **Reading.** (i) The gamma formula holds (Monte Carlo within 1.3%) and, with known parameters, beats the average-case loading by 25% at `a = 2` (2.5% at `a = 1`). (ii) With fitted parameters (`J = 30`) the gain in its own world shrinks to 4–10% at `a = 2` and vanishes at `a = 1`: the noise in `τ̂²` costs as much as the shape is worth. (iii) With lognormal levels the level law has no exponential moment, so by (ii) of the derivation every premium with weight `w < 1` and finite loading (avg, gamma) has infinite expected LINEX loss for every cohort; the simulated means are partial sums of a divergent mean and move by orders of magnitude between runs (S160's 5–160, here 2.4–1700). Only premiums whose weight on `x̄` tends to 1 in the upper tail (raw, grow, the lognormal Bayes premium with the right parameters) have finite risk; `lnB` still blows up when `τ̂²` is fitted near 0 (40–60% of the losses above 50 have `τ̂² < 0.2` against the true 0.5). (iv) With normal levels the average-case loading stays best (Finding 106); both skew-aware Bayes premiums cost 15–50% there.
  **General target** (Finding 107): (a) the finiteness criterion, any level law; (b) the gamma–Poisson closed form. Both now in Lean (distribution layer, `LinexMgf`, `LinexGammaPoisson`).
  *General:* proved (Finding 107, `LinexMgf`, `LinexGammaPoisson`): (a), (b) hold in every world of their kind, known parameters; the rankings with fitted parameters are this design's (`τ² = 0.5`, `J = 30`, `a = 1, 2`).

- S162. *[practice]* **Gluck's Generalized Cape Cod against the BLUP of the level: the excess of fixed weights `λ^|i−k|` on chain-ladder row ultimates** (2026-12-13; PLAN-ultimates, Pending from literature; Taylor 2026, literature §10bv; Findings 89, 97, 104).
  `runs/gluck-gcc.js [draws=4000] [Rdraws=20000]`, output `gluck-gcc.out.txt` (run with 20 000 / 40 000, about 10 s).
  **Question.** Practitioners smooth chain-ladder row ultimates with Gluck's fixed weights, which Taylor shows are the MMSE smoother only for a doubly-infinite, homoscedastic random-walk level. How much MSE do they lose against the BLUP of `Models/KalmanMean` at the current accident year and the two before it, on triangles with the volume rule `w·p` (Finding 89) and the shared-factor error (Finding 97)?
  **Design.** Level `L_i = μ + Σ η`, `Var η = q = 0.05²`, `μ = 1` unknown; cells `L_i d_k + √(v d_k) z`, `d_k ∝ r^k`, `r = 0.3 / 0.5 / 0.75` (fast / medium / slow: current-year `p` 0.70 / 0.50 / 0.25–0.28); N = 8, 12, 20; `κ = v/q = 0.25, 1, 4, 16` (`v` = noise variance of a mature year's CL loss ratio, so year `i` has `v/p_i`). Observations: chain-ladder ultimates with *estimated* volume-weighted factors, so the error has the shared-factor covariance. The BLUP's "true moments" `K = q·min(i,j) + R`, `R` the covariance of the CL error in the `q = 0` world (40 000 draws; level part of the numerators is 0, Finding 89 §5). Predictors of `L_k`, `k = N, N−1, N−2`, all unbiased for `μ`: (a) Gluck, `λ = (1 + 2κ − √(1+4κ))/(2κ)`, renormalized at the ends; (a2) the same with `κ` from the average noise `mean v/p_i`; (b) the BLUP; (c) Cape Cod (weights `∝ p_i`); (d) chain ladder. Each is also priced by the formula `MSE(b) + (d − d*)ᵀK(d − d*)`.
  **Result.** *Formula against Monte Carlo (20 000 draws):* within 0–3 points of excess everywhere (e.g. N = 12, medium, κ = 4, current year: 12 | 11), so the first-order `R` is enough on these worlds. *Excess of Gluck (a) over the BLUP, range over N and κ:* current year fast 2–7%, medium 6–17%, slow 23–56%; year N−1 fast 0–3%, medium 1–10%, slow 6–40%; year N−2 fast 0–2%, medium 0–6%, slow 3–28%. (a2) is 25–30% smaller. Largest at moderate-to-large κ and slow development, and nearly flat in N (8 → 20 changes it by a few points). *Control* (homoscedastic noise `v`, no pattern error, formula): the excess is 0–1.7% at every year, κ and N, so the edge effect of the renormalized kernel is small; the excess above is the heteroscedastic noise `v/p_i` of the young years (and a little the shared-factor error). Cape Cod's excess is 2% (κ = 16, slow) to 2200% (κ = 0.25, N = 20), chain ladder's 30–1100%; the BLUP's own MSE is 0.3–6.6 `q`.
  **Reading.** The BLUP is only a handful of percent better than Gluck's weights when the current year is at least half developed, and a quarter to a half better when it is a quarter developed; Cape Cod and chain ladder are the wrong ends of the κ scale (Cape Cod loses when `q` is not small, chain ladder when noise dominates), which Gluck's single `κ` bridges. The price of Gluck's weights is not about the random-walk kernel but about its ignoring that `p` differs by year (Taylor §7.2.1 relaxes `κ_i` for BF only).
  *General:* proved for the identity (excess = `(d − d*)ᵀK(d − d*)`, `Core.predMse_eq_blup_add`; `d*` in closed form, `Models/KalmanMean`, Finding 104; the CL observation with variance `s²/(w p)`, T8 / Finding 89, `Reserving/UltimateSE`); the size (a few % to ~50%) is this design's (random walk, `q = 0.05²`, geometric patterns, normal noise) with the sign and the driver (`v/p` heteroscedasticity) expected in every world. No new Lean statement needed.

- S163. *[exploration]* **The large-`n` excess of the selection-adjusted hierarchical blend with unequal volumes and an estimated `σ²`** (2026-12-13; open item A3 of `studies/thesis-topics/proposal.tex` §Open problems; Finding 101, S157).
  `runs/cut-volumes.js [n=4000] [R=60] [B=20] [DFR=10]`, output `cut-volumes.out.txt` (about 30 s).
  **Question.** Finding 101 gives hierD's excess over Bühlmann–Straub at large `n`, normal levels, equal volumes and known `σ²` as `(2/π)Z²(1 − Z)σ²` per cohort (derivation: `Ẑ_G, Ẑ_w → Z`, the cut is the median split with group means `m ± s√(2/π)`, and `pred − post = Z(1 − Z)(g − m)`). Does it hold with unequal volumes `Var εⱼ = σ²/wⱼ` and with `σ²` estimated?
  **Design.** `n` = 4000 cohorts, `R` = 60 draws, levels `N(0, τ²)`, `τ²` = 0.25, 1, 2, 4 (`Z` = 0.2–0.8 at `w = 1`), volumes lognormal with mean 1 and log-sd `v` = 0, 0.5, 1, data two years of volume `wⱼ/2`. Excess = mean over cohorts of `(pred − post)²`, `post = m + Zⱼ(xⱼ − m)` (the Bayes rule; fitted BS reaches it within 0.001). Cut: best weighted two-group split (`CutCurse.cutGain`). Rules: hierD as in S157 (`Ẑ_G = 1 − σ²(df − 1)/B*`, one `Ẑ_w = 1 − σ²(n − df)/W`, all `w`-weighted); hierDv, the same with a per-cohort `Ẑ_wj = wⱼτ̃²/(wⱼτ̃² + σ²)`, `τ̃² = (W − σ²(n − df))/(Σw·(n − df)/n)` (equal to hierD's `Ẑ_w` when all `wⱼ = 1`). Each with known `σ²` and the true `df` (`CutCurse.cutDf`, Monte Carlo over 600 extra draws), and fitted: `σ̂² = Σ wⱼ(xⱼ₁ − xⱼ₂)²/(4n)`, `df̂` by S157's bootstrap (`B` = 20). References: fitted BS, and BS1 (one `Z` for every cohort).
  **Result** (excess per cohort, `σ²` units; known → fitted). *Equal volumes:* hierD 0.021 / 0.081 / 0.094 / 0.082 against theory 0.020 / 0.080 / 0.094 / 0.082 at `Z` = 0.2 / 0.5 / ⅔ / 0.8; fitted 0.022 / 0.082 / 0.094 / 0.082; `df/n` = 0.637 at every `Z` (= `2/π`; scale invariance makes it `Z`-free). *`v` = 0.5:* hierD 0.033 / 0.143 / 0.186 / 0.171, hierDv 0.020 / 0.090 / 0.124 / 0.124, BS1 0.010–0.056. *`v` = 1:* hierD 0.069 / 0.413 / 0.685 / 0.811, hierDv 0.024 / 0.119 / 0.205 / 0.273, BS1 0.067 / 0.324 / 0.512 / 0.602. Fitted (`σ̂²`, `df̂`) within 0.004 of known everywhere. The candidate `Ẑ_G²·mean_j (1 − Zⱼ)²(gⱼ − x̄)²` (the equal-volume formula with `(1 − Z)²` replaced by its cohort mean, `Ẑ_wj → Zⱼ` assumed) gives 0.024 / 0.098 / 0.129 / 0.126 (`v` = 0.5) and 0.034 / 0.149 / 0.235 / 0.295 (`v` = 1): within 0.01 at `v` = 0.5, 10–25% above hierDv at `v` = 1.
  **Reading.** (i) An estimated `σ²` changes nothing at large `n`: `σ̂²` is consistent, and the bootstrap `df̂` with it as well. (ii) With unequal volumes the formula fails, for two reasons. Finding 101's rule shrinks every cohort with one `Ẑ_w`, which alone costs what BS1 costs (most of the excess at `v` = 1). And the cut gives every cohort its group's offset in proportion `1 − Ẑ_wj`, so small cohorts, whose group label is mostly noise, get the most of it: `(1 − Z)²` becomes a cohort mean of `(1 − Zⱼ)²`, up to 3.4 times the equal-volume value at `v` = 1. Under normal levels the group label carries nothing that `xⱼ` does not, so this excess is a pure loss. (iii) A rule meant for real portfolios needs the per-cohort within credibility (hierDv); its large-`n` excess at normal levels is up to 0.27σ² per cohort (`v` = 1, `Z` = 0.8), not 0.094.
  **Side result (random generator).** S155–S157 (`cut-floor.js`, `soft-vs-cut.js`, `cut-select.js`) use `seed = (seed·1103515245 + 12345) mod 2³¹` in floating point. The product exceeds 2⁵³, so the low bits are lost, and from seed 157 the sequence cycles after 10 466 numbers. With it, this study's `df/n` came out at 0.627–0.661 instead of 0.637, and hierD's excess at `Z` = 0.2 at 0.045 instead of 0.021. S157's null share of the best cut at `n` = 100 is 0.6498 with it and 0.6467 with mulberry32 (20 000 draws). This file uses mulberry32. S155–S157 were rerun with mulberry32 on 2026-12-13 (same seeds and draws counts): numbers moved by a few hundredths (for example `E B*` at the null 64.0 instead of 65.2, hierD's excess at `Z` = 0.2 0.04 instead of 0.06, which now sits next to the large-`n` theory), no ranking or conclusion changed except small swaps among near ties (at `n = 100` hierD ties CP at 0.032 and the NPMLE reference is second behind the held-out year, 0.020).
  *General:* partly. (i) and the sign of (ii) hold by a large-`n` argument for normal levels and any volume law; the sizes are this design's (lognormal volumes, two years, `σ² = 1`, two groups). The candidate form in (ii) is an approximation, not a theorem.

- S164. *[exact]* **The year-shock plug-in's first-order cross term in closed form against Monte Carlo** (2026-12-13; app check of Finding 109 / U4c part 2; `studies/PLAN.md` Pending, "Finding 109").
  `runs/yearshock-cross.js [draws=3000000] [--theta=c,tau2,s2]`, output `yearshock-cross.out.txt` (two runs, about 1 min each).
  **Question.** Lean `YearShock.crossTerm_yearShock` gives `2E[AB] = 2Σₗₖ(H⁻¹)ₗₖ S(Qₖ, d*, gₗ)` exactly for any invariant forms; is the written-out `S` (Finding 109, "Year shocks") right, and does the first-order cross term really carry only fourth cumulants?
  **Design.** Cells `yⱼₜ = μ + uⱼ + ηₜ + eⱼₜ`, J = 6 cohorts, T = 4 periods, levels `Var u = τ²`, one shock per period `Var η = c`, noise `s²/wⱼₜ`, `wⱼₜ = bⱼ·exp(0.5z)`, `b` = 0.4…6 (cohort totals 1.3–30), `μ = 2`. Parameters `(c, τ², s²)` = (0.5, 1, 2) and (3, 0.5, 1). Laws (standardized): normal, Laplace (γ = 3), centred gamma(2) (γ = 3, skew 1.41), centred exponential (γ = 6, skew 2), uniform (γ = −1.2); eight worlds, among them each source non-normal alone. Fits (two, mine): `proj`, `Qₖ = P Vₖ P` with `P = I − X(XᵀX)⁻¹Xᵀ`; `minque`, `Qₖ = R Vₖ R` with `R` the residual projector of the true `K` (both symmetric, `QₖX = 0`, `θ̂ = H⁻¹(yᵀQₖy)ₖ`, no truncation, unbiased exactly). Targets: cohort 0 (smallest) and 5 (largest). `d* = blup K X (τ²·row i) x₀`, `gₗ = blup K X (wₗ − Vₗd*) 0` (checked against a finite difference of `d*(θ)`: error 3·10⁻¹¹ and 2·10⁻¹⁰). `A = d*ᵀy − θᵢ`, `B = Σₗ(θ̂ₗ − θₗ)gₗᵀy`, `2E[AB]` by the mean of `2AB`.
  **Result.** 72 comparisons (2 parameter sets × 2 fits × 9 worlds × 2 cohorts): rms z 0.92, one |z| > 2 (2.4, a world where the formula is 0), no sign pattern. Normal world: 0 within ±0.001 (so no Gaussian term, as the Lean statement says). Gamma(2) against Laplace, same `c₄`, different skew: same formula and same Monte Carlo (−0.2767 against −0.2764 at cohort 0, `proj`). Size, as % of the BLUP's MSE at the true `θ`: cohort 0, all exponential, `proj`: −68.9% (formula) against −69.4% (Monte Carlo); `minque`: −27.9% against −28.1%; cohort 5: −4.3% (`proj`), −5.7% (`minque`). The two fits differ by a factor of 2.5 in size at the same data law: the cross term depends on `Qₖ`, not only on the model. The shock's share is small (≤ 0.75% of the MSE, −0.0014 ± 0.0002 for exponential shocks alone at cohort 5, matching −0.0014), because `d*` and `gₗ` have small period sums for a cohort target; it is resolved only with `γη = 6` and 3 000 000 draws.
  **Reading.** (i) The closed form, written out by source, is correct: levels, shocks and noise enter each through the sums of `Q`, `d*`, `gₗ` over the cells they load, with `c₄u`, `c₄η`, `c₄eⱼₜ`; skewness does not enter. (ii) Heavy tails in levels and noise move the fitted predictor's MSE at first order by up to −69% at a small cohort (kurtosis 6): the sign is negative here (the cross term reduces the excess; Finding 39 says it can be positive), the sizes are this design's. (iii) **Not checked:** the app's `corrBS` (its `Σ̂` is not a Henderson fit of `(c, τ², s²)`; checked only once its estimators are written as such forms), and the remainder beyond first order (only `2E[AB]`, not the full MSE).
  *General:* yes for the identity (it is Lean's theorem, exact for every design and every invariant `Qₖ`); the sizes are this design's.
- S165. *[exact]* **Which forms fit the year-shock model: does the cross term change?** (2026-12-13; Finding 110).
  `runs/yearshock-forms.js`, output `yearshock-forms.out.txt` (under a second).
  **Question.** Lean `YearShock.crossTerm_yearShock` holds for any invariant forms; with unequal volumes, do the ANOVA-type forms `Qₖ = PVₖP` and MINQUE at the true `K` (`Qₖ = RVₖR`) give the same estimator, and if not, how far apart are their cross terms?
  **Design.** S164's model, J = 6, T = 4, `(c, τ², s²)` = (0.5, 1, 2) and (3, 0.5, 1); volumes (mean 1): equal; by cohort `bⱼ` = 0.4…6; by period `aₜ` = 0.5…4; product; S164's `bⱼ·exp(0.5z)`; milder `bⱼ^α·exp(0.5αz)`, α = 0.25, 0.5. Estimator matrices `𝒬ₗ = Σₖ(H⁻¹)ₗₖQₖ` compared (relative max gap); cross term per unit excess kurtosis of each source (`κ_u`, `κ_η`, `κ_e`), % of the BLUP's MSE, cohorts 0 and 5. Column "free": share of `‖PFₗP‖` outside `span{PVₘP}` (0 would mean every invariant unbiased fit has the same cross term).
  **Result.** Gap 2·10⁻¹⁵ (equal volumes), 0.6–3.5 otherwise. At all `κ` = 6, first parameter set, cohort 0: `proj` −79.2 / `minque` −24.2 (by cohort), −46.2 / −24.0 (product), −46.9 / −33.9 (α = 0.25), −61.4 / −21.6 (S164); cohort 5: −11.7 / −19.9, −15.9 / −31.8, −24.0 / −28.6, −13.0 / −23.8. By period only: `a_u`, `a_e` equal to 3 digits, `a_η` −0.81 / −1.57. Second parameter set the same pattern (cohort 0: −34.4 / −10.5 by cohort). "free" 0.81–1.00 everywhere, 0.92 balanced.
  **Reading.** (i) The cross term is a property of the fit: with unequal volumes ANOVA and REML-type fits differ by up to 3× at the smallest cohort, mainly through `κ_e` (per unit: −9.5% against −1.9%). (ii) Even balanced, unbiasedness and invariance do not fix it; cohort symmetry of the fit does here. (iii) **Not checked:** `E[B²]`, so nothing about which fit has the smaller total MSE.
  *General:* partly: the dependence is Lean's (`Core.Target.crossTerm_fit_sub`, `_surj`); the sizes are this design's.
- S166. *[exact]* **Which fit minimizes the plug-in's full first-order excess?** (2026-12-13; Finding 111).
  `runs/yearshock-excess.js`, output `yearshock-excess.out.txt` (about 2 s).
  **Question.** S165 showed that the cross term `2E[AB]` depends on the fit; the variance term `g₃ = Σₗₘ GₗₘCov(θ̂ₗ, θ̂ₘ)` (`Gₗₘ = gₗᵀKgₘ`, Kackar–Harville form) does too. Does `g₃ + 2E[AB]` rank ANOVA and MINQUE the same way for every target and kurtosis, and how far is either from the best invariant unbiased quadratic fit?
  **Design.** S165's model, designs and parameter sets; cohorts 0 and 5; kurtoses `κ = 0`, `κ_e = 6` alone, all `κ = 6`. `Cov(θ̂)` from Finding 108 per source (`2 tr(𝒬ₗK𝒬ₘK) + Σₛ c₄ₛ uₗₛuₘₛ`, `uₗₛ = bₛᵀ𝒬ₗbₛ`), `2E[AB]` from Finding 110. Fits: `proj` (`PVₖP`), `minque` (`RVₖR` at the true `K`), `biq4` (minimizes `Cov(θ̂)` under the sources' kurtosis, target-free) and `opt` (minimizes `g₃ + 2E[AB]` for the given target and kurtoses). The last two from a closed form: the optimum's `𝒬ₗ` lies in `span{R bₛbₛᵀ R}` (one matrix per source), where the problem is a quadratic in `u` with linear constraints (Finding 111). Checks: unbiasedness and invariance to 10⁻¹², and 20 random invariant model-blind perturbations of `opt` never lower the excess.
  **Result.** % of the BLUP's MSE, first parameter set unless said. `κ = 0`: `minque` = `biq4` = `opt` in all 28 rows; `proj` equal only with equal volumes (15.2), otherwise worse: 47.3 / 23.7 (by cohort, cohort 0), 119.6 / 24.7 (product), 70.1 / 21.5 (S164). `κ_e = 6`: α = 0.25, cohort 0: `proj` 7.0, `minque` 15.6; cohort 5: 18.2 / 10.2 (second set 3.0 / 4.9 and 4.6 / 2.4); α = 0.5: 11.3 / 18.7 and 24.4 / 9.4; by cohort, cohort 0: 21.0 / 16.5. All `κ = 6`, by cohort: cohort 0 15.6 / 24.9, cohort 5 20.6 / −3.2. `biq4` is not uniformly better than `minque` (by cohort, cohort 0, `κ_e = 6`: 18.7 against 16.5). `opt`: −3 to +3 at `κ_e = 6`, down to −39 (first set) and −74 (second) at all `κ = 6`, by trading `g₃` of 50–85% against a cross term of −80 to −150%, and different for cohorts 0 and 5.
  **Reading.** (i) Normal-like data (zero fourth cumulants): MINQUE at the true `K` is best for every target and every design; Lean `Core.minque_hendersonEst_g3_min`. (ii) With heavy-tailed noise there is no fit-independent ranking: in one portfolio ANOVA wins for the small cohort and MINQUE for the large one. (iii) Minimizing the variance of `θ̂` alone (`biq4`) is not the criterion either. (iv) The `opt` fit is an oracle (needs `θ`, the kurtoses and the target) and its first-order terms are no longer small, so its values say how much the criterion can move, not what a fit achieves. **Not checked:** the exact `E[B²]` (higher cumulants beyond the Kackar–Harville form), the remainder, Monte Carlo of the full MSE.
  *General:* partly: (i) proved (Finding 111); (ii) a counterexample, so no ranking of the two fits holds for every target; sizes are this design's.
- S167. *[numerical]* **One-step MINQUE τ̂² against eq. (39) in the app's fit** (2026-12-13; Finding 111; app, `studies/PLAN.md` Pending "MINQUE τ̂²").
  `runs/minque-tau.js` (3000 draws per world), output `minque-tau.out.txt`; engine option `fitVC(data, { tau: 'minque' })`, `Engine.minqueTau`, Node test in `engine-fits.test.js`. The app's default is unchanged.
  **Question.** Finding 111: MINQUE at the true `K` is variance-optimal with zero fourth cumulants; S166: ANOVA-type forms cost up to 5× with unequal volumes; S100: the Fay–Herriot equation won with few large cohorts and lost with many small ones. Does a one-step MINQUE started from the app's own estimates, with estimated noise variances and skewed or heavy-tailed claims, keep the gain or lose it like FH?
  **Candidate.** With the app's noise table `Σ̂` (σ̃ⱼ², ρ̂, as fitted) as given, `K₀ = Σ̂ + τ₀²I`, `τ₀²` = eq. (39)'s `τ̂²` truncated at 0 (no hand-set prior), `R = K₀⁻¹ − K₀⁻¹11ᵀK₀⁻¹/(1ᵀK₀⁻¹1)`: `τ̂² = (mᵀR²m − tr(R²Σ̂)) / tr(R²)`, truncated at 0 as eq. (40). Unbiased for any prior when `Σ̂` is (Node test, 20 000 draws); distribution-free; equals `s² − v` on a balanced diagonal. Everything else in the fit (σ̃ⱼ², ρ̂, K̂, blend, BLUP) is unchanged.
  **Design.** J = 8; regime app (volume 500) / thesis (4400); volume spread 1, 2; T = 3, 5, 10 and 12 ragged worlds (T = 8, history 3–8); noise normal / gamma (shape 2) / Lomax claims α = 3 (infinite fourth moment); σⱼ spread 0, 2 (σⱼ × 1/2–2 over the cohorts); ρ 0, 0.3 (ragged: 0): 156 worlds. Level MSE of the rates against the true levels, unbalanced, in % of the floor (true `K`, τ²); paired differences ± 2 SE (common random numbers); control `tk`: the true τ² in the same fit. Both the blend and the BLUP on `K̂`.
  **Result.** MINQUE − eq. (39), blend: worse in 0, better in 143, even in 13 of 156; mean −5.4 points of the floor, range −25.9 to +1.1 (BLUP: worse in 1, better in 135; mean −5.1). By regime: app −6.9, thesis −3.6 (better in 70 of 72). By noise: normal −5.7, gamma −5.7, Lomax −4.8 (better in 46 of 52). By T: 3 −4.5, 5 −5.5, 8 (ragged) −7.2, 10 −5.7. By σⱼ spread: 0 → −1.8 (−0.1 to −5.0), 2 → −9.0 (up to −25.9, gamma app T = 5: 221 → 201 % of the floor). Volume spread 1 −6.7, 2 −4.1. The control `tk` (true τ²): −22.2 on average (−3 to −143), so a perfect τ̂² would gain four times as much: MINQUE's τ̂² is closer but still far off in the app regime with a σⱼ spread. Truncated τ̂²/τ² (mean over worlds, range): app regime with a σⱼ spread 1.67 (1.02–3.49) for eq. (39) against 1.42 (0.89–2.89) for MINQUE; app with equal σⱼ 1.06 against 1.07; thesis regime 0.99 against 0.94. rms of (τ̂²/τ² − 1): app with a σⱼ spread 3.0 against 2.7 (up to 6.6 against 5.9), thesis 1.03 against 0.81. Share of draws with τ̂² ≤ 0 (mean over worlds, MINQUE a little lower than eq. (39) throughout): app with a σⱼ spread 45 % against 39 % (up to 54 % for both), app with equal σⱼ 16 % against 14 %, thesis 6 % against 4 %. Per cohort (smallest to largest, % of the world's mean cohort floor): equal σⱼ, app regime +3.3, +4.2, +3.4, +1.3, −0.6, −1.5, −2.1, −0.6 (the three smallest cohorts lose at T = 3: +4.2, +3.6, +2.0); equal σⱼ, thesis regime −4.6 … −0.0; with a σⱼ spread the pattern follows each cohort's noise factor (cycle of four) rather than its size, and most cohorts gain.
  **Reading.** Unlike FH (S100) the one-step MINQUE did not lose in any world, in few-large and many-small cohorts, with short and ragged histories, with skew and with infinite-kurtosis claims; the gain is largest where eq. (39) is worst (a σⱼ spread in the app regime), and small with equal σⱼ. The weights `1/(τ₀² + v̂ⱼ)` that cost FH through Jensen enter MINQUE only through `R`, whose prior `τ₀²` is eq. (39)'s own, and the bias correction `tr(R²Σ̂)` uses the same `Σ̂` as the fit. Caveats: the worlds are the app's (J = 8, σⱼ spread by a fixed cycle of four, volumes by quantile); cohort-by-cohort the smallest cohorts lose slightly with equal σⱼ and short histories, which the weighted MSE hides; a perfect τ̂² would gain four times more, so a better τ̂² (iterated MINQUE / REML) is the next candidate. Not tested: J = 4 or 16, a different prior (zero, the mean of the two), iterating the step.
    **Note 2026-12-23:** this script rerun today compares MINQUE with itself (the default moved here); its MINQUE columns reproduce in all 156 worlds. A known τ² would gain 16.8 points over today's default. On raw
    crop data with a year effect the change makes corrBS much worse (S144).
  *General:* partly: unbiasedness for any prior when `Σ̂` is unbiased is exact (Node test; the proof in Lean would be a corollary of the Henderson III unbiasedness in Finding 108) [real data, post hoc, 2026-12-23: in the S126/S127 reruns MINQUE against eq. (39) is mixed for small companies: better in commercial auto (eq. (39) 4.7 ± 1.3 % worse in the small third), no difference in workers' comp, worse in other liability (eq. (39) 11.1 ± 2.5 % better); all companies together no difference seen; 5 held-out years per line, SEs optimistic]; the ranking over eq. (39) is open (a candidate target: a variance comparison under zero fourth cumulants, not a statement for every world). "Any prior" means a prior fixed in advance; the app's prior comes from the data and is not covered.

- S171. *[numerical]* **Cross-region correlation of Uzbek cotton loss costs, and the correlated Z against the plain one** (2026-12-19; literature §10ai-2, Finding 50; practitioner baseline, not a core result).
  `runs/uzb-cotton.js` (4000 year-bootstrap draws, 1000 permutations), output `uzb-cotton.out.txt`; data `studies/data/uzb/cotton-region.csv` (raw cotton in all farm categories, t, 13 regions, 2010–2025, from siat.stat.uz indicator 1.03.03.0073, API `/api/sdmx/2389/table/`, fetched 2026-12-19; Tashkent city, all zeros, and the national total left out; 2025 not used).
  **Question.** §10ai-2: Nosurullaev (2026) reports plain Bühlmann `Z = 0.21` for 13 regions × 15 years and treats regions as independent. Finding 50 says a common year shock makes `EPV` too large and `VHM` too small. How large is the mean cross-region correlation `r` of the annual loss costs, and what is `Z = n/(n + v₀/a)` with `v₀ = (1 − r)EPV`, `a = VHM + r EPV/n`?
  **Recipe.** The paper's: per-region OLS trend of production, `L_t = max(0, θ − y_t/ŷ_t)/θ`, `EPV` the mean sample variance of the 13 `L` series, `VHM = var_i(L̄ᵢ) − EPV/n`. Check against the paper (θ = 90 %): `EPV 0.00537`, `VHM 9.73e-5`, `k 55.2`, `Z 0.214`, mean `T₀ 2.61 %`, Surkhandarya 7.94 % — all reproduce. Pair estimator: S106's `ρ̂_jk` with all weights 1, i.e. the sample correlation of two regions' `L` series, averaged over the 78 pairs; SE by resampling years.
  **Result.** θ = 90 %: mean `ρ̂ = 0.746` (year bootstrap 5/50/95 %: 0.25 / 0.75 / 0.93; permutation null mean 0.001, sd 0.030). Correlated `Z = 0.80` (bootstrap 0.42 / 0.83 / 0.95), plain `0.214` (bootstrap 0.00 / 0.37 / 0.73). Using the mean covariance over `EPV` (0.466, which does not need equal variances) instead of the mean correlation: `Z = 0.58`. θ = 85 %: `ρ̂ 0.84` (66 of 78 pairs defined), plain 0.34 → correlated 0.89 (0.64). θ = 80 %: `ρ̂ 0.84` (36 of 78 pairs defined, 4 regions never lose), plain 0.41 → 0.91 (0.77). At 90 % no region has a loss in 2010–15 and 2021–23; 5, 8, 13, 6, 3 regions have one in 2016–20 and 4 in 2024. 80 % of region-years have `L = 0`.
  **Reading.** The correlation is large and far from the permutation null, so the independence reading behind `Z = 0.21` does not fit these data, and Finding 50's direction holds: the plain `Z` is far too low (0.21 against 0.6–0.8). But the number is that of a censored, spiky variable: `ρ̂` is driven by a handful of common bad years (2016–20, 2024), a drought-type shock in every region at once, and 15 years give a very wide interval (0.25–0.93). The additive model `L = μᵢ + c_t + e` is a first look; Z 0.58 against 0.80 shows how much depends on equal variances (Surkhandarya's `T₀` is 40 times Bukhara's). The paper's trend (Z lower at higher coverage) survives in direction for the correlated Z too (0.80, 0.89, 0.91 at 90, 85, 80 %) but flattens, and at 80–85 % many pairs are undefined (regions with no loss year), so it is weak evidence; whether `r` rises with θ, as §10ai-2 suspected, is not settled (0.75, 0.84, 0.84 on fewer pairs). Not done: grain (indicator 1.03.03.0009), the 2025 year (the data hold it), a model for the censoring, per-region variances.
  *General:* partly: the direction (plain Z under-weights own data under a common shock) is Finding 50 and the shock algebra in §10ai-2; the size here is one data set; a correlated-`Z` fit with proper handling of the censored loss cost is open.

- S172. *[numerical]* **Uzbek grain: is the paper's `VHM < 0`, `Z = 0` a common year shock? Cross-region correlation of loss costs and the correlated Z** (2026-12-19; literature §10ai-2, Finding 50; practitioner baseline, grain analogue of S171).
  `runs/uzb-grain.js` (copy of `uzb-cotton.js` plus a common-shock block; 4000 year-bootstrap draws, 1000 permutations), output `uzb-grain.out.txt`; data `studies/data/uzb/grain-region.csv` (grain crops, all farm categories, t, 13 regions, 2010–2025, siat.stat.uz indicator 1.03.03.0009 = sdmx id 275, `/api/sdmx/275/table/`, fetched 2026-12-19; Tashkent city, all zeros, and the national total left out; 2025 not used). Note the indicator code and the API id differ (cotton: 0073 → 2389).
  **Question.** §10ai-2 reports for grain at θ = 90 % `VHM < 0` and `Z = 0`. Finding 50: a common year shock `c_t` enters the within-region variance (`EPV = v₀ + γ`) and cancels in the variance of the region means, so `VHM = a − γ/n` is biased down, possibly below zero. Does that explain grain?
  **Result.** θ = 90 %: `EPV 0.00076`, `VHM −1.08e-5`, plain `Z = 0` (the paper's sign reproduces; the paper's grain numbers are not printed, so only the sign and `Z = 0` are checked). Mean pair `ρ̂ = 0.496` over 78 pairs (year bootstrap 5/50/95 %: 0.09 / 0.52 / 0.79; permutation null 0.000, sd 0.031, so 16 sd); mean cov / EPV 0.36. Correlated `Z = n/(n + v₀/a) = 0.36` (bootstrap 0.11 / 0.58 / 0.87); with the covariance share 0.36 instead of the correlation, `Z = 0.19`. The year mean of `L` carries 41 % of `EPV`. Removing it (region means of `L − year mean`, `EPV` on the same basis, 0.00049): `var_i(L̄ᵢ) − EPV/n` is **+7.4e-6**, so the sign flips. The uncensored deviation `y/ŷ − 1` has mean pair correlation 0.50 and 49 % of its variance in the year mean (2018: −16 % in the mean over regions; 2024: +9 %). Losses: 15 % of region-years; regions with a loss per year 2010–24: 0 3 0 1 1 0 0 3 13 2 4 2 0 0 0 (all 13 in 2018). θ = 85 %: `VHM +2.1e-6`, plain `Z 0.13`, `ρ̂ 0.49` (45 of 78 pairs, 3 regions never lose), correlated `Z 0.55` (0.19 / 0.67 / 0.98); the year-removed `VHM` is 4.8e-6. θ = 80 %: 98 % of region-years have no loss, 11 regions are constant zero, one pair is defined, so nothing is estimable (the printed 0.38 / 0.63 are noise).
  **Reading.** Yes, a common shock explains it, with a caveat on size. One year, 2018 (a −16 % grain shortfall against trend; cause not checked), produces most of the losses, hits all regions together, and inflates `EPV` while leaving the region means almost equal; the negative `VHM` is the sampling noise of `var_i(L̄ᵢ) − EPV/n` once `EPV` contains that shock (here `EPV/n` is 1.3 times `var_i(L̄ᵢ)`). The negative `VHM` is therefore not evidence of no between-region difference: with the year mean removed the difference is positive, and the correlated `Z ≈ 0.4` against plain 0. The honest uncertainty is wide (0.11–0.87), the estimate rests on a single event year (so it is closer to "one shock" than to a correlation estimated over 15 years), and `Z` is not monotone in θ here (0.36, 0.55, undefined) as the loss share falls to 2 %. Compared with cotton (S171: `ρ̂ 0.75`, correlated 0.80, plain 0.21), grain has lower correlation and fewer losses, so the gap between plain and correlated `Z` is smaller in level but the sign problem is worse. Regions' own uncensored variability differs by a factor of 2.6 (Andijan 5 % to Fergana 12.8 %), which the unit-weight pair estimator ignores (covariance version 0.19).
  *General:* partly: the mechanism (a shock in `EPV` and not in the region-mean variance gives `VHM` too small, even negative) is Finding 50's algebra; the size here is one data set and one event year, so the numbers are a worked example, not a result. Not done: 2025 (the data hold it; national grain production is +23 % on 2024, which would change the trend), a per-region variance model, a censoring model, a `VHM` estimator that is robust when `VHM̂ < 0`. In Lean: `Model.tauHatBS_unbiased_corr`.

- S173. *[numerical]* **Uzbek cotton and grain: per-region Z when the region variances may differ** (2026-12-19; literature §10ai-2, Finding 50; practitioner baseline; follows S171, S172).
  `runs/uzb-hetvar.js` (1000 year-bootstrap draws), output `uzb-hetvar.out.txt`; data and `L` series as S171/S172 (θ = 90 %, 13 regions × 15 years).
  **Question.** S171/S172's single Z assumes one noise variance for all regions (Surkhandarya's `T₀` is 40× Bukhara's, the `σ̂ⱼ²` range 818× cotton, 27 000× grain). What is the per-region Z of the repo's correlated model with unequal `σⱼ²` (`K = diag(σⱼ²/n) + ρσⱼσₖ/n + τ²I`, eq. (26) weights), and how far does it move from the single Z?
  **Method.** No new estimator: the app's corrBS (`E.fitVC`: S106's pair estimator for one common `ρ̂`, credibility for the variances, MINQUE `τ̂²`, GLS `z`), with weights 1 (equal exposure). Three variance steps: `pooled` (`fitVC {pooled:true}`), `credib` (the app default), `own` (raw `σ̂ⱼ²`, no smoothing; `ρ̂` recomputed with them, `τ̂²` by `minqueTau`, `σⱼ²` floored at 0.1 % of the pooled one). The year-shock Henderson forms (Finding 109, S164) predict a next period under a shock and are not this question (the target here is the regional level, whose Z the common-`ρ` `K̂` already gives); not used.
  **Result.** Cotton: `pooled` `ρ̂ 0.466`, `τ̂² 2.6e-4`, Z = 0.58 in every region (S171's covariance-share value); `credib`: `β̂² = 0`, every `σ̃ⱼ²` = the pooled 0.00537, so **the same 0.58 in every region**, bootstrap 5/50/95 % by region 0 / 0.13–0.55 / 0.78–0.88 (Surkhandarya 0 / 0.13 / 0.78); `own`: `ρ̂ 0.71`, `τ̂² = 0`, **Z = 0 in all 13**, bootstrap 5 % always 0, 95 % between 0.16 (Surkhandarya) and 1.01, medians 0.01 (Surkhandarya) to 0.91 (Bukhara), and in 29 % of draws some region's z leaves [0, 1]. Grain: `pooled` `ρ̂ 0.360`, `τ̂² 7.4e-6`, Z = 0.19 (S172's covariance-share value); `credib`: `β̂² = 4.8e-7` (σ̃ⱼ² 1.8e-4–2.6e-3, 14×), `ρ̂ 0.413`, `τ̂² = 0`, **Z = 0 in all 13**; `own`: `ρ̂ 0.49`, `τ̂² = 0`, Z = 0. The across-region rank correlation of `σ̂ⱼ²` with the regional mean `L̄ⱼ` is 0.95 (cotton) and 0.91 (grain).
  **Reading.** Unequal variances do not give a spread of Z over regions; they give either nothing (cotton: the 800× raw spread is not credible against the sampling noise of a variance from 15 zero-heavy years, `κ̄ = 5.9e-4`) or Z = 0 (grain, and cotton with raw variances). The mechanism is that `σⱼ²` and `μⱼ` are the same thing here: a censored `max(0, ·)` loss cost has a variance that rises with its level, so a region with a high mean is also a noisy region and the model reads the differences in means as noise, `τ̂² → 0`. That is S115's point (the variance is a function of the level it weights) and a version of the VHM-by-noise confound of Finding 50 in the other direction. Single Z against per-region Z: S171 0.80 (correlation) or 0.58 (covariance share) → 0.58 (cotton, credibility step) or 0 (raw variances); S172 0.36 or 0.19 → 0 (credibility step) or 0.19 (pooled). So S171/S172's single Z is the upper end of what a correlated fit gives, and the only values that are stable under the year bootstrap are the pooled ones; per-region Z from 15 years is not estimable. Not done (needs a new estimator, an Opus task): a variance as a function of the mean (σⱼ² = φ·μⱼ^p with a censoring-aware form) so that the level is not read as noise; censoring modelled with a distribution (not wanted: distribution-free core); 2025; a VHM estimator robust to `VHM̂ < 0`.
  *General:* none: one data pair, one θ. The mechanism (variance tied to level makes `τ̂² → 0` when `σⱼ²` is estimated per cohort) is a hypothesis for a general statement, not a result.
- S174. *[numerical]* **Uzbek cotton and grain: a per-region Z that does not read level differences as noise** (2026-12-19; exploration; follows S173; S115, Finding 69; literature §10by; Finding 116).
  `runs/uzb-levelz.js` (1000 year-bootstrap draws), output `uzb-levelz.out.txt`; data and `L` as S171–S173 (θ = 90 %, 13 regions × 15 years).
  **Question.** S173: per-region variances in the correlated fit give `τ̂² = 0` (Z = 0) because a censored loss cost's variance rises with its mean. Is there a distribution-free per-region Z for short, zero-heavy series that keeps level differences as level?
  **Why S173 failed (general, Finding 116).** For `x₁, …, xₙ ≥ 0` with `k` nonzero (`1 ≤ k < n`), `n x̄²/s² ≤ k(n − 1)/(n − k)`, with equality iff the nonzero values are equal (Cauchy–Schwarz on the `k` nonzero values; checked on 200 000 random series, max ratio 1.000). So a region judged by its own variance is never more than `√(k(n − 1)/(n − k))` own standard errors above any collective mean in `[0, L̄ⱼ]`, whatever the loss sizes: here `t²` = 1.0–4.3 (bound 1.0–7.0), `k` = 1–5 loss years. Every region "fits" the collective mean and the moment `τ̂²` is 0. Finding 69 says the best linear weights need only `E σⱼ²` (one pooled variance, S173 `pooled`); a per-region variance helps only as a *signal for the level*, used nonlinearly.
  **Method (no new theory, existing pieces combined).** (1) Level index `s_R,j` = sd of the detrended yield ratio `R = y/ŷ` over all `n` years (uncensored; a loss year moves it, but so do the other 13 years). (2) Prior level `mⱼ = c·s_Rⱼᵃ` from the log-link moment equations `Σⱼ (L̄ⱼ − c s_Rⱼᵃ)(1, log s_Rⱼ) = 0` (quasi-Poisson score, no family; zeros allowed). (3) Variance power `p` by OLS of `log σ̂ⱼ²` on `log mⱼ` (S115's moment regression), clipped to `[1, 2]`. (4) Ohlsson–Johansson (2006) ratio units (`RatioUnits`, §10al): `Yⱼₜ = Lⱼₜ/mⱼ`, volumes `mⱼ^(2−p)`, corrBS with one pooled variance (`E.fitVC {pooled}`: S106 `ρ̂`, MINQUE `τ̂²`, GLS), rate `mⱼ·rateYⱼ`. The variance function is evaluated at the prior level, never at the region's own loss mean. Compared with `pooled` (S173, one Z), `ownvar` (S173 `own`), `synth` (`mⱼ` alone), `own` (`L̄ⱼ`), `grand`. Checks: leave-one-year-out prediction of the held-out year's `Lⱼₜ` (everything refitted on 14 years) and the year bootstrap (everything refitted per draw), which doubles as a resampling world whose truth is the full-data `L̄ⱼ`.
  **Result.** Cotton: `a = 2.10` (bootstrap 1.82–2.88), `p̂ = 1.99` (1.43–2.60), rank correlation `s_R`–`L̄` 0.98; `mⱼ` 0.58–8.53 % against `L̄ⱼ` 0.20–7.94 %; ratio units `ρ̂ 0.69`, `Var Û = 0`, so **Z = 0 in every region** and the rate is `mⱼ` (Surkhandarya 8.31 %, pooled 5.70 %; Bukhara 0.57 %, pooled 1.22 %); bootstrap Z 5/50/95 % 0/0/0.52–0.54 by region, `τ̂² > 0` in 30 % of draws (pooled: 99 %, Z 0.28/0.63/0.81). Grain: `a = 2.43` (1.62–4.56), `p̂ = 2.72` → 2 (0.55–2.75), rank correlation 0.86; Z = 0 everywhere, bootstrap 95 % 0.44–0.63, `τ̂² > 0` in 27 % (pooled 91 %). Leave-one-year-out MSE (pooled = 100): cotton grand 102.1, own 99.5, ownvar 111.7, synth 99.7, level 100.2 (p = 1: 100.1, p = 2: 99.8); grain 99.9, 100.1, 108.6, 100.0, 100.2. Resampling world, rate MSE against `L̄ⱼ` (pooled = 100): cotton grand 224, own 82, ownvar 459, synth 85, level 94; grain 149, 95, 372, 97, 100.
  **Reading.** The level index does what was asked: level differences go into `mⱼ`, not into the noise, and the rates spread with risk (14× cotton, 9× grain) instead of being pulled to the portfolio. But once the level is explained, nothing is left for the loss-cost history: `Var U ≈ 0`, Z = 0, and the region's own data enter only through `s_R` (all 15 yield years, not the 1–5 loss years). So "per-region Z" is the wrong question for these series: the per-region information is in the yield volatility, which a censored loss cost throws away. Held-out years cannot rank the fits (the year shock dominates; Finding 60), except that own variances are clearly worse (+9–12 %; ×4 in the resampling world). The resampling world favours own data (its truth is the data), so its ranking (own < synth < level < pooled) is an upper bound for own-data methods, not evidence for them. Not done: a level index from data outside the loss series (irrigation share, soil, area planted: none in siat.stat.uz extracts used here); a simulated world where `μⱼ` is not a function of `s_R` (then the synthetic prior is biased and Z > 0 should appear); 2025; θ = 85 / 80 %.
  *General:* partly: Finding 116's bound is for every nonnegative series (on paper, Lean target); the estimator's ranking is one data pair, one θ. *Since then in Lean:* `Fin.sq_mean_div_sampleVar_le`, with equality iff the nonzero values are equal.

- S175. *[numerical]* **Review B2: bias of the fitted portfolio level when the noise variance grows with the level** (2026-12-19; Review B2 of `paper/reviews/2026-12-07-deep-review.md`; Finding 117; S173, S174, Findings 69, 116).
  `runs/levelnoise-bias.js` (2000 reps per cell, `node studies/runs/levelnoise-bias.js 2000 6`), output `levelnoise-bias.out.txt`; a T = 12 run with 800 reps in `levelnoise-bias-T12.out.txt`. Fits from `app/engine.js`.
  **Question.** `Core.Estimates.integral_crossFit_sub_eq_zero` gives an unbiased cross-fitted level only if `cov(d̂, level) = 0`. Two channels were untested: (1) noise variance tracking the level (Tweedie, `σⱼ² = φ μⱼ^p`), so `σ̂ⱼ²` and the weights correlate with `μⱼ`; (2) `τ̂²` inside the weights.
  **World.** `μⱼ` lognormal (CV 0.8) or gamma (shape 1.5), mean 1, `τ² = Var μⱼ`; volumes `vⱼ` lognormal CV 1 independent of the level, `wⱼₜ = vⱼ`; `T = 6` (12 for a check); `J = 10, 30`; `X = μⱼ + √(φ μⱼ^p/wⱼₜ) ε`, ε standardized gamma(4) (skew 1); `p ∈ {0, 1, 1.5, 2}`; φ set so that the average noise variance of a cohort mean equals `τ²` (Z about 0.5). Noise independent across cohorts; the fits still estimate `ρ̂`. Target: `E μ = 1` for the level; `Σ Vⱼ μⱼ` (`Vⱼ = wⱼ*`) for the premium; per-cohort `μⱼ` for the MSE (units of `τ²`).
  **Arms.** `vc` = `E.fitVC` default (per-cohort credibility-weighted σ̃ⱼ², MINQUE τ̂²); `vcP` = `{pooled: true}`; `lvl` = `vcP` on ratio units `X/mⱼ` with volumes `w mⱼ^(2−p̂)` (S174), `mⱼ = c sⱼᵃ` from a noisy index `sⱼ = μⱼ e^(0.3 z)` (damped Newton for `a ∈ [0, 4]`; `p̂` clipped to `[1, 2]`); `bs` = `E.fitBS`; `vcT`, `vcPT` = `vc`, `vcP` with the true `τ²`; `orS` = GLS with the true `σⱼ²` and `τ²`; `orP` = GLS with the true pooled `E σⱼ²/wⱼ*` and `τ²`; `xf`, `xfP` = two-fold cross-fit over years (weights `b̂` from half the years, means from the other half).
  **Result (T = 6, 2000 reps; bias of the level in % of `E μ`, s.e. 0.4–0.8).** `vc`: p = 0 −1.4 to −2.6 (J = 10 / 30, both families); p = 1 −8 / −11; p = 1.5 −12 to −16; p = 2 −12 to −18. Aggregate premium bias −5 to −15 % for p ≥ 1; the top third of cohorts (by true level) is under-priced by 50–75 % of the level, the bottom third over-priced by 22–26 %. `vcP` and `bs`: −2 to +0.6 % in every cell. `orS` (true per-cohort variances): −15 to −24 %; `orP` (true pooled): −1.2 to +1.2 %. Channel (2): the true τ² (`vcT` against `vc`) removes 1.5–4 points of the `vc` bias (largest at p = 2, J = 30: −16.3 to −12.4) and lowers the MSE of the level (8.3 against 10.6 at J = 10, p = 2); with pooled variance (`vcPT` against `vcP`) it changes the bias by ≤ 1 point: τ̂² adds to the effect of the variances, it is not the source. Cross-fit: `xf` −4 to −11 % (about half of `vc`), `xfP` −2 to 0. Per-cohort MSE of the premium (units of `τ²`, J = 30, lognormal): `vc` 0.54 / 0.65 / 0.74 at p = 1 / 1.5 / 2, `vcP` 0.46 / 0.49 / 0.51, `orP` 0.43 / 0.44 / 0.43, `lvl` 0.22 / 0.26 / 0.30; at J = 10 `lvl` 0.40–0.64 against `vcP` 0.51–0.59. T = 12: the same pattern with larger `vc` bias (−14 to −21 % at J = 30, p ≥ 1). p = 0 (no variance–level link): all within ±3 %, except `lvl` at J = 10 with gamma levels (+21 %, MSE 42: ratio units divide by an index near 0 and p̂ is clipped to ≥ 1, the wrong direction at p = 0).
  **Reading.** The review's channel (1) is real and large, channel (2) is minor (it adds a few points on top). The default corrBS reads each cohort's own spread as its noise; a high-level cohort then gets a large variance, a small weight in `b`, and the portfolio level drops below `E μ` by `Σⱼ Cov(bⱼ, μⱼ)`. The oracle `orS` shows it is not a small-sample problem: weights that are a function of the true level are biased for `E μ` at any `J`; weights that use only the pooled `E σⱼ²` are not (Finding 69's statement, here with the level as a random effect). Cross-fitting over years does not help much because `b̂` from the other years still tracks the level through `σ̂ⱼ²`: the hypothesis is `cov(d̂, μ) = 0`, not independence of data. The premium is under-priced exactly where the level is high. With pooled variance the bias is gone, and a prior level `mⱼ` adds the level back as a covariate, which is what lowers the MSE.
  *General:* partly: `E μ̂ − E μ = Σⱼ Cov(bⱼ, μⱼ)` is proved for weights summing to 1 with noise centred given what they see (Finding 117, `Core.Estimates.integral_randomLin_sub_of_condExp`; independence is the wrong hypothesis, the noise scale depends on `μⱼ`), and its tilt form reproduces the oracle arm exactly (S176); that it applies to the estimated `b̂` of the app's default, and the sizes above, are numerical (one family of worlds, `ρ = 0`, `T ∈ {6, 12}`). Not done: correlated noise (ρ > 0); volume–level correlation; unequal history lengths; the Z of ratio units at `p = 0`.

- S176. *[numerical]* **Finding 117's tilt formula against S175's oracle** (2026-12-19; Finding 117; S175).
  `runs/levelnoise-tilt.js` (20000 draws per cell, `node studies/runs/levelnoise-tilt.js 20000`), output `levelnoise-tilt.out.txt`.
  **Question.** `Core.Estimates.integral_randomLin_tilt_sub_nonpos` says the bias of tilted weights `bⱼ = aⱼgⱼ/Σ aₗgₗ`, with noise centred given what they see, is `E(Σⱼ bⱼμⱼ − Σⱼ aⱼμⱼ)`, which needs no observations. Does it reproduce S175's oracle arm `orS` (GLS with the true `σⱼ² = φμⱼ^p`), and how good is the first-order term?
  **World.** S175's lognormal family (CV 0.8, mean 1, `τ² = 0.64`), volumes lognormal CV 1, `T = 6`, φ as in S175; `a` = GLS weights with the pooled `E σⱼ²` (S175's `orP`), `b` = `orS`.
  **Result.** Exact tilt −8.2 / −14.7 / −18.8 / −20.5 % (J = 10) and −8.6 / −15.4 / −19.5 / −21.2 % (J = 30) at p = 0.5 / 1 / 1.5 / 2; S175's simulated `orS` −15.3 / −19.6 / −20.3 (J = 10) and −16.0 / −19.2 / −20.8 (J = 30). First order `−p E[Σⱼ aⱼ(1 − zⱼ)] Cov(ln μ, μ)`: −9.3 / −18.5 / −27.8 / −37.1 %.
  **Reading.** The oracle bias is the theorem, to Monte Carlo error: it is a property of the weights against the levels, not of noise or estimation. The first-order term is linear in `p`; the true bias saturates (a weight cannot go below 0), so the linear term is a guide for p ≤ 1 only.
  *General:* partly: the identity is proved (every world); the sizes are one family of worlds. Not done: the estimated-variance arm (`ζ < 1`) through the same formula; a remainder bound for the first-order term.
- S177. *[numerical, evidence for article 1]* **Article 1's examples from raw period data** (2026-12-19; owner's review of 2026-12-16, `paper/reviews/2026-12-16-owner-article-review.md`; Findings 23, 49).
  `runs/article1-sim.js` (`node studies/runs/article1-sim.js 40000`, 7 s), output `article1-sim.out.txt`.
  **Question.** Lean is exact only for its formal statements. Do the article's formulas for the error of each rule (blend `ω'Kω − 2τ²ωⱼ + τ²`, BLUP, Bühlmann–Straub scored with the true `K`, clipping `gⱼ·dist(zⱼ, [0, 1])²`, the common shift and the best balanced correction `2γⱼψⱼ + γⱼ²V`) agree with the simulated mean squared error when the data are raw periods with skewed noise?
  **World.** Examples E1 = §9 (`τ² = 1`, `v = (0.25, 1, 4)`, `ρ = 0.8`) and E2 = Example 5.6 (`v = (1, 16, 16)`, `ρ = 0.75`), `J = 3`, `T = 4` periods of volume `wⱼ*/T`, `wⱼ* = 1/vⱼ`; levels centred gamma(3) with variance `τ²`; noise centred gamma(2) (skewness 1.41). Two noise worlds with the same `K` at volume ×1: (M2) fixed correlation `ρ` per period (the shared noise falls with volume: `N/f`), and a common shock per period with loadings `λⱼ = √(ρ vⱼ T)` (the shared part stays, `N_ij = λᵢλⱼ/T`; only the own part falls). Volume ×1 and ×4; one data set feeds every rule (common random numbers); the correction uses `u = φ = wⱼ*`.
  **Result (parameters known).** The formulas hold: 144 comparisons (8 worlds × 6 rules × 3 cohorts), largest |deviation| 2.0 standard errors, the deviations of one world being common to all its rules (same draws). §9's table (blend 0.246 / 0.832 / 1.756, BLUP 0.184 / 0.674 / 1.737, BS 0.319 / 0.980 / 1.789) and Example 5.6's `E₁(0) = 15/21` (clipped 0.714 against 0.619, +15 %) reproduce; the best balanced correction is balanced to `1e-14` on every draw. The shift loses `0.0003–0.045` against the best correction, as Corollary 7.5 gives. Volume changes `K` differently in the two worlds, as Remark 2.4 says: E2 at volume ×4 has `z₁ = 2.0` under (M2) but `−0.84` under the shock (the shared noise does not shrink), and the formulas hold in both.
  **Result (fitted).** Theorem 6.1's estimators with damping `θ = 0.5`, `τ̂²` truncated at 0, against the known-parameter rule of the same kind (volume ×1, (M2), `T = 4`): E1 blend ×1.02 / ×1.20 / ×1.25, BLUP ×1.28 / ×1.38 / ×1.26, fitted BS ×1.02 / ×1.07 / ×1.14 (the BS ratios are against the true-diagonal BS rule); E2 blend ×1.5 / ×2.8 / ×2.8, BLUP ×1.5 / ×2.7 / ×2.7, BS ×0.88 / ×1.9 / ×1.9, with `|ẑ| > 5` in 0.1 % of the E2 fits. The shock world and volume ×4 give the same picture (E2 ×4: ×1.3–1.5 under (M2), ×2.5–2.7 under the shock). With `T = 12` E2 only falls to ×1.4–2.6. So with three cohorts the fitted BLUP is not better than fitted BS for E2's two noisy cohorts (BLUP 7.84 against BS 7.15), though it is much better for the precise one (0.94 against 1.30): estimation, not the formulas, is what costs (companion paper territory). BS's ratio below 1 at E2's first cohort is Remark 4.10 (it estimates `τ² − c̄`, not `τ²`).
  **Reading.** The statements say what we mean: raw periods with skewed noise reproduce the formulas to Monte Carlo error under both noise structures. The shock world adds nothing new to the formulas (they depend on `K` only) but confirms that what differs is `K`'s dependence on volume.
  *General:* the formula agreement is the Lean statements seen from outside (every world); the fitted costs are two examples with `J = 3`. Not done: a second correlation structure with unequal volumes across periods; the thesis' `θ` chosen by data; larger `J`.

- S178. *[numerical, exploration]* **Choosing the cohort cut by Poisson data thinning** (2026-12-20; PLAN Parked "Choosing cohorts from data by data thinning"; literature §10cc; S96, S61; Finding 65). *Under Poisson noise*; the core is distribution-free.
  `runs/group-thinning.js` (`node studies/runs/group-thinning.js 400`, 17 s on 4 cores), output `group-thinning.out.txt`. **Question.** S96's cut chosen on held-out years loses to one group in 56 of 72 worlds because the minimum over many noisy scores is biased. Thinning makes the cut and the blend use independent data: does that fix it?
  **World.** S96's 72 worlds (trend β ∈ {0,1,2}·τ and two-cluster κ ∈ {1,2,3}·τ, app / thesis regime, J 8 / 20, T 3 / 5 / 10, gamma levels, τ = 0.10) with counts `N_jt ~ Poisson(w_jt/36 · μ_j)`: exposure `w/σ²` so a cell's rate has S96's variance `σ²/w` and the same credibility `z`. Fold 1 `N1 ~ Bin(N, ε)`, fold 2 `N − N1` (independent given the rates). **Rules:** *Thin-F2* cut `c*` = SURE-minimising cut of the sorted fold-1 means; on fold 2 the fit with groups from `c*` against one group, the lower fold-2 SURE wins, blend fitted on fold 2 only. *Thin-full* the same decision, the chosen groups refitted on all counts. *Thin-alw* always split at `c*`. *G-CV*, *G-CVp* S96's held-out-year rules on the same counts. Two extra worlds with a common calendar-year shock `g_t = 1 + 0.2·(standardised gamma)` on the rate (J 20, T 5, app; trend β = 0 and clusters κ = 2). 400 paired draws per world; "beats" = paired difference to one group below 0 by 2 SE.
  **Result.** Worlds where the rule beats / loses to one group (of 72): G-CV 5 / 59, G-CVp 9 / 53 (S96: 7 and 9, the "16" is their sum); Thin-F2 0 / 72 at every ε (mean +31 / +66 / +137 % of one group's loss at ε = 0.3 / 0.5 / 0.7); Thin-alw 0 / 72 (+29 / +61 / +129); Thin-full 5 / 62, 5 / 60, 7 / 56 (mean +11 / +14 / +14), all the wins in cluster worlds with κ ≥ 2. Without structure (12 worlds) and under a trend (24) no thinning variant beats one group in any world; Thin-full costs +15 to +20 % without structure. Shock worlds: no thinning variant beats one group (no structure: +3 to +21 %; clusters κ = 2: +12 to +24 %, G-CVp −1.3 ± 2.2, the only gain), so the shock neither rescues nor breaks thinning here; its costs look smaller than in the shock-free twins (+19 to +91 %, +24 to +85 %) because the shock inflates the within-cohort variance estimate and one group's loss, the denominator, so read the rows, not the comparison.
  **Reading.** The fold-1 cut is a noisy argmin over `J − 3` cuts that splits in 35–90 % of draws; the independence of fold 2 removes the selection bias from the *score*, not the fact that a cut of noisy means is a poor group (S96's G2-true, the cut of the true order, gains only −1 / +3 / −7 %). Fitting on fold 2 alone then pays `1/(1 − ε)` in variance on top, so Thin-F2 is worst at large ε (fold 1 gets the cut, fold 2 too little data). The remaining loss against one group is the price of the cut itself, which no sample split can remove. Thinning is not clearly better than S96's 16 of 72 (Thin-full's best 7 equals G-CV's S96 count), so the Parked item stops here.
  *General:* a ranking in the 74 worlds visited; not tested: other cut rules on fold 1 (a penalised or tested cut instead of the SURE minimum), a decision on fold 2 by held-out year instead of SURE, overdispersed counts, ε chosen by data. Step (1), the conditional-independence statement for a selection rule on fold 1 under a shared shock, is untouched (mixed Poisson: independent only given the shock).

- S179. *[exact, evidence for article 3]* **Article 3's numbers and identities** (2026-12-20; Findings 92, 23, 89, 113; `paper/journal/a3/article.tex`).
  `runs/article3-numbers.js` (`node studies/runs/article3-numbers.js`, under a second), output `article3-numbers.out.txt`.
  **Question.** Does every number printed in article 3 follow from its model, and do its propositions hold as stated? (Lesson of the review of the paper, 2026-12-19: no printed number without a script.)
  **World.** Part A: cells `μ_jt = μ_j + e_jt`, `τ² = σ² = 1`, two cohorts, target cohort 1; noise (M2) (`ρ_ij σ_it σ_jt`, `σ² / w`) and (S) (`c + δ_ij σ² / w` in each period); the cohort-mean rule is the best rule on volume-share means. Part B: random cell models (2–4 accident years, 1–3 cells each, random `R ⪰ 0`) and two worked examples.
  **Result.** (M2) reproduces Finding 92's numbers (crossing (1,4;4,1): 3.40 / 19.78 / 152.36 %; (1,9;9,1): 6.14 / 35.33 / 270.11 %; 20 % growth against flat: 0.16 / 0.91 / 6.94 % at ρ = 0.3 / 0.6 / 0.9; (1,1.5;1.5,1): 0.37 / 2.19 / 17.01 %; proportional and constant volumes 0). Under (S), proportional volumes (1,2;2,4) cost 2.04 / 3.93 % at c = 0.3 / 0.6 (all 100 random proportional-volume worlds positive), constant volumes 0 (300 random worlds). Theorem 3.1(iii) (price zero iff `K̄Ac*` is constant over each cohort's periods) held in every world, and Theorem 3.1(i)–(ii) to 1e−8. Propositions 5.1 and 5.2 and Corollary 5.3 hold to 1e−8 on 200 random cell models; the BF example (τ² = v = 1, p = ½): 1/2 against 1/3, excess 1/18 = 11.1 %; the mature-noise example: price 9.13 %.
  **Reading.** Finding 92's lossless condition "proportional volumes" is a statement about (M2): under a common shock the cohort means need constant volumes. Finding 92's summary "under 1 % for realistic share drift" holds for ρ ≤ 0.6 with 20 % growth; at ρ = 0.9 the same worlds cost 6.9 % (growth) and 17 % ((1,1.5;1.5,1)).
  *General:* proved (hand, Theorem 3.1(iii), Corollary 3.2(b)); the sizes are 6 worlds. Not done: Lean for 3.1(iii) and 3.2(b); necessity of the conditions for every target. *Since then in Lean:* Theorem 3.1(iii) with necessity, one target or all (`Core.blup_cells_eq_cohortAgg_mulVec_iff`).
  *Added 2026-12-20 (proof pass):* uncorrelated cohorts with an own shock (`C = 0.3 I`) and volume-weighted means are not lossless under (S) either: 3.99 % in the crossing world (1,4;4,1); only precision weights make them lossless (Corollary 3.2(b)). The data yardstick of article 3 §4, `f = r/((1+r)z)`, is checked against the error ratio.

- S180. *[numerical, evidence for article 2]* **The estimators, the repair and the error split of the fit, on raw period data** (2026-12-20; `paper/journal/SERIES.md` row 2; Findings 23, 38, 108–110, 115; Handbook res:estimation, res:damped; `Credibility/Models/Shock.lean`, blueprint `12-shock`).
  `runs/article2-numbers.js` (`node studies/runs/article2-numbers.js 100000`, 40 s on 4 cores; the output is the same for any `--jobs`), output `article2-numbers.out.txt`.
  **Question.** Four checks for article 2: (1) are the unbiased estimators of `K̂` unbiased; (2) does damping make `K̂` positive definite; (3) does the excess error of the fitted BLUP equal the error split (price of estimating `E B²` + cross term `2E[AB]`, with `A` = error of the known-parameter rule `d*`, `B = (d̂ − d*)·μ̂`); (4) what does the cross term do under heavy tails?
  **World.** `J = 6` cohorts with sizes 0.4–6; three histories: balanced (`T = 6`), unequal (`T = 6`, cohort `j` observed from period 0, 0, 1, 1, 2, 2) and long (`T = 24`, starts ×3); volumes `w_jt` = size × period factor (1, 1.3, 0.7, 1.6, 0.9, 1.2); `τ² = 1`. Noise (M2): `cov = c_ij/√(w_it w_jt)`, `ρ_ij = l_i l_j`, unequal `σ_j²`; or common shock (`e_it = λ_i η_t + ε_it`, `var ε = s_i²/w_it`; the shock does not shrink with volume). One law for levels, shock and cell noise: normal, gamma(2) (excess kurtosis 3), t(5) (6), Lomax(5) (70.8; skewed). Cohort means with exposure weights; estimators of Shock.lean (`Ĉ_ij` from same-period residual products, `Ĉ_jj` and `ŝ_j²` from two weightings, 1 and `w`) and the (M2) pair estimators with the per-pair count `n_ij` (res:unequal_est), written for ragged histories; `τ̂²` from the between-cohort spread with `x ∝ w_j*`. Fitted rule: BLUP on the cohort means with the repaired `K̂` (`τ̂²`, `Ĉ_jj`, `ŝ²` truncated at 0; off-diagonal correlations of `Ĉ` × θ = 0.5); targets: the smallest and the largest cohort's level.
  **Result 1 (unbiased).** 1104 entries (`K̂` 21, `τ̂²`, `Ĉ` 21, `ŝ²` 6 under the shock) over 24 worlds: max \|z\| 2.94, none beyond 3, 60 beyond 2 (50 expected). The shock estimators are unbiased with ragged histories too (the Lean statements are for a full period table; ragged shock tables are only checked here).
  **Result 2 (positive definite).** Raw `K̂` fails to be PD in 0–18.9 % of draws (worst: shock, Lomax, unequal; `τ̂²<0` alone gives up to 10.9 %); truncation alone (θ = 1) leaves 0–6.3 %; θ = 0.8, 0.5, 0 give PD in every draw of every world. With ragged (M2) histories the estimated correlation table is PSD in 0.0 % of draws (min eigenvalue −0.58), so Handbook res:damped's hypothesis is empty there; the sharper condition `λ_min(R̂) > −(1−θ)/θ` holds in every draw and PD follows in every such draw. Under the shock `Ĉ_jj ≤ 0` for some cohort in 93.5–96.7 % of draws: the shock variance is weakly identified next to `s²/w` (this world, `λ² ≈ 0.1–0.3` against noise `2/w`), so the truncation does the work.
  **Result 3 (split).** `E A²` equals `d*ᵀKd* − 2τ²d*_j + τ²` (48 comparisons, max \|z\| 2.56, five beyond 2, mean z −0.29: it checks the generator and `K`). The split adds up per draw to 2.8e-14 (an identity; its content is the size of the terms). The excess of the fit is 16.3 % (smallest) and 8.4 % (largest) of the known-parameter MSE under (M2), normal law, unequal; 38.4 % and 34.4 % under the shock, almost all of it `E B²`. **The first-order price `g₃ = ΣG_lm E[δ_l δ_m]` (δ = repaired table − truth) is not the simulated `E B²`**: 0.46–1.20 × under (M2) with normal law (1.2 × at `T = 6`, 0.46 × at `T = 24`, where `τ̂²` from six cohorts keeps its error and second-order terms dominate), 0.59–4.63 × under the shock, up to 8 × and 50 × with heavy tails; `E B_lin²` is as bad. The paper's "price of estimation estimated from the data" is therefore a first-order statement that does not describe this repaired fit with `J = 6`.
  **Result 4 (cross term, unequal histories, normal / gamma(2) / t(5) / Lomax(5)).** In % of the known MSE: (M2), smallest cohort −0.1 / −11.3 / −14.0 / −52.6, largest 0.0 / −0.5 / −1.5 / −8.3; shock, smallest −0.3 / −12.5 / −19.2 / −59.8, largest −0.3 / −11.1 / −11.9 / −50.8. About zero for normal laws, negative and growing with the kurtosis for the others (per unit of kurtosis −3.8, −2.3, −0.7 at the smallest (M2) cohort: concave); `E B²` grows with the kurtosis too (16 → 40 %), so the excess falls (16.3 / 11.0 / 7.1 / −12.6 %) and with Lomax(5) the fitted rule beats the known-parameter *linear* BLUP at the smallest cohort (excess below zero beyond 2 SE in 3 of 12 Lomax rows). The skew-free t(5) has a larger cross term than the skewed gamma(2) in all four target/model cases, but the laws also differ in kurtosis, so this is no separate test of skewness.
  **Reading.** The estimators are what article 2 needs them to be, also with ragged histories and under the shock; the repair is needed (up to 19 % of raw `K̂` not PD) and θ ≤ 0.8 suffices here. Article 2 must not state res:damped's hypothesis as the condition for ragged data, and must not present `g₃` as the price of a repaired fit; the exact split `E B² + 2E[AB]` is what the data show, and its cross term is the heavy-tail effect of Findings 38, 109 and 115 (it shrinks the excess; it is not a gain over the best rule).
  *General:* partly: check 1 and the identities in check 3 are exact statements seen in simulation (for every law with these moments); checks 2 and 4 are a ranking in the worlds visited (one design, `J = 6`, θ = 0.5, one fit). Not done: a Lean statement of the shock estimators for ragged histories; the closed-form cross term of Findings 109–110 for these fits; the unrepaired unbiased fit (where `g₃` should be the right order); larger `J`; the fits of the app (one correlation, credibility variances).
  **Added 2026-12-22 (Deep Review of article 2):** `--blocks=10`, output `article2-blocks.out.txt`: ten independent blocks for t(5) and Lomax(5), unequal histories. Two SE of a price from the spread between blocks: at most 1.2 for t(5) (as estimated inside a block), up to 2.7 for Lomax(5), where one block says at most about 2 (no fifth moment). The signs in article 2's Table 5 hold in every block, except that the Lomax price of the largest shock cohort is zero within error.

- S181. *[numerical, illustration at fitted moments, evidence for article 3]* **Real data in article 3** (2026-12-20; S179, S126, S131; Theorem 3.1, Proposition 5.1; `paper/journal/a3/article.tex`). *Illustrative, not a test:* every price is computed with the fitted model taken as true on both sides.
  `runs/article3-realdata.js` (`node studies/runs/article3-realdata.js`, a few seconds), output `article3-realdata.out.txt`.
  **Question.** Part 1: on the Hachemeister data, what would aggregating the 60 state-quarter cells to claim-weighted state means cost, and do the claim shares drift or cross? Part 2: on one real line (CAS Schedule P workers' compensation, paid), how much do the youngest accident years add to a company level when entered as chain-ladder ultimates with volume `w p`, against dropping them or entering them as mature?
  **World.** Part 1: `E.fitVC` (ρ̂, per-state σ̃ⱼ², τ̂²) and, as a contrast, `E.fitBS` (ρ = 0, one σ²) read as the cell model (M2) of the article (`cov = δ_st ρ σ_i σ_j / sqrt(w_is w_jt)`, whose cohort-mean covariance is exactly `fitVC`'s `K̂`); target = each state's level; price by Theorem 3.1(ii) and test (iii). Part 2: the paid triangle of `cas-wkcomp-lags.csv`, cutoff 1997 as in S131 (pooled link ratios, `p_a = 1/F_a`, accident year `s` seen at lag `10 − s`), 83 of 132 companies with ≥ 3 valid years among 1988–92; `E.fitBS` on the chain-ladder ultimates with volume `w p` gives ν = σ² = 0.4375 and τ² = 0.0057 (no year effect: `R = τ² 11ᵀ`); the credibility blend with the portfolio level, errors under the fitted model, premium-weighted over companies.
  **Result.** Part 1: ρ̂ = 0.327, τ̂² = 70 368, σ̃ⱼ²/10⁶ = 444 / 58 / 90 / 52 / 51; the price is 0.077 / 0.092 / 0.100 / 0.092 / 0.082 % of the cell predictor's error for states 1–5 (0.04–0.05 % more typical error): positive for every state (the test of (iii) fails to be flat, relative spread 3–7·10⁻³), and negligible. With BS fitted (ρ = 0) it is exactly 0 for every state (Corollary 3.2(a)); (iii) agrees in all 10 cases. Volume pattern: state claim shares (57.5 / 11.4 / 7.9 / 2.4 / 20.7 %) move within 3.3 points over 12 quarters, none changes order, each state's own volume varies with CV 0.08–0.12 around its mean: nearly proportional volumes. Part 2: `p_a` = 0.24 / 0.54 / 0.71 / 0.81 / 0.88 / 0.92 / 0.95 / 0.97 / 0.99; against the best rule, dropping the latest 1 / 2 / 3 / 5 years costs 2.27 / 8.15 / 17.9 / 51.2 % of the level error (1.1 / 4.0 / 8.6 / 23 % more typical error; per company the median is 1.01 / 1.03 / 1.07 / 1.16 times the best error), entering the young years as if mature (volume `w` in place of `w p`) 14.85 % (7.2 % more typical error). The incurred triangle is not used: its development factors are below 1 for lags 1–3 (`p_a > 1`, outside the model).
  **Reading.** Real volumes are far from the crossing shares that make aggregation expensive, so on Hachemeister cohort means are all but free even with the fitted ρ̂ = 0.33: the table of Example 3.4 is a map of where a price could arise, not of where Hachemeister sits. The chain-ladder-ultimate rule matters on a real triangle: an immature year with `p = 0.24` carries a quarter of a mature year's weight, and mis-weighting the young years as mature costs about as much as dropping the latest two. **Check that does not fully support the model:** the noise of the ultimate rescaled by `w p` (ν̂ by seen lag) is 0.19 (a = 1, n = 69) / 0.57 (2–3) / 0.39 (4–6) / 0.47 (7–10) against the fitted 0.44, so the youngest ultimates are *less* noisy than ν/(w p) says (n = 69; the cause is not investigated). Were their noise lower, dropping them would cost more than the 2.3 % computed under the volume rule. A year effect `θ²` (a calendar-year shock shared across companies) is left out.
  **Addendum 2026-12-21 (Part 1b, review item B1).** The same prices under the common shock (S), C = c 11', c, σⱼ², τ² fitted by moments (no engine fitter): ĉ = 13 650, τ̂² = 72 609, σ̂ⱼ²/10⁶ = 421 / 11 / 60 / 21 / 0 (state 5 at the floor); price 0.124 / 0.468 / 0.275 / 0.167 / 0.615 % (0.06–0.31 % more typical error), against 0.077–0.100 % under (M2); (iii) agrees in all 5 cases. The shock c absorbs the upward trend; not ordered by state size.
  *General:* an illustration at fitted moments, one data set per part, one cutoff; not a test of the model and not a claim that the cell predictor's advantage survives fitting `K̄` (the Conclusion's "Fitted moments"). Not done: a fitted cell covariance (60 × 60 from 5 states), a year effect in Part 2, other lines or cutoffs.

- S182. *[numerical, illustration at fitted moments, evidence for article 3]* **Held-out quarters on Hachemeister** (2026-12-20; S181; Theorem 3.1, Example 3.5; `paper/journal/a3/article.tex`). *Illustrative, not a test:* the model-based errors take each fit as true (article 3 Conclusion, "Fitted moments").
  `runs/article3-heldout.js` (`node studies/runs/article3-heldout.js`, under a second), output `article3-heldout.out.txt`.
  **Question.** Fit on the first k quarters (k = 4, 6, 8), predict the claim-weighted mean of the remaining quarters per state: how far is the rule on state means (`E.fitVC` rates) from the cell predictor, and does S181's price (0.08–0.10 %) show up?
  **World.** `E.fitVC` on quarters 1..k; its ρ̂, σ̃ⱼ², τ̂² give the 5k-cell covariance as in Part 1 of `article3-realdata.js` (M2: `δ_ij τ² + δ_st ρ σ_i σ_j / sqrt(w_is w_jt)`); target `Y_j` = level + held-out noise, `Var = τ̂² + σ̃ⱼ²/w_held`; cell predictor = best unbiased linear predictor on the 5k cells; means rule = the `fitVC` rates (`z m_j + (1−z) Σ b m`, reproduced to 1e-16 from z, b, the means). Realized error: squared difference to the actual held-out mean.
  **Result.** ρ̂ = 0.22 / 0.30 / 0.25, τ̂² = 36.6 k / 50.9 k / 47.6 k. Under the fitted model, summed over states, the means rule has **0.19 / 0.22 / 0.09 % more expected error** than the cell predictor for k = 4 / 6 / 8 (per state 0.02–0.39 %; state 4, the one far from the others in level, 0.02–0.06 %); as a share of the *level* error, 0.45–0.77 % for states 1, 2, 3, 5. Beside it S181's price (best rule on means, full 12 quarters, fitted ρ̂ = 0.33): 0.077–0.100 % of the level error; the best rule on the means at the k-quarter fit is 0.02–0.06 %. So the larger numbers come from `fitVC`'s restricted blend (own mean and portfolio level only), not from aggregating: the rule on means costs the same order as S181 only when it is the best rule on the means. Realized against the actual held-out means: the means rule has 5.8 / 6.0 / 2.2 % more squared error summed over the five states (cell 2.3e5 / 1.4e5 / 3.1e5), but both predictors miss the held-out mean by far more than they differ (states 1 and 3 are about 400 and 200–400 above the prediction; the data trend upward, which the model does not have), the difference rides on 5 states at one split, and the cell predictor is closer in 13 of 15 state-splits (state 4 at k = 6, 8 is the exception, by 1–3 %), which is not evidence for the model.
  **Reading.** At fitted moments the cell predictor's advantage on held-out quarters is a fraction of a percent of the error, in line with S181's "nearly free" but not equal to it: S181's number is for the best rule on means, the practitioner's `fitVC` rate has a larger, still small, price. Real held-out error is dominated by drift in the level, which neither predictor models.
  **S181's a = 1 noise check (read, not chased).** ν̂ by seen lag was 0.19 (a = 1, n = 69) against 0.57 / 0.39 / 0.47 and the fitted 0.44. Candidates, from the code of `immature()` in `article3-realdata.js`, unverified: (1) *noise*: with n = 69 the normal-theory standard error of a variance is ν̂ sqrt(2/n) ≈ 17 %, i.e. 0.19 ± 0.03 if the squares were normal, so 0.19 against 0.44 is far outside it; heavy tails would widen it but then ν̂ would typically be large, not small: noise alone looks unlikely; (2) *link-ratio absorption*: the a = 1 ultimate `x₁F₁` uses `F₁ = Π` pooled link ratios from accident years 1988–96 only (`s ≤ 9 − b`), never the a = 1 cell, so there is no in-sample absorption for the youngest year, but `F₁` is common to all companies and its estimation error shifts all a = 1 ultimates together, which would raise the spread around `m_j`, not lower it; (3) *year effect*: R = τ²11ᵀ assumed no year effect, a common 1997 shock would also raise ν̂, not lower it. None of the three explains a lower value; a candidate not on the list is that paid-to-date at lag 1 is a small, smooth share of premium so that its scaled ultimate `x₁F₁` barely varies across companies (noise ∝ 1/(w p) too large at small p, e.g. ν ∝ 1/p^κ with κ < 1); this would also make the weight `w p` for the youngest year too low. Not tested; a by-company-size split of ν̂ for a = 1 and a bootstrap of the ν̂ by lag over companies are the two cheap checks if it is taken up. Consequence for article 3 if real: dropping the youngest year costs more than the 2.3 % of S181.
  *General:* an illustration at fitted moments, 5 states, one data set, three splits that overlap; not a test of the model, and the `fitVC` rule here is the app's restricted blend, not the best rule on means. Not done: re-estimating at every split with a fitted 5k-cell covariance, trend in the level.

- S183. *[numerical, check of a fitted-moment diagnostic, evidence for article 3]* **Bootstrap of S181's by-seen-lag noise check, and the a = 1 estimate by company size** (2026-12-20; S181, S182 last paragraph; Proposition 5.1; `paper/journal/a3/article.tex`, not changed). *Illustrative:* the resampling spread of one statistic, not a test of the model.
  `runs/article3-bootstrap.js` (`node studies/runs/article3-bootstrap.js 2000`, about a minute), output `article3-bootstrap.out.txt`.
  **Question.** S181's check gave ν̂ by seen lag 0.19 (a = 1, n = 69) / 0.57 / 0.39 / 0.47 against the fitted ν = 0.4375. Is 0.19 outside the spread from resampling companies, and does it depend on company size (S182's two cheap checks)?
  **World.** Same data, floor, ≥ 3-valid-years filter, link ratios, `E.fitBS` on the chain-ladder ultimates (volume `w p`) and statistic as `immature(5, 'paid')`; B = 2000, seed 20261220. (A) the 83 companies resampled, link ratios kept; (B) all 132 resampled, link ratios re-estimated, filter applied (the whole pipeline). Size = a company's mean premium per valid year, split at the median (5.6 M) and in terciles (cuts 2.0 / 16.5 M), cut points fixed from the sample.
  **Result.** (A) ν̂(a = 1) has mean 0.184 and 95 % interval **0.093–0.292**; the replicate's own fitted ν is 0.26–0.63 (mean 0.43); **no replicate** has ν̂(a = 1) ≥ the original 0.4375 and 0.000 have it ≥ their own fitted ν; ν̂(a = 1)/ν̂ has interval 0.22–0.73; ν̂(a = 1) is the lowest of the four groups in 99.1 % of replicates, and ν̂(a = 1) − ν̂(a = 2–3) is −0.38 (−0.68 to −0.10). The other groups sit inside the spread of the fit: 0.57 (0.28–0.88), 0.39 (0.21–0.60), 0.46 (0.28–0.67). (B) is the same to the third decimal (a = 1: 0.092–0.299). **By size, a = 1:** small half 0.100 (n = 28, interval 0.03–0.22), large half 0.244 (n = 41, 0.11–0.42; 3 % of replicates reach their own fitted ν); terciles 0.027 / 0.222 / 0.266 (n = 19 / 23 / 27), the smallest 0.011–0.048. Large minus small 0.14 (−0.04 to 0.33). **Not specific to a = 1:** the point estimates by size tercile and lag group are t1: 0.027 / 0.028 / 0.038 / 0.037, t2: 0.22 / 0.15 / 0.17 / 0.23, t3: 0.27 / 1.32 / 0.87 / 1.06 (a = 1 / 2–3 / 4–6 / 7–10).
  **Reading.** Yes, 0.19 against 0.44 is outside the resampling spread (noise alone does not explain it, which settles S182 candidate 1). But the pattern is mostly size, not youth: the scaled noise ν̂ grows about 30-fold from the smallest to the largest tercile at every lag, so `w p`-scaled noise is far from constant across companies, and the model ν/(w p) (constant ν) is a poor description of this triangle in the size direction. The by-lag ν̂ therefore confounds lag with size (the size mix of each lag group was not tabulated); only in the largest tercile is a = 1 clearly lower than the mature lags (0.27 against 0.9–1.3; n = 27 against 54–112, so this one is not bootstrapped). The weight `w p` is a defensible volume for the youngest year *given* a company's size, which is what matters for Proposition 5.1(ii); the variance level by size is a separate, unmodelled feature (a variance growing slower than 1/w: ν ∝ 1/w^κ, κ < 1, an unverified idea). For article 3: the caveat in the S181 row stays true as written (the youngest ultimates are less noisy than ν/(w p) says) but its likely cause is size heterogeneity, not development; the article text is not changed.
  *General:* one line, one data set, one cutoff; the bootstrap resamples companies only (no year effect, no resampling of the pooled factors in (A)); the size terciles are descriptive, with their own noise (n = 19–112 rows per cell). Not done: a fit of ν by size (for example ν ∝ w^(−κ) or a size-dependent τ²), the same check on other lines and cutoffs, whether premium-weighted prices (S181) change when ν depends on size.

- S184. *[numerical, fit and re-run of a fitted-moment model, evidence for article 3]* **Size-dependent noise in the immature-years model: fit of κ in `ν₀/(w^κ p)`, and S181's prices with it as the true model** (2026-12-20; S181 Part 2, S183; Proposition 5.1; `paper/journal/a3/article.tex`, not changed). *Illustrative:* fitted moments of one triangle, taken as true.
  `runs/article3-sizenoise.js` (`node studies/runs/article3-sizenoise.js 2000`, about 5 s), output `article3-sizenoise.out.txt`.
  **Question.** S183 found ν̂ by seen lag rising about 30-fold with company size at every lag, so constant ν in the noise `ν/(w p)` is a poor description. Fit `ν(w) = ν₀ w^(1−κ)` (noise `ν₀/(w^κ p)`, w = the cell's premium, p = developed share), with a company-bootstrap interval for κ; then redo S181's Part 2 (price of dropping the latest 1/2/3/5 years, and of entering young years as mature) with this as the true model.
  **World.** Same data, floor, ≥ 3-valid-years filter, link ratios and `E.fitBS` on the chain-ladder ultimates as S181/S183. *Fit:* with trial precision `v = w^k′ p`, the scaled squared deviation `y = v (U − m_j)²/(1 − a)` (rows with a < 0.9, as S183) has mean `ν₀ w^(k′−κ)`, so the slope b₁ of log E y on log w (quasi-Poisson regression, log link: no log-of-χ² bias) gives κ = k′ − b₁; iterate k′ ← κ to b₁ = 0 (start k′ = 1, the S181 model); ν₀, τ² from `E.fitBS` with weights `w^κ p`. Bootstrap B = 2000, seed 20261221: (A) the 83 companies resampled, link ratios kept; (B) all 132 resampled, link ratios re-estimated, filter applied. *Part 2:* as `immature()`: premium-weighted error of the company-level blend; (a) all years with the true precision; (b) drop the latest m years; (c) all years, young ones entered as mature (assumed volume `w^κ`, i.e. the same size law without p; at κ = 1 this is S181's `w`); (d) new: all years with the constant-ν rule `w p`, i.e. the size effect ignored.
  **Result.** **κ̂ = 0.339** (size = company mean premium instead: 0.288); interval (A) **0.263–0.426**, (B) **0.261–0.424**; κ < 0.5 in 100 % and κ < 0 in 0 % of replicates. Fit: ν₀ = 0.061, τ² = 0.0099 (S181: ν = 0.4375, τ² = 0.0057). Check by terciles of the cell premium (0.9 / 7.0 / 77 M): ν̂ 0.052 / 0.222 / 1.035 against the fitted curve 0.040 / 0.193 / 1.076 (the power law is a little too low at the small end). Part 2, price in % over the best rule (error 0.1564 τ²):

  | rule | S181 (κ = 1) | κ̂ = 0.34 | κ = 0.26 | κ = 0.43 | κ = 0 |
  |---|---|---|---|---|---|
  | drop latest 1 year | 2.27 | 2.49 | 2.49 | 2.48 | 2.47 |
  | drop latest 2 years | 8.15 | 8.82 | 8.78 | 8.81 | 8.36 |
  | drop latest 3 years | 17.92 | 18.83 | 18.69 | 18.91 | 17.25 |
  | drop latest 5 years | 51.22 | 52.86 | 52.13 | 53.38 | 45.98 |
  | young years as mature (c) | 14.85 | 16.96 | 17.08 | 16.79 | 17.47 |
  | constant-ν rule (d) | 0 | 21.95 | 24.40 | 19.09 | 39.23 |

  The κ = 1 column is reproduced by the new code (check line in the output). Typical error (square root): 1.24 / 4.31 / 9.01 / 23.6 % for (b), 8.15 % for (c), 10.4 % for (d) at κ̂. The per-company spread widens: median error ratio of dropping 5 years 1.41 (S181: 1.16), 90th percentile 1.60 (1.81).
  **Reading.** (1) The noise of an ultimate falls with premium roughly as `w^(1/3)`, clearly slower than `1/w` and clearly faster than flat: κ is a size law the constant-ν model cannot express, and the interval does not reach either end. (2) The headline of S181 survives: how much dropping young years costs is almost unchanged (+0.2 to +1.6 points; 51 → 53 % at five years), because the price is driven by p (the share of information in the young years), not by how noise depends on size. Entering young years as mature costs about 2 points more (17.0 against 14.9 %). (3) What does change is the cost of the size error itself: using `w p` as volume when the truth is `w^0.34 p` is 22 % worse than the best rule (19–24 % across the interval, 39 % if size does not help at all), a bigger loss than dropping the latest two years. So in this triangle, getting the size weighting right matters more than the p-adjustment for the middle years, and about as much as the p-adjustment for the whole immature block (c). (4) τ² doubles (0.0057 → 0.0099) because ν₀ w^(−κ) is much smaller for large companies than constant ν allowed, leaving more of their spread to the level; the error unit τ² is therefore not the same across columns, but the prices are ratios within a column.
  *General:* one triangle, one cutoff, one line; κ is estimated under (M1)-type noise only (no year effect, no cross-company correlation), the power law is a two-parameter summary of a size effect that S183 saw in terciles, and a size effect in ν could partly be a size effect in τ² (large companies' level varying less), which this fit does not separate. Not done: a size-dependent τ², the same on other lines and cutoffs, whether the fit by `w^κ p` weights improves a held-out ultimate (the out-of-sample test that would decide it), and the article's text (a one-line pointer to Proposition 5.1's volume `w p` becoming `w^κ p` would be the change).

- S185. *[numerical, held-out test of a fitted-moment rule, evidence for article 3]* **Do the weights `w^κ p` beat `w p` on held-out ultimates, and is part of S184's size effect in τ²?** (2026-12-20; S181, S184; Proposition 5.1; `paper/journal/a3/article.tex`, not changed). *One triangle, one split; the target is the chain-ladder ultimate, not the realised final payment.*
  `runs/article3-sizeheldout.js` (`node studies/runs/article3-sizeheldout.js 1000`, about 1 min), output `article3-sizeheldout.out.txt`.
  **Question.** S184 fitted κ̂ = 0.34 on all ten accident years, in sample. Fit everything on accident years 1988–92 (lags 10..6; the link ratios that give those ultimates use only these years) and score on 1993–97 against the chain-ladder ultimates of those years: does the size law beat the constant-ν weights `w p`, and is the size effect partly in τ²?
  **World.** Same data, floor, ≥ 3-valid-years filter (all in 1988–92, 83 companies; 75 have a 1993–97 cell), `E.fitBS`, link ratios F as S181/S184. Rules, each fitted on the training years only: R1 `w p`, constant ν and τ² (S181); R2 weights `w^κ̂ p`, κ̂ refitted on the training years (S184's fit), constant τ²; R3 / R4 = R1 / R2 weights with `τ_j² = t₀ (c_j/c_ref)^(−λ)`, c_j the company's mean training premium, (t₀, λ) by Gaussian REML on the company means with ν from `fitBS` (a working model for this check only; the core stays distribution-free); references R0 grand mean (z = 0), Rz1 own mean (z = 1). Score: error of the predicted company level against T_j = the company's premium-weighted mean ultimate over its 1993–97 cells, premium-weighted over companies and per company; also cell-level error (includes each cell's own noise). Interval: company bootstrap, B = 1000, seed 20261221, refitting everything on the resample's training years and scoring on its later years.
  **Result.** κ̂ = 0.486 on 1988–92 (bootstrap 0.37–0.61; in the training years p ≥ 0.88, so this is nearly all size). Change against R1 (negative = better), median [95 % interval], share of replicates better:

  | rule | premium-weighted | per company | cell, premium-weighted |
  |---|---|---|---|
  | R2 `w^κ̂ p` | +1.7 % [−2.1, +8.3], 23 % | **−5.4 % [−15.5, +3.3], 89 %** | +1.4 % [−1.7, +6.4] |
  | R3 R1 + τ²(size) | +0.35 % [−0.3, +1.5], 15 % | −0.5 % [−6.6, +2.1], 63 % | |
  | R4 R2 + τ²(size) | +1.9 % [−3.7, +10.2], 27 % | −6.4 % [−19.8, +9.6], 82 % | +1.6 % [−3.0, +7.9] |
  | R0 grand mean | −5.7 % [−34, +40], 63 % | +4.2 % [−4.8, +14.4], 18 % | |
  | Rz1 own mean | +10.4 % [+3.4, +27.6], 0 % | +0.6 % [−23, +37], 48 % | |

  On the full sample (no resampling), per size tercile of the company (per-company error, R2 against R1): −12.4 % (smallest, mean premium 0.8 M), −1.3 %, **+3.8 %** (largest, 63 M); R4: −14.5 / −0.7 / +3.3 %. By accident year the premium-weighted cell-level difference is +0.5 to +2.9 % for R2, +6.6 % for 1997 under R4. τ² by size: `E.fitBS` at `w p` gives τ̂² = 0.0074 (ν = 0.223) and the REML slope is λ̂ = 0.00 (LR 0.0); at `w^κ̂ p` τ̂² = 0.0107 (ν₀ = 0.068), **λ̂ = 0.30 (bootstrap 0.10–0.50), LR 4.4 against χ²(1) 3.84**. Descriptive τ_j² estimates by terciles (mean (x̄_j − μ)² − ν/π_j): 0.025 / 0.014 / 0.009 for mean premium 0.8 / 5.2 / 63 M, beside the noise parts 0.022 / 0.008 / 0.003.
  **Reading.** (1) *Does `w^κ p` beat `w p` on held-out ultimates?* Only for small companies. Per company the gain is about 5 % of the squared error (12 % in the smallest third), but the interval includes 0 and the sign flips for the largest third (+4 %) and for the premium-weighted score (+1.7 %, where the large companies carry the weight): a distinction in the size direction, not a uniform improvement. For a portfolio priced by premium, constant ν did as well. (2) *Size in τ²:* partly. Once the noise is size-scaled (`w^κ̂ p`), the level variance of the smaller companies is larger (τ² ∝ size^−0.3, about 2.7 times from the smallest to the largest tercile; borderline by LR and bootstrap); with constant ν there is no trace of it (λ̂ = 0), because the constant-ν model puts all the excess of small companies into noise that is too large for them. So the size effect is mostly noise (S184's κ̂ is identified from within-company spread, which τ² cannot touch), and a minor part of the between-company spread. (3) *Using it did not help:* R3/R4 are no better held-out than R1/R2 (R4 against R2: −1.0 % per company, +0.4 % premium-weighted). (4) The held-out error is dominated by what neither rule models: R0 (grand mean) is as good as any rule premium-weighted, and the company-level target error (0.04–0.07 loss-ratio²) is of the order of τ² × 4–6; the large companies' level drifts between 1988–92 and 1993–97 (no year effect, no trend in the model, as S182 on Hachemeister).
  *General:* one triangle, one line, one 5/5 split (not rolling origin; no other cutoff tried), training ultimates all nearly mature so p hardly enters the training weights; the bootstrap resamples companies, with link ratios fixed; "beats" is measured against chain-ladder ultimates, which contain the cell noise being modelled. Not done: other splits (e.g. fit 1988–94), other lines, a size-dependent τ² estimated jointly with year effects. Consequence for article 3: S184's one-line pointer (volume `w p` becoming `w^κ p`) is not supported as an improvement for premium-weighted pricing; for small companies it is.

- S186. *[numerical, robustness of a held-out result across train/test cut-offs, evidence for article 3]* **Does S185's sign pattern by size (small companies gain from `w^κ p`, large lose) hold when the training window is 1988–90 or 1988–94?** (2026-12-20; S185). *Same triangle, three cut-offs of one data set: not independent replications.*
  `runs/article3-sizeheldout.js` (`node studies/runs/article3-sizeheldout.js 1000`, about 3 min; optional 3rd argument lists the splits, default `5,3,7`), output `article3-sizeheldout.out.txt` (now three blocks plus a summary; the `NTR = 5` block reproduces S185 to the digit).
  **Setup.** Training years 1988–90 (`NTR` = 3, score 1991–97, 73 companies pass the ≥ 3-valid-years filter, 72 have a held-out cell) and 1988–94 (`NTR` = 7, score 1995–97, 91 companies, 76 held-out). The filter is applied inside the training years. Link ratios: the training ultimates use only factors `f_b` with `b ≥ 10 − s`, which use accident years `≤ 9 − b ≤ NTR − 2`, i.e. training years only (asserted in the script); the held-out targets use all years, as in S185. Everything else (rules R1–R4, bootstrap of companies, seed) as S185.
  **Result** (R2 `w^κ̂ p` against R1 `w p`, negative = R2 better; bootstrap median [95 %], B = 1000):

  | train → score | κ̂ | per company | premium-weighted | small tercile | middle | large tercile |
  |---|---|---|---|---|---|---|
  | 88–92 → 93–97 (S185) | 0.49 | −5.4 % [−15.5, +3.3] | +1.7 % [−2.1, +8.3] | −12.4 % (boot. −11.4 [−30, +5], 92 % better) | −1.3 % | +3.8 % (+3.2 [−1.4, +11], 8 %) |
  | 88–90 → 91–97 | 0.37 | +0.2 % [−13.9, +18.9] | +4.9 % [−1.6, +20.2] | −12.9 % (−13.5 [−47, +38], 77 %) | +7.1 % (18 %) | +6.8 % (+6.1 [−2.0, +25], 11 %) |
  | 88–94 → 95–97 | 0.34 | −19.2 % [−35.6, −5.6] | +7.9 % [+1.2, +14.9] | −29.8 % (−28.9 [−49, −9], 100 %) | −11.7 % (90 %) | +7.6 % (+6.4 [−2.5, +23], 7 %) |

  **Reading.** (1) *The sign pattern holds in all three splits:* the smallest third gains (−12, −13, −30 %), the largest third loses (+4, +7, +8 %); the middle third flips (−1, +7, −12 %), so only the two ends are stable. The large-company loss is small and its interval includes 0 in each split separately (bootstrap share better 7–11 %), but the sign is the same three times; the small-company gain is large and its interval excludes 0 only for 88–94. (2) *Premium-weighted, `w^κ p` is worse every time* (+1.7, +4.9, +7.9 %), and the loss grows with the training window, because the larger κ̂-shrinkage of big companies is what the premium-weighted score rewards least. (3) The per-company total is not stable: −5 %, ±0, −19 %. It depends on how many small companies the held-out set has and on how noisy their 1–3 held-out cells are (the 88–94 held-out is 3 years, so the small-company level target is noisier, but the same noise hits both rules). κ̂ settles at 0.34 as the training window grows (S184: 0.339 on all years); with 3 training years it is 0.17–0.58 (bootstrap).
  *General:* three cut-offs of one triangle are one world seen three times, not three worlds; chain-ladder ultimates are the target; the pattern is the mean-squared error of company levels, not of reserves; the middle tercile does not carry a sign. This supports S185's reading (use `w^κ p` for small companies, `w p` where large companies carry the premium), it does not turn it into a rule. A statement for every world would be the bias-variance trade-off of a misspecified noise exponent as a function of size: open (no Finding, no Lean). *Settled since:* the trade-off is Finding 121 (`VarianceBlend.LevelNoisePortfolio.mse_vRule`), for a known mean.
  *Not applied:* `paper/journal/a3/article.tex` (not changed, as S185).

- S187. *[numerical, a fitted two-class rule against S185/S186's two rules, evidence for article 3]* **Can a rule fitted on the training years only, with exponent `κ_S` for small companies moving to 1 for large ones, beat `w p` and `w^κ p` premium-weighted?** (2026-12-20; S185, S186). *Same triangle, same three cut-offs: not independent replications.*
  `runs/article3-sizeclass.js` (`node studies/runs/article3-sizeclass.js 1000`, about 4 min), output `article3-sizeclass.out.txt`; machinery copied from `article3-sizeheldout.js`.
  **Rule R5 (smallest parametrisation).** Two classes at the training median of company mean premium `c*` (the class of a company is fixed by its training premium). Precision `(w/c*)^{k_j} p` with `k_j = κ_S` for `c_j ≤ c*` and `k_j = 1` above, so the weights are continuous at `c*` and one `ν` serves both classes; `κ_S` is fitted by S184's regression on the small class only, `ν` and `τ²` by `E.fitBS` on the weighted data, all on the training years (link ratios as S186). One extra parameter over `w p`. Scored against R1 `w p` and R2 `w^κ̂ p` (κ̂ on all companies), company bootstrap B = 1000, refit everything each replicate.
  **Result** (R5 against the rule named; negative = R5 better; point estimate, bootstrap interval in brackets for the R1 column):

  | train → score | κ̂ / κ_S | prem-weighted vs R1 | vs R2 | per company vs R1 | vs R2 | R5 vs R1 by tercile (small / mid / large) |
  |---|---|---|---|---|---|---|
  | 88–92 → 93–97 | 0.49 / 0.34 | −0.2 % [−1.7, +1.4] (64 %) | −1.9 % | −4.0 % [−9.7, +0.8] | +1.4 % | −7.3 / −1.6 / −0.6 % |
  | 88–90 → 91–97 | 0.37 / −0.02 | −1.2 % [−4.2, +3.9] (78 %) | −6.9 % | −7.3 % [−16.9, +9.8] | −7.9 % | −13.2 / −5.7 / −2.4 % |
  | 88–94 → 95–97 | 0.34 / 0.30 | −0.2 % [−2.2, +1.2] (64 %) | −7.8 % | −5.9 % [−14.7, −1.2] | +16.8 % | −9.1 / −2.3 / −0.6 % |

  **Reading.** (1) By the task's criterion (better than both premium-weighted in at least two splits) R5 passes, in point estimates, in all three: against `w^κ p` clearly (bootstrap share better 86, 96, 99 %; interval excludes 0 for 88–94), against `w p` only by 0.2–1.2 %, with intervals that contain 0 in every split (better in 64–78 % of replicates). So the honest statement is: R5 removes the premium-weighted loss of `w^κ p` and ties `w p`; it is not shown to beat it. (2) What it does is keep part of the small-company gain without the large-company loss: the largest tercile no longer loses (−0.6, −2.4, −0.6 % against `w p`, was +3.8, +6.8, +7.6 % for R2), the smallest keeps −7 to −13 % (R2: −12, −13, −30 %). Per company it beats `w p` in all three splits (interval excludes 0 only for 88–94) but loses to `w^κ p` in two of them (+1.4, +16.8 %): taking the exponent to 1 for the larger half gives up most of the 88–94 gain, which sits in the middle and small terciles. (3) `κ_S` is noisy (88–90: −0.02, bootstrap −0.37 to 0.53), because the small half of 37 companies has three training years each; the 88–90 result rests on it.
  *General:* one triangle, three cut-offs of it, a median split chosen in advance (no tuning of the break); CL ultimates as target; the gain over `w p` is inside the noise. The rule's claim is only that a fitted size-dependent exponent need not cost premium-weighted accuracy; a statement for every world remains open (S186's bias–variance trade-off of a misspecified noise exponent as a function of size). Not a practitioner recommendation yet. *Not applied:* `paper/journal/a3/article.tex`. *Settled since:* Finding 121; a fitted exponent is not covered.

- S188. *[numerical, CAS triangle, evidence for `notes/size-exponent.md`]* **Is the noise's size dependence the same within a company and between companies?** (2026-12-20; S185–S187). *Same triangle, same three cut-offs as S186: not independent replications.*
  `runs/article3-sizecurve.js` (`node studies/runs/article3-sizecurve.js 1000`, about 25 s), output `article3-sizecurve.out.txt`; machinery copied from `article3-sizeclass.js`.
  **Method.** (1) S184's exponent on the smaller and the larger half separately (company bootstrap of the difference). (2) Variance model `ν₀ c_j^{−κ_B} (w_js/c_j)^{−κ_W} / p_s` (`c_j` the training mean premium), both exponents by S184's quasi-Poisson iteration; rule R6 = `κ_W` fixed at 1: weights `c_j^{κ_B−1} w_js p_s`, `E.fitBS`; bootstrap B = 1000 refitting everything. (3) Per tercile: mean `z`, the held-out scale `c` of each rule's `z` (least squares of `T − μ̂` on `z(x̄ − μ̂)`), and the two parts of R1 and R2 swapped (R1's means with R2's `z` and collective mean, and conversely).
  **Result.** Half fits: larger half 0.67 / 0.39 / 0.39 against smaller half 0.34 / −0.02 / 0.30 (share > 0: 96, 92, 75 %). Joint fit: `κ_B` 0.44 [0.31, 0.57] / 0.33 [0.14, 0.55] / 0.28 [0.20, 0.38]; `κ_W` 1.05 [0.66, 1.67] / 0.87 [−0.79, 1.73] / 0.95 [0.59, 1.47]. The half-fit difference is the mixture of these two exponents, not curvature (S189 world B). Swap, smallest / largest tercile, change against R1: R1 means + R2 `z` −11.7 / −0.5, −17.5 / −0.8, −28.5 / +0.1 %; R2 means + R1 `z` −0.6 / +4.4, +0.5 / +7.3, −0.3 / +6.8 %. R6 against R1: per company −7.0 % (better in 93 % of replicates), −1.1 % (56 %), −21.5 % (100 %); premium-weighted −0.2 % (55 %), +1.6 % (31 %), −0.6 % (60 %); by tercile −14 / −1 / −1, −17 / +10 / −1, −34 / −8 / −0 %. Held-out scale of `z`: smallest tercile R1 4.5 / 2.6 / 14 (far too little credibility), R2 1.8 / 0.8 / 2.4; largest tercile R1 0.48 / 0.49 / 0.76, R2 0.39 / 0.27 / 0.45 (both too much).
  **Reading.** The data separate the two places where size enters: within a company the noise falls like `1/w` (classical BS), between companies like `c^{−0.3…−0.45}`. `w^κ p` uses one exponent for both, so it fixes `z` (the small-company gain) and spoils the within-company weights (the large-company loss): exactly the two excess terms of `notes/size-exponent.md` §2. R6 keeps the gain and drops the loss; premium-weighted it ties `w p` (not better). *Not explained:* the size of the large-tercile loss in two splits (predicted ≈ 2 % from the premium swings, observed 4–7 %), and the over-crediting of large companies by every rule (a level drift between training and scored years?).
  *General:* partly: one triangle; the claim for every world is `notes/size-exponent.md` §2 (exact) and S189. *Not applied:* `paper/journal/a3/article.tex`. In Lean: Finding 121.

- S189. *[numerical, synthetic worlds, evidence for `notes/size-exponent.md`]* **What does a wrong noise exponent cost by size, and can fitting noise in the exponent produce a size crossover?** (2026-12-20).
  `runs/sizeexp-theory.js` (`node studies/runs/sizeexp-theory.js 2000`, about 20 s), output `sizeexp-theory.out.txt`. J = 75, n = 5, τ² = 0.01, sizes at lognormal quantiles (median 5, log-sd 1.6), `k = N/τ² = 0.6` at the median (CAS middle tercile). Worlds: A power law 0.4; B S187's two-class law (0.34 below the median, 1 above); C 0.9; D 0.97 (premiums constant within a company); E noise `1/w` within a company and `c^{−0.4}` between, premiums log-sd 0.4 over the years. Normal and standardised gamma(2) noise.
  **Result.** (1) Exact split, world E, fixed rule (`w^0.4` within, z = 0.5): Monte Carlo within 2.1 % of `MSE* + (τ²+N*)(z−z*)² + z²(N^v−N*)` for all 75 companies (MC s.e. 0.7 %). (2) Fitted exponent against `w`, by tercile: A −24 / −10 / −3 %; C −0.5 to −0.8 / −0.5 / −0.0 %; D +0.2 / −0.1 / 0.0 % (tie); B −12 / −0.2 / −0.1 %; E −22 / −7.5 / −0.3 %, while R6 (`w` within, `κ_B` fitted) gives −24 / −10 / −3.6 % in E. (3) sd of κ̂: 0.051–0.055 normal (formula 0.051), 0.074–0.078 gamma(2) (formula 0.081). (4) Second-order form `τ² z(1−z)² Δ²`: within 0.99–1.35 of exact for an exponent error of 0.1, up to ×5 off for κ = 1 against 0.4.
  **Reading.** Under a correct power law there is no size crossover, with known or fitted moments: the fitted exponent's variance enters every company with the same size factor as a fixed exponent's bias, so one of them wins at every size. A curved law alone (B) does not make the fitted exponent lose for large companies; premiums moving within a company with `1/w` noise there (E) does remove its large-company gain, and R6 dominates. *General:* the split is exact for every law with these moments; the tercile numbers are five worlds.

- S190. *[numerical, CAS triangle and parametric bootstrap, evidence for article 3 and Finding 122]* **Why does R6 (year weights `w p`, company size only in `z`) lose +10 % against `w p` in the middle size tercile of the split 1988–90 → 1991–97 (S188), and only there?** (2026-12-20; S188, S189; Gemini review of article 3, `paper/reviews/2026-12-20-gemini-article3-review.md` §B). *Same triangle and cut-offs as S186–S188: not independent replications.*
  `runs/article3-midtercile.js` (`node studies/runs/article3-midtercile.js 2000`, about 35 s), output `article3-midtercile.out.txt`; machinery copied from `article3-sizecurve.js`, so R1 and R6 reproduce S188 to the digit (+10.2 % in the middle tercile).
  **Method.** (1) Per company in each tercile: its contribution `(T − m₆)² − (T − m₁)²` to the excess, leave-one-out and leave-two-out. (2) Slope `b` of the held-out deviation `T − μ̂` on the training deviation `x̄ − μ̂` (least squares in the tercile): the empirical vertex of the factor, pooled and per held-out accident year; and the held-out scale of R6's `z` over all companies (1 = R6's factor right on average). (3) Parametric bootstrap under the fitted R6 model (its `ν`, `τ²`, `κ_B`; the data's premiums, development factors `p` and held-out cells): simulate training and held-out cells, refit R1 and R6 (with `κ_B`), score by tercile; normal and standardised gamma(2) noise, no drift; and normal noise with a level drift (held-out level `μ + ρ(μⱼ − μ) + √(1−ρ²) τ η`) at ρ = 0.7 and at the split's own held-out scale.
  **Result (1988–90 split).** Middle tercile: z R1 0.479, R6 0.756; slope `b` −0.031; excess spread over the tercile: 16 of 24 companies worse, the largest contribution 33 % (GRCODE 14508, training deviation +0.35, held-out −0.10), without it +7.1 %, without the two largest +5.4 %. Per held-out year the slope is 0.47 (1991), −0.29, −0.16, −0.31, −0.14 (1992–95), 0.19, 0.26 (1996–97), and R6 loses +12, +11, +14, +8 % in 1992–95, +2 to +3 % in the other years: not a decay with the horizon, a period in which the middle companies' 1988–90 deviations reversed. Smallest and largest terciles: slopes 0.43–0.68 and −0.01 to 0.63 per year. Held-out scale of R6's `z`: all companies 0.40 (terciles 0.76 / −0.12 / 0.29), against 0.92 (1988–92) and 1.57 (1988–94). R1's τ̂²: 0.0106, 0.0074, 0.0047 for 3, 5, 7 training years (R6: 0.021, 0.011, 0.011).
  Bootstrap (B = 2000), middle tercile R6 vs R1 in the 1988–90 split: no drift median −2.4 % (normal) / −3.1 % (gamma), ≥ +10.2 % in 5 % / 5 %, slope ≤ −0.031 in 1 % / 0 %; some tercile ≥ +10 % in 12 % / 11 %; drift ρ = 0.7: median +1.7 %, ≥ observed 14 %; ρ = 0.40: median +4.9 %, ≥ observed 26 %, slope ≤ observed 13 %. The other splits' middle terciles (−0.7 %, −7.9 %) are ordinary under no drift (≥ observed 44 %, 78 %).
  **Reading.** Not one company and not a fault of putting size in `z`: in the three-year split the company deviations of 1988–90 carry over to 1991–97 only weakly (scale 0.40), and in the middle tercile not at all in 1992–95. Under the fitted no-drift model that is a 1–5 % event; with the split's own drift the +10 % is a one-in-four event and a loss is the median. The mechanism is exact (Finding 122): with a level that moves between the fitted and the scored years, Proposition 5.5's split holds with `z*` replaced by `ρz*`, so raising the factor from `z₁` to `z*` loses iff `z₁ > (2ρ − 1)z*`. R6 raises the factor most, relative to R1's, where R1's is moderate (middle, 0.48 → 0.76); where R1's is tiny (smallest tercile, 0.13 → 0.61) the gain survives any ρ above about 0.6, and in the largest both factors agree. The same drift is S188's over-crediting of the largest companies (scale 0.3–0.8). Why 1988–90 persists weakly (a market or reform period effect, or a transient company component that a three-year mean counts as τ²) is not settled here.
  *General:* proved: the vertex shift is exact for every law with these moments (Finding 122); the size of the loss is one split, one tercile of 24 companies. *Applied:* `paper/journal/a3/article.tex`, §5 after Proposition 5.5 (2026-12-20). In Lean: `VarianceBlend.LevelNoisePortfolio.mse_vRule_drift_lt_iff`.

- S191. *[numerical, CAS triangle, fit of four noise models and company bootstrap, evidence for article 3 and article 8 and Finding 123]* **Why is the rescaled noise of the youngest ultimates 0.19 against 0.44 over all years, and does company size explain it?** (2026-12-20; S181, S183, S184; review `paper/reviews/2026-12-20-deepreview-article3-review.md` §B "0.19 vs 0.44"; `paper/journal/a8/article.tex` Section 4, `paper/journal/a3/article.tex` Section 5). *One triangle, one cutoff; the size terciles are descriptive.*
  `runs/article3-yeareffect.js` (`node studies/runs/article3-yeareffect.js 1000`, about two minutes), output `article3-yeareffect.out.txt`.
  **Question.** S183 found ν̂ at lag 1 of 0.19 (interval 0.09–0.29) against the all-years fit 0.44, and ν̂ rising with size at every lag. Under S184's power law `ν₀/(w^κ p)` the rescaled noise `w p · Var` is `ν₀ w^(1−κ)`: `p` cancels, so size alone predicts no lag gap. Is the gap (i) composition (the lag-1 fit weighting the size classes differently), or (ii) a noise that scales with `p` otherwise than `1/p`?
  **World.** Same data, floor, ≥ 3-valid-years filter, pooled link ratios, chain-ladder ultimates `U`, volume `v = w p` and statistic `y = v (U − m_j)²/(1 − a)` (rows with `a < 0.9`) as S183. Under any noise model with `Var(U_i | company level) = s_i²`, rows uncorrelated, `E y_i = v_i [s_i²(1 − 2a_i) + Σ_k a_k² s_k²]/(1 − a_i)` exactly (equal to ν for M0). Models: M0 `ν/v` (S181); M1 `ν₀/(w^κ p)` (S184); M2 `c + φ/v` (a year deviation of variance `c` carried whole by the projection, plus cell noise `φ/v`); M3 `c + ν₀/(w^κ p)`. Fit: gamma-type IRLS on the rows (moment fit), κ by grid. Company bootstrap B = 1000, seed 20261222 (M0–M2 refitted, link ratios kept).
  **Result.** Fits: M0 ν = 0.437 (deviance 3274); M1 κ̂ = 0.36, ν₀ = 0.064 (2102); M2 φ̂ = 0.041 (0.022–0.075), ĉ = 0.0233 (0.016–0.032; sd of a year deviation 0.15 loss-ratio points; c > 0 in all replicates) (2112); M3 κ̂ = 0.58, ν₀ = 0.053, ĉ = 0.013 (2071). M1 against M2 deviance: a tie (M2 lower in 45 % of replicates). *Composition:* the size mix of the lag-1 rows (0.28 / 0.33 / 0.39) is that of all rows (0.30 / 0.33 / 0.37); re-weighted, the lag-1 mean is 0.179. *Within terciles*, mean y at lag 1 over lags 7–10: observed 0.72 / 0.95 / **0.25**, all 0.40 (bootstrap 0.27–1.62 / 0.24–2.36 / **0.10–0.46**, all 0.21–0.70; below 1 in the largest tercile in every replicate); M0 1 / 1 / 1; M1 1.23 / 1.11 / 1.10 (1.18); M2 0.80 / 0.47 / 0.32 (0.38); M3 1.00 / 0.75 / 0.49 (0.58). Largest tercile, observed by lag group 0.27 / 1.32 / 0.87 / 1.06; mean premium of its rows 60–79 $M, volume `v` 16 at lag 1 against 49–67.
  **Reading.** (i) Not composition. (ii) Not size through a power law in `w` either: any law in which `p` cancels predicts no gap, and M1 predicts a slightly *higher* lag-1 value. The gap sits in the largest companies, where a young ultimate is about as noisy as a mature one (rescaled noise falls with `p`, ratio 0.25 ≈ p₁ = 0.24). That is the signature of a deviation of the accident year's own level, which a chain-ladder projection carries whole: `Var U = A + B/p` with `A` the year part and `B/p` the undeveloped cell noise (Finding 123); the share `A/(A + B)` of a mature row's noise is `(1 − r)/(1 − p₁)` = 0.37 / 0.06 / **0.99** by tercile (0.80 overall), so size enters by making the year part dominate in large companies. Proposition 5.1's `1/p` law is the law of the cell noise about the row's own level and is not contradicted; what fails is the fitted model of article 3's Section 5 (no year effect), and with it the reading "a year seen at p = 0.24 carries a quarter of a mature year's weight", which holds only where `A = 0`: with the M2 fit a lag-1 year carries about 0.33 of a mature year's weight at w = 1 $M and 0.92 at w = 60 $M.
  *General:* the moment identity and the lag ratio hold for every law (Finding 123); the share estimates are one triangle, one line, descriptive terciles (19–27 lag-1 rows each). M2's constant `c` over-predicts the mature noise of the largest tercile (1.4–1.6 against 0.9–1.1) and S188 found the within-company premium exponent near 1, so `A` probably scales with premium too (M3 is better); the lag test identifies the split `A : B`, not how `A` scales. Not done: the prices of S181 Part 2 with a year effect in the fitted model (the weight of young years for large companies would rise), the same on other lines and cutoffs, a calendar-year (diagonal) reading of the year part (Bühlmann & Moriconi 2015). By hand, not in Lean.
- S192. *[numerical, CAS triangle, S181's prices re-run with a year effect in the true model, evidence for article 3 and article 8 and Finding 123]* **What do the S181 prices become when the true model has a year effect, by company size?** (2026-12-20; S181, S184, S191; Finding 123; `paper/journal/a3/article.tex` Section 5, `paper/journal/a8/article.tex` Section 4). *Illustrative: fitted moments of one triangle, taken as true; terciles by mean premium (cuts 2.04 / 16.46 $M) are descriptive.*
  `runs/article3-yearprice.js` (`node studies/runs/article3-yearprice.js`, seconds), output `article3-yearprice.out.txt`.
  **Question.** Finding 123: a young ultimate's noise is `A + B/p`, `A` (a year deviation) carried whole by the projection. With that as the true model, what do dropping the latest m years and entering young years as mature cost, by size, against S181 (no year effect)? And does it matter how `A` scales with premium (S188: within-company exponent near 1; constant `c` over-predicts the largest tercile)?
  **World.** Same data, floor, filter, link ratios, ultimates as S181/S191. True row variance about the company level `s²(w,p)`, rows uncorrelated: M0 `ν/(w p)` (S181, check); M2 `c + φ/(w p)` (c = 0.0233, φ = 0.041); M3 `c + ν₀/(w^κ p)` (0.0133, 0.053, κ = 0.58); M4 `(a + φ/p)/w` (A ∝ 1/w); M5 `a/w^kA + φ/(w p)`; M6 `a w̄^(1−kA)/w + φ/(w p)` (A ∝ 1/w within a company, w̄ the company's mean premium, exponent kA across companies). M4–M6 fitted here by S191's moment method. Rules as S181: (a) best, weights `1/s²`; (b) drop the latest m; (c) young years as mature = the true law with p = 1 for every year (analyst's blend variance `1/Π`); (d) S181's constant-ν rule (weights `w p`, ν̂ from `E.fitBS`). τ² from `E.fitBS` with the true precisions as weights.
  **Result.** Deviance of the fits: M0 3274, M4 3250, M2 2112, M3 2071, M5 2078 (kA = 0.24), **M6 2025** (kA = 0.22, a = 0.048, φ = 0.012). M0 reproduces S181 (2.27 / 8.15 / 17.92 / 51.22 %, mature 14.85). Price in % over the best rule, columns all / smallest / middle / largest tercile:

  | true model | drop 1 | drop 2 | drop 3 | drop 5 | young as mature |
  |---|---|---|---|---|---|
  | M0 (S181) | 2.3 / 0.4 / 1.4 / 2.8 | 8.2 / 1.4 / 5.2 / 10.1 | 17.9 / 2.6 / 10.3 / 22.7 | 51 / 6 / 24 / 67 | 14.9 / 4.1 / 11.7 / 17.2 |
  | M2 | 7.4 / 2.4 / 5.4 / 7.8 | 17.4 / 7.2 / 13.9 / 18.0 | 29.6 / 13.7 / 24.3 / 30.6 | 64.7 / 33 / 54 / 67 | 0.6 / 5.7 / 2.1 / 0.2 |
  | M3 | 4.9 / 1.8 / 3.3 / 5.3 | 13.8 / 5.9 / 10.1 / 14.6 | 25.6 / 11.6 / 19.1 / 27.0 | 61.6 / 29 / 46 / 65 | 3.5 / 8.5 / 7.5 / 2.8 |
  | M5 | 7.9 / 3.2 / 6.3 / 8.3 | 18.4 / 8.5 / 15.2 / 19.3 | 31.9 / 15.1 / 25.6 / 33.5 | 71.6 / 34 / 54 / 76 | 0.15 / 1.7 / 0.5 / 0.04 |
  | M6 | 8.6 / 4.5 / 8.2 / 8.8 | 20.7 / 11.8 / 20.3 / 21.1 | 37.7 / 20.6 / 33.9 / 38.8 | 91.5 / 47 / 75 / 95 | 0.06 / 1.2 / 0.15 / 0.01 |
  | M4 (A ∝ 1/w) | 4.7 / 0.9 / 3.0 / 5.8 | 13.0 / 2.2 / 8.3 / 16.2 | 25.2 / 3.6 / 14.4 / 32.1 | 63.1 / 7 / 30 / 84 | 1.8 / 0.4 / 1.3 / 2.1 |

  Best weight of a lag-1 year (p = 0.243) relative to a mature year's at the median premium of the thirds (0.9 / 5.6 / 34.7 $M), smallest / middle / largest: M2 0.33 / 0.57 / 0.87; M3 0.28 / 0.35 / 0.49; M5 0.52 / 0.77 / 0.93; M6 0.61 / 0.85 / 0.96 (S181: 0.24 everywhere). The constant-ν rule `w p` costs 17–27 % overall under M2/M3/M5/M6 (smallest tercile 50–75 %, largest 13–27 %). Best-rule error in τ²: 0.157 (M0), 0.20 (M2), 0.18 (M3), 0.16 (M6); τ² refits to 0.010 (S181 0.0057) once the year deviation is no longer absorbed in it.
  **Reading.** (1) For large companies the price moves materially, and in the direction Finding 123 predicts: a year seen at p = 0.24 is worth 0.5–0.95 of a mature year (not 0.24), so dropping the latest year costs 5–9 % (not 2.8 %) and the latest two 15–21 % (not 10 %); entering young years as mature costs about 0–3 % (not 17 %), i.e. nearly free. (2) For small companies the S181 reading mostly stays (weight 0.3–0.6; as-mature 1–8 %), but dropping years costs more than in S181 (2.4 / 7.2 / 13.7 / 33 % under M2 against 0.4 / 1.4 / 2.6 / 6 %); not explained here. (3) The ranking of rules is stable across M2/M3/M5/M6; the size of the effect depends on how `A` scales: constant `A` (M2) and `A ∝ w^−0.58`-type (M3) bracket it, and M6 (within-company exponent 1, 0.22 across) fits best and gives the largest prices of dropping (95 % for five years in the largest tercile). A pure `A ∝ 1/w` across companies (M4) fits no better than M0 (3250): the across-company exponent is near 0.2, not 1. (4) The level of the five-year price (65–92 % overall against 51) depends on the assumed law for `A` and is the least robust number; the ordering of rules and the near-zero price of entering young years as mature in large companies are the findings.
  *General:* one triangle, one cutoff, one line; the five noise laws are descriptive fits (no hold-out, no bootstrap here); the true-model prices are taken at fitted moments, as in S181; a year effect in the *fitted* model (a correlated-row `K` with the year deviation as a random effect, not only a variance law) is not done. Not done: bootstrap interval for the prices; other lines and cutoffs; calendar-year (diagonal) reading of the year part (Bühlmann & Moriconi 2015). Finding 123 is unchanged; its open question on how `A` scales is answered only descriptively (best fit: exponent 1 within, about 0.2 across).
- S193. *[numerical, CAS triangle, size computation at fitted moments, evidence for Finding 91 (vii)]* **How large is a pooled, fitted development pattern's error against the volume rule `w p`?** (2026-12-21; S181; Finding 91 (i), (v), (vii); review `paper/reviews/2026-12-21-deepreview2-article3-review.md` §B "Pattern estimation"; `paper/journal/a3/article.tex` Remark 5.4). *One triangle, one cutoff, first-order covariance; a size check, not a test.*
  *Set-up.* S181's paid triangle (83 companies, link ratios pooled and premium-weighted, fitted `ν = 0.4375`, `τ² = 0.00567`, `m = 0.641`). Finding 91 (i)'s pattern covariance `m²Γ_ts`, `m²v_t/ν = Σ_{k≥a_t}(1/W_k)(1/Y_k − 1/Y_{k+1})`, `W_k` the premium entering link `k`; shared part `m²(11ᵀ ⊗ Γ)`, its spectral radius against the noise diagonal from the `T × T` matrix `diag(√P)Γdiag(√P)`, `P_t = p_tΣ_jw_jt/ν`.
  *Results.* Shared part: `ε` = 0.327 (`Γ^add`), 0.931 (`Γ^CL`); the youngest year alone `(1 − p_1)Σ_jw_j/W_1` = 0.076. Per company, `max_t g_tw_jtp_t`: 0.015 / 0.012 / 0.011 / 0.007 / 0.005 for the five largest, median 3.3 ×10⁻⁴. Hadamard parts: `Γ_tt` on the noise 2.0 ×10⁻⁴, `τ²Γ` on the level block 9.4 ×10⁻⁴. With all parts, `ε/(1 + ε)` = 0.247: the price of keeping the `w p` weights is at most a quarter of what the pattern error costs the rule anyway (Finding 91 (vii)); Kantorovich would allow 12 %.
  *Reading.* The pattern error is small against each company's own noise but not against the portfolio's: it matters for the collective mean (where it does not average out, Finding 91 (iii)), and the global `ε` overstates its effect on a single company's weights. Whether the actual price is near the per-company scale: S194 (the shape is, the price has a collective floor). Incurred: not applicable (the incurred pattern exceeds 1 at every lag, Finding 91's `Γ` assumes increments with the pattern's sign).
  *General:* one triangle; first-order moments; additive-increment `Γ` for the bound (under the chain-ladder mean `E` is not `⪰ 0`).
- S194. *[numerical, CAS triangle, exact computation at fitted moments, evidence for Finding 91 (vii) (b)–(d)]* **The exact price of keeping `w p` under a pooled fitted pattern** (2026-12-21; S193, S181; Finding 91 (vii); `paper/journal/a3/article.tex` Remark 5.4). *One triangle, first-order pattern covariance taken as true; a check of a derivation, not a test.*
  *Set-up.* S193's model as a full 746-cell covariance `K` (BS blocks, `ν = 0.4375`, `τ² = 0.00567`, `m = 0.641`), `K' = K + E` with `E` shared (`m²(11ᵀ ⊗ Γ)`) or shared + Hadamard parts, `Γ^add` and `Γ^CL`; for each of the 83 companies the target is its level, `d*` = BLUP under `K`, `d'*` under `K'` (one Cholesky of `K'`).
  *Results.* `K'` is positive definite in all four cases. Price / MSE_{K'}(d*) min / median / max: `Γ^add` 6.2 ×10⁻⁵ / 1.0 ×10⁻⁴ / 2.2 ×10⁻³; `Γ^CL` 1.0 ×10⁻³ / 1.5 ×10⁻³ / 3.3 ×10⁻². Price / `d*ᵀEd*`: 0.04–0.07 (`Γ^add`, under S193's bound 0.247), 0.16–0.64 (`Γ^CL`, where the bound does not apply). Own-year proportions, total variation: max 6.9 ×10⁻³ / 2.0 ×10⁻²; largest single-year relative change 3.7 % / 37 % (youngest year, largest companies), always within the exact bound `spread(Ga')W_k/(νs'_k)` and the first-order bound `m²v_1(1/τ² + W_k/ν)`. Smallest companies: price / MSE 7.0 ×10⁻⁵ / 1.0 ×10⁻³, a floor. Hadamard parts: no visible change. The identity `hᵀEd*`, the `T`-dimensional formula and the shape `d'*_kt = (w_ktp_t/ν)(κ'_k − (Ga')_t)` agree with the solves to 10⁻¹⁰.
  *Reading.* The volume rule survives: the pattern tilts all companies' years by one period factor, which matters only for the youngest year of the largest companies under the chain-ladder mean; the price is a collective-mean effect, so it does not vanish for small companies.
  *General:* partly: the price formulas and the tilted shape are proved for every world with a shared first-order pattern term (Finding 91 (vii)); the sizes are for one triangle and cutoff. In Lean: `PooledPattern.blup_pooledPattern`.
- S195. *[exact identities checked numerically; numerical on the CAS triangle at fitted moments; exploration, evidence for Finding 124]* **The shared-term price at its other instances** (2026-12-21; `notes/shared-term-price.md`; Finding 91 (vii), S194, S181).
  *Set-up.* Part A: 400 random worlds (`n = 12` cells, 3 columns, `G` symmetric with no sign condition, kept when `K' = K + AGAᵀ ≻ 0`: 329), exact prices by direct BLUP solves against (A1) the any-design form `max_α 2αᵀGa* − αᵀ(G + (AᵀPA)⁻¹)α`, (A2) the design-in-range form with a target loading `g` (`a* → a* − g`), and both. Part B: S194's 83 companies, 746 cells, fitted `ν`, `τ²`, `m`, target the company level, design 1; a common accident-year term `G = cI` and a calendar-year inflation shock `G = cLLᵀ` (`L_{s,k} = m ×` the share of accident year `s`'s paid-to-date paid in calendar year `k`), both ignored by `K`; prices from the `T`-dimensional formula, checked by dense solves for three companies. `c` from cross-company residual products about each company's volume-weighted mean (unbiased under a common accident-year term for any law). Part C: a 4 × 3 crossed table (`α² = 1`, `β² = 0.5`, `γ² = 0.2`, noise `1/w`), working model without the column term, row and cell targets, balanced and unbalanced volumes.
  *Results.* Part A: max relative gaps 8 ×10⁻¹², 2 ×10⁻¹¹, 3 ×10⁻¹² (`G + (AᵀPA)⁻¹` positive definite in every world kept). Part B: `ĉ = 6.6 ×10⁻³` (sd 0.082; top 20 companies 7.9 ×10⁻³, the rest 6.1 ×10⁻³; unit weights 7.0 ×10⁻³); volume-weighted mean residual by accident year +0.08 / +0.08 / +0.12 / +0.08 (1988–91), −0.09 / −0.10 / −0.11 (1993–95). Accident-year term, price / MSE median (max) at sd 0.01 / 0.02 / 0.05 / 0.10 / 0.082: 0.004 % (0.3 %) / 0.04 % (2.7 %) / 0.5 % (14 %) / 1.8 % (22 %) / 1.3 % (20 %); its own cost `a*ᵀGa*` at `ĉ` 17 % (median) to 81 % of the MSE. Calendar shock: 0.001 % (0.02 %) / 0.01 % (0.3 %) / 0.2 % (3.4 %) / 1.0 % (11 %) at sd 0.01 / 0.02 / 0.05 / 0.10. Dense-solve gaps 10⁻¹³. Part C: balanced, row targets price 0 (exactly), cell targets 23.5 %; unbalanced, row targets up to 7.0 %, cell targets 12–37 %; formula gaps ≤ 10⁻¹⁴.
  *Reading.* The common accident-year effect is the largest omitted shared term found so far on this triangle: about as large as the company level variance, and costly for the largest companies, whose predictors lean on a few accident years. A mean per accident year (the range case) removes its price for any covariance of the effect. The iid form understates the structure (the cycle is autocorrelated), and `ν`, `τ²` were fitted without it.
  *General:* partly: the identities are proved for every world (A1 and A2 since 2026-12-21, Finding 124); the sizes are for one triangle, with assumed shock sizes for the calendar part.

  *Corrected 2026-12-23:* Parts A and C drew their random inputs from a generator that overflowed and cycled after 10,466 numbers (S163's entry). With the engine's generator (`shared-term-price.rng2.out.txt`): 337 worlds, gaps at most 9 ×10⁻¹², so the identities stand; the unbalanced table's largest row price is 6.0 % (7.0 % in the first table): "up to 7 %" is one random table, not a bound. Part B has no random numbers and is unchanged.
- S196. *[numerical at fitted second moments on one triangle; bootstrap under normal draws; exploration, evidence for Finding 124]* **The common accident-year effect with the model refitted** (2026-12-21; `notes/shared-term-price.md` §5; S195).
  *Set-up.* S195's 83 companies, 746 cells, chain-ladder ultimates with volume `w p`. `X_ks = m + θ_k + a_s + ε_ks`, `Var θ = τ²`, `Var ε = δ + ν/w`, `Cov a = c R(φ)` (`R` AR(1); `φ = 0` iid). Two fits, neither with a hand-set value: **moments** (any law: `c, φ` from cross-company residual products, then `ν`, then `τ²`, each corrected for the term; `c = 0` returns `fitBS` exactly), and **Gaussian REML** as a quasi-likelihood, with and without `δ`. Prices by the `T`-dimensional formula, checked by dense solves (5 ×10⁻¹⁴).
  *Fits.* Moments iid / AR(1): `c` = 8.2 / 35 ×10⁻³, `φ` = 0.88, `ν` = 0.26 / 0.19 (0.44 without the term). REML: `c` = 8.8 / 26 ×10⁻³, `φ` = 0.95, `ν` = 0.23. With `δ`: `c` = 7.7 / 71 ×10⁻³, `φ` = 0.98, `ν` = 0.048, `δ` = 1.3 ×10⁻² (2.3 ×10⁻² without the term, so about 40 % of the size-independent company-year variance is common to all companies: the link to Finding 123 left open in S195). Restricted −2 log-likelihood: `δ` alone 531, the iid term 385 without `δ` and 139 with it, AR(1) a further 12–13.
  *Price of ignoring the term* (share of the MSE of the rule that ignores it, target `m + θ_k`; median / max / largest company): moments iid 2.3 / 23.5 / 9.9 %; REML iid 2.7 / 24.0 / 10.2 %; moments AR 10.2 / 18.4 / 12.3 %; REML AR 5.8 / 9.6 / 7.0 %; REML + `δ` iid 0.9 / 10.8 / 0.03 %; REML + `δ` AR 1.8 / 2.8 / 1.6 %. With `ν`, `τ²` as fitted without the term (what is actually done) the medians are 8.1, 11.8, 11.1, 7.0, 2.5, 1.8 %. S195's 1.3 / 20 % used the unrefitted `ν`, `τ²` in both rules.
  *A mean per accident year* (weights 1/10 on the years). No term present: extra MSE median 0.07–0.12 %, max 8 % without `δ`, 0.7 % with it. Window level `θ_k + mean of the ten a_s`: within 0.01 % (median) and 0.32 % (max) of the best rule that knows the term, in all six fits. Long-run level `m + θ_k`: the same for iid; under AR(1) 1.5 / 4.1 / 6.9 % worse (median; δ-REML / REML / moments), because equal year weights are not the best year weights for an autocorrelated effect.
  *How well ten years determine it* (parametric bootstrap of the moment fit, B = 300, normal): truth iid `c` = 8.8 ×10⁻³: `ĉ` 3.3–16.9 ×10⁻³ (5–95 %), `φ̂` −0.79 to 0.78. Truth REML AR(1) (`c` = 26 ×10⁻³, `φ` = 0.95): `φ̂` −0.07 to 1.00, AR `ĉ` from 0.8 ×10⁻³ to 3.6 (as `φ → 1` the variance is confounded with the common level), iid `ĉ` median 3.2 ×10⁻³. The fitted `φ` = 0.88 is above the iid world's 95 % point, so the cycle shows; its size does not.
  **Reading.** The effect is real and every fit puts the iid variance at 7.7–8.8 ×10⁻³, but the price depends on two modelling choices more than on the estimate: the noise model (`δ`) and whether the effect is autocorrelated. Under AR(1) the term is 89–97 % of the `m + θ_k` error (median): that is mostly the model's extrapolation of the cycle, not something ten years measure. The mean per accident year needs neither choice. Not done: the next year's level (target loads `a_11`), size-dependent noise `ν/w^κ` (S184), other lines.
  *General:* open: the refit, the sizes and the cost of a mean per accident year are for one triangle; the price formula they use is Finding 124's.

- S197. *[numerical, simulated card world, exact oracle; exploration / decide]* **Which features are worth fitting together on a card portfolio?** (2026-12-21; proposal sec. "Combining extensions"; `runs/combine-features.js`, output `runs/combine-features.out.txt`).
  *World.* `J` cards, `Y` years of months, lognormal volumes (sd 1 on the log scale, median 20 claims a month). Card levels: frequency `A`, claim scale `B`, independent gamma, mean 1, CV 0.25. Claims Poisson, sizes Lomax(2.5) with scale `∝ B e^{γs/12}`; layers cut at 2 and 8 mean claims; reporting delay 0–11 months, independent of size; no shocks, no IBNER. Target: each card's expected claims per unit volume over the next 12 months. Grid: `J` = 5/20/80, `Y` = 2/3/5, scenarios `γ` = 0, 1, 2, 5 (base), 10 % a year, 2 claims a month, `B` CV 0.05 and 0.5; 200 draws each. The `app/` worlds do not have all the features; only `engine.js`'s generator and solver are reused.
  *Fits* (no true value, no hand-set number): `trend` none / one slope (Poisson quasi-likelihood with card effects) / one per layer; `fs` BS on counts times BS on amount per claim; `layers` total / one BS per layer / matrix blend (Finding 52); `dev` all months with volume `w p̂` (chain ladder on the pooled count run-off) or only months aged ≥ 11. Loss: % above the oracle's exact MSE (best linear predictor from all cells with true moments and known collective).
  *Exact ceilings* (known moments, no simulation; base, `J` = 20, `Y` = 3; % above the oracle): total, developed months 136; total, all months 85; counts and total 75; layer amounts 6.9; counts and layer amounts 0.1; developed months only, all cells, 29. Simulated oracle / exact: 0.88–1.12.
  *Fitted, median loss by J = 5 / 20 / 80* (%): total on developed months 244 / 227 / 220; + young months 151 / 137 / 136; + layers (matrix) 215 / 179 / 155; + fs 249 / 241 / 216; + trend 723 / 239 / 145; all four, matrix layers 196 / 46 / 13; all but the trend 112 / 109 / 79; layers split and young months, nothing else 143 / 120 / 112.
  *Single features* (share of pairs, other features fixed, where adding it pays beyond 2 SE / costs beyond 2 SE, `J` = 5; 20; 80): young months 80/0, 82/0, 97/0 %; layers split over total 70/4, 82/4, 91/6 %; matrix over split 32/6, 71/2, 92/1 % (Finding 63's break-even); fs 26/1, 52/0, 76/0 % (median gain 8–9 points); trend 24/67, 51/39, 66/24 %. Gains are not additive: at `J` = 80 the median goes 220 → 145 (trend alone), → 79 (all but the trend), → 13 (all four); `fs` is worth 4 points on the total and a large share of what is left in the full fit.
  *The trend rule.* With `γ/sd(γ̂)` in [0, 0.5) the trend paid in 0 of 228 pairs, [0.5, 1) 12 of 120, [1, 2) 95 of 168, [2, 4) 156 of 156, above 4 192 of 192. This is the classical mean-square criterion for dropping a regressor (include it iff `γ² > Var γ̂`; Toro-Vizcarrondo & Wallace 1968), here for a nonlinear fit inside a blend, so approximate, and it is a statement about the world, not a data rule: `γ̂²/se²` is a pre-test.
  *Per-layer trends.* Claims inflation with fixed bounds gives each layer its own trend, but a slope per layer, fitted alone, was worse than one common (misspecified) slope in every setting's median and diverged where the top layer is sparse (losses above 10⁶ %). Not tried: shrinking the layer slopes to the common one.
  **Reading.** A feature that only reads more of the data (young months, layers, counts) has a ceiling ≥ 0 exactly, so only its estimation price can make it lose, and here it rarely does. The trend is a term of the mean: ignoring it is a bias, and it pays about when `γ` exceeds `sd(γ̂)`, which needs cards or years. *General:* partly: the ceilings' sign is the best linear predictor's (handbook res:blup) and the trend criterion is classical for an unbiased slope; the fitted rankings are for these worlds. Young months are favoured by the design (delay independent of size, stable pattern, no IBNER, and the simpler rule drops all months aged below 11). Settled 2026-12-23 for known moments: the trend pays iff `γ² > Var γ̂` (Finding 146, Lean).

- S198. *[numerical, simulated card worlds; exploration / decide]* **Does nested model selection work at the size of a card portfolio?** (2026-12-21; proposal sec. "Comparing models on data"; `notes/model-comparison.md` §4; `runs/nested-selection.js`, output `runs/nested-selection.out.txt`).
  *Design.* S197's world and five of its fits: `00t0` totals on developed months (simplest), `00t1` + young months, `10t1` + trend, `01m1` all but the trend, `11m1` all features (full). Cards 5/20/80, years 5/8/12, 400 draws. Origins every 3 months from month 24; a 12-month window is usable once ended and developed (origin + 23 months ≤ now). The chosen fit has the least mean score over usable origins; the *nested* score repeats that choice at every origin. Eight worlds: S197's base (trend 5 % a year); + a common frequency shock per calendar year (CV 0.10); + a frequency break (× 0.75) 24 or 48 months before the end; and four simulated from the models fitted to one base data set per size (card levels in frequency only; + trend; frequency × severity; both), with estimated parameters and reporting pattern and the claim sizes resampled. *Level error*: volume-weighted squared error against the true expected cost.
  *Strategies* (next year's level error, % above the best single fit of that world and size; median / worst over the 72 cells): always the simplest 438 / 27547; always the full fit 0 / 419; average of the five 120 / 9271; the chosen fit 28 / 1380. The chosen fit's median is 70 / 21 / 8 % at J = 5 / 20 / 80. In the four worlds with trend and card severity (base, shock, trend, full) the full fit is the best one and choosing costs a median 13–62 %; in the four others (two breaks, frequency only, no trend) choosing beats the full fit in the median (break 24: 197 against 233; break 48: 8 against 53; 18 against 75; 9 against 27). Cell by cell it is 33 wins each: a property of this half-and-half list. The average is only as good as its list: with a large trend, three trendless members ruin it.
  *Optimism of the winner's own score* (the part due to choosing, measured against a fixed fit's score on the same noise): median over worlds −24 / −9 / −5 % of the level error at J = 5 (5 / 8 / 12 years), −20 / −5 / −3 at J = 20, −6 / −1 / −0 at J = 80; worst −86 % (J = 5, 5 years). A raw score is mostly noise (1–24 times the level error), so in score units this is small.
  *Nested score.* Its optimism from choosing is 0 within Monte Carlo error in all 48 cells where it exists. It needs at least 70 months (24 before the first origin, then two windows with their development), so **none at 5 years**. It is not the error of today's fit: it averages choices made with shorter histories, and in the median over worlds it lies 64–149 % (J = 5, 20) and 33–68 % (J = 80) above the deployed fit's true error on the next year. Its rms distance to that truth is larger than the winner's own score's in 41 of 48 cells. In the shock world even a fixed fit's score is too good (−7 to −17 %): a yearly shock is shared between the training months and the window scored.
  *Cost of choosing against the bound* (note §2; the pathwise inequality, here with the second moment of the score differences averaged over origins). On the scored periods it held in all 72 cells and used at most 8 % of the bound; the bound is 19–588 % of the best fit's level error, so it says nothing. It is driven by the fits far from the best, which are never chosen. It says nothing about the next year, where the cost reached 1380 %.
  *Where choosing fails.* A change newer than the newest developed window is invisible (break at 24 months: at J = 80 and 12 years the full fit is chosen in 99 % of draws and is 235 % worse than the best). An old change in a long history is outvoted by the origins before it (break at 48 months, 12 years: the trendless fit is chosen in 69–78 %, 5–14 times the best error).
  *Limits.* One world family (S197's: stable reporting pattern, delay independent of size, no IBNER), one data set per size behind the fitted worlds, resampled claim sizes capped at the observed maximum, one break size and shock size, origins weighted equally, no model confidence set or test. *General:* partly: the nested score's unbiasedness is the held-out identity (`CrossFit.integral_heldOutScore`), given noise independent of the fits; everything else is for these worlds.
- S199. *[numerical, S197's simulated card world, exact oracle; exploration]* **Layer trend slopes shrunk toward the common slope** (2026-12-21; S197; `runs/combine-features.js … 200 --layer-trend`, output `runs/combine-layer-trend.out.txt`; literature §10cm).
  *Estimator.* One scoring step per layer from the common slope `γ_c` (card effects, Poisson quasi-likelihood), so a sparse layer cannot diverge; contrasts `d_l = γ̂_l − γ_c` with their sandwich covariance `V` over card-months; `τ² = max(0, (|d|² − tr V)/K)`; `d* = τ²(τ²I + V)⁻¹d`. Empirical Bayes for near-parallel slopes (Morris 1983; Robert & Saleh 1991), no hand-set number, no new derivation. Compared with no trend, one common slope, S197's per-layer slopes and the unshrunk one-step slopes; same 72 worlds and draws.
  *The card total* (all layer settings; young months): median loss by `J` = 5 / 20 / 80: common 199 / 62 / 29 %, shrunk 209 / 64 / 31, one-step 350 / 77 / 34, per layer 418 / 79 / 36. Worst: shrunk 440 %, common 430 %, per layer 7 ×10¹² %. Against per layer and one-step, shrunk is never worse beyond 2 SE; against common it is better in 0–1 % of pairs and worse in 41–69 %.
  *Why common wins there.* The top layer is unlimited, so the card total's mean is exactly log-linear with the common rate. A layer's own rate depends on the card's claim scale `B`, which one rate per layer cannot follow. S197's wording "one common (misspecified) slope" was wrong for the total; it is misspecified only for a single layer.
  *One layer as the target* (new: exact oracle per layer; fs, matrix blend, young months; median loss over the worlds with `γ > 0`, %; none / common / shrunk / per layer):
  `J` = 5: bottom 93 / 415 / 250 / 101; middle 146 / 151 / 172 / 232; top 558 / 579 / 794 / 8265.
  `J` = 20: bottom 72 / 119 / 69 / 23; middle 137 / 59 / 61 / 53; top 329 / 239 / 289 / 1046.
  `J` = 80: bottom 70 / 47 / 21 / 8; middle 118 / 29 / 24 / 16; top 190 / 107 / 100 / 237.
  So for a layer premium the common slope is biased (true rates about 3, 7 and 11 % a year at `γ` = 5 %), per-layer slopes pay where the layer has claims (bottom, and middle from 20 cards), and on the sparse top layer the shrunk or common slope is far safer.
  **Reading.** Shrinking is a safety device here, not a gain over the better of its two ends. Likely cause (not tested): one `τ²` with very unequal `V` lets the noisy top layer drive `τ²` to 0 and pull the well-measured bottom layer to the common slope; a weighted moment estimator (Paule & Mandel) or one variance per layer is untried. *General:* partly: exact log-linearity of an uncapped total under claims inflation holds in every such world; the rankings are for these worlds (γ on sizes only, fixed cuts, no policy limit: a limit would make the total's trend depend on the card too).

- S200. *[exact evaluations and simulation, evidence for article 2]* **The price of fitting, recomputed for article 2 §6** (2026-12-22; S165, S180; Findings 37–40, 45, 49, 94, 108–110, 115, 126, 127; `paper/journal/a2/article.tex`).
  `runs/article2-price.py` (`python3 studies/runs/article2-price.py`, numpy, about 30 s), output `article2-price.out.txt`.
  **Question.** Does every closed form and number of article 2 §6 hold, and how far is the first order from the exact price?
  **Result.** (1) Balanced BS: estimation and cross term equal the general formula in five worlds. (2) Normal data: the untruncated price is `(J−1)/(J−3)` times the first order; truncated (quadrature = simulation in nine rows) it is 51 % against a first order of 161 % at `J = 6`, `z = 0.2`, and 11.9 against 10.1 % at `z = 0.8`. (3) Any volumes: closed cross term matches to 1e−13 in 4000 worlds; level part never positive, noise part positive in 1020 of them; realistic case +6.7 % first order, +4.7 ± 0.3 % simulated. (4) Normal data, rule on cohort means: cross term +0.3 / +1.2 / +2.7 % with crossing volumes (Finding 126), zero when proportional. (5) Common shock, damped pooled fit: exact zero for an exponential shock with normal rest (at most 0.06 %, within 2 SE); heavy tails −9.5 to −10.3 % simulated against −13.8 to −14.9 % first order at `J = 10`. (6) Three-point law: estimating helps by 2.8e−4. (7) Classical fit at its expectation: two-cohort ratio formula to 6e−12; three cohorts up to 1.635 against 1.5625.
  **Reading.** The first order is a formula about the unrepaired fit near the truth, not the price of the fit in use: with few cohorts it can be three times too high for the truncated fit, and it is always too low for the untruncated one.
  *General:* (1), (3) closed forms, (5a), (7) hold in every such world by hand proofs in the article; the sizes are for the worlds visited.
  **Added 2026-12-22 (article 2 §7):** `runs/article2-reading.py` (output `article2-reading.out.txt`) derives §7's numbers from S180 and (2): the typical-error increases of the repaired fit, and the truncated price against the gain over the portfolio average (the average wins at `J = 6, 10`, `z = 0.2`).
  **Added 2026-12-22 (statement check):** `runs/article2-check.py` (output `article2-check.out.txt`), separate code: the determinant identity of Theorem 3.4, what two periods identify under a common shock, the truncated price against the gain, the classical fit's shortfall over the length of the history.

- S201. *[closed form, quadrature and simulation; evidence for article 2]* **When does the fitted rate beat the portfolio average?** (2026-12-22; Findings 127, 128; S200; `paper/journal/a2/article.tex` §7).
  `runs/article2-worth.py` (`python3 studies/runs/article2-worth.py`, numpy, about 80 s on 4 cores), output `article2-worth.out.txt`.
  **Question.** Is the threshold of `SERIES.md` ("Article 2: what lifts it over the gate", item 2) right, and what survives correlated cohorts and unequal volumes?
  **Result.** (1) Untruncated: `τ²/v' > √(2c/(J−3))`, `c = 1 + (J−1)/n`. Truncated (quadrature, one crossing in `z` in the six cases scanned): lower. (2) Balanced, from raw data at the threshold with a common part fitted, 400 000 data sets: average and untruncated fit have equal error within 2 SE, under (M2) `ρ = 0.6` and a common shock. (3) 48 worlds, T = 5, one σ, equal histories, one volume table per (J, R): crossing of the truncated fit in units of `D` = mean noise variance − mean noise covariance. Common part fitted: at most 0.69 of the untruncated threshold and 1.03 of the truncated one. Classical fit: up to 1.46 of the untruncated one (J = 30, `ρ = 0.6`, volumes 1:10 normal and gamma, 1:100 normal).
  **Reading.** Correlation enters only through the noise cohorts do not share, if the fit removes the rest. Crossings near zero with unequal volumes and `ρ > 0` come from a better portfolio mean, not from credibility.
  *General:* (1), (2) for every balanced normal world with equal correlation or equal loadings (hand proof). (3) is for the worlds visited; unequal σ, unequal histories, heavier tails than gamma and a decision by `ẑ` were not tried.
  **Added 2026-12-22 (Deep Review of article 2; part 4 of the script):** the same fit against its *own* average (GLS with the fitted table, `τ̂² = 0`), which removes the gain from a better portfolio mean: at most 0.71 of the untruncated and 1.02 of the truncated balanced threshold in the 48 worlds. So the rule stays safe there for credibility alone. Against the volume average the fit won at the smallest `τ²` in 14 worlds (all (M2), `ρ` 0.3 or 0.6); its own average had down to 0.16 of the volume average's error.

- S202. *[exploration; heuristic derivation and simulation]* **One threshold for "is fitting worth it?" in any portfolio?** (2026-12-22; extends S201, Finding 128; plan in `paper/journal/SERIES.md`, "Article 2: a more ambitious lead".)
  `runs/worth-any-k.py normal|skewed` (numpy, about a minute each), output `worth-any-k.out.txt`.
  **Question.** Theorem 7.2 of article 2 needs equal volumes and normal data. Is there a version for every noise covariance and claims law?
  **Idea (not proved).** Near `τ² = 0` the best predictor is linear in `τ²`, so for every cohort price/gain `≈ E(τ̂²₊ − τ²)²/τ⁴`: volumes and correlation enter only through the standard error of `τ̂²`. If `τ̂²` is asymptotically normal and one cohort's share in it vanishes, the limit is `R(h) = E(max(h + Z, 0) − h)²/h²`, `h = τ²/sd(τ̂²)`; `R = 1` at `h = 0.840`. Untruncated: `1/h²`, threshold `h = 1`, which is Theorem 7.2 with `J − 1` for `J − 3`.
  **Result.** Equal volumes, volumes up to 1:30, and a common shock plus five regional shocks; normal and gamma (skewness 2.8) laws; `J = 30, 100, 300`; `h` from 0.6 to 1.9. Averaged over cohorts, price/gain was below `R(h)` in all 54 rows and rose towards it with `J` (normal, `h = 0.6`: about 1.0, 1.3, 1.45 against 1.74). Convergence is slow; the limit errs on the safe side here. Single cohorts scatter around it, the noisiest highest, up to 1.3 times the limit; with `J = 300` these are noisy.
  **Watch out.** `sd(τ̂²)` must be the real one: with the skewed law, putting the normal-theory value in `h` gave price/gain up to 4.0 at an apparent `h = 0.84` (a first run, not kept).
  *General:* open: nothing proved yet. Not tried: estimated noise covariance, `J < 30` with the actual `sd`, `τ²` replaced by its estimate (what the actuary has).
- S203. *[closed forms and simulation, evidence for Finding 129]* **The threshold of S202: proof checks, a counterexample, the rule with an estimated `h`** (2026-12-22; S202, Finding 128; proofs in `notes/worth-any-k.md`).
  `runs/worth-limit.py limit|uniform|driver|rule` (numpy, each about a minute or less), output `worth-limit.out.txt`.
  **uniform** (normal, volumes 1:30, with and without an unequal common shock and five regions; 12 cohorts from the most to the least precise): at `h = 0.84` (limit 1.00) the cohorts' ratios ran 0.47–1.03 at `J = 100`, 0.69–1.07 at 400, 0.81–1.07 at 1600; mean 0.76–0.81, 0.90–0.93, 0.96–0.98. So S202's scatter between cohorts shrinks with `κ`; convergence is slow.
  **driver** (skewed errors in half the cohorts, one cohort driving a shared term): correlation 0.42 between `τ̂²` and that cohort's correction, limit 1.28; simulated 0.68, 0.94, 1.10 at `J = 2500, 20 000, 100 000` (normal errors 0.74, 0.92, 0.95). A first version, driver loading all others equally, showed nothing: estimating the mean removes it.
  **limit** (closed form): switching at `h`-estimate 0.84 / 1.645 / 2.48 beats always fitting only for `h < 0.28 / 0.51 / 0.70`; largest price 1.14 / 1.95 / 3.59 against 1.00.
  **rule** (independent, volumes 1:10, `J = 30, 100, 300`): always fitting cost at most 0.46 `sd²` units more than the average; for `h ≥ 0.5` switching at 0.84 was never better than always fitting. Skewed claims: the robust standard error is too small (median 0.3–0.6 of the sd at `J = 30`, 0.8 at 300).
  *Watch out:* skewed, `J = 30`, `h ≥ 1` means `τ²` as large as the noise, far from the limit; those rows only say the fit wins.
  **Corrected 2026-12-26** (audit, `notes/audit-articles-2-3.md`): with gamma levels `h` is bounded (0.99 in the portfolio drawn for `J = 30`, 1.72 for 100, 2.99 for 300). The rows skewed `J = 30`, `h = 1` and `2` and `J = 100`, `h = 2` did not run at the stated `h` (the solver for `τ²` ran away) and are no evidence. In **driver**, 0.42 and 1.28 are values at `J = 100 000`; the limits are 0.43 and 1.30.
  *General:* partly: the limit and the cut-offs are Finding 129 (by hand); the finite-`J` ratios are the worlds visited.

- S204. *[simulation; published data]* **Test for heterogeneity first, or always fit? A published example** (2026-12-22; Finding 129, `studies/literature.md` §10co).
  `runs/hospitals.py <csv>` (numpy, about 5 s), output `hospitals.out.txt`. The table is not in the repo; the script says which columns to type in.
  **Question.** Datta, Hall and Mandal (2011) report a 325 % higher error with hospital effects than without. What is it if both rules are judged in the same world?
  **Result.** Their two error columns are reproduced (median increase 327 % from the rounded table), but one assumes `τ² = 0` and the other `τ² = 0.0177`. Mean squared error over the hospitals, normal data, 200 000 data sets per `τ²`: no effects / always fit / test at 20 % is 0.0105 / 0.0128 / 0.0124 at `τ² = 0`, 0.0256 / 0.0246 / 0.0250 at 0.0177, 0.0615 / 0.0390 / 0.0393 at 0.06.
  **Reading.** Dropping the effects gains little if there are none and costs much if there are. A mild test is nearly the same as always fitting.
  *General:* partly: one design (23 units, four regression parameters), `τ²` on a grid; the general statement is Finding 129 (d).

- S205. *[check of hand proofs]* **Are the proofs of Finding 129 right?** (2026-12-22; `notes/worth-any-k.md`, "Independent check".)
  `runs/worth-proof-check.py` (numpy, about 15 s), output `worth-proof-check.out.txt`, code written without that of S203.
  **Result.** 400 random worlds (3 to 24 cohorts, random noise covariance): the four identities hold to 1e−14, the four inequalities hold (largest ratio 0.9999). Threshold 0.8399; each of five cut-offs is better than always fitting on one interval `h < h_c` only; the table is reproduced.
  *General:* checks the algebra, not the limit argument, which was re-derived by hand.
  **Added 2026-12-22 (Deep Review of article 2):** an estimated scale: the scaled step `ĝ(t) = g(t/α)/α`, the bound `|ŝ/s − 1| ≤ |α − 1| + |τ̂²₊ − τ²|‖P‖` for `Q = P²/tr P²` and `Q = P/tr P`, and the bound `2(J − 1)κ/n` for the scale part of `(s‖P‖)²`, in 400 random worlds.

- S206. *[numerical integration]* **Test for heterogeneity first, or always fit, with few cohorts?** (2026-12-22; Findings 128, 129; article 2, Table 4.)
  `runs/test-first.py` (numpy, seconds), output `test-first.out.txt`. Balanced Bühlmann–Straub, independent cohorts, normal data, `T = 5`, `τ̂²` truncated at 0; "test first" uses the average unless the F test rejects.
  **Result.** The 5 % test is better than always fitting only for `z < 0.22, 0.19, 0.12, 0.07` (`J = 6, 10, 30, 100`); above that its error is up to 27, 22, 14, 8 % larger, near `z = 0` up to 23 % smaller. The 20 % test: better below `0.13, 0.11, 0.07, 0.04`, never more than 6 % worse.
  **Check.** The borders against the average (0.30, 0.25, 0.18, 0.11) and the price at `J = 6`, `z = 0.2` (0.41) are those of S201 and S200.
  *General:* partly: exact for these `J`, `T`; the general statement for many cohorts is Finding 129 (d).
- S207. *[closed forms and simulation, evidence for Finding 131]* **Is the fitted rate worth it when the whole noise table is estimated?** (2026-12-22; `notes/worth-estimated-table.md`.)
  `runs/worth-table.py moments|fixed|limit|typical0|typical3|factor` (numpy, a minute at most each), output `worth-table.out.txt`. Normal data, `nΣ̂ ~ Wishart(n, Σ)`, `n = T − 1`.
  **Result.** The exact slope, bias and price of the table average hold for three random `Σ`; the many-cohorts formula agrees with simulation at `J = 400` in nine worlds. The border in `z` with infinitely many cohorts: 0 from 3.4 periods per cohort, 0.18 at 2, 1/3 at 1, 0.43 at 0.5.
  Typical worlds (108): whole table beats the volume average at `z ≤ 0.3` only at `T = 60`; halfway to the diagonal beats the whole table in 103.
  **Caution.** Near `T = J + 1` the errors have no finite mean, so those numbers (10 to 150) are only "very large". The small-differences limit is slow: at `J = 50, 200` the fit does better than it says.
  *General:* moments for every `Σ`; the border for equal independent cohorts; the typical worlds are rankings in the worlds visited.
- S208. *[closed forms and simulation, evidence for Finding 132]* **A damped estimated noise table: when does the fitted rate beat the average, and which damping is best?** (2026-12-22; `notes/worth-damped-table.md`.)
  `runs/worth-damped.py check|loo|border|best|rules0|rules3|rulesf|ruless|summary` (numpy, under half a minute each), output `worth-damped.out.txt`. Setting of S207; the rate is the volume average plus `τ̂²P̂y`.
  **Result.** The identity and the "twice the variance" condition hold in 4000 random worlds. Border in `z` by `θ` and `J/n`: 0 for `θ ≤ 1/2`, at most `1 − 1/(2θ)`. Best `θ` at `J = 30`, `T = 20`, average squared correlation 0.09: 0.22 (equal), 0.29 (mixed signs), 0.53 (blocks), 0.92 (no structure).
  Fitted portfolios (144): MSE above the best fixed `θ`, by noise world (independent, equal, factor, mixed signs): app's rule 0.0, 2.3, 1.5, 6.0 %; leave-one-period-out 0.3, 0.7, 0.7, 0.7 %; halfway 4.3, 1.9, 1.5, 1.4 %.
  **Caution.** 80 to 400 portfolios per case; the best fixed `θ` is picked on the same portfolios. The rate is the BLUP form, not the app's blend; its cells are normal with proportional volumes.
  *General:* partly: the identity, the condition and the bound for every world; the best `θ` from a large-portfolio formula; the comparison of rules is a ranking in the worlds visited.
- S209. *[exploration; numerical evaluation of closed forms, limit problem only]* **Does a smoother fit of `τ²` than truncation do better?** (2026-12-22; follows Finding 129 and the reading of Katz 1961, `literature.md` §10co.)
  `runs/katz-rule.py` (seconds), output `katz-rule.out.txt`. `h` is `τ²` in standard errors of `τ̂²`; Katz's rule puts `ĥ + φ(ĥ)/Φ(ĥ)` in place of `h`.
  **Result.** Katz's rule is cheaper than the truncated fit for `h > 0.64`, by up to 0.27 units (at `h = 1.6`), and dearer below: 1 against 0.5 at `h = 0`. It beats the portfolio average for `h > 0.78` (truncated: 0.84). Both have the largest price 1, which no rule based on `ĥ` can lower (Katz).
  **Caution.** Many cohorts, normal data, known standard error of `τ̂²`; no portfolio simulated. Unlike truncation it needs that standard error, the weak point of testing first (S203).
  *General:* the minimax statement for every rule in the limit problem; the comparison of the two rules is numerical.
- S210. *[numerical check of short proofs; random matrices, no simulated claims]* **Is the rate ever worse than the tariff, the average or own experience when `k` is off by at most a factor two?** (2026-12-22; `notes/goal-safety.md`, literature §10cs.)
  `runs/safe-factor-two.py` (seconds), output `safe-factor-two.out.txt`. The rule is the BLUP on levels `L` and noise `rV`, `1/2 ≤ r ≤ 2`, `L` and `V` any covariance matrices (2 to 5 cohorts).
  **Result.** Never worse, in matrix order (every cohort and every total), than a known tariff, nor than own experience; the latter also when the average is estimated. Outside the factor two there are portfolios where it loses: to the tariff when `k` is too small, to own experience when too large. Against the *fitted* average (one shared `τ²`) the sum over cohorts never loses but one cohort can: `τ² = 1`, `v = (18.7, 6.9, 0.16)`, `r = 0.5`, two of three cohorts lose.
  **Caution.** `L` and `V` right up to one factor each, and that factor not fitted from the same data.
  *General:* proved: `Core.forall_predMse_tariff_le_iff`, `Core.predMse_blup_le_own_of_le` and the rest of Finding 133 are in Lean.
- S211. *[numerical check of proofs and counterexamples; random matrices and closed forms, no simulated claims]* **Which part of Finding 133 does each model get?** (2026-12-22; `notes/goal-safety.md`, S2; Finding 134.)
  `runs/safe-models.py` (seconds), output `safe-models.out.txt`. 6000 random cases per row, 2 to 9 cells.
  **Result.** Never worse, every cohort and total: than the volume-weighted average with `k` within two; than the tariff with noise of any shape at least half the right one; than own experience with levels of any shape at least half the right ones (groups, random walk). In a balanced crossed table each variance may be off by two on its own, against the tariff and the average. Can lose: the wrong pattern for the benchmark, a random walk with the drift overstated tenfold against the volume-weighted mean, an ignored common shock, split layers, BF with `σ²/τ²` halved.
  **Caution.** Working moments not fitted from the same data. The groups row against the tariff loses rarely and little for a cohort with data; more for one without.
  *General:* the never-worse rows are proved in Lean, except the balanced crossed table (by hand, in the note).
- S212. *[simulated claims, normal and skewed, 200 000 portfolios per world; one exact enumeration]* **Is a rate safe when `ẑⱼ` is fitted on the same portfolio without cohort `j`?** (2026-12-22; `notes/goal-safety.md`, S3; Finding 135.)
  `runs/safe-fitted.py` (seconds), output `safe-fitted.out.txt`. 20 cohorts, volumes over a factor 7, known `vⱼ`, truncated `τ̂²` from the other cohorts' distances from the tariff.
  **Result.** The formulas hold within two standard errors. All 20 cohorts lose to the tariff at `τ² = 0.05`; at `0.3` none (normal), 16 (skewed). None loses to own experience. Against the average of the others the rule does better than the tariff formula, as proved. One shock of variance 0.5 shared by all (normal): true excess 0.71 `τ²`, formula 0.35; with `τ̂²` from differences between the others 0.06, formula 0.06. The two-cohort counterexample: `+1/6` against `−1/18`.
  **Caution.** The counts of losing cohorts are for these worlds; `vⱼ` is known.
  *General:* proved: the identities, the borders and the counterexample are in Lean.
- S213. *[numerical check of proofs and counterexamples; random matrices and closed forms, no simulated claims]* **Which cohorts lose to the average with the model's own weights, and which level errors are safe against the tariff?** (2026-12-22; `notes/goal-safety.md`, S4; Findings 136, 137.)
  `runs/safe-shapes.py` (seconds), output `safe-shapes.out.txt`. 15 000 random cases, 2 to 9 cells.
  **Result.** The condition of 136 (b) agrees with the sign of the excess in every case. Never worse: independent cohorts with `k̂ ≥ ¾k`; groups with each level variance and the noise right or understated by at most two, one cohort or a total with weights `≥ 0`, against the tariff; one cell of a crossed table; totals of a crossed table (proved since, Finding 159). Can lose: correlated noise against the fitted average for `k̂/k` in `[¾, 2]`; weights of both signs; groups with an estimated average, even one cohort. One large and `m` small cohorts with variances off by two in opposite directions: the summed loss appears from about 40 to 60 small cohorts.
  **Caution.** 'Never worse' for crossed totals is a search only. Working moments not fitted from the same data.
  *General:* the other never-worse rows and the counterexamples are proved in Lean. *Settled 2026-12-24:* totals of a table with two crossed factors never lose (Finding 159, Lean); with three factors a single cell can, within any range, but by at most 1/8 when the noise is right and no variance is understated by more than two or overstated (Finding 166, Lean). Groups with an estimated average (Finding 161, Lean): the total in volume weights never loses, a single cohort has no margin that holds for all portfolios.
- S214. *[simulation; exploration with two closed forms]* **A log-link GLM tariff fitted on the same data: what does it cost the credibility step on top?** (2026-12-22; literature §10cu.)
  `runs/glm-onepass.js` (about 25 minutes of one core per `p`), output `glm-onepass.out.txt`; closed-form check `glm-onepass-eq.js`.
  *General:* partly: the closed form and the `p = 1` identity hold for every world; the leverage correction is unbiased for additive (linearized) residuals only; all rankings and point sizes are for the worlds visited. *Settled 2026-12-23 (H3):* for variance power p > 1, one parameter per class and each entity in one class, the premium of every class is at most its claims at a fixed point, strictly less once an entity's ratio is not one (Finding 151, Lean); for 1 ≤ p < 2 there is exactly one fixed point. *Settled 2026-12-24:* at a fixed variance ratio the loop converges for any tariff that has a fixed point, 1 ≤ p < 2 (Finding 160, Lean). For a multiplicative tariff the plain total has no sign.
  **World.** 20 tariff cells with a parameter each (also two additive factors, 5 × 4), 1–30 entities per cell, rate `m_c U`, `E U = 1`, `var U = τ² = 0.25` (also 0.05), gamma levels, `T` = 2, 5, 10, lognormal volumes (log-sd `s` = 0, 1, 2; also one entity × 50 in one cell), `p = 1` (scaled Poisson) and 1.5 (compound Poisson–gamma). `z` = 0.2 / 0.5 / 0.8 is the credibility of a median entity at `T = 5` in a cell of level 1. The fits see none of this.
  **Methods.** MSE of `(price − mU)/m`, the **known tariff** (variances estimated) = 100. *one*: GLM in volume weights, then Bühlmann–Straub on the ratios, blended to 1. *2004*: Ohlsson–Johansson's loop (GLM with `log Û` offset, `σ̂²`, `τ̂²` around 1, repeat). *2008*: Ohlsson's, as restated by Campo & Antonio (the level and `τ̂²` from Bühlmann–Straub on the ratios). *corr*: one pass with `τ̂² = (Σ W̃(R−1)² − (K−q)σ̂²) / Σ W̃(1−h)`, `q` tariff parameters, `h` the GLM's leverages. *cit*: corr, then the GLM refitted with weights `w(1−ẑ)`. All `±` in the output are paired standard errors (1000 replications, 500 at 30 per cell).
  **Result 1, `τ̂²`.** One pass reads `τ̂²/τ²` = 0.11 / 0.51 / 0.72 / 0.89 at 2 / 5 / 10 / 30 per cell (`z` = 0.5, `p = 1`), `ẑ − z` = −0.41 / −0.16 / −0.08 / −0.03. For additive residuals and exactly equal volumes the bias is exact: `E τ̂² = [τ²(K−C) − v(C−1)] / (K−1)` (`C` cells, `K` entities, `v` the noise variance of a ratio). With the leverage correction: 0.92 / 0.94 / 0.96 / 0.98.
  **Result 2, what one pass loses** (MSE points, `p = 1`, `s = 1`, `z` = 0.5):

  | entities per cell | one | 2004 | 2008 | corr | cit | GLM alone |
  |---|---|---|---|---|---|---|
  | 2 | 219 | 218 | 216 | 189 | 193 | 239 |
  | 5 | 144 | 136 | 135 | 134 | 131 | 220 |
  | 10 | 120 | 115 | 115 | 117 | 114 | 214 |
  | 30 | 107 | 105 | 105 | 107 | 105 | 208 |

  At `z` = 0.8 one against 2008 is 18 / 12 / 6 / 2 points; at `z` = 0.2 it is 0–3. Much of the excess over 100 at few entities per cell is the tariff itself and no credibility step removes it (GLM with weights `w(1−z)` and the true `κ` still gives 184 / 129).
  **Result 3, the two channels.** *Wrong weights* (true `κ`, one pass against the level refitted with `w(1−z)`): exactly 0 at equal volumes within cells (one-way); 1–4 points at `s = 1` with 5 or more per cell; 10–13 at `s = 2`; slightly negative (−1 to −3) with 1–2 per cell at low `z`. *`τ²` too low* (one against corr): 30 / 9 / 3 / 0.5 points at 2 / 5 / 10 / 30 (`z` = 0.5). So few entities per cell → `τ²`; many entities and very uneven volumes → weights.
  **When the correction hurts.** With 1 and 2 entities per cell alternating and `z` = 0.2 the corrected estimator is noisier than the truncated zero: corr loses 11 points against one (`p = 1`; 21 at `p = 1.5`) and cit 40–46. At 2 per cell and `z` = 0.2 corr is neutral, cit loses 14–19.
  **Balance** (price total / true expected total). `p = 1`: one pass and both loops within 0.5 %. `p = 1.5`: **the 2004 loop underprices by up to 5 %, and the gap does not close with more entities** (0.947 at 30 per cell, `z` = 0.2); it also reads `τ̂²` up to 30 % too high. The 2008 loop is balanced (1.000–1.003). Reason: the offset GLM's score is `Σ w Û^(1−p) (ȳ − m Û) = 0`; the factor `Û^(1−p)` weighs down high `Û`. For `p = 1` it is absent, and with `κ` fixed the loop is exactly the GLM with prior weights `w(1−ẑ)` (credibility weights, as Finding 55 for an additive tariff; checked to `1e−9`, not for `p = 1.5`, where the two differ by up to 30 % in a cell).
  **Convergence.** The 2004 loop always moved to a limit but slowly with uneven volumes: mean 800–1000 rounds at `s = 2`, up to half the replications over 500, 1–7 in 1000 not there after 20 000 (stopping at 500 left prices up to 34 % off, in 100 replications of each of two worlds). Weights-`w(1−z)` (cit) always converged. The 2008 loop converges, but when one entity carries almost all of a cell's volume it can settle on a **degenerate** level (cell about 20 × too high, `Û ≈ 0.05` for the big entity): a few replications in 1000 at `p = 1.5`, `s = 2` or a ×50 entity, enough to spoil the mean there (see the output's lines "MSE above 10 ×").
  **Heavy-tailed averages.** With 1–2 entities per cell, up to 9 % of replications (every method alike) have an MSE above 10 × the mean of the known tariff, so those means rest on few draws; the paired differences are the safer reading there.
  **Caution.** One rating factor (or two additive), no trend, no year effect, independent noise, levels independent of the cell and of volume. The level's noise variance is `φ E[U^p]` (no model of its dependence on `m` beyond `w̃ = w m^(2−p)`); `p` is given to the fits, not estimated.
  *Lean (2026-12-23):* the closed form for any design and volumes and the corrected estimator are Finding 138, the `p = 1` identity Finding 139.
  *Corrected 2026-12-28:* what this entry calls "the 2008 loop" (`iter08`) is Campo & Antonio's (2022) form. Ohlsson (2008), now read (literature §10ee), blends towards 1 like the 2004 loop and takes `τ̂²` around the weighted average; that exact combination was not run. At `p = 1.5` it underprices each class by Finding 151, whatever the variance estimate, unless the factors are 0 or 1. No number changes.

- S215. *[numerical; real data, exploration]* **Florida flood insurance, county × year: neither credibility with correlated counties nor without it beats the state rate on next year's county loss costs** (2026-12-23; literature §10cx; Findings 65, 116).
  `runs/nfip-prep.py` (needs OpenFEMA's parquet files, 2.6 GB, not kept) writes `data/nfip/florida-county-year.csv`; `runs/nfip-county.js [WIN]` (seconds), outputs `nfip-county.out.txt`, `-w10`, `-w5`. Cite OpenFEMA and its disclaimer (`data/nfip/README.md`).
  **Data.** 67 counties, 2010–2025, volume = policy-years (1.66–2.11 million a year), loss = paid on building, contents and compliance ($4M to $7 925M a year; 2022 and 2024 are 82 %).
  **Loss scale, fixed and committed before fitting** (the script's header). *Primary:* each county's loss cost divided by that year's state loss cost, each held-out year counted once, predictions scaled to the year's total: no price index can change it; no cap, no year or county dropped. *Secondary:* dollars with a partial price index from the data (mean coverage per policy-year, up 18 % over 2010–2025).
  **Held out, leave one year out** (squared error, state rate = 100, ± paired SE against BS with years as replicates): BS 99.5, own variances ρ = 0 100.1 ± 0.2, common ρ (app's `fitVC`) 100.0 ± 0.6, common ρ with one noise variance 99.8 ± 0.2, distance ρ blend 100.2 ± 0.3, its BLUP 100.3 ± 0.3; the state rate itself is within BS ± 0.6. Deviance alike (BS 97.7, pool 100 ± 4, distance 104.3 ± 2.7). Fit on 10 or 5 years before: all within 1.6 of BS. Dollar scale: BS's `τ̂² ≤ 0`, so it is the state rate; no method below it beyond its SE.
  **The correlation.** App fit: `τ̂² < 0` on the relative data (−3.9e4 on 16 years) and truncated, so it charges every county the state rate (Finding 116's mechanism: zero-heavy series with variance rising with level, S173); its common ρ̂ is 0.01. Distance fit: no common part after the year index, `r₀ ≈ 0.44`, `R` = 41 km (fitted, not tested against a permutation). Finding 65's gate, that `K̂` as if true: a county's level error is 0.7 % of one year's noise, so modelling the correlation can gain at most 0.01 % held out; observed: nothing.
  **Why nothing is there to gain.** A county's relativity hardly persists: between odd and even years, or the first and second eight, the linear correlation is about 0 (0.02, −0.04; ranks 0.35, 0.25). BS does read a level spread (`z` up to 0.86 for the largest county), which does not show held out.
  **Caution (found after the run, not in the protocol).** "Each year counts once" does not make years equal: a year whose losses sit in small counties has large relative errors, and 2018 (37 %) and 2021 (25 %) carry most of the primary score; 2022 and 2024, the big years, only 1.4 and 0.8 %. Without 2018 and 2021 (state rate = 100): BS 100.1 ± 1.3, distance fit 101.2, so the answer is the same. Counting years, BS beats the state rate in 10 of 16. Counties only, not tracts; 2025 may still develop; claims and policies are joined by county and calendar year, not policy year.
  **Not tried.** Tracts (6 362 codes, needs a crosswalk), a tariff by flood zone with credibility on what is left (probably where the level is: county rates mix zones), totals over neighbouring counties, capped or layered losses.
  *General:* proved, Finding 65 (`CrossFit.heldOut_gain_div_le`) is the gate; that its bound is small here is this data set's. The rest is one data set.

- S216. *[numerical; real data, exploration]* **Florida flood insurance with a flood-zone tariff: the zones split a storm's bill, but not an average year's, and county credibility on top still finds nothing** (2026-12-23; follow-up to S215; literature §10cx).
  `runs/nfip-zone.js [WIN]` (seconds), outputs `nfip-zone.out.txt`, `-w10`, `-w5`; data `data/nfip/florida-county-zone-year.csv` from `runs/nfip-prep.py` (its third argument; the county file it writes is unchanged). Protocol in the script's header, committed before fitting.
  **Data.** Zone group of the rated zone: V (coastal, 4 % of policy-years, 6 % of paid), A (rest of the special hazard area, 64 %, 88 %), X (all else, 32 %, 6 %). 173 county × zone cells; no paid claim without exposure.
  **Fits**, none with a hand-set parameter: state rate; S215's county Bühlmann–Straub; zone tariff; tariff × county credibility factor (one pass, and iterated with the tariff); tariff × county×zone factor (one variance, or one per zone); two-level county and county×zone.
  **Protocol score** (each cell's and year's state ratio divided out, every held-out year once; squared error on cells, state rate = 100, ± paired SE against the zone tariff): zone tariff 100.1 ± 0.1 against the state rate; county BS 99.6, tariff × county 99.7, iterated 99.6, × cell 99.5, × cell per zone 99.4, two-level 99.6, all ± 0.5–0.9 against the tariff. So neither the zones nor credibility on top carries anything beyond one SE; county level (S215's unit) and fits on the 10 or 5 years before say the same. Deviance alike (best: cells per zone, 95.4 ± 3.6).
  **Which years carry it.** 2018 and 2021 carry 59 % of the state rate's error; the zone tariff differs from the state rate by under 0.05 % of the total in every year. Without the two years with the largest share of that difference (2014, 2021), no change.
  **Why.** A zone's relativity is a property of the year's weather, not of the zone: A / state runs 0.41–1.51 and X / state 0.07–2.24. In storm years A is about 1.4 and X 0.1; in several dry years X is 1.5–2.2 times the state rate. Averaged with each year once, the three zones come out near 1 (1.04, 0.91, 0.93). County factors on top of the tariff do not persist either (linear correlation 0.03 between odd and even years, −0.03 between halves).
  **Dollar scale** (protocol's secondary, level not known): zone tariff 99.7 ± 0.6 squared error, deviance 94.3 ± 4.0; the storm year's size swamps the split. County τ̂² = 0, so county factors change nothing.
  **Post hoc (not in the protocol): the year's total known, errors in dollars.** Tariffs fitted on coverage-index dollars have A 1.37, V 1.74, X 0.19. The tariff scores 94.2 against the state rate's 100 (± 4.2), deviance 88.5 (± 8.0; fits on 10 and 5 years before: 94.2, 93.9). 2022 and 2024 are 94 % of the weight (tariff 95.1 and 92.9); without them 99.0 ± 0.7. It also wins in 2016, 2017, 2019, 2020 and 2023 and loses in the dry years 2010–2015, 2018, 2021 and 2025. County factors again add nothing.
  **The two-level fit is misspecified here** (post hoc check): it takes a county's zone cells as independent, but their deviations correlate 0.57 within a county and year, and a county total's noise variance is 2.0 times what the cells' implies. It reads county level as more reliable than it is (τ̂² 1.65 against 0.72) and does badly in dollars (133, ± 29).
  **For pricing.** The zone tariff is what splits a storm's total; which zone is dearer in one coming year depends on whether a storm comes, so a yearly held-out score cannot judge it unless the years are weighted by their losses. The 16 years hold two storms of that size.
  **Not tried.** A finer zone split (A against AE, pre-/post-FIRM), tracts, capped or layered losses, separate storm and non-storm tariffs (needs a rule for "storm" fixed beforehand).
  *General:* none proved; one data set. The county×zone cells sharing a county's storm is a case of correlated noise between cells (the crossed pools of the moment layer), not pursued.
- S217. *[numerical; real data, protocol committed before the run]* **The low noise of the youngest ultimates is a matter of lag 1, not of accident year 1997; but the projection does not carry the year's deviation whole** (2026-12-23; follow-up to S183, S191; Finding 123, article 8).
  `runs/article8-lag-year.js` (default B = 2000), output `article8-lag-year.out.txt`. CAS paid workers' compensation, the whole 10 × 10 square, S191's 83 companies and thirds.
  **Question.** At the cutoff 1997 every lag-1 row is accident year 1997 and every mature row 1988–91, so S191 compared two sets of years as well as two lags. The square sees each year at both. Ratio of rescaled noise `R = Y₉₇(1)/Y₈₈₋₉₁(10) = LAG × YEAR`, exactly.
  **Result, link ratios of the 1997 triangle** (95 % company bootstrap). All companies: R 0.38 [0.17, 0.75], LAG in 1997 0.32 [0.15, 0.70], YEAR 1.17 [0.58, 2.27], LAG over ten years 0.44 [0.32, 0.59]. Largest third: R 0.21 [0.09, 0.39], LAG in 1997 0.25 [0.11, 0.58], YEAR 0.82 [0.33, 1.82], LAG over ten years 0.37 [0.25, 0.51]; 1997 lies inside the range of the other nine years (0.20–0.79). Middle third, ten years: 0.56 [0.31, 1.06]; smallest: 2.16 [0.82, 4.60]. None of the protocol's outcomes against Finding 123 occurred in this primary analysis.
  **What contradicts Finding 123.** Largest third, mean of `w p ×` squared deviations at lag 1: outcome's own deviation 0.354, projection error 0.423, cross term **−0.244**, sum 0.533. Were the year's deviation carried whole and the projection error uncorrelated with it, the cross term would be 0. The lag-1 projection carries about 65 % of the deviation (`1 − 0.244/(2 · 0.354)`).
  **Common accident-year effect taken out (secondary b).** Largest third: LAG over ten years 0.67 [0.37, 1.16], no longer distinguishable from 1; 1997's 0.26 falls below the other nine (lowest 0.34); YEAR 2.04 [0.89, 3.11]. The outcome's own deviation falls from 0.354 to 0.168, so about half of a large company's year deviation is common to all companies. Link ratios of the whole square (secondary c): as the primary (largest third 0.36 [0.26, 0.49]).
  **0.19 against 0.44 in words.** Rescaling by `w p` presumes that a year seen at 24 % is four times as noisy as a mature one. For a large company it is only about 1.5 times (0.37/0.24): most of its year-to-year deviation is the year itself, about half of that shared by the industry, and two thirds of it shows already at lag 1. The rescaling therefore over-corrects. In small companies it does not.
  **For pricing.** By inverse variance a lag-1 year of a large company weighs about 0.66 [0.47, 0.99] of a mature one, middle 0.44 [0.23, 0.78], smallest 0.11 [0.05, 0.30] (post hoc arithmetic, `p₁`/LAG, `p₁ = 0.24` taken as known); `p` says 0.24 for all. The shared half calls for a mean per accident year (Finding 124), not for company weights.
  *Tried:* 3 versions (primary, b, c) × 4 company groups, all in the output.
  *General:* none; the factorization is an identity, the rest is one line of business and ten accident years.
- S218. *[numerical; real data, protocol committed before the run]* **One noise level for all sizes: by the fitted moments it is worse than the company's own mean for 38 of 83 companies, but the interval is 0 to 71 and held-out years do not settle it** (2026-12-23; Findings 121, 133; article 8).
  `runs/article8-safe.js` (default B = 1000), output `article8-safe.out.txt`. S188's data, splits and rules: R1 one noise level on `w p`; R6 noise level growing with the company's mean premium (exponent fitted), year weights `w p`. It reproduces S188's −7.0 / −1.1 / −21.5 %.
  **Part 1, R6's fitted moments taken as true.** The one `k` is right at a mean premium of 48 $M and within a factor two from 18 to 128 $M (a factor 7, `4^{1/(1−κ)}` with κ = 0.29); companies run from 0.2 to 290 $M. `k` is more than twice the right one for 59 companies [42, 78], less than half for 4 [0, 9]. Worse than the company's own mean: 38 [0, 71], 19 each in the smallest and middle thirds. Worse than the collective mean: none [0, 0].
  **Part 2, held out**, change in error per company, target ultimates, splits trained on 1988–92 / 88–90 / 88–94 (they overlap). *Primary:* R1 against own mean, smallest third +7.1 [−40, 94] / −14.6 [−53, 88] / +100.8 [8, 275]; R1 against the collective mean, largest third +0.5 [−17, 28] / +0.3 [−18, 43] / −7.6 [−24, 24]. So the lower border shows in one split of three, the upper nowhere. *Secondary:* R6 against R1, smallest −14.1 [−32, 6] / −16.7 [−48, 37] / −33.9 [−54, −11]; middle −0.7 / +10.2 / −7.9; largest −0.8 / −1.3 / −0.4; all −7.0 [−17, 2] / −1.1 [−16, 15] / −21.5 [−37, −8]. With the actual lag-10 ratios as target: smallest −12.2 / −18.8 / −35.1 [−57, −4]; **middle +3.5 / +11.8 / +5.8**, worse in all three though each within noise; all −4.1 / −1.5 / −13.4 [−32, 1].
  **Reading.** Size in the factor probably helps the smallest companies; the evidence is one clear split of three. The draft of article 8 ("keeps the gain without the loss, except in one split") said more than this supports.
  **Part 3, year weights `w^κ p`, κ = 0.34.** Loss `Nᵛ/N* − 1` in noise, median (largest) by third 9.5 (30) / 14.8 (118) / 7.4 (65) %, never above Kantorovich's bound `(1 + R^{1−κ})²/(4R^{1−κ}) − 1`, `R` the largest over the smallest yearly premium. The rate's error pays `z²` times this.
  *Tried:* 5 comparisons × 2 targets × 3 splits × 4 groups, all in the output.
  *General:* partly; the borders are Findings 121 and 133 for one company, the counts are one triangle.
- S219. *[numerical check of hand derivations; no protocol needed]* **One `k` for a company with right ratio `k_j`: where it loses, and by how much at worst** (2026-12-23; Findings 121, 133; article 8, `a8/STATUS.md`).
  `runs/article8-border.js`, output `article8-border.out.txt`. `r = k/k_j`, `x = W/k_j`, known reference. Worse than the reference iff `r < 1/2` and `x < 1 − 2r`, at worst `1/(4r(1−r))` times its error; worse than the own mean iff `r > 2` and `x > r/(r−2)`, at worst `r²/(4(r−1))` times; against the best rule at worst `1 + (1−r)²/(4r)` (Mahler 1986). All agree with a grid over `x` for twelve values of `r`. The three-term split with a biased reference correlated with the level holds within one standard error for three rules (10⁶ draws, skewed noise).
  *General:* proved: the borders and the largest losses outside a factor two hold for every design and correlation with these patterns, and are best possible (Findings 133 and 141, Lean).
- S220. *[numerical; real data, protocol committed before the run]* **A fitted `k` is often not known to a factor two, and by the formula that costs little in four of seven portfolios; elsewhere mostly against the simple rate that is already nearly right** (2026-12-23; Findings 133, 135; article 10; *headline corrected the same day*: it said "usually not known" and "usually it does not matter much").
  `runs/article10-fitted-k.py`, output `article10-fitted-k.out.txt`. Seven public portfolios, `k` fitted on `n` units against `k` fitted on all the others, 2000 draws. PRIMARY (`n = 20`, within a factor two): workers' compensation classes 31 %, Schedule P workers' compensation 36, commercial auto 62, other liability 58, MTPL provinces 49, pricing game 53, NFIP counties 32. **By the protocol this counts against "a fitted `k` is usually good enough" in four of seven by this score, and in five of seven with the limit of 25 % for the share lost (*corrected 2026-12-23*: the five was not stated; motor zones is the fifth. The sets were to have at least 60 units; Schedule P workers' compensation has 59 and was kept.)** Within a factor 1.5: 16 to 40 %.
  Share of the gain lost at `n = 20`, the rest's `k` taken as right, against the average / own experience: 12/3, 32/6, 8/5, 7/11, 0.4/13, 4/146, 249/0.2 %. Above the protocol's 25 % in three: Schedule P workers' compensation and NFIP (against the average), pricing game (against own experience). NFIP has a median factor of 0.06 and the pricing game one of 0.86, so there the simple rate in question is already nearly the best one; workers' compensation (0.61) is not such a case.
  Full portfolios: jackknife variance of `1/k̂` relative to its square 0.03 to 1.5; bootstrap 95 % intervals for `k̂` with high over low 2.0 to 23, at most 4 in three of seven. The jackknife as a check: averaged over draws its squared error is within a factor two of the actual one in 10 of 12 rows (the exceptions 2.1 and 2.3 times too small); in medians it is 0.9 to 6 times the actual one, above 3 in five rows.
  Held out by years: `k̂` beats both simple rates in six of seven; in MTPL provinces no `k` does (own experience wins). The range of `k` that beats both contains `k̂` in the same six, but its upper end is below `2k̂` in the workers' compensation classes (1.83) and its lower end always at most 0.08 `k̂`. Raw instead of on-level ratios: below half in three of seven, otherwise the same picture, except that NFIP has `k̂ = ∞` and in two sets (workers' compensation classes, other liability) the range ends at 0.92 `k̂`, so `k̂` loses to own experience there.
  *Watch out:* the "rest" has its own error, so the distances overstate those of `k_S`; seven portfolios, three from one source. One estimator, no variant dropped.
  *General:* none; seven public portfolios. The formula behind the shares is Finding 141. It is in Lean since 2026-12-23.
- S221. *[exploration, post hoc]* **The error of a fitted `k` on real portfolios is larger than normal theory says** (2026-12-23; article 10). `runs/article10-k-error.py`. Relative variance of `1/k̂`: jackknife over normal theory 10, 4.0, 0.6, 4.4, 7.3, 2.4, 2.7. In the workers' compensation classes and the MTPL provinces most of it is one unit with 0.7 and 3 % of the volume (jackknife 1.54 → 0.05 and 0.37 → 0.04 without it). *Limits:* thought of after S220; the jackknife is itself noisy; the unit left out was chosen because it moves `k̂` most.
  *General:* none; seven portfolios, post hoc. For normal data the variance has a formula (Finding 142).
- S222. *[numerical check of a hand proof, and simulation; protocol committed before the run]* **A `k` fitted on the same data with the cohort included: exact for normal data, and for skewed claims the formula is mostly on the safe side for the portfolio** (2026-12-23; article 10).
  `runs/article10-same-data.py`, output `article10-same-data.out.txt`. Independent cohorts, five periods, volumes over a factor 30, `J` = 10, 20, 40, median factor 0.2, 0.5, 0.8, four laws; 36 worlds, all printed. Normal data: formula against simulation 54 of 54 within three standard errors (largest 2.92).
  PRIMARY: gamma levels with skewed noise lose more than twice the normal share in 0 of 9 designs, and never pass 100 % where the normal case does not. For the unweighted sum it is always *less*: at `J = 20`, `z = 0.5`, 1.5 against 8.6 % of the gain over the average. Negative shares occur (the fit beats the best *linear* rule): skewed noise in a cohort raises `σ̂²` with its mean, so the fit shrinks just then.
  **Against us:** one cohort is not safe by the normal formula: the largest cohort against its own experience, skewed noise and normal levels, loses 101 % (se 4) where the formula gives 67 (`J = 10`, `z = 0.8`), and 22 against 12 (`J = 40`). Normal data, `z = 0.2`, `J = 10`: the smallest cohort loses 232 % against the average.
  *General:* partly; the normal part is a theorem (Finding 142, by hand); the rest is a ranking in these worlds, equal volumes over time, independent cohorts. Volume concentrated in one year can turn the sign under heavy tails (Finding 39), so "less than normal" is not a rule.
- S223. *[numerical; real data, protocol committed before the run]* **A `k` off by a factor two or four, on later years: too little power to confirm or refute the formula; it misses for one portfolio** (*headline corrected 2026-12-23*: it said "within the uncertainty in 10 of 12 comparisons, and fails where company levels move"; wide intervals are not support, in four of six sets a loss has the wrong sign, and the cause is untested) (2026-12-23; article 10, Finding 122).
  `runs/article10-heldout-loss.py`, output `article10-heldout-loss.out.txt`. Six portfolios, first half of the years fitted, the rest scored, bootstrap over units with refit. PRIMARY (`c k̂`, `c` = 1/2 and 2): 2 of 12 intervals of realised minus predicted loss exclude 0, both Schedule P workers' compensation (limit set beforehand: three). There `2k̂` *gains* 5 % where the formula says a loss of 1 % of the gain over the average, and `4k̂` gains 11 %; commercial auto points the same way within its interval.
  The realised gain over the average is 0.08 and 0.16 of the predicted one in these two, against 0.95 to 1.28 in the other four: levels that drift between the halves would do this (Finding 122), untested; in the MTPL provinces and NFIP a *smaller* `k` did better. The gain over own experience is 1.17, 1.55, 2.02, 0.48, −1.27 and 0.48 of the predicted one. *Corrected 2026-12-23 (S226):* the output's intervals for realised over predicted *gain* hold the prediction fixed and are too narrow; use S226's.
  With `k̂/2` and `2k̂` the rate still beats both simple rates on the later years in five of six; in the MTPL provinces own experience wins against every `k`.
  *Watch out:* little power: intervals of up to ±100 % of the gain (NFIP). An earlier design was dropped before any real data were used (biased on synthetic data where the model holds; described in the script's header).
  *General:* none; six portfolios with little power.
- S224. *[closed forms and quadrature; no simulation, no protocol needed]* **The printed numbers of article 10 that are not data** (2026-12-23). `runs/article10-numbers.py`, output `article10-numbers.out.txt`. Share lost for `z` 0.05 to 0.95 and `k̂/k` from 1/4 to 4; exact share lost by the truncated Bühlmann–Straub fit on balanced normal data, five and three periods, 6 to 100 cohorts (20 cohorts, `z = 0.5`: 12.4 %, one more than a `k` off by two); its border against the average, 0.296 and 0.254 for 6 and 10 cohorts, agrees with article 2's 0.30 and 0.25; ranges for `k`. Added after round 1 of the checks: portfolios of 3 and 5 cohorts, a storm shared by five of ten cohorts, a worked example in points, Table 5's columns with more digits. After round 2: a factor four in `k`, the plain volume-weighted average in the storm example, the worked example with `σ²` held fixed (first version held `τ²` fixed), a moving level at a factor two.
  *General:* partly; the closed forms of Findings 141 and 142, by hand, evaluated for the worlds listed. Finding 141's part is in Lean since 2026-12-23.
- S225. *[simulation and real data; protocol committed before the run, after a checker had reported scratch numbers for all four questions]* **A bootstrap range for `k` is too narrow when cohorts are few, and misses on the low side** (2026-12-23; article 10, round 3). `runs/article10-range.py`, output `article10-range.out.txt`.
  PRIMARY: a 95 % percentile range over resampled cohorts contains `k` in 81, 87, 91 and 92 % of 1000 replications with 10, 20, 40 and 80 cohorts and normal levels, and in 77, 81, 83 and 88 % with exponential levels. The limit set beforehand (85 % with 20 cohorts, normal) is met. In nearly all misses `k` is below the range; then the harmonic mean of the ends can exceed `2k` (12 and 19 % with 20 cohorts). With 20 cohorts the upper end is infinite in 58 and 70 %.
  Random halves of the seven portfolios of S220 differ by more than a factor two in 89, 63, 28, 37, 52, 4 and 64 % of splits: a difference between small and large units proves little by itself. Single draws of 20 units lose more than 25 % of the gain over one simple rate in 21, 33, 11, 16, 40, 50 and 60 % of draws (S220 gives averages).
  S222's promised volume-weighted sum (its protocol named it, its output left it out): skewed claims lose less than normal ones in 27 of 27 designs, largest ratio 0.95. *Limits:* one estimator, one spread of volumes, `z = 1/2` for the median cohort.
  *General:* open; how often a resampled range holds `k` is known only in these worlds.
- S226. *[real data; post hoc correction, script committed before its run]* **The gain of credibility on later years against the gain the fitted model promises** (2026-12-23; article 10). `runs/article10-gain-refit.py`, output `article10-gain-refit.out.txt`. S223's six portfolios and split, 5000 resamples, prediction refitted in each. Short of the model by both scores set beforehand (ratio below one and difference below zero) in one of twelve cases: Schedule P workers' compensation over the average, 0.08 [−1.26, 0.96].
  Commercial auto over the average is borderline, 0.16 [−0.43, 1.00]; provinces over own experience −1.27 [−3.91, 1.62], not shown; flood over own experience 0.48, ratio [−0.41, 0.95] but difference up to 0.00 and 391 resamples with `k̂` infinite. *How the error was found:* a checker reported S223's narrower intervals as three failures; the article said so for one commit; the last checker saw that they left out the prediction's own error.
  *General:* none; the same six portfolios as S223.
- S227. *[numerical; protocol committed before the run]* **S80 with every fit named: its conclusion holds on today's engine** (2026-12-23; Finding 47). `runs/vcw-corr-named.js`, output `vcw-corr-named.out.txt`. *Why:* `vcw-corr.js` rerun today prints −0.1 points, 12 wins and 11 losses where S80 has +4.1, 4 and 19, because its "raw" column is the engine's default, and the default changed twice since (the volume-based `Wⱼ` at S92, the one-step MINQUE `τ̂²` at S167). S80's 36 worlds, 600 paired draws, 3 `Wⱼ` × 2 `τ̂²`, seeds 2026 (S80's) and 2027 (fresh).
  PRIMARY (corrected − raw `Wⱼ`, today's `τ̂²`), points of the floor: mean +4.6 and +4.1; 5 and 3 wins, 23 and 24 losses beyond 2 SE; range −8.9 to +43.6. With eq. (39)'s `τ̂²`: +4.1 (4 wins, 19 losses: S80's saved numbers) and +3.5.
  Corrected − volume-based `Wⱼ` (today's default): mean −0.1 and −1.2, 12 and 17 wins, 11 and 10 losses, range −56 to +61: no difference on average, large ones both ways by world (the volume-based one is better at ρ = 0 and app volume, worse at ρ = 0.6 with a σⱼ spread). So S80 says "do not correct the raw `Wⱼ`"; it does not say that today's default beats the corrected one. Nothing dropped; both seeds and all six fits are in the output.
  *General:* none; a ranking in 36 worlds, `J` = 8, gamma noise. A fixed amount of variance shrinkage cannot be safe in every world (Finding 150); a bounded pull can (Finding 155).
- S228. *[numerical; protocol committed before the run]* **Choosing the variances by gain against price no longer pays: "corrBS g/p" is worse than today's corrBS** (2026-12-23; corrects S57). `runs/gain-price-app.js`, output `gain-price-app.out.txt`; reference `S228, seed 2028, engine 99f80e2`, 1000 draws. *Why:* S57's rerun reversed, but its script is not the app's fit. S57's 24 worlds, fresh draws.
  *Already seen before the run:* a scratch check on the same worlds with other draws (600 draws, seed 2026): mean +3.1, at most +17.7, worse in 15, better in none. So this confirms that result; it is no evidence about other worlds.
  PRIMARY (g/p − corrBS/3): mean +3.4 ± 0.4 points of the floor (2 SE, upper bound), worse beyond 2 SE in 16 worlds, better in 0, even in 8; range −0.2 to +18.9 (app volume, σⱼ spread 2, ρ = 0.6, T = 5). Secondary, no verdict: always pooled +28.9 on average, up to +166; BLUP/3 − corrBS/3 −2.1, better in 9, worse in 5 (by at most 0.3).
  With equal σⱼ, where pooling is right, g/p gains nothing beyond noise either. Nothing dropped; one seed, one run.
  *General:* none; a ranking in 24 worlds, `J` = 8, gamma noise. That law (b) prices unshrunk variances is exact; a price for the shrunken ones is open. A fixed amount of variance shrinkage cannot be safe in every world (Finding 150).
- S231. *[simulation; protocol committed before the run]* **A cap on how far a noise variance may be shrunk helps where the variances differ and hurts where they are equal and histories short; the default stays** (2026-12-24; Finding 155). `runs/pull-cap.js`, output `pull-cap.out.txt`; reference `S231, seed 2031, engine 6586db0`, 1000 draws, 56 worlds that share the seed. The owner left the decision to run, and the cap of one standard error, to Claude.
  PRIMARY (cap − corrBS/3, points of the floor): better beyond 2 SE in 37 worlds, worse in 11, even in 8; mean −9.3, range −100.0 to +20.6. By block: A (`σⱼ` spread 0–2) 22 better, 7 worse; B (thesis's spread) 8 better, 0 worse; C (claim worlds) 3 better, 4 worse; D (`J` = 30) 4 better, 0 worse.
  *The three criteria:* (i) worse more often than better: no. (ii) worse by more than 5 points in a world of A or C: **yes, in five** (+20.6, +10.4, +9.0, +9.0, +8.9; all app volume, `T` = 3 or 5, four with equal variances). (iii) better in at least 5 of B's 8: yes, 8. One criterion against is enough, so the default stays.
  Secondary: cap − own-data weight never worse in 56 worlds, better in 28 (mean −3.8); cap − thesis/1 better in 52, worse in 0.
  *Reading (post hoc):* the losses are where the pool is right and the own variances rest on few years; the gains grow with the spread. Neither rule wins everywhere, so the open question is a border the data can show (roadmap §2k item 2). A rule that chooses between them would be a new hypothesis and needs fresh worlds.
  *Limits.* One seed, one run, nothing dropped; the exploration behind Finding 155 had seen worlds of A and B for one cohort.
  *General:* none; a ranking in 56 worlds. What is general is Finding 155, and since 2026-12-24 Finding 163 (Lean): no border in the noise variances alone can tell the two cases apart, the level variance and the volumes must enter; an unbiased one exists under normal noise and is too noisy for one small portfolio.
- S232. *[simulation; protocol committed before the run]* **One fitted weight for the portfolio's noise variances passes its protocol against the default, with a small gain** (2026-12-24; Finding 163). `runs/one-weight.js`, output `one-weight.out.txt`; reference `S232, seed 2032, engine 3d2a28c`, 1000 draws, 40 worlds that share the seed, so they are dependent.
  PRIMARY (`one` − `corrBS/3`, points of the floor, paired, 2 SE): better beyond 2 SE in 21 worlds, worse in 4, even in 15; mean −1.6, range −10.3 to +3.2. By block: A (`σⱼ` spread 0, 0.7, 1.5) 13 better, 1 worse, 10 even, mean −0.6; B (`thesisShape`) 4 better of 4, mean −7.6; C (claim worlds) 2 better, 2 worse, 4 even, mean −0.8; D (`J` = 40) 2 better, 1 worse, 1 even, mean −3.1.
  *The three criteria:* (i) worse in more worlds than better over all 40: no (4 against 21). (ii) worse by more than 5 points in a world of A or C: no (largest +3.2 in A, +2.7 in C). (iii) not better beyond 2 SE in at least 2 of B's 4 worlds: no, better in all 4 (−5.8 to −10.3). **None is met, so the rule is not dropped.** By the protocol the study does not decide a change of the default, and none is made.
  *The four losses:* app volume, `σⱼ` spread 1.5, `J` = 8 (A, `T` = 4: +3.2 ± 2.4; C, `T` = 4: +2.7 ± 1.7; C, `T` = 7: +1.1 ± 0.6), and equal variances, `J` = 40, `T` = 4 (D: +0.5 ± 0.2). The protocol expected the possible loss at `J` = 8; it expected even or better at spread 0, which the D world is not.
  Secondary (worse / better / even of 40, mean): `one` − `cap` 24 / 9 / 7, +6.6 (−11.4 to +33.1); `one` − `own` 22 / 11 / 7, +3.8 (−18.3 to +32.9); `one` − `thesis/1` 8 / 26 / 6, −5.6 (−33.3 to +23.6). In B `one` is behind `cap` by 12 to 33 points and behind `own` by 14 to 33, in all 4 worlds.
  *Reading (post hoc):* `one` stays close to the default: at most 3.2 points worse here, and it gains little. With equal variances it is within 0.5 points of the default, while `cap` and `own` lose up to 12 and 19 points to it (read from the columns). Where the variances differ most it recovers only a part of what `cap` or `own` gain: in B about a fifth to a third of the default's gap to `own` (from the rounded columns). On the mean over the same 40 worlds `cap` is 8.2 points below the default (difference of the two printed means), more than `one`'s 1.6, at a larger worst loss; that repeats S231's picture on settings S231 did not use, though it was not a listed comparison.
  *Limits.* One seed, one run, one candidate, nothing dropped; gamma noise and claim worlds, no real data. The theory behind the rule (163 (b)) bounds the error of the variances, not of the rates, under conditions the rule does not meet (given weights, independent cohorts).
  *General:* none; a ranking in 40 worlds. Finding 163 is what holds for every world.
- S233. *[simulation; protocol committed before the run]* **Taking the larger of MINQUE's and Fay–Herriot's `τ̂²` fails its protocol: it protects the far-out cohort, and costs too much in some ordinary portfolios** (2026-12-24; Finding 164). `runs/spread-guard.js`, output `spread-guard.out.txt`; reference `S233, seed 2033, engine 9bc9693`, 1000 draws, 40 worlds that share the seed, so they are dependent. Candidate `larger` against `corrBS/3` (default), `fh` and `BS/1`; 24 ordinary worlds (O) and 16 with the smallest cohort moved 4 or 7 of its standard errors (F).
  PRIMARY (`larger` − `corrBS/3`, points of own experience's error, paired, 2 SE). O: worse beyond 2 SE in 12 worlds, better in 4, even in 8; mean +1.5, range −0.8 to +6.6. F: better in 16 of 16; mean −77.2, range −255.2 to −5.8 (spread 2: mean −127.9, better in 8 of 8).
  *The two criteria against the idea:* **(i) met.** Its first clause, worse beyond 2 SE by more than 5 points in any O world, holds in three: +6.4 ± 1.0 (`J` = 8, `ρ` = 0), +6.6 ± 1.0 (`J` = 8, `ρ` = 0.3), +5.9 ± 0.8 (`J` = 20, `ρ` = 0.3), all with volume spread 2 and `τ` = 0. The lower ends (5.4, 5.6, 5.1) are above 5 too, so the reading of "beyond 2 SE by more than 5" does not matter. Its second clause, worse in more than half of the 24, does not hold (12, exactly half). **(ii) not met:** better beyond 2 SE in 8 of the 8 F worlds with spread 2 (at least 3 were needed to trigger it). **By the protocol the default stays and the rule is dropped.**
  Secondary: `larger` − `fh`: in O worse in 8, better in 16 (mean −0.4, −2.5 to +1.5); in F the two are the same to the printed rounding, so the protection there is `fh`'s own. `fh` − `corrBS/3`: in O worse in 18, better in 0, even in 6 (mean +1.9, −0.2 to +5.6); in F better in 16.
  *Expected:* a small loss in O, most at `τ` = 0, and a win in F with spread 2. The direction was as expected; the loss at `τ` = 0 with spread 2 was larger than the protocol's limit, and F was won at spread 1 too.
  *Reading (post hoc):* all 8 O worlds with `τ` = 0 are worse (+2.2 to +6.6); at the app's default `τ` the change is −0.1 to +1.7, at twice it −0.8 to −0.1 (read from the columns). This does not reopen the criterion: `τ` = 0 was among the ordinary worlds before the run. Protected is not the same as better than own experience: in F, `larger` is still at 97 to 129 % of its error.
  *Limits.* One seed, one run, one candidate, nothing dropped; gamma noise with equal `σⱼ`, `T` = 5, one cohort moved; no real data. Finding 164's guarantee is for one common `σ̂²` and no correlations; these fits use a fitted table, so it motivates but does not cover them.
  *General:* none; a ranking in 40 worlds. Finding 164 is what holds for every world. *2026-12-24:* a protection that is proved for any fit exists (Findings 170, 171, Lean): scale the adjustments to a budget, or limit them per cohort; its cost is S234: the budget at most 1.3 points in 48 ordinary worlds, the limit per cohort up to 10. Whether credibility gains in a portfolio at hand can be read off the data only with one noise variance per unit of volume: for a `k` fixed beforehand (Findings 173, 174, Lean), and for a `k` fitted on the same data only from separate years and about 1000 cohorts or more (Findings 179, 180, Lean).
- S234. *[simulation; protocol committed before the run]* **A budget on the adjustments costs next to nothing in ordinary portfolios and saves much when one cohort lies far out and volumes are very unequal; a limit per cohort costs too much** (2026-12-24; Findings 170, 171). `runs/budget-guard.js`, output `budget-guard.out.txt`; reference `S234, seed 2034, engine 3c6c8f5`, 1000 draws, 80 worlds that share the seed, so they are dependent. Candidates `budget` and `cap2`, both on the rates of `corrBS/3` (default, the baseline); 48 ordinary worlds (O), 32 with the smallest cohort moved 4 or 7 of its standard errors (F).
  PRIMARY (points of own experience's error, paired, 2 SE). `budget` − default: O worse in 13, better in 22, even in 13, mean −0.0, range −1.2 to +1.3; F worse in 0, better in 30, even in 2, mean −48.8, range −189.8 to −0.0 (spread 2: better in 16 of 16, mean −91.3; spread 1: mean −6.3, at most −20.4). `cap2` − default: O worse in 35, better in 5, even in 8, mean +2.1, range −0.8 to +10.0; F better in 32 of 32, mean −90.4 (spread 2: −144.1).
  *The two criteria.* `budget`: (i) more than 5 points worse in an O world: no (largest +1.3 ± 0.4); (ii) better in at least 12 of the 16 F worlds with spread 2: yes, 16. **Not dropped.** `cap2`: (i) **met**, more than 5 points worse in six O worlds (+5.2 ± 0.4 to +10.0 ± 0.3), all with `τ` = 0 and skewness 4: **dropped** by the protocol. (ii) not met.
  Secondary: `cap2` − `budget` in O worse in 42 of 48 (mean +2.2), in F better in 32 of 32 (mean −41.6). The worst single cohort in F: up to 48 times its own experience's error with the default, 18 with `budget`, 4.4 with `cap2`.
  *Expected:* as expected for `budget`; `cap2`'s cost at `τ` = 0 with skewness 4 was expected in place, and was above the limit in size.
  *Protected is not better than own experience:* in 27 of the 32 F worlds credibility with the budget is still worse than own experience (83 to 189 % of its error; default 91 to 377 %); `cap2` is at 53 to 129 %, above 100 % in 9.
  *Dull explanation* (the reviewer's check, post hoc): in O the budget binds in only 2 to 20 % of the draws, hence the small cost; and the moves in F are extreme, 7 standard errors are 1.8 to 6.0 on a tariff of 1.
  *Limits.* One seed, one run, nothing dropped; gamma noise with equal `σⱼ`, `T` = 5, one cohort moved; no real data. The budget's condition (noise estimates right on average) holds in all 80 worlds: years are independent and the variance is inverse to the volume. The protocol wanted its failure tested; these worlds do not test it. A default change needs fresh worlds and held-out real data (protocol).
  *General:* partly: the guarantee is Finding 170 (Lean), for any fit and claims law with a variance: at most four times own experience's error on average if the budget is right on average. The cost is a ranking in 48 worlds.
- S235. *[simulation; protocol committed before the run]* **Own noise estimates in the score are a little better than a pooled one with very skewed claims, not with mildly skewed ones; both scores stay behind the default** (2026-12-24; Finding 175). `runs/own-score.js`, output `own-score.out.txt`; reference `S235, seed 2035, engine 3c6c8f5`, 1000 draws, 48 worlds that share the seed, 24 with equal noise variances and 24 with unequal ones (noise spread 1).
  PRIMARY (`own` − `pool`, points of own experience's error, paired, 2 SE): noise spread 0 better in 12, worse in 1, even in 11, mean −0.5, range −2.4 to +0.4; noise spread 1 better in 14, worse in 5, even in 5, mean −0.7, range −2.8 to +1.3.
  *The criterion:* against the idea if better in fewer than half of the 24 worlds with noise spread 1 (it is 14) or worse by more than 3 points in any (largest +1.3). **Not met: the idea stands, with a mean gain of 0.7 points.** But 11 of the 14 wins are at skewness 4; at skewness 1 with unequal noise `own` is better in 3 and worse in 5 of 12 (mean +0.2; post hoc).
  Secondary: against `corrBS/3` `own` is worse in 22 of 24 at noise spread 1 (mean +4.4, −1.9 to +12.2) and 17 of 24 at 0 (mean +1.8, −7.5 to +9.3); `pool` a little further behind (+5.1, +2.3). The score is ahead of the default in a few worlds only: at 80 cohorts, skewness 4 and equal noise by 7.5 ± 0.5 and 3.1 ± 0.4 (no real differences) and 2.3 ± 0.7, with unequal noise by 1.9 ± 0.5 and 1.7 ± 0.7.
  *Expected, and partly so:* with unequal noise and real differences `own` is better in 8 of 12 and worse in 2, as expected; "within 1 point" where the noise is equal failed in five worlds (−1.2 to −2.4). The gain follows the skewness (4: better in 12 of 12 with equal and 11 of 12 with unequal noise; post hoc reading).
  *Limits.* One seed, one run, nothing dropped; `ρ` = 0. The scores choose one `k` for all, the default fits a noise variance per cohort: in the reviewer's exploration (300 draws) it beat even the best fixed `k` in about 13 of 48 worlds.
  *General:* the cap on the price of the score with own estimates is Finding 178 (Lean), with its constant for years of equal volume (here they grow 3 % a year). That the default beats the score here is a ranking in 48 worlds; no cap is proved for the default.
- S236. *[simulation; protocol committed before the run]* **Under a yearly shock residual noise estimates help where cohorts differ; where all levels are equal they cost a little, with or without a shock** (2026-12-24; Findings 181, 182). `runs/year-effect-score.js`, output `year-effect-score.out.txt`; reference `S236, seed 2036, engine 3c6c8f5`, 1000 draws, 40 worlds that share the seed.
  PRIMARY (`resid` − `spread`, points of own experience's error, paired, 2 SE): no shock: better in 1, worse in 4, even in 3 of 8, mean +0.4, range −0.3 to +1.8. Shock 20 % a year: better in 8, worse in 8 of 16, mean −3.9, range −16.7 to +3.4. (10 %: 8 and 8, mean −0.4.) Added and multiplying shocks give nearly the same rows, so the 16 are about 8 distinct worlds, and half of them have equal levels by design.
  *The criterion:* against the idea if better in *fewer than half* of the 16 worlds at 20 % (it is exactly half) or more than 3 points worse in any world without a shock (largest +1.8). **Not met; the first part by the smallest margin.** The protocol set no criterion for the constant.
  *Which half* (read from the rows): all 8 worlds with real differences are better (−4.5 to −16.7 at 20 %, −1.6 to −4.2 at 10 %), all 8 with equal levels worse (+0.9 to +3.4, +1.2 to +3.8). With equal levels an inflated noise estimate only shrinks more, which is right there. Without a shock nothing is inflated and `resid` still loses in all 4 equal-level worlds (+0.2 to +1.8): it is slightly too low, 0.95 of the truth at 20 cohorts and 0.99 at 80, against 1.00 for `spread` without and 1.83 to 1.90 with a 20 % shock (the reviewer's check, 3000 draws, post hoc).
  *Expected, and not so:* within 1 point without a shock (failed in 2 of 8: +1.2, +1.8); `resid` better at 20 % (failed in all 8 equal-level worlds).
  Secondary: `resid+c` − `resid` (one constant so that the total stays own experience's): worse in 0 of 40, better in 18, range −0.6 to +0.1: **S236 does not count against the constant**, and it is worth almost nothing here. `resid` − `corrBS/3`: worse in 7 of 8 without a shock (mean +1.4), better in 6 and even in 10 of 16 at 10 % (mean −0.6), better in 12 of 16 at 20 % (mean −4.2, −11.5 to −0.6).
  *Limits.* Own experience's error, the unit, holds the common shock, so points do not compare across shock sizes. One seed, one run, nothing dropped; gamma noise of skewness 1, equal noise variances, volumes in the same proportions every year, volumes and levels unrelated (where they are related the constant matters most, 181).
  *General:* Finding 182 (Lean) caps the price of `resid` for added shocks and equal year volumes; these worlds (volumes growing 3 % a year, half of the shocks multiplying) lie just outside. No cap is proved for `spread`; its price grows like `J` in the examples of 182. The ranking is for these 40 worlds.
- S238. *[real data, all used in earlier studies for other questions; protocol committed before the first run on real data]* **Do real levels move away from the average, towards it, or neither? Mostly not told** (2026-12-25; Finding 187). `runs/level-drift.js real`, output `level-drift.out.txt`; reference `S238, seed 238, engine fe44350`. One run, ten tables of S237 (five sources), nothing dropped beyond cohorts without volume in some year (0 to 83).
  PRIMARY (`λ`: share by which cohorts lie further from the average in the year predicted than in the years before, noise bias removed by halves of the past [95 %, cohorts resampled, not years]): CAS workers' compensation −29 % [−59, −11], towards, also at 99.5 %; workers' compensation −4 % [−10, −0], towards, and motor cells' counts +9 % [1, 18], away, neither at 99.5 %. Not told: commercial auto −17 [−35, 4], other liability +6 [−11, 27], motor provinces +15 [−2, 37] and +15 [−13, 57], motor cells' losses +17 [−5, 49]. Florida's two: no spread that can be measured.
  *The criterion against us* ("away" in half of the told tables or more): not met, one of three.
  *Dull explanations* (reviewer, post hoc, scripts not kept). The motor cells' "away" is one province, Naples: with provinces resampled [−3, 24], without it 1 [−4, 7]. Workers' compensation rests on a few classes. In CAS workers' compensation, noise that is correlated between neighbouring years, or premiums that follow the last loss ratio, would give the same sign and size without any movement of the risks; with all year triples instead of halves −17 [−36, 10].
  *Limits.* No table shows a general movement away, but the intervals do not exclude one. A random walk of 5 % a year, or a return after jumps of 15 %, was not detectable in the self-test's tables. The motor tables are one source. In simulations with independent noise the intervals cover 92 to 96 % (reviewer). Not to be read as "levels return to the average" or "credibility is safe here".
  *General:* partly: what a drift does to each bound is Finding 187, for every `λ`; which `λ` a portfolio has, data of this size mostly do not say.
- S237. *[real data; EXPLORATION: the protocol was written first, but the first run printed real results before it was committed, see the script's header; all data were used in earlier studies]* **On five real portfolios credibility usually beats raw own experience on later years, but our tests cannot show it** (2026-12-25; Findings 179, 184, 185). `runs/real-gain.js`, output `real-gain.out.txt`; reference `S237, seed 237, engine 350b08f`.
  PRIMARY (error of `BS/1`, own experience = 100, every year from the third predicted from the years before, scaled to the year's total [95 %, units resampled, not years]): workers' compensation (5 years) 95.0 [82.4, 102.0]; CAS commercial auto 96.8 [92.8, 101.0], other liability 90.5 [52.5, 102.7], workers' compensation 94.3 [85.8, 98.2] (8 years each); European motor, one year: provinces 105.6 [96.9, 114.9] for counts and 94.2 [81.5, 108.7] for losses, province × gender × fuel 90.8 [85.4, 96.2] and 73.3 [58.2, 87.6]; Florida flood (14 years) 88.8 [78.6, 94.2] for counts and 84.0 [70.7, 91.1] for losses.
  The errors contain the held-out year's own noise, so the per cents look small. The ten tables are five sources. One company carries other liability: without it 100.3 (reviewer).
  *The criteria against us.* (1) "`BS/1` not below own, interval at or above 100, in half of the sets": **unclear by our own wording**: one estimate of ten is above 100, but five of ten intervals reach 100. (2) "Yes where credibility loses in the last year": no. But run on earlier years the test of 185 says yes for Florida's counts of 2021, where `BS/1` scores 102 after scaling (reviewer). (3) "The rule of 184 above own experience": no, 72.8 to 103.7, about as good as `BS/1`. (4) Assumptions: volumes within five to one hold nowhere (largest over smallest 686 to 77,000, 90 % over 10 % quantile 11 to 590), one noise variance per unit of volume is doubtful.
  Secondary: `corrBS/3` 74 to 107, but 133 for the motor provinces' counts, fitted on two years; the pool 84 to 816. **Florida agrees with S215:** `BS/1` is nearly the state's rate there; it beats own experience because own experience is poor, not because counties differ.
  *Assumptions.* Units with a year above half of their volume: 0 to 2 %. Yearly share moves (median) 2 to 15 %. Year index, standard deviation: 3 to 17 %, Florida 116 to 119 % (cut at the floor of a fifth in 10 of 16 years). Multiplying fits a little better than adding (−0.3 to +8 %; Florida's 94 to 99 % comes mostly from years with hardly any claims). Drift: commercial auto 1.71 and CAS workers' compensation 4.62 times the neighbouring years' squared difference, more than shuffled years give (reviewer); three years cannot tell. Rank correlation of the noise estimates between halves 0.31 to 0.73, but part of it is the level: with the level held fixed workers' compensation falls to −0.08.
  *The tests.* 179's says no everywhere and could not have said yes: its fixed charge exceeds the most it can credit below 300 to 378 cohorts within five to one, and the windows hold 20 to 322 (reviewer). 185's: motor 0.18 to 2.1, no, **uninformative through a mistake of ours**: the file's squares are divided by the policy's exposure, so `κ` and `q` came out wrong. Florida's counts of 2025: evidence 2.5·10⁹², and that proves nothing: claims were 3 % of the level charged, so any flatter table wins; and one storm hits many policies, so the units are not independent (with claims in blocks of 100 the evidence is about 3, reviewer).
  *Limits.* Intervals say nothing about other years; resampling years too, CAS workers' compensation reaches 100 as well (reviewer). Units with volume in every year only, which uses the future; without that the CAS lines are at 85 to 92 (reviewer). Negative incurred losses (4 and 8 cells) are kept, which the protocol did not say. The reviewer's scripts are not kept.
  *General:* none. What it asks for: a test for volumes spread over a factor of hundreds, with a charge that does not need 300 cohorts, and one for units that share a catastrophe.
- S229. *[numerical; protocol committed before the run]* **With the noise variances of the thesis's own example, today's corrBS loses to the thesis's full damped fit; the variance step of S92 is the cause** (2026-12-23; corrects S50). `runs/thesis-shape-default.js`, output `thesis-shape-default.out.txt`; reference `S229, seed 2029, engine 341ab4b`, 2000 draws. *Why:* S50's rerun showed the full fit ahead in 5 of these 8 worlds. Regime thesisShape: J = 8, nearly equal volumes, σⱼ² × 1/16 to 16, ρ 0–0.9, T = 5, 10.
  PRIMARY (corrBS/3 − thesis/1): worse beyond 2 SE in 6 of 8 worlds, better in 1; mean +6.6 points of the floor, −2.3 to +12.4. The rerun's result is confirmed on fresh draws in the same worlds.
  Secondary: the S92 step (own-data `Wⱼ` → volume-based) costs +15.2 on average (+1.6 to +24.1, worse in 8 of 8); the S167 step (MINQUE) gains 5.6 (better in 8 of 8). BLUP/3 − thesis/1: worse in 4 (ρ ≤ 0.6), better in 2 (ρ = 0.9), mean +1.7.
  *Reading.* The volume-based `Wⱼ` shrinks every variance towards the pooled one; it was chosen in claim worlds, where the own-data `Wⱼ` fails (S89, S92), and pays for it where the variances truly differ by a factor 256. Which case a portfolio is in, the data may show (the fitted between-variance); not tested. **No default changed.** Nothing dropped; one seed, one run; the worlds share the seed.
  *General:* none; a ranking in 8 worlds. When the shrinkage pays, in terms of the spread of the variances and `T`, is an open target. Settled 2026-12-23 in one direction: no fixed weight below one on the own variance is safe (Finding 150, Lean). How much spread it takes: Finding 155 has the border for a given pool and weight (first order for the rate), and what is safe against any spread, a bounded pull. Pool and weight from the same data: Finding 163.
- S239. *[exact for parts B, C; numerical for A, D; exploration, no protocol, written after the results were seen]* **Numbers behind Finding 194** (2026-12-25). `runs/expected-fit-check.py`, output `expected-fit-check.out.txt`; reference `S239, seed 194`.
  (A) Search over volumes and `τ²`, equal correlations: `J = 2` equals `1/(1 − r²)`; from `J = 3` above Finding 20's bound (1.635 against 1.5625 at `J = 3`, `r = 0.5`) and below `A/a`. A search gives a lower limit for the worst case only.
  (B) With a negative average noise covariance `A/a` fails: 47.0 against 37 (exact fractions). (C) At fixed `r` the ratio grows with `J`: 27.6 at `r = 0.5`, 100 other cohorts.
  (D) The constant `max(E τ̂², 0)` against the random `τ̂²` cut at zero, normal data, noise variance known, 100,000 paired draws: random dearer at `r = 0` (+0.148, se 0.003), cheaper at `r = 0.5`, `τ² = c̄` (−0.083 to −1.378 for 2 to 11 cohorts, se at most 0.011). Four worlds, chosen to show both signs, not typical ones.
  *Before it:* runs with other seeds and forms of the same checks, `J` to 50, and searches over general correlation matrices; same picture, scripts not kept (listed in Finding 194).
  *General:* partly: the bound is proved (Finding 194, `Core.predMse_expectedFit_le`); its sharp constant, and any bound for the random `τ̂²`, are open.
- S249. *[exact; two drawn checks of a closed form; exploration, no protocol]* **Numbers for article 1, version 2** (2026-12-27). `runs/article1-v2.py`, output `article1-v2.out.txt`.
  Agrees with the article's Section 9 table (34, 23, 1 %; 1.74, 1.45, 1.03) and with S170 on the growth example. The three-cohort instance (noise variances 1, 5, 100; correlation 0.5; `τ² = 1.4`) was picked for round numbers among three tried by hand;
  a 72-point grid at `τ² = c̄` reached 1.633, below the 1.635 of S239. Two cohorts: `1/(1 − ρ²)` not exceeded in 20,000 random worlds, also with the constant cut at 0.
  *General:* the two-cohort bound is proved (Finding 49); the rest are examples.
- S240. *[numerical integration for A to E, enumeration for F; exploration, no protocol, written after the results were seen]* **Numbers behind Finding 195** (2026-12-25). `runs/random-fit-check.py`, output `random-fit-check.out.txt`; reference `S240, seed 195`.
  (A) Normal claims, equal volumes, `J` = 2 to 300, nine correlations from 0 to 0.99, 34 values of `τ²`: largest ratio to the best rules 1.92 (`J = 300`); no violation of the proved bounds. (B) Finding 49's four numbers reproduced.
  (C) Two cohorts, random volumes, `c ≤ v₁` (12,165 worlds): no violation of `max(v₁, 2·best)`; nor of the lower bound (20,000). (D) `c > v₁`: exceeded by up to 1.42. (E) Independent, volume ratio 1000: 334 times the best at `τ² = 0`, 16.9 at `τ² = v₁/100`, 1.31 at `τ² = v₁`.
  (F) Independent two-point claims with a rare large value: `max(v₁, 2·best)` fails (1.456 against 1), in the grid from skewness between 2 and 3 of the small cohort's mean.
  *General:* yes, partly: the bounds and the absence of one are proved (Finding 195, `FittedBest`); a threshold in skewness, the sharp constants and unequal volumes from three cohorts on are open.
- S241. *[exact given the table; tables drawn; exploration, no protocol; parts A, B written after their results were seen, part C before]* **Numbers behind Finding 196** (2026-12-25). `runs/blend-damped-check.py`, output `blend-damped-check.out.txt`; reference `S241, seed 196`.
  (A) The two Lean examples: the app's blend +1.65 % and +0.14 % over its average; with a credibility-weighted average −0.94 % and −0.11 % against that average, yet the larger total error (80.8 against 77.3, 6.04 against 5.29).
  (B) Independent cohorts, right variances, halfway: largest loss found by hill climbing 0.43 %, 0.30 %, 0.14 % for 3, 4, 6 cohorts.
  (C) 24 rows (independent, equal 0.3, uneven shock; `z` = 0.1, 0.5; `J` = 6, 30; `T` = 5, 20), 2000 or 400 tables: the app's blend loses in 85.8 % of tables in one row (mean +0.24 %, at most +0.76 %) and 0.9 % in another; the credibility-weighted one in none. Error of the latter over the app's: 0.93 to 1.00 independent, 1.00 to 1.25 equal correlation, 1.00 to 1.34 uneven shock.
  `τ²` and the variances are known here, so this is kinder than a real fit. One volume profile per row.
  *General:* yes: the condition and why no other average has one are proved (Finding 196, `Core.weightedMse_blendAround_le`, `Core.exists_lt_weightedMse_blendAround`); the sizes are a picture of the worlds visited.
- S248. *[simulation; protocol committed before any scored run]* **Should the jackknife be extended to the plug-in errors?** (2026-12-26; Finding 144; `ENGINE.md`, "Every stated error, and how often the price is in it"). `runs/jackknife-errors.js`, output `jackknife-errors.out.txt`; reference `S248, seed 248000, engine 2802cfa, args 2000`.
  Seven errors (BS level; BLUP balanced on exposures and by the page's rule; the portfolio level's two readouts; group levels; group effects), each the plug-in against the jackknife of `E.jackknifeMSEP`. 96 worlds (`J` 8, 20; `T` 3, 5, 8; two volume levels; skewness 1.4 and 4; `ρ` 0 and 0.3; equal and unequal noise variances; unequal volumes throughout) and 24 group worlds, 2000 draws each. `R` = mean stated over mean true squared error; `D` = squared distance of the figure from the true squared error of the data set in hand.
  **By the protocol's rule all seven fail, on all `T` and on `T ≥ 5`. Nothing was added.** Median `R` over worlds, plug-in → jackknife at `T = 3 / 5 / 8`, then worlds (of all) where `R` came closer / farther beyond 2 SE, and where `D` got worse (mean change of `D`):
  - BS: 0.63 → 0.97, 0.72 → 0.94, 0.76 → 0.91; 93 / 0 of 96; 34 worse, 22 better (+4 %). Fails only the limit on `D` (19 worlds).
  - BLUP balanced on exposures: 0.84 → 1.16, 0.87 → 1.10, 0.92 → 1.07; 41 / 30; 87 (+29 %).
  - BLUP balanced by rule: 0.74 → 1.20, 0.81 → 1.12, 0.88 → 1.09; 48 / 27; 88 (+47 %).
  - Portfolio level, fit's own: 0.87 → 1.12, 0.86 → 1.07, 0.91 → 1.09; 42 / 24; 88 (+48 %).
  - Portfolio level, cross-fitted target: 0.86 → 0.87, 0.89 → 0.95, 0.96 → 1.00; 53 / 25; 28 (+0 %). Only the bias correction acts (the level is held fixed): a partial extension.
  - Group levels: 0.97 → 1.41, 0.94 → 1.30, 0.86 → 1.22; 11 / 12 of 24; 24 (+66 %).
  - Group effects: 1.11 → 1.17, 1.05 → 1.22, 1.00 → 1.14; 8 / 11 of 24; 24 (+24 %).
  **What it says about the plug-ins.** BS's level error is too small in all 96 worlds (0.32 to 0.95 of the true one); balanced BLUP in 88 and 92 (down to 0.63 and 0.53). The portfolio readouts go both ways (too small in 67 and 58; 0.49 to 1.44), group effects too (too large in 12 of 24; 0.74 to 1.38).
  *Post hoc* (breakdowns made after seeing the result; the verdict does not use them): BS in the 24 worlds where its model holds (`ρ = 0`, equal noise variances): median `R` 0.82 → 1.03, closer in 21, `D` worse in 8 and better in 6, so it fails there too. With `ρ = 0.3` BS is misspecified: 0.55 → 0.82, still too small.
  *Tried:* one jackknife formula, no variants; one scored run. A first `save` stopped at the script's 600 s limit with nothing saved or shown, and the same commit was rerun with a longer limit. Before the protocol commit only `--check` was run (the refit code reproduces the engine's rates, plug-in errors and BLUP jackknife to 5e−16). Not studied: taper and leave-one-year-out blends, corrBS balanced, the other modules; complete histories only.
  *General:* no. Why the jackknife helps the average and not the single portfolio is presumably its own noise (a guess, not measured).
- S247. *[one triangle, fitted moments taken as true; protocol committed first, but not blind: an audit agent's scratch code had given the numbers]* **Which volume for a chain-ladder ultimate when there is a year effect?** (2026-12-26; Finding 123; S192, S137; `notes/audit-articles-2-3.md`, 3.1; article 3, "On a real triangle"). `runs/article3-weights.js`, output `article3-weights.out.txt`, commit 4fe74ed; nothing random.
  **Result** (price over the best rule, premium-weighted; range over S192's five year-effect models; all companies | largest third). Volume `w·p`, one noise level: 2.2 to 27.5 % | 2.7 to 26.7. Volume `w`, one noise level: 1.6 to 23.9 | 2.0 to 22.6. The same with the best credibility factor: `w·p` 2.1 to 10.1 | 2.7 to 10.5; `w` 0.05 to 9.2 | 0.01 to 8.7. So more than half of the largest losses is the factor between companies, not the year weights.
  Dropping the latest year from the `w·p` rule itself makes it 3.5 to 4.7 % worse (thirds: 0.6 to 1.2, 2.2 to 3.7, 4.1 to 5.0). "Do not drop" holds in all five; "`w·p` is the best weight" does not. Every number agreed with what the protocol expected.
  *Watch out:* S192's "as mature" is the model's own variances with `p = 1`, not volume `w` with one noise level; article 3 mixed the two until 2026-12-26.
- S246. *[quadrature and simulation; protocol committed first, but not blind: audit agents' scratch code had given the numbers]* **Four numbers for article 2** (2026-12-26; Findings 128, 129, 142; `notes/audit-articles-2-3.md`, 2.2, 2.11, 2.15, 2.19). `runs/article2-audit-numbers.py`, output `article2-audit-numbers.out.txt`; seed 246, commit 4fe74ed.
  **Result.** (A) Balanced, five periods: the largest loss relative to the better of always fitting and the average is 69, 79, 96 % for always fitting (6, 10, 30 cohorts), 61, 70, 84 % for the 20 % test and 30, 34, 41 % for the 5 % test, all near `z = 0`; in units of the noise variance the order is the reverse (Table 1 of article 2). (B) Two periods, six cohorts: the 20 % and 5 % tests lose up to 13.5 and 66.5 % against always fitting.
  (C) 30 equal cohorts, `z = 0.2`, known noise variance, noise ±10 sd with total probability 1/100: price 17.1 times the normal one (one-sided 17.1); with `σ²` from five periods the price is negative (the reference is the best *linear* rule). (D) S222's world, ten cohorts: the five smallest lose by fitting, the five largest gain, summed 0.89 of the gain; of forty none loses.
  All as the protocol expected (B's 13.5 against 14). *General:* (C) is a counterexample, no more; which laws and which fits are safe is open question 4 of article 2.
- S245. *[real data; protocol committed before the fit was run on them; the data are not fresh]* **The year-centred noise variance on the raw crop data** (2026-12-26; owner's decision of that day). `runs/rma-corn-bsy.js` (protocol in its header), output `rma-corn-bsy.out.txt`; reference `S245, seed none, engine e67db93`, data `corn-county.csv` 437b5970 (downloaded again; own experience, BS and the pool give S144's numbers).
  `BSy/1` (`E.fitBSYear`, `studies/ENGINE.md`) is Bühlmann–Straub with `σ̂²` from what is left after a county effect and a year effect. Corn loss cost, 794 counties in 12 states, each state alone, one year held out. Fits: pool, own, `BS/1`, `BSy/1`, `corrBS/3`, `BLUP/3`, and BS after dividing by the state's year index (`BS adj`). The volumes are **not** in proportion (a county's share of volume by year differs from its state's by 8 % in the median fit, at most 33 %), so Finding 143's immunity is not proved for these fits.
  **Primary** (squared error of relativities, 5 years before, 19 held-out years, pool = 100, ± 1 SE with years as replicates): pool 100, own 134.7, BS 99.8, **BSy 103.8**, corrBS 518.5, BLUP 1131.3, BS adj 106.0. BSy − BS **4.0 ± 2.6** (no difference seen; without 2012 and 2013, 1.1 ± 1.3; BSy better in 8 years, worse in 11), BSy − pool 3.8 ± 4.4, BSy − own −30.9 ± 13.8, BSy − BS adj −2.2 ± 2.3, against corrBS and BLUP −415 ± 327 and −1027 ± 707.
  **By the protocol's rule this counts against the fit**: it does not beat the pool (nor does BS), so credibility with it adds nothing shown here.
  **Other windows** (BSy − BS): 10 years before 1.2 ± 2.9 (without 2012 and 2022: 5.4 ± 2.8, BSy worse); leave one year out 0.0 ± 0.8 (BSy 91.7, BS 91.8, pool 100). **Other scores**, 5 years: deviance of relativities 2.1 ± 1.8, rates as they are 0.8 ± 0.5 (squared error) and 0.8 ± 0.6 (deviance). Leave one year out has the only favourable differences, none reaching 2 SE (deviance of relativities −1.3 ± 1.0).
  **What the fit did do** (5 years): `σ̂²` is 0.63 of BS's in the median fit, `τ̂²` = 0 in 36 of 228 fits against BS's 116, median `z` 0.31 against 0.00. So BS does give up less; the extra credibility did not predict better.
  **By state** (primary window): BSy behind BS in 10 of 12, ahead in MI and OH; no state's difference reaches 2 SE (the count is a reading of the table made after seeing it).
  *Why, a guess, not tested:* the shared year swing is not the same size in every county, so a constant year effect leaves correlated noise behind, and S144's year-adjusted arm already showed that more credibility did not help on these data (BS adj 106 against the pool's 100, known before).
  *Tried:* one run; 7 fits × 4 scores × 3 windows × 12 states, all in the output, nothing dropped, no deviation from the protocol. Before any result: for uneven volumes `σ̂²` was defined by two-way least squares, not by the prototype's year means (those are not unmoved by a year effect there); the two were not compared.
  *General:* no. One crop, one country, states with ≥ 30 counties, counties picked by volume in all years.
- S244. *[simulation; exploration, found by an AI review of Finding 198]* **Sizes that move with the level** (2026-12-26). `runs/own-variance-sizes.py`, output `own-variance-sizes.out.txt`; `S244, seed 244, engine e3d0ada`. With one size and a level that moves only the number of claims the rates are too low in the same set-up, as proved.
  *General:* a counterexample to a wider reading, not in Lean.
- S243. *[exact sums and simulation; exploration, no protocol, worlds chosen after first looks]* **Numbers behind Finding 198** (2026-12-26). `runs/own-variance-sign.js`, 5,000 draws, output `own-variance-sign.out.txt`; reference `S243, seed 243, engine 4c58196, args 5000`.
  (A) Two Poisson years, exact: a cohort weighted by `1/(a + s)` against its true mean, 15 pairs of volumes and frequency, four sizes of `a`. Wrong sign only at volumes 5:1 and 20:1, with small `a`. (B) 20 cohorts, 16 worlds (four volume patterns × four claims laws), total against own experience's: see the index row. (C) The identity (a) of Finding 198 holds on the package's own fit in all 37,072 draws with `ρ̂ = 0` and `τ̂² > 0`.
  One seed for all worlds, so they are not independent. The first looks before it (what was searched, what was dropped) are listed in Finding 198, "Tried".
  *General:* the sign with known `τ²` and even volumes is proved; for the default it is a picture of these worlds.
- S242. *[linear programmes and enumeration, no simulation; exploration, no protocol, written after the results were seen]* **Numbers behind Finding 197** (2026-12-26). `runs/random-fit-tails.py`, output `random-fit-tails.out.txt`; reference `S242, seed 197`.
  (A) Own noise with mean zero given the rest: worst error over own experience 1.107 to 2.388 for `r` = 0.05 to 1 (proved 1.15 to 2.5; any law 2.1 to 4). Grid laws, so a lower limit. (B) Noise `±1`, remainder `±2`: 2.222. (C) The Lean counterexample: 1.386 against 1; 1.143 with own noise `±3`.
  (D) 16 worlds, two starts each, levels with one law, all independent; largest error over `max(own, 2·best)` with the noises' kurtosis at most 3, 5, 6, 7, 8, 12, 20, uncapped: symmetric 0.832, 0.976, 1.047, 1.096, 1.135, 1.237, 1.328, 1.386; any skewness 0.851, 0.968, 1.048, 1.104, 1.148, 1.255, 1.344, 1.403. The free search should never be below the symmetric one (it is at 5): it stops at local optima.
  Values lie on a grid up to 6 standard deviations, so "uncapped" is not the limit of heavy tails.
  *General:* yes, partly: the bound and the counterexample are proved (Finding 197); a kurtosis threshold is open.
- S250. *[simulation; protocol committed before any comparative run]* **Should the coverage tables be projected in units of the noise?** (2026-12-27; Finding 200). `runs/noise-projection.js`, outputs `noise-projection.out.txt` (broken) and `noise-projection-2.out.txt`; reference `S250, seed 250, engine 97992c4`.
  Candidate `E.projectPSDNoise` against `E.projectPSD`, same data: 48 worlds of the layers module (1000 draws; score: the `matrix` total premium), 36 of the slices module (500 draws; `joint` and `cover`, sum of nine ultimates).
  *Deviation:* the first run printed NaN for every difference (the script read `.d` where `L.paired` returns `.m`); only standard errors and shares of differing draws were seen. That line was fixed and nothing else; same seed and design.
  **Result by the rule fixed beforehand.** Layers: **keep Frobenius.** Noise metric better beyond 2 SE in 0 worlds, worse in 20 (by more than 2 % in 12), mean +1.65 %, range −0.39 to +13.05 %; the larger losses are at 10 and 30 cohorts. Slices: **switch.** `joint` better in 25, worse in 1 (by 1.7 %), mean −1.15 %; `cover` better in 22, worse in 0, mean −0.97 %. Secondary (per slice in units of the true noise): better in 32 of 36, worse in 0, mean −2.2 % and −1.6 %.
  **Deviation from the rule, *post hoc*.** The slices default was switched as the rule said; an app test then failed (the coupled draw, noise persisting across development months, which the protocol's worlds did not have). `runs/noise-projection-coupled.js` (exploration, output `noise-projection-coupled.out.txt`; 200 draws of the default world, four settings of the noise fit): with the fitted power shape the cover blend's error is 0.40 ± 0.21 against 0.14 ± 0.01 and the joint 0.44 ± 0.18 against 0.15; with plain across noise the noise metric is not better either (0.29 and 0.30 against 0.27). **The switch was withdrawn; slices keeps Frobenius.** The protocol's worlds were too narrow for its question.
  *Tried:* one candidate, one baseline, one seed (worlds not independent); nothing dropped. The modules' own simulators, no real data. *Why the two differ is not known* (a guess, not tested: the layers score is one total, the hand result is about a sum over coordinates with known means).
  *General:* no. Finding 200's practical advice is corrected there.
- S251. *[real data, recomputation; no protocol: no comparison is decided by it]* **Can an outside reader recompute article 3?** (2026-12-27). `runs/article3-outside.py` (argument: the CAS file `wkcomp_pos.csv`), output `article3-outside.out.txt`.
  Written from the article's text first, without opening the `article3-*` scripts (the Lean file `VolumeRule.lean` had been read). Counts, shares, `ν̂`, `τ̂²` and all five year-effect fits matched at once. Four things were not in the text, and were found by trying variants and then reading the scripts:
  (i) ties at the size cuts: the thirds are 27/28/28, not 28/28/27; (ii) a rule with one noise level is given the model's `τ̂²` (with its own, e.g. the smallest third's upper end is about 102 % instead of 75 %); (iii) the later-years block shares `ν₁, ν₂, τ̂²` and the collective mean across its three rules, takes premium in $ thousands, and has its own standard error; (iv) the covariance `G` of the pattern price was not defined.
  **Sensitivity, seen while doing this:** (iii) run to convergence: difference −0.41 (SE 0.17) instead of −0.43 (0.18); premium in $ millions, five rounds: −0.45; `τ̂²` and mean fitted per rule: −0.61 and mature-years-only 73 % worse instead of 47 %. Same sign throughout. The printed numbers were kept and the article now says how they arise.
  Wrong in the article: the upper end over all companies, 27.53, was printed 27 %; corrected to 28 %. Bootstrap intervals agree up to the last digit (other draws).
  *General:* no.
- S252. *[real data used before; post hoc, exploration, no protocol; prompted by the `sceptic` review of article 3]* **What the review asked after S251** (2026-12-27).
  `runs/article3-outside-post.py`, output `article3-outside-post.out.txt`, seed 252.
  (1) Company bootstrap (2000, link ratios fixed, `ν̂`, `τ̂²` refitted): dropping the latest year 2.27 % (1.5–2.9), young years as mature 14.85 % (11.7–16.7). The five largest companies carry 54 % of the weights.
  (2) Later accident years, 57 companies, 4 cuts: `w` with one noise level 27.88, fitted year part with `w·p` 32.33, `w·p` with one level 33.51, collective mean only 44.07 (×10⁻³). Differences to the fitted rule, SE as S138 (clustered by company): −4.45 ± 1.38 (1.13), +1.18 ± 1.34 (1.14), +11.74 ± 5.56 (5.11).
  **Weak test of weights:** the market fell, and up to 89 % of the fitted `w·p` rule's squared error in a cut is a miss shared by all companies; S138's persistence and trend arms did far better than all of these (16 to 22). Data used many times before.
  *Tried:* the review agent also looked at dropping the latest year there (worse, by its own definition of the rule; not rerun here).
  *General:* no.
- S253. *[simulated; exploration, no protocol]* **The default's pull in the whole fit as cohorts become many** (2026-12-27; Finding 202). `runs/whole-fit-tails.js`, seed 252, output `whole-fit-tails.out.txt` (first run labelled S252, a number another chat had taken; rerun with the label changed, same numbers).
  *Seen before:* the same worlds with seed 77 (48 cells, also 300 cohorts and claims of one size) and a computed many-cohort limit (40 and 16 worlds, 400 000 cohorts); scripts not kept, same pattern. No world was dropped for its result.
  *Worlds:* 2 or 20 claims a year on average over cohorts (median 0.61 of that), 3 or 8 years, 10, 30, 100, 200 cohorts, one claim in ten 5 times as large or one in a hundred 30 times; gamma levels, no correlation. 1500, 500, 120, 40 portfolios.
  *Result,* error in % of Bühlmann–Straub's: rare large claims, 2 a year: default 72 ± 6, 102 ± 4, 141 ± 4, 156 ± 5 at 3 years and 103 ± 3, 132 ± 3, 141 ± 4, 144 ± 9 at 8; with eq. (39) 73, 83, 95, 101 and 87, 98, 101, 102. The default's `τ̂²` was 3 to 54 % of the true one. All other cells: default 98 to 109.
  Own variances mostly (`corrBS/1`'s weights, eq. (39)): 92 to 108 with rare large claims, 101 to 154 with mild ones. One pooled variance with MINQUE: 99 to 111.
  *Post hoc:* `poolw`, the MINQUE step with weights from the pooled variance: 69 to 104, like eq. (39).
  *Left out:* portfolios where a fit failed, for all fits: 47, 2, 6, 66, 1, 1, 4 of about 1500 in the 10-cohort cells (one of 500 at 30 cohorts). A reviewer found the failures come from the own-variance fit; keeping them did not change the picture (77 ± 3 instead of 72 ± 6 at 10 cohorts, 3 years, fresh draws).
  *General:* yes: Finding 202 (a) to (c) for a fixed pull and many cohorts; the sizes are these worlds'.
- S255. *[simulation; protocol committed (3e63f4e) before any run that shows a comparison]* **When does modelling a shock that must be estimated from few years beat Bühlmann–Straub?** (2026-12-28; Findings 203, 204). `runs/estimated-corr.js`, output `estimated-corr.out.txt`; reference `S255, seed 255, engine 3e63f4e`.
  360 worlds: 10, 30, 100 cohorts; 3, 5, 10 years; credibility 0.3, 0.7; normal or skewed (one bad year in ten); no shock, or `ρ` = 0.1, 0.5, 2 with loadings equal, same sign or mixed. No draw left out. Score: relativities, in % of `BS/1`; better / worse = beyond 2 SE.
  **By the rule fixed beforehand, always fitting a shock (`fac`) fails.** Main worlds = loadings not equal, `ρ ≥ 0.5`, 30 cohorts or more, 5 years or more.
  | against the year effect `BSy/1` | main, 64 | no shock, 36 | equal shock, 108 | 10 cohorts, 120 | all, 360 |
  |---|---|---|---|---|---|
  | `fac`, always fitted | 41 / 9 (limit 6) | 0 / 33 | 0 / 100 | 6 / 78 | 61 / 219 |
  | `see`, fitted when it shows | 49 / 2, mean −19.8 | 0 / 3, mean +1.4 | 0 / 12 | 14 / 8 | 85 / 23, mean −4.7 |
  | `two`, stricter | see output | see output | see output | see output | 33 / 0, mean −1.9 |

  P1 passed: `BSy/1` against `BS/1` in the 72 equal-shock worlds with `ρ ≥ 0.5`: 66 / 0, mean −25.4; at `ρ = 0` +0.2. P2 failed as above. **P3 missed in part:** `see` loses 1.4 % on average without a shock, but 40 % (± 25) in one skewed world with 10 cohorts (limit 3 %); it loses to `fac` in 7 of the 64.
  P4 passed: stated over true error of the total off by more than 3 SE in 2 of 360 worlds. Bühlmann–Straub's own statement: 1 to 30 % of the true error with equal or same-sign shocks, `ρ ≥ 0.5`. True total above the 95 % `t` limit: about 5 % for normal data, 30 to 58 % for the skewed same-sign shock, 6 to 12 % for mixed signs.
  *The other package fits against `BS/1`, all worlds:* `corrBS/3` 310 / 2 (mean −10.0), `BLUP/3` 306 / 2 (mean −11.1).
  *Post hoc (sceptic, a rerun of the same script with per-world output, not kept):* `see` against `BLUP/3`: main 47 / 5 (same sign 17 / 5 of 32, mixed 30 / 0); all 113 / 103; without a shock 0 / 23 of 36. So the strongest rival is the package's own one-correlation fit, not `BSy/1`.
  *Limits.* One shock; volumes equal over the years; normal levels; every score is an average over a world. `fac` was changed after a rough prototype on other worlds (in the protocol).
  *Tried:* three rules for the shock, one seed per world, one run. *General:* partly: the borders and the many-cohort limit in Finding 203, the unbiased spread in 204; no statement about `see`.
- S256. *[numerical check of formulas; no comparison of methods, no protocol]* **Do the by-hand formulas of Findings 203 to 205 hold?** (2026-12-28). `runs/estimated-corr-checkA.py` (rates), `runs/estimated-corr-checkC.py` (total and limit), written by two agents that saw the claims and not the derivations; outputs `estimated-corr-checkA.out.txt`, `estimated-corr-checkC.out.txt`.
  Exact cost of ignoring: holds in 6,000 random worlds to 1e−13. The one-step formula: holds; **its shortened border `1/(T − 2)` is false** (4,266 of 8,685; the reverse error 17 of 20,000). Year-effect border: holds without the cut; with it Bühlmann–Straub wins at every shock tried for `τ²` = 0.02 and 0.1 (8 cohorts, 3 years).
  Average squared sample correlation `1/(T − 1)`: holds. Many-cohort limit: holds if the shock moved in the window, not uniformly. Total and limit: hold with the conditions now written in the note (three years for unequal volumes, unknown mean, normal shock for the floor).
  *Limits.* The first runs were in scratch; the scripts were trimmed and run again for the saved output. *General:* no: a check of statements that are general.
- S254. *[simulation and real data used before; protocol committed (654fd41) before any run that shows a comparison]* **Should the default (`corrBS/3`) estimate `τ²` another way?** (2026-12-27; Finding 202, S253). `runs/tau-step.js`, output `tau-step.out.txt`; reference `S254, seed 254, engine 654fd41`.
  Same pulled noise variances and `ρ̂` in all; only `τ̂²` differs: the default's MINQUE step (`mq`), the same step with weights from the pooled variance (`pw`, the candidate), eq. (39) (`e39`, `corrBS/2`). 332 worlds, one run, no failed fit. Points = % of the floor's error; in B the floor is the best *linear* rule, so points there and in A are not on one scale.
  **By the rule fixed beforehand neither passes: the default stays.** (1) holds, (2), (3) and (4) fail for both.
  | `pw − mq` | worlds | better / worse beyond 2 SE | mean | range |
  |---|---|---|---|---|
  | B, claim counts, 10 to 300 cohorts | 144 | 143 / 0 | −16.2 | −77.5 to −0.7 |
  | A, S167's grid | 156 | 1 / 81 | +4.4 | −0.2 to +33.9 |
  | C, 30 correlated cohorts | 24 | 0 / 9 | +3.3 | −0.3 to +27.9 |
  | D, S229's | 8 | 0 / 8 | +6.9 | +4.5 to +9.5 |

  B by claims a year for a cohort of mean size (the median cohort has 0.61 of that): −28.8 at 1, −14.5 at 4, −5.3 at 12. With the plain mean over cohorts −9.8 instead of −16.2. `e39`: −15.8 in B (135 better, 0 worse), +5.2 in A and D.
  A: +8.8 where `σⱼ²` runs from 1/16 to 16 times the base, +0.1 where all are equal.
  *Real tables, scaled to the year's total (primary):* `pw` better in 7 of 10, worse in 3; 8 of the 10 differences under 1 %; interval wholly below 0 in three (Belgian motor, one held-out year of overlapping data), wholly above in one (Florida flood paid, +0.8 %).
  *As they are (secondary):* **`pw` is 37 % [16, 92] and 25 % [11, 68] worse on the two flood tables**, where the default has `τ̂²` = 0 in all 14 years. (S237: year effects there are the largest of the ten tables.) Elsewhere within 1 % except general liability (−5.7 %, interval includes 0) and motor cells, loss (−4.7 %).
  *Post hoc, from rounded means:* in B the default 120, Bühlmann–Straub 108, `pw` 104. At 10 cohorts the default beats Bühlmann–Straub (104 against 112), from 30 up it loses (125 against 106). At 1 claim a year `pw` too loses to Bühlmann–Straub in 28 of 48 worlds, so `τ̂²` is not the only weak spot there.
  *Reading corrected by the `sceptic`* (its own small runs, new seeds, up to six worlds each, scripts not kept; exploration). The first reading was "the default wins if the variances differ, loses on claim counts because its `τ̂²` is too low". Both causes were too simple:
  (a) Unequal variances do not decide it: in B `pw` gains more, not less, with two kinds of cohort (noise 1 : 4). What mattered in five of B's worlds is that noise grows with the cohort's level, as claim counts make it: without that link the gap fell from 7 to 28 points to 1 to 6. (Findings 35 and 117 have the matching bias.)
  (b) The whole gap comes through `τ̂²` by construction, but its low mean (0.64, 0.40, 0.32, 0.29 of the truth at 10, 30, 100, 300 cohorts, 1 claim) is only part: multiplying it right closed a small part of the gap. Draws with `τ̂²` = 0 carry 21 to 62 % of it. `pw`'s own `τ̂²` is too high with few cohorts (1.5 at 10).
  (c) Paired: default − Bühlmann–Straub +17 to +48 points in five worlds with 30 or 100 cohorts, all beyond 2 SE. Even with the true `τ²` the pulled variances lost to Bühlmann–Straub at 1 claim and 300 cohorts (119 against 107): the pull itself is the suspect, not tested.
  *Limits.* B is S253's kind of world, where `pw` was thought of: fresh draws, claim laws and cells, not a new setting. A and B differ in more than the noise (volumes, number of cohorts, spread of the levels: about 10 % in A, 50 % in B). The real tables were all used before.
  *Tried:* two candidates, one seed per world, nothing dropped. Before the commit the report was tested with the digits masked (what that showed is in the script's header).
  *General:* no. The question it leaves: a fit that is good both when noise follows the level and when it does not.
- S257. *[real data not used before; protocol committed (3a366d5) before any run that computes a miss or a stated error]* **Does the stated error of a total from the spread of its yearly totals match next year's miss better than the fit's own?** (2026-12-28; Finding 204; goal `notes/estimated-correlation.md` stage 5). `runs/total-spread-murders.js`, output `total-spread-murders.out.txt`; reference `S257, engine 3a366d5, data countymurders.csv 1d185f1a`. No random numbers.
  *Data.* US county murders 1980–96 (PyPI `wooldridge`, from Census and FBI; not checked against them): counties in 38 states, volume population. 453 state-windows of 5 training years and the next year; 263 of 10. Three left out for a year without a murder.
  *Compared.* The same predictor for all (the state's pooled rate), only the stated variance `v` of next year's miss differs: `spread` = Finding 204 (a)'s `Ŝ` plus the spread of one year; `bs` = Bühlmann–Straub's own; `corr` = the package's correlated fit (`corrBS/3`). Score `log v + miss²/v`, lower better; standard error the larger of clustering by state and by year.
  | 5 training years | `spread` | `bs` | `corr` |
  |---|---|---|---|
  | mean log score | −2.62 | 2.20 | −2.56 |
  | inside the 90 % interval (protocol: `t₄` for `spread`, normal for the fits) | 86.5 % | 60.5 % | 73.1 % |
  | the same `t₄` quantile for all (post hoc) | 86.5 % | 70.6 % | 82.8 % |
  | mean `miss²/v` (right = 1; post hoc) | 2.7 | 8.3 | 2.9 |

  **Primary:** `spread − bs` = −4.82 (SE 2.04 by state, 1.18 by year): `spread` better, just past the bar. 10 years (secondary): −8.38 (SE 2.88).
  **Against the list in the protocol.** (1) passed; (2) passed (86.5 ≥ 80 %); **(3) met at 5 years:** `spread − corr` = −0.06 (SE 0.29), no difference seen. At 10 years −0.65 (SE 0.21). With the same quantile the coverage gap to `corr` is 3.8 points (SE 2.1) at 5 years, 4.9 (SE 2.5) at 10.
  *Expected, written before:* `spread` beats `bs` (yes), both too narrow (yes), `spread` under 80 % (**wrong**, 86.5 %).
  *Post hoc* (`total-spread-murders-posthoc.js`, `…-posthoc2.js`, outputs beside them):
  - **The protocol's reading of (3) was wrong.** It said a tie with `corr` would mean the gain comes "from modelling correlation at all". `corr` also has a noise variance per county, `bs` one for all. Raw county variances without correlation: −4.69 against `bs` (`corr` −4.76), `spread − own` −0.13 (SE 0.33) at 5 years, −1.27 (SE 0.44) at 10. `ρ̂` is 0 in 38 % of windows.
  - **Carried by few states:** New York 30 % and Texas 28 % of the summed difference to `bs`; without them −2.13 (SE 0.86). Median difference −0.13; `spread` better in 20 of 38 states. Small states: no difference in score.
  - Coverage of `spread` stays near 86 % without windows that hold a jump of the yearly rate (factor 2); large states 81.9 %, small 91.2 %. By target year 71 to 97 % (`sceptic`, from the main output).
  *Limits.* One data set, crime counts, not insurance. The states share years and the windows overlap: two or three independent stretches, and no error above covers a national swing. The file lacks large counties (Cook, Maricopa, Miami-Dade) and has 13 county-years with no murder in counties that average 10 or more. `v` of `spread` is mostly next year's spread (`Ŝ` is `s²/T` for equal years), so **this tests Finding 204 (a) only weakly**; its assumptions (constant levels, uncorrelated years) are not expected to hold here.
  *Tried:* one data set (chosen from package listings before any value was looked at), two training lengths, three methods in the protocol, two more and several cuts post hoc; nothing dropped. *Review* (`sceptic`, after the first two outputs): stands if reworded; its null check (independent Poisson, constant county rates, 1,359 draws, script not kept): intervals hold 90 / 83 / 88 %, and `spread` scores *worse* than `bs` (+0.59, SE 0.13).
  *General:* no.
- S258. *[numerical; real data, exploration: no protocol]* **Can the Swedish bus data carry an article on credibility on a GLM tariff?** (2026-12-28; Findings 138, 139, 151, 160; `paper/journal/next/tariff-claims.md`.) `runs/tariff-bus.py`, output `tariff-bus.out.txt`; the data are not in the repo (how to get them: the script's header).
  **Data.** `swbusscase` of CASdatasets, by its description the book's (Ohlsson and Johansson 2010, §4.5): 1,542 cells, 666 company codes (the description says 670), 3,012 claims, 1990–98 added up. Exposure must be days, not the policy years it is described as. 281 of 616 cells with claims cost zero or less.
  **Class gap (151): not shown.** Pure premium, `p = 1.5`: `τ̂² < 0` under both tariffs. Severity, `p = 2`: `τ̂² < 0` by area; 0.05 by area and age, negative without company N145. There the plain GLM is already off by area (premium over claims 0.94 to 2.27), more than the loop adds.
  **`τ̂²` after the tariff (138), frequency:** 0.176 against 0.198 with the leverage correction (area); 0.437 against 0.510 (area and age, approximate).
  **One company.** N145 has 27 % of the claims. By area and age the loop, `κ` re-estimated, stops at `τ̂² = 3.81` after 695 rounds, the refit in weights `w(1 − z)` at 1.40; without N145 0.401 and 0.403.
  **One negative binomial GLM? (post hoc)** Not when companies have several age classes: at fixed `κ` = 0.5, 2, 10 the cell-wise fit is 0.67 to 2.4 times the loop's tariff; the loop's limit solves the shared-level likelihood (score below 1e−9). Corrects the advice in 139.
  **Size of the gap (post hoc, by hand):** premium over claims of a class is about `1 − (p − 1)(1 − z)τ²`; against the population equation (equal entities, gamma ratios) within 0.003 at `τ²` = 0.05 and 0.031 at 0.25.
  *Tried:* 3 targets × 2 tariffs, with and without N145 (post hoc), all printed. In a first run the round limit was 20,000; one refit (severity, area and age) never settles, its `τ̂²` going to and fro round zero, so it was cut to 2,000. No standard errors, nothing held out (no calendar year). *General:* the size formula, by hand; the rest is one data set.
- S259. *[numerical; exploration, no protocol; one world, suggested by the table at the end of S258]* **How far off is the loop's tariff, and which rescaling repairs it?** (2026-12-28; Findings 151, 160; `paper/journal/next/tariff-claims.md`.) `runs/tariff-level.py`, output `tariff-level.out.txt`.
  **By hand, first order in `τ²`:** the price is `zy + (1 − z)m'`, so from S258's size formula the resting tariff is `m'/m ≈ 1 − (p − 1)τ²` for every `z`. The extra squared error over the best rule is then about `(1 − z)(p − 1)²τ²` of the best rule's.
  **World.** Crossed 3 × 4 tariff, 1,500 entities per cell, median `z` 0.2, 0.5, 0.8 by factor A, `κ` known, one `τ²`, no trend.
  **Result.** Loop tariff over true, twelve cells: 0.94–0.95 (by hand 0.95) at `p = 1.5`, `τ² = 0.1`; 0.72–0.77 (0.75) at `p = 2`, `τ² = 0.25`. Extra error, % of the best rule's, at `z` = 0.2: 2.1 and 18.0 (by hand 2.0 and 19.8); prices scaled to the total 1.3 and 10.0; *tariff* scaled so that the ratios average to one in the credibility weights 0.0 and 0.6; refit in weights `w(1 − z)` 0.0 and 0.0. At `p = 1` all agree.
  **Limits.** `κ` known, very many entities, `τ²` equal in all classes, `p` and the variance function right: the favourable case for the repairs. Nothing on real data. *Tried:* 3 powers × 2 level variances, all printed. *General:* a target, not a result: that the refit is consistent and the loop is not, for any tariff.
- S260. *[numerical; protocol committed before the first run]* **Is the loop's tariff too low by one factor, and what repairs it?** (2026-12-28; Finding 206; proofs `notes/tariff-factor-proofs.md`.) `runs/tariff-factor.py`, output `tariff-factor.out.txt`.
  **A, bound for any law:** 20,000 random discrete laws, no violation; attained for `p = 2` by the two-point law. **B, gamma laws:** exact at `z = 1`; the protocol's bar against "about one factor" (a spread over `z` of more than a third of the loss) is **passed at `τ² = 0.5`** for all three `p` (`p = 2`: 0.677 to 0.500), not at `τ² ≤ 0.25`.
  **C, unequal `τ²`; D, wrong `p`:** the relativities are wrong, in C one cell is too high (up to 1.059), and scaling the tariff does not repair it; the refit gives 1. **E, entities in two classes:** loop 0.91 and 0.82 at `τ² = 0.2` (first order 0.90, 0.80), both refits 1 within sampling error.
  **F, finite samples**, `σ²`, `τ²` estimated in every round, 200 replications. Refit minus loop, extra error in % of the best rule's (se): 50 per cell −1.15 (0.17), −2.52 (0.23), −4.98 (0.31), −11.13 (0.37); 10 per cell −0.48 (0.40), −0.95 (0.45), −2.71 (0.72), −5.41 (0.87); 3 per cell 0.27 (0.60), **+3.85 (1.15)**, −0.33 (1.14), −1.36 (3.08) (`p`, `τ²` = 1.5, 0.1; 1.5, 0.25; 2, 0.1; 2, 0.25). Against scaling the tariff no difference in any world at 50 per cell (−0.03 to 0.03, se 0.02 to 0.10): **by the protocol this counts against the refit**. Against scaling the prices −0.55 (0.13) to −5.92 (0.29) there. 7 of 2,400 loop fits did not converge in 500 rounds; all kept.
  *Tried:* everything in the script, all printed. Two commits before the first run: scipy was missing and its solvers were replaced by numpy ones, nothing else changed. *Limits:* `τ²` equal in all classes and `p` right in F; gamma laws; no real data. *General:* yes, Finding 206 (a) to (c), (e) for any law.
- S261. *[exploration, no protocol; formulas derived by hand first]* **Leave a shared term out, estimate it freely, or give it credibility?** (2026-12-28; Finding 124; `paper/journal/next/article4-claims.md`.) `runs/three-choices.py`, output `three-choices.out.txt`. **A.** 1,000 random worlds (8 to 15 cells, 1 to 3 levels, any `K`, `G`, design and target loading): largest relative mismatch 5·10⁻¹³ or less for all three errors. **B.** Working covariance `cG`: no loss against leaving out for `c ≤ 2` (123 losses at `c = 4`), none against free for `c ≥ ½` (656 at `c = 0.2`); the pattern of `G` was always right, and `G` non-singular. **C.** Three made-up tables of 40 cohorts and 5 levels, one draw of volumes each: an illustration only. *Tried:* one version of the script. *Not done:* fitted `G`, real data.
- S262. *[exploration; the expectation written in the script before the run]* **Always fit, or test first, with skewed claims?** (2026-12-28; Finding 129, article 2 question 1; `notes/switch-skewed.md`.) `runs/switch-skewed.py`, output `switch-skewed.out.txt`.
  **World.** Independent cohorts, known noise variances, gamma levels and noise of skewness 2.8; volumes equal, 1:10, and 1:1000 (the last weighted by volume); 100, 1,000 and 10,000 cohorts; `h` 0.25 to 1.5. Error: the actual squared error, cross term included.
  **Result.** Ratios move towards the normal-data limits, slowly: equal volumes, `h = 1`, always fitting 0.23, 0.56, 0.72 (0.04) against the limit 0.76; testing at 5 % with a robust standard error 0.44, 0.92, 1.15 (0.03) against 1.21. With volumes 1:1000 still 0.59 (0.03) at 10,000 cohorts. The test is better at `h` = 0.25 and, narrowly, at 0.5, and worse at 1 and 1.5, in every portfolio; the limit's border is 0.51.
  **Proof** by hand for the sum weighted by volume, reviewed and repaired the same day (the note). **Against us.** The first-order cross term written down before the run (+0.53 for the fit at `h` = 1, 100 cohorts) does not describe finite portfolios: prices there are *below* the limit. *Tried:* one version; part 2 was added after a first look at part 1. *Not done:* estimated noise variances, correlated cohorts, single cohorts.
- S263. *[simulation; protocol committed before the saved run, but not blind: the case was found by the `sceptic` review of article 2 and seen in two scratch codes]* **Skewed claims: the border 0.84 can fail for one very small cohort, also among independent cohorts** (2026-12-28; Findings 129, 207; article 2, Remark 4.2). `runs/tiny-cohort.py`, output `tiny-cohort.out.txt`.
  **World.** Half the cohorts have noise variance 10 and gamma noise (skewness 2.8), half variance 1 and normal noise; normal levels, known variances, `h` = 1; the target's volume tends to zero, so its rate is the estimated portfolio mean.
  **Result.** Price over gain 1.61 (se 0.01), 2.07 (0.08), 2.38 (0.27) at 100, 1,000, 3,000 cohorts, nearly all from the cross term; normal noise 0.69 (0.01), 0.66 (0.12). Gamma noise in all cohorts turns the sign: −0.22, −1.18. The protocol's condition (above 1 by more than two standard errors at 1,000 and 3,000) is met.
  Part B: S262's equal cohorts in the unit `s²Σπ²`: `h` = 1, always fitting 0.34, 0.64, 0.71 (0.03) at 100, 1,000, 10,000, limit 0.76; 5 % test 0.63, 1.04, 1.16; average 0.69, 0.89, 0.96. S262's price with volumes 1:1000, `h` = 1.5, 10,000 cohorts (0.62) is 0.71 in this unit (exact factor 1.142).
  *Heuristic, not proved:* the cross term over the gain is to leading order `2[Σ Qⱼⱼaⱼbⱼκ₄ⱼ + s·sd(X)·sd(e)·r₁r₂φ(h)]/(h²s²Var X)`, `r₁`, `r₂` the correlations of `τ̂²` with the step `X = a'x` and with the best rule's error `e = b'x`; it grows like `√J` for fixed `r₁r₂`. It gave 0.99, 1.40, 1.67 where a scratch simulation had 0.84, 1.18, 1.42.
  *Tried:* `h` = 1 only, these three laws, two volumes. *General:* refuted in general (that skewed claims leave each cohort's border alone); how small a cohort must be is open.
- S264. *[exploration, no protocol]* **Numbers behind the twelve candidates of `notes/next-goal.md`** (2026-12-28; `runs/next-goal-checks.py`, seed 264, script 7f6c92e, output 503a29b). Written after subagents had reported most of these numbers and after scratch runs of parts A and D, in separate code. No method is ranked and nothing is claimed as new.
  **A, one group-year grows** (equal volumes, 5 years, normal data, usual estimators): the group's own rate falls somewhere in 62 of 192 portfolios with 10 groups, 145 of 200 with 30, 200 of 200 with 100, but at the turning point that year is 6, 10 and 21 times the average (medians).
  **B, portfolios as drawn** (compound Poisson, lognormal sizes, 150 per number of groups, those with `τ̂²` > 0 counted): a tiny extra amount in some cell lowers the group's own rate in at most 14 of 129 (11 %) without a cap on single claims, at most 3 of 119 (2.5 %) with a cap at 10 times the mean, and 0 to 3 of about 150 with sizes of cv 1.
  **C, equal levels merged by least squares** (normal, `σ²` known): true error over the stated one 2.1 (5 groups into 2), 3.9 (20 into 5), 7.1 (20 into 2), 9.5 (50 into 5), 16.6 (50 into 2).
  **D, best plain average of the last years with its best weight, against the best linear rule, moments known:** largest ratio found by random search 1.10 to 1.13 for one fading drift and equal volumes, 1.24 for up to three drifts at 10 years, 1.18 with volumes within a factor 3. Lower bounds of the maximum, not maxima; a scratch optimizer found up to 1.25 and 1.29 (volumes within a factor 10).
  **E, new rate = 0.3 × five-year average + 0.7 × current rate:** weights 6.0, 10.2, 13.1, 15.2, 16.6 % for the five years, newest first, then 11.6, 8.2, … %.
  **F, `z = N/(N + K)` from actual counts:** the total comes out 0.25 to 2.5 % too high for the three pairs tried, (n, K) = (20, 20), (20, 100), (100, 100). *Corrected 2026-12-29:* this said "n and K 20 to 100"; a reviewer found 0.14 % at (100, 20).
  **G, falling towers:** the rule in the note agrees with 20,000 random cases.
  *Tried:* only these settings; the scratch runs of A and D used other draws and gave the same picture. *General:* no Finding; the short hand arguments are in the note, credited to the sources that make them short steps.
- S270. *[protocol first; one check post hoc]* **A steady pull weight that also works with 2 and 3 years?** (2026-12-29; `runs/steady-pull-short.js`, protocol 556c498, seed 270; `notes/switch-estimated-noise.md` 5g.)
  Two candidates, both equal to `corrBS/4` from 4 years on. `corrBS/5` (main): with fewer years the excess spread that the volumes do not explain is called true. `skew` (option `vcW: 'within-skew'`, no named fit): the same after taking off the kurtosis that the skewness implies if claims are compound Poisson. 482 worlds, ten real tables; short (2, 3 years: 252 worlds) and long (4 or more: 230) judged apart. **Neither passes, in either half.**
  *Short, `corrBS/5` - `corrBS/3`, points of the floor:* steady (mean weight moves by at most 0.079 at log-range 0.2; `corrBS/3` 0.47). (Nearly) equal volumes, normal, gamma, Lomax noise: better in 49, worse in 0 of 80, mean -19.2. Other worlds: mean +0.6. Real tables: no visible difference. **Against it:** claims with the same true variance for all cohorts (block B): better in 7, worse in 25 of 72, up to +38.8 +- 9.5 (100 cohorts, 3 years, 4 claims a year, rare large ones, equal volumes); 8 worlds beyond the 5-point limit, all with equal volumes and 30 or 100 cohorts; mean +2.20 over the 92 worlds with skewed noise and equal variances (limit +1). Criteria 3 and 5 fail. In those 8 worlds `BS/1` beats both (mean error 104 to 118 % of the floor against 121 to 141 and 137 to 180).
  *Short, `skew`:* passes on the equal-variance criterion (-0.35) and is better than `corrBS/3` in 15 of 36 claim worlds with 3 years, worse in 0; but it cannot help with 2 years (three bad worlds), loses 19.4 +- 8.4 in the thesis's shape with rho 0.9, and moved by 0.11 in one portfolio (limit 0.1). Criteria 0 and 3 fail.
  *Against `corrBS/4`:* `corrBS/5` is better by 50 points on average with (nearly) equal volumes, and worse by up to 75 in the claim worlds. *Why no rule wins:* with 3 equal-volume years the variances and yearly terms hold no information that tells true spread from kurtosis (`withinCoef`: determinant 0), so each rule is a bet, and each loses where the other is right.
  *Long (S268's worlds, new draws):* "4 years or more is fine" was post hoc and **fails here**. Better on average again (equal volumes -9.4: better in 35, worse in 3 of 82; others -0.7, but in block A, 8 cohorts with volumes that differ, worse in 24 of 48, by at most 2.5). But the same two worlds are bad again (thesis's shape, rho 0.9, 5 years +13.9 +- 7.9; 100 cohorts, one claim, rare, 9 years +14.8 +- 7.1), so those losses are real; the workers' compensation table has its whole interval above 0 (by less than 0.005 %: no practical size); and criterion 0 fails: with 5 years and log-range 0.2 the mean weight moved by up to 0.18, above 0.1 in 2 of 100 portfolios.
  *Post hoc (`steady-pull-posthoc.js`, 500 more portfolios):* above 0.1 in 3, largest 0.138. So S268's "at most 0.097" was luck. `corrBS/3` exceeds 0.1 in about half.
  *Small factors (F, 3 years, equal volumes, skewed):* `corrBS/5` gives exactly `corrBS/3`'s rates: volumes equal to the last digit make `corrBS/3`'s determinant 0, and its guard then calls all the spread true too (same weights in 80 of 80 draws, scratch check). Price over gain up to 6.58; `skew` 2.38; `corrBS/4` and `BS/1` at most 0.69.
  *Protocol, what went differently:* the 3-draw trial left minus signs readable (in the protocol). The first start was stopped by the save tool's 600 s limit before printing anything; rerun unchanged. The real-data design was split by years of history, so the long half has six tables, not ten. One draw of 246,800 lost: a portfolio without any claim, on which all correlated fits stop.
  *Not tried:* portfolios where only some cohorts have 4 years. *General:* the indeterminacy at 3 equal volumes is by hand; all comparisons are simulated.
- S268. *[protocol first; the split by years post hoc]* **Can the pull of the noise variances be made steady without losing accuracy?** (2026-12-29; `runs/steady-pull.js`, protocol fd9066d, seed 268; `notes/switch-estimated-noise.md` 5g.)
  Two candidates, both judged by the same rule. `corrBS/4` (main): the kurtosis from the yearly terms inside each cohort, unbiased from 4 years on whatever the volumes; with 3 years or fewer the rule of the second. `vol`: the volumes only, and the pooled variance when they do not tell. 290 worlds, 10 real tables.
  *Steadiness:* other units, volume units and order change no weight of `corrBS/4` by more than 1e-13 (`corrBS/3` with exactly equal volumes: up to 0.62). Two random draws of nearly equal volumes (log-range up to 0.2) change the mean weight by at most 0.097, against over 0.1 in 46 to 57 of 100 portfolios. `vol` misses this criterion by a hair (0.104 in one portfolio).
  **Against `corrBS/4`:** with volumes over a range of 2.7 or 10 and 5 years its mean weight moved by more than 0.1 in 45 and 14 of 100 portfolios, `corrBS/3`'s in 20 and 2. (There the own variances themselves change with the volumes, so some change is right.)
  *Accuracy, `corrBS/4` - `corrBS/3`, points of the floor:* (nearly) equal volumes better in 36, worse in 31 of 118, mean +2.6 (-61 to +117): criterion 1 fails on the mean. Other worlds +2.1: criterion 2 (at most +1) fails. 31 worlds worse by more than 5 at the lower end: criterion 3 fails. Real tables: worse in 3, better in 5, but two whole intervals above 0 (by at most 0.05 %): criterion 4 fails. **It does not pass.** `vol` fails all five, +31.9 and +7.3.
  *Post hoc, by years:* 3 years, +29.6 (equal volumes, 36 worlds) and +13.4 (others, 24), never better: there the pooled rule steps in, and it costs most where the variances truly differ by a factor 256. 4 years or more: -9.2 (82 worlds; better in 36, worse in 4) and -0.2 (116; better in 28, worse in 27). 29 of the 31 bad worlds have 3 years; the other two are the thesis's shape with rho 0.9 and 5 years (+17.7 +- 7.0) and 100 cohorts with one claim a year and rare large ones (+17.6 +- 9.1).
  *Eq. (39) with the total kept (`corrBS/4`'s variances), small factors (F, 32 worlds):* price over gain at most 0.71, below 1 in every world, where `corrBS/3` reached 5.95 and `corrBS/4` alone 1.59; against `BS/1` better in 24, worse in 1. Also better than `corrBS/3` in 34 of 36 claim-count worlds (mean -20). But it is worse than `corrBS/3` in 143 of the 222 other worlds of E, A, C and D (mean about +20, up to +164): a rule for small factors, not a default. `corrBS/2` with the total kept does the same.
  *Not tried:* another rule for 3 years, such as calling all the excess spread true when the volumes do not tell. Choosing it now would be choosing after seeing the result; it needs its own protocol and fresh draws. *General:* the unbiasedness is exact by hand and tested on a two-point law, not in Lean; the comparisons are simulated.
  **Corrected by S270 (2026-12-29):** the steadiness criterion held here by luck: on other draws `corrBS/4`'s mean weight with 5 years moves by up to 0.18, above 0.1 in 5 of 600 portfolios. The post hoc split by years did not pass its own protocol: the mean gain from 4 years on holds, but so do the two bad worlds.
- S267. *[protocol first; explorations post hoc]* **Does "always fit" survive when each noise variance is pulled to the pool?** (2026-12-29; `runs/switch-pulled-noise.py`, `runs/switch-pulled-noise.js`, protocol 3c94446, seeds 267 and 26700 on; Finding 208 (c); `notes/switch-estimated-noise.md`, section 5.)
  *Formula weight, equal volumes*, 12 worlds, `h` = 1, 100 to 10,000 cohorts: normal claims as with one variance; skewed claims, default form, up to 692 times the gain; neither criterion against the derivation met. *The package*, 36 worlds (8 of them, with mean factor 1.00, do not exist), 30, 100, 200 cohorts: with claims at `h` = 1 `corrBS/3` 0.14 / 1.43 / 2.42, `BS/1` 0.09 / 0.45 / 0.51, total kept −0.02 / 0.26 / 0.37. **The criterion against** ("no worse than `BS/1` with claims at 200 cohorts") named no `h`: not met at 1 and 2, met at 4, where `corrBS/3` is better by 0.03 to 0.04.
  *Explorations, no protocol:* `switch-noise-limits.py` (borders by formula, 12 worlds of S267 and 20 of very uneven variances), `switch-pull-rare.py` (exact, 60 laws, 6 with no border; written after a reviewer had found such laws), `pull-equal-volumes.js` and `pull-near-equal-volumes.js`: with exactly equal volumes the same portfolio in other units gets another weight in 173 of 200 cases and other rates (median change 0.31 of their spread); with nearly equal volumes the weight hangs on tiny volume differences.
  *Not run:* eq. (39) with the total kept in the package. *General:* the failure by hand for equal volumes; the rest simulated.
- S266. *[protocol first]* **Always fit or test first when the noise variances are estimated from the same skewed claims** (2026-12-29; `runs/switch-estimated-noise.py`, protocol 7a8fac6, seeds (266, part, configuration); Finding 208 (a), (b); `notes/switch-estimated-noise.md`, section 4.) The first start used one core and was stopped unread; only the parallel running and the seeds changed before the run.
  *Pooled scale:* always fitting at `h` = 1 costs 0.03, 0.32, 0.63, 0.74 (0.02) at 30, 100, 1,000, 10,000 cohorts, limit 0.76; test worse at `h` ≥ 0.84, better at 0.25. *Own variance:* see the index row. At 100 cohorts and `h` = 2 it still beats the average.
  *Against, and errors:* the printed limits of the repaired fit (part 3) are wrong (divided by `h²`); by them a protocol criterion was triggered; corrected *post hoc* in the note. Part 4, one very small cohort: 0.62 (0.06), 2.17 (0.37), 3.86 (0.92). Printed zeros at 30 cohorts are worlds that do not exist.
- S265. *[protocol first, one part post hoc]* **Does a real claim ever lower its own group's rate enough to matter?** (2026-12-29; `runs/claim-lowers-rate.py`, protocol 00e39cb, seed 265; candidate 5 of `notes/next-goal.md`). Bühlmann–Straub, every variance from the same claims; take away a group's largest claim, fit again, and see if its own rate is higher.
  **Result: it counts against the candidate, as the protocol defined it.** Share of 1,000 portfolios with a rise of at least 5 %: at most 0.2 % in each of the 27 worlds with single claims capped at 10 times the mean, and at most 0.2 % in the 27 without a cap (the border was 5 %). Any rise at all: at most 0.9 %. With 50 claims a cell: none. Largest single rise 22.5 %.
  **Hand formulas** (part H): exact slope for equal volumes, 0 mismatches in 14,642 tables; noise variance not computed from the claim, volume-weighted average, any volumes: 0 falls in 20,000; limit of `z` for one huge year, 0 mismatches in 5,000. With the noise variance taken from the other groups a rise of 1 % never occurred, any rise in at most 0.2 % (credibility-weighted average, outside the proof).
  *Post hoc* (`runs/claim-lowers-rate-any.py`, 16 of the worlds, 500 portfolios each), because a reviewer's scratch runs had 2 to 7 %: with **any** claim taken away, some rise in 0.2 to 8.6 % of portfolios, at least 1 % in at most 2.0 %, at least 5 % in at most 0.4 %. The reason I wrote in that script before running it (claims in a group's good years) is wrong: they are 0 to 11 % of the cases. The rest are claims other than the largest, in years above the group's own mean.
  *Tried:* sizes with cv 3 only, one spread of volumes and of levels, standard fit only. *General:* the exact condition is in the note; no Finding.

- S269. *[protocol first; two checks post hoc]* **The year-aware factor on LGPIF with the entity levels taken out** (2026-12-29;
    `runs/lgpif-glm-levels.js`, protocol 821f09a, bootstrap seed 20261130; S99's saved output untouched).
  **The choice the finding left open.** Its formula and the Lean statement use one metric `V_t` (noise only) for `χ²` and `Q`.
    S99 takes `χ²` in the pooled entity-clustered sandwich `V_p` and `Q` in each year's sandwich. Three terms were fixed before the
    run: **A** (primary) `τ̂²·tr(V_p⁻¹LLᵀ)`, the metric of `χ²`; **B** the same year by year in `Q`'s metric; **C** no `τ̂²`, the
    cross-year covariance of each entity's scores. `τ̂²`: Bühlmann–Straub on the total relativities, volume `w μ^{2−p}`.
  **Result.** `τ̂² = 0` in all six fits (all years, five folds), so A = B = γ_Q: 0.553 on all years, 0.36–0.75 per fold; held
    out unchanged (split 98.9, alone 100.2). Against γ CV (98.4 / 99.8): +0.48 ± 0.65 and +0.48 ± 0.68, by held-out year
    −1.97, +0.15, +0.15, −1.03, +2.09: no difference seen. C is **negative** (−7.0 on all years, −8.3 to +0.1 per fold), so it
    raised γ (0.644; folds 0.47–0.75), against the protocol's "the repair can only lower γ"; held out C − γ_Q = −0.02 ± 0.10
    (split), C − CV +0.46 ± 0.70. The protocol's line against the repair (A worse than γ_Q by 2 SE) could not trigger.
    Check before reading: the recomputed `χ²` matches S99's (asserted) and γ_Q's rows equal S99's (100.2, 98.9).
  *Post hoc* (`runs/lgpif-glm-levels-posthoc.js`). The zero is a truncation: the one-layer estimate before it is −0.6 to −6.5
    (3 exponents, 6 fits), noise of a heavy-tailed total and no sign that levels are absent. At S148's values (0.031 / 0.058 /
    0.083) version A gives 0.544 / 0.537 / 0.531 on all years and lowers no fold by more than 0.030; lowering γ by 0.05 takes
    `τ² ≥ 0.14` (0.19 on all years).
  **S148's `λ̂` (0.03–0.08) is positive only through the projection** of the 3×3 layer matrix to positive semidefinite: before
    it, `1ᵀΛ1` is the negative one-layer number. Read them as upper figures, not estimates; its conclusion (small `z`) stands.
  **Limits.** Same data and folds as S97–S99 and S148, already seen; entity-clustered SE ignores shared year shocks; `Q` and `χ²`
    stay in different metrics, so the theorem does not cover S99's γ_Q exactly; no per-block factor. Three terms and two post
    hoc checks were run, nothing dropped.
  *General:* none: one data set. Finding 55 (D) keeps its statement.
- S271. *[simulation; protocol committed before the run]* **The exact interval for `k` (Harville and Fenech 1985) does not keep its 95 % on skewed claims** (2026-12-30; `notes/simulation-claims.md` row 4). `runs/k-interval.js`, output `k-interval.out.txt`; reference `S271, seed 2701, engine dcbd66c`.
  Eight laws (one all-normal control, three additive with skewed levels or noise, four compound Poisson), `J` = 5 to 160 cohorts, 5 years, volumes over a factor 30, median `z` 0.2, 0.5, 0.8: 120 worlds, 20,000 draws each; `E.kRange` (B = 1000) on the first 4,000 where `J` ≤ 40 (96 worlds).
  *Control:* all-normal worlds 94.8 to 95.2 %; `kRange` there at 20 cohorts, `z` = 0.5: 87.1 %, as S225.
  PRIMARY: **against the idea.** Below 93 % by more than 2 SE in 31 of 63 skewed worlds with `J` ≤ 20 (range 75.6 to 96.3 %). At 20 cohorts and `z` = 0.5: exponential levels 89.6, gamma noise 93.1, both 88.8, claims with lognormal size 91.5, Pareto size 89.4, lognormal levels and size 81.5, fixed claim size 94.4 (normal control 95.1).
  *The guess in the protocol held* in most skewed worlds: coverage falls as `J` grows and does not return (`z` = 0.8, 160 cohorts: 56.1 to 88.4 %). The exceptions: gamma noise with normal levels at `z` = 0.2 and 0.5 (about level in `J`), and fixed claim size with level cv 0.3 (93.3 % or more everywhere).
  *Against `E.kRange`:* it is below 93 % in all 96 worlds (63.3 to 92.8 %). On the same draws the exact interval covers more beyond 2 SE in 70 worlds, `kRange` is nearer 95 % beyond 2 SE in 16 (all at 20 or 40 cohorts; the second criterion is also met), no difference seen in 10. With 5 cohorts the exact interval is higher in all 24 comparisons, with 10 in 20 of 24 and lower in none.
  *What the ranges say at 5 cohorts:* at `z` = 0.5 the exact one has no upper end for `k` in 67 to 77 % of draws and spans 0.82 to 0.85 of the scale of `z`: it says almost nothing, which is the honest width.
  *Post hoc:* coverage is mostly worse at larger `z`. The fixed-size world also has a noise variance that moves with the level and covers about 94 %, so at level cv 0.3 that alone did little; the study does not otherwise separate level skew from level-dependent noise.
  *Run:* first as "S270" (a number already taken), then again as S271 with the same code and seed. The saved output (engine dcbd66c) equals the first run line for line apart from the reference line. Nothing dropped, one seed.
  *Limits:* equal numbers of years, one spread of volumes, no common year effect, laws chosen by us; no real portfolio.
  *General:* open. Target, not proved: with normal noise, equal volumes and levels of non-zero excess kurtosis, the coverage of the normal-theory interval tends, as `J` grows, to a limit other than 95 %.

