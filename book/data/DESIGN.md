# The simulated portfolio: design, version 3

Written and committed on 2026-12-29, **before** the script was run and before any observation was looked at. Only exact moments (variances, credibility
factors), which follow from the design and not from the draw, were computed while choosing it.

Version 2 (seven new columns, for chapter 5) was written and committed on 2026-12-31, **before** the script that draws them was run. When it was chosen, the draw of
version 1 had been seen and used in chapters 1 to 4; no value of `yearly`, `group` or `group2` had been drawn with the seed. No column of version 1 changes.

Version 3 (one new column, `rshock`, for chapter 6) was written and committed on 2027-01-02, **before** it was drawn. When it was chosen, the draws of versions 1 and 2
had been seen; no value of `rshock` had been drawn with the seed. No earlier column changes.

## What it is
Ten cohorts, six years. An observation is a claims cost per policy-year, in euros. Volumes are in thousands of policy-years.
Every observation is a mean plus error terms, and every term has its own column:

    Y = mean + level + noise [+ shock] [+ yearly] [+ group [+ group2]] [+ rshock]

A chapter says which columns it uses. Chapters 1 and 2 use `level` and `noise`; the second half of chapter 3 and chapter 4 also use `shock`.
Chapter 5 takes one new term at a time, never `shock`:

| Part of chapter 5 | An observation |
|---|---|
| unequal histories | `mean + level + noise + yearly`, in the years `first` to `last` |
| groups (regions) | `mean + level + noise + group` |
| crossed levels (region and type) | `mean + level + noise + group + group2` |

`level` keeps its variance and is then the part that a cohort has alone.

Chapter 6 (common shocks) also takes one new term at a time, never `yearly`, `group` or `group2`:

| Part of chapter 6 | An observation |
|---|---|
| a shock that is the same for all | `mean + level + noise + s_t`, where `s_t` is the `shock` *of cohort 1* in that year (its loading is 1), added to every cohort |
| the same with a short history | the same, in the years `first` to `last` (only cohort 1 is cut, to years 5 and 6) |
| loadings | `mean + level + noise + shock` |
| a shock in one region | `mean + level + noise + rshock` |

`s_t` is read from cohort 1 and not computed as `shock` divided by the loading, which would differ in the last decimal.

| Column | Symbol | Law | Variance |
|---|---|---|---|
| `mean` | `mu` | 200, the same everywhere | 0 |
| `level` | `a_j` | `tau * (G4 - 4)/2`, one draw per cohort | `tau^2 = 900` |
| `noise` | `e_jt` | `sigma/sqrt(w) * (Gk - k)/sqrt(k)`, `k = 2w`, one draw per cell | `sigma^2/w`, `sigma^2 = 9000` |
| `shock` | `lambda_j s_t` | `s_t = omega * (G4 - 4)/2`, one draw per year | `lambda_j^2 omega^2`, `omega^2 = 400` |
| `region`, `type` | labels, 1 to 3 and 1 to 4 | given | |
| `first`, `last` | the years the cohort is observed in the section on histories | given | |
| `yearly` | second part of `e_jt` | `sigma_0 * (G4 - 4)/2`, one draw per cohort and year | `sigma_0^2 = 300` |
| `group` | level of the region, `g^(1)_k` | `gamma_1 * (G4 - 4)/2`, one draw per region | `gamma_1^2 = 450` |
| `group2` | level of the type, `g^(2)_m` | `gamma_2 * (G4 - 4)/2`, one draw per type | `gamma_2^2 = 200` |
| `rshock` | shock of the region in that year, `s_kt`, loading 1 | `omega_r * (G4 - 4)/2`, one draw per region and year | `omega_r^2 = 600` |

`Gk` is a gamma variable with integer shape `k` and scale 1, a sum of `k` exponential variables. All terms are skewed to the right and centred; all draws are independent.
Skewness is `2/sqrt(k)`: 1 for the level, the shock, the yearly part, the group levels and the region shock, and up to 2 for the noise of the smallest cells. So `kappa = sigma^2/tau^2 = 10` (thousand policy-years).

## Why these values
- `kappa = 10` and the totals 40, 10 and 2.5 of cohorts 1 to 3 over years 1 to 4 give the factors 0.8, 0.5 and 0.2, so the corner (three cohorts, four years) can be done by hand.
- Skewed terms, so that no example suggests that the theory needs normal data.
- The noise shape grows with volume, as it does for a sum over many policies. Level plus noise is at least `200 - 60 - 134.2 > 0` (with `yearly` or the group levels no such bound holds; see below).
- The shock hits cohorts with different strength (`lambda_j` 0.5, 1 or 1.5) and does not shrink with volume. A standard deviation of 20 euros is a tenth of the mean.

## Volumes (thousand policy-years) and loadings
| Cohort | Y1 | Y2 | Y3 | Y4 | Y5 | Y6 | lambda |
|---|---|---|---|---|---|---|---|
| 1 | 8 | 9 | 11 | 12 | 13 | 13 | 1 |
| 2 | 2 | 2.5 | 2.5 | 3 | 3 | 3.5 | 0.5 |
| 3 | 0.5 | 0.5 | 0.5 | 1 | 1 | 1 | 1.5 |
| 4 | 20 | 20 | 21 | 22 | 22 | 23 | 1 |
| 5 | 5 | 5 | 4.5 | 4 | 4 | 3.5 | 1.5 |
| 6 | 1 | 1.5 | 1.5 | 2 | 2 | 2.5 | 1 |
| 7 | 3 | 3.5 | 4 | 4 | 4.5 | 5 | 0.5 |
| 8 | 0.5 | 1 | 1 | 1.5 | 1.5 | 2 | 1 |
| 9 | 6 | 6 | 6.5 | 7 | 7 | 7.5 | 1.5 |
| 10 | 1.5 | 1.5 | 1.5 | 1 | 1 | 1 | 0.5 |

## Regions, types and histories (version 2)
| | Type 1 | Type 2 | Type 3 | Type 4 |
|---|---|---|---|---|
| Region 1 | cohort 1 | 3 | 6 | 9 |
| Region 2 | 2 | *empty* | 5 | 10 |
| Region 3 | 4 | 8 | 7 | *empty* |

Histories: cohort 1 is observed in years 5 and 6 only (`first` 5); every other cohort in years 1 to 6. The file has all sixty rows for every column; `first` and `last` say which rows the section on histories uses.

## Why the values of version 2
- **Histories.** Cohort 1 then has volume 26 in two years and cohort 5 has 26 in six. Without `yearly` both get the factor 0.722; with it 0.645 and 0.694, and the errors (known mean) are 320 and 275 where the formula without `yearly` says 250 for both.
- **`sigma_0^2 = 300`** gives `w_0 = sigma^2/sigma_0^2 = 30`, so volumes 6, 7.5 and 20 count as 5, 6 and 12. No other variance has this value, nor 450 or 200, so a mix-up of two variances shows in the numbers.
- **`gamma_1^2 = 450`.** In the corner (cohorts 1 and 3 in one region, 2 in another; own factors 0.8, 0.2, 0.5) the group factors are 1/3 and 1/5, the collective weights 5/8 and 3/8, and the errors of cohorts 1, 2, 3 are 207, 675 and 1152. A new cohort: 1575 in region 1, 1800 in region 2. `900` would also be easy by hand but would hide a mix-up with `tau^2`.
- **The table.** Cohort 3, small, has the large cohort 1 as neighbour; each region has a large and a small cohort; the corner is a 2 x 2 table with one empty cell; the tables stay connected.
- **What it will not show,** known from the design: groups are no large gain here. A rule that ignores them (total level variance, one collective estimate) has 0.6 to 8.1 % more error, most for the small cohorts, and "each region on its own" 1.1 to 9.8 %. For a new cohort the first rule has 12 to 14 % more error than the group rate. The variances are not raised to make groups look better.
- **Too small to estimate the group variances:** three regions and four types cannot show how well `gamma^2` is estimated.
- **Costs can be negative.** With the new terms positive costs are no longer guaranteed. In 20,000 redraws with other random numbers (planning, not this seed) some cell was negative in 0.74 % (region and type levels together), 0.19 % (region level alone) and 0.07 % (yearly). If it happens in the file, it stays and is mentioned (it does not: the smallest cells are 50.69 yearly, 85.75 groups, 81.87 crossed).
  *Correction, 2026-12-31:* this read "0.75 % (groups) and 0.06 % (yearly)"; the first figure was that of region and type together.

The numbers in this section are exact moments from the design (and, in the last point, redraws). They were first computed while planning in a script that was not committed; `numbers/ch05.py` recomputed them on 2026-12-31 (the redraws, 200,000 of them: `python3 ch05.py --redraws`).

## Why the values of version 3
- **No new column for the equal shock and the loadings:** they are in the file since version 1.
- **`omega_r^2 = 600`.** No other variance has this value, so a mix-up shows in the numbers. In the corner cohorts 1 and 3 lie in one region, and their means share the error variance `600 (0.2^2 + 0.225*0.2 + 0.275*0.2 + 0.3*0.4) = 156`.
  The own factors `tau^2/(tau^2 + v_j - 156)` are then 0.802 and 0.199, near the 0.8 and 0.2 of before, so what changes is what is done with them. Cohort 3's weight on its neighbour, cohort 1, is 0.427 without a shared term, 0.408 if the 156 is a shared error, and 0.449 if the same table is read as a shared *level* of variance 156.
- **The corner can be done by hand, the whole portfolio cannot:** with uneven volumes the covariances within a region differ a little.
- **What it will not show,** known from the design (exact mean squared errors, single observations, `omega^2 = 400`). *Same for all:* ignoring the shock costs 0.01 to 0.7 % of the best error, taking the year out 0.00 to 0.13 %; in the corner 0.1 to 0.3 % and 0.3 to 0.9 %. With cohort 1 cut to two years it costs cohort 1 15.1 % to ignore the shock and 3.4 % to take the year out.
  *Loadings:* 0.4 to 3.4 % and 0.5 to 3.3 %. *One region:* 0.4 to 7.5 % and 0.4 to 7.4 %. So with even histories a shock of this size hardly changes the rates; what it changes is the error, which the classical formula gives as 66 for cohort 4 where it is 133. The variances are not raised to make the shock look more important.
- **Too small to estimate the shock variances:** six years and three regions cannot show how well `omega^2` or `omega_r^2` is estimated.
- **Costs can be negative.** In 200,000 redraws with other random numbers (numpy, not this seed) some cell was negative in 0.41 % with the region shock, 0.15 % with the equal shock and 0.69 % with the loadings. If it happens in the file, it stays and is mentioned. (`numbers/ch06.py --redraws` repeats the count.)

## Random numbers
Seed **20261229**. Each draw has its own stream, Python's `random.Random("20261229/<term>/<cohort>/<year>")` (0 where an index does not apply; `group/<region>/0`, `group2/<type>/0`, `yearly/<cohort>/<year>`, `rshock/<region>/<year>`),
and uses only `random()` and `log`. A new term, cohort or year therefore leaves every existing number unchanged. Values are rounded to two decimals in the file,
and the file is the data: the text is computed from the rounded numbers.

## Rules
- The seed, the laws and the parameters are never changed because of how the draw looks. A cohort that turns out misleading is part of the lesson.
- A change made because a chapter needs a feature gets a version and a line below.
- One draw illustrates; it never ranks methods and never supports a claim.
- Name kept for a later term: `drift`.

## Versions
1. 2026-12-29: first version (level, noise, shock).
2. 2026-12-31: regions, types, histories, `yearly`, `group`, `group2`, for chapter 5. Appended as the last columns; no earlier number changes.
3. 2027-01-02: `rshock`, for chapter 6. Appended as the last column; no earlier number changes.
