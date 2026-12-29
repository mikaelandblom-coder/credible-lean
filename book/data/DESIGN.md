# The simulated portfolio: design, version 1

Written and committed on 2026-12-29, **before** the script was run and before any observation was looked at. Only exact moments (variances, credibility
factors), which follow from the design and not from the draw, were computed while choosing it.

## What it is
Ten cohorts, six years. An observation is a claims cost per policy-year, in euros. Volumes are in thousands of policy-years.
Every observation is a mean plus error terms, and every term has its own column:

    Y = mean + level + noise [+ shock]

A chapter says which columns it uses. Chapters 1 and 2 use `level` and `noise`; the second half of chapter 3 and chapter 4 also use `shock`.

| Column | Symbol | Law | Variance |
|---|---|---|---|
| `mean` | `mu` | 200, the same everywhere | 0 |
| `level` | `a_j` | `tau * (G4 - 4)/2`, one draw per cohort | `tau^2 = 900` |
| `noise` | `e_jt` | `sigma/sqrt(w) * (Gk - k)/sqrt(k)`, `k = 2w`, one draw per cell | `sigma^2/w`, `sigma^2 = 9000` |
| `shock` | `lambda_j s_t` | `s_t = omega * (G4 - 4)/2`, one draw per year | `lambda_j^2 omega^2`, `omega^2 = 400` |

`Gk` is a gamma variable with integer shape `k` and scale 1, a sum of `k` exponential variables. All terms are skewed to the right and centred; all draws are independent.
Skewness is `2/sqrt(k)`: 1 for the level and the shock, and up to 2 for the noise of the smallest cells. So `kappa = sigma^2/tau^2 = 10` (thousand policy-years).

## Why these values
- `kappa = 10` and the totals 40, 10 and 2.5 of cohorts 1 to 3 over years 1 to 4 give the factors 0.8, 0.5 and 0.2, so the corner (three cohorts, four years) can be done by hand.
- Skewed terms, so that no example suggests that the theory needs normal data.
- The noise shape grows with volume, as it does for a sum over many policies. Level plus noise is at least `200 - 60 - 134.2 > 0`.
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

## Random numbers
Seed **20261229**. Each draw has its own stream, Python's `random.Random("20261229/<term>/<cohort>/<year>")` (0 where an index does not apply),
and uses only `random()` and `log`. A new term, cohort or year therefore leaves every existing number unchanged. Values are rounded to two decimals in the file,
and the file is the data: the text is computed from the rounded numbers.

## Rules
- The seed, the laws and the parameters are never changed because of how the draw looks. A cohort that turns out misleading is part of the lesson.
- A change made because a chapter needs a feature gets a version and a line below.
- One draw illustrates; it never ranks methods and never supports a claim.
- Names kept for later terms: `group`, `drift`.

## Versions
1. 2026-12-29: first version (level, noise, shock).
