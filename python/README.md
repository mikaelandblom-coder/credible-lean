# credible: the library that goes with the book

A model is a sum of a mean and error terms, written as in *Credibility from error terms* (`book/`). So far it covers chapters 1 and 2, with known
variances. An early version: names can still change.

    pip install ./python          # from the repository's root; needs numpy only

```python
from credible import Data, Mean, Tariff, Level, Noise, Shock, own_mean, average

data = Data(cohort=[1, 1, 2, 2], year=[1, 2, 1, 2], volume=[8, 9, 2, 2.5], cost=[188, 156, 146, 266])

model = Mean() + Level(900) + Noise(9000)     # the overall mean is not known
best = model.fit(data)                        # the best premium for each cohort
print(best)                                   # premium, credibility factor, mean squared error
best[2].premium, best[2].weights              # cohort 2: a number, and the weight of each row

model.mse(own_mean(data))                     # the error of another rule, if the model is right
model.price(average(data))                    # its error less that of the best rule
model.mse(0.3 * own_mean(data) + 0.7 * average(data))     # rules can be mixed
```

With a known mean, `Tariff(200)` in place of `Mean()`, a rule may also contain a constant: `0.3 * own_mean(data) + 0.7 * 200`. With `Mean()` that is refused,
because a premium with a constant in it can then be wrong by any amount.

| Part | Means | Shared by |
|---|---|---|
| `Tariff(200)`, `Tariff("rate")` | a mean that is known: a number, or a column | |
| `Mean()` | a mean that is not known | |
| `Level(900)` | how a cohort differs from the mean; part of what is estimated | all rows of a cohort; `by="region"`: of a region |
| `Noise(9000)` | chance, variance 9000 / volume; `per=None`: the same at every volume | nothing |
| `Shock(400, loading="loading")` | a bad or a good year | all rows of a year, times the column `loading` |

**To ask what a wrong model costs,** fit it and price it under the right one:

```python
truth = model + Shock(400)
truth.price(model.fit(data))                  # what it costs to leave the year shock out
```

**Good to know**
- `Data` takes lists, a dict or a data frame; `Data.read("file.csv")` reads a file. `data.means()` gives one row per cohort.
- Without a column `cohort` all rows are one cohort, and every answer is a number. Otherwise an answer has one entry per cohort, in sorted order.
- Variances are taken as given. Estimating them comes with Part III of the book, and until then every stated error assumes that they are right.
- **Speed.** Rows that differ only in their noise are merged first. With one `Level` and `Noise`, 100,000 cohorts take a fraction of a second. With a shock or groups a full matrix is solved, one row for each combination that remains, which is fine up to some thousand.
  The weights of all cohorts at once are a large table; ask for one cohort (`best[2].weights`).

Tests: `python3 -m unittest discover -s python/tests`. They are also part of `make -C book check`, where the book's numbers are computed with the library. Design and plans: `notes/python-library.md`.
