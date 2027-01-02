# The Python library (started 2027-01-02)

`python/credible/`, built alongside the book (owner, `notes/decisions.md`, 2027-01-02). First part: chapters 1 and 2. The reader's guide is
`python/README.md`; this note holds the bar, the design and what the next chapters need.

## Bar, written before any code
1. **The book tests the library.** `numbers/ch01.py` and `ch02.py` get their numbers from it, and `make -C book check` passes with every printed value unchanged.
2. **The calls read well.** The sketch below is what we aim for. A fresh agent with only chapter 1's pages is asked what each call in the box does and where it had to guess.
3. **The design holds for chapters 3 to 5.** Groups, crossed levels, a yearly part of the noise and wrong rules from chapters 3 to 5 come out with the printed values and **no change in the core** (a test does this; the chapters' scripts are not rewritten now).
4. **The fast way agrees with the slow one** on random portfolios, and 100,000 cohorts take less than a second.
5. **Nothing printed is unchecked:** every command in the book's box is run by `make -C book check`.

If 2 or 3 fails, the design is changed before chapter 3 is moved over.

### Outcome, 2027-01-02
1. *Met.* Every printed value of chapters 1 and 2 unchanged. Chapters 3 to 5 still work with matrices, but their covariances and best weights now come from the library too, also unchanged.
2. *Met after one change.* A fresh agent (AI, not a human reader) with only chapter 1's pages matched every line to its result and wrote correct calls for three new cases. It could not see how to mix two premiums, nor that `wrong.mse` is the error *believed* and
   `model.mse(wrong)` the true one, and found "any premium" vague. The box now has a mixture and the text says the rest. The changed box has not been read by a new agent.
3. *Met for what was tried* (`python/tests/`, `LaterChapters`): the year shock in chapters 3 and 4, unequal histories, groups and crossed levels for existing cohorts, and the rules that ignore them. **Not tried, needs new code:** a new cohort (`target=`), "each region on its own" (one unknown mean per
   region), errors of the means with any covariances, the best mixture of two rules, and the total.
4. *Met.* Fast, slow and a third calculation written out by hand agree on 300 random cases (15 portfolios, 20 models). 100,000 cohorts with six years each: about 0.15 s. Only one `Level` plus `Noise` is that fast: groups with 3,000 cohorts took 0.9 s, a year shock with 6,000 rows 2.0 s
   (premiums only). **Next step for speed:** solve through the shared terms (a few years or regions) instead of the full matrix; in `solve.py`, no call changes. Worth doing when chapter 7 brings monthly data (moved there from chapter 6 by the owner, 2027-01-02).
5. *Met.* `make -C book check` runs the box (`book/python/run.py`) and the library's tests, so CI does too.

## The calls, written first
Chapter 1, the example:

    data  = Data(volume=[2, 2.5, 2.5, 3], cost=[145.62, 265.92, 234.63, 213.61])
    model = Tariff(200) + Level(900) + Noise(9000)        # Y = mu + a + e
    best  = model.fit(data)
    best.premium, best.factor, best.mse                   # 209.17  0.5  450
    wrong = (Tariff(200) + Level(900) + Noise(18000)).fit(data)   # kappa taken as 20
    wrong.premium, model.mse(wrong), model.loss(wrong)    # 206.11  500  0.111
    model.mse(own_mean(data))                             # 900
    mix = 0.3 * own_mean(data) + 0.7 * 200                # any mixture P_z

Chapter 2, the example:

    model = Mean() + Level(900) + Noise(9000)             # the overall level is not known
    best  = model.fit(corner)[2]                          # cohort 2
    best.premium, best.mse, best.weights                  # 208.13  600  twelve weights
    model.price(own_mean(corner))[1]                      # 300
    model.price(average(corner))                          # the average weighted by volume
    shock = model + Shock(400, loading="loading")         # a new term changes the list, not the method
    shock.fit(data)[2].mse                                # 649.0
    shock.price(model.fit(data))[1]                       # 1.4, the price of leaving the shock out

Three ideas carry this. (1) **A model is a sum**, written as the book writes it. (2) **The best premium is a rule like any other**: it has weights, can be mixed, and can be priced under another model.
So "a wrong `κ`", "ignores the shock", "ignores the groups" are all the same call: fit one model, price it under another. (3) **The truth prices**: `model.mse(rule)` reads "the error of this rule if this model is right".

## Design
| File | Holds | Grows when |
|---|---|---|
| `data.py` | `Data`: columns, selection of rows, cohort means and other combinations of rows | a new kind of data |
| `terms.py` | the parts of a model: `Mean`, `Tariff`; `Level`, `Shock`, `Noise` | **a chapter adds an error term**: one class with one method, `cov(rows, others)` |
| `solve.py` | best weights from `K`, `ℓ`, `X`, `x₀`: the one linear system of chapter 2, and its closed form for a diagonal `K`. Arrays only, knows no insurance | almost never |
| `rule.py` | `Rule` (weights and a constant; mixing) and `Best` (factor, error) | a new thing to ask of a premium |
| `model.py` | adds the parts up, merges rows, calls `solve.py`, prices rules | a new thing to ask of a model |
| `simulate.py` | shapes, and drawing data from a model; the only file that knows of a distribution | a new shape |

**One fast step instead of many closed forms.** Rows that share every error term but the noise are first replaced by their mean, weighted by one over the noise variance (`prop:means`; with a part of the noise that does not shrink with volume it is
`prop:effective`). In chapters 1 to 3 (without shock) this leaves one row per cohort and a diagonal `K`, and the formula of `cor:formula` needs no matrix. With groups it leaves one row per cohort. So each later chapter gets its speed from the same step, and there are no
formulas per chapter to maintain. `fit(data, fast=False)` skips it and solves the full system; the tests compare the two.

## What later chapters need, and where it goes
| Chapter | Needs | Place |
|---|---|---|
| 3 | errors of the means with any covariances | a term that takes a matrix (`cov` returns it) |
| 4 | best mixture of two rules; the total | `Rule` already mixes; a target that is a weighted sum of cohorts |
| 5 | groups, crossed levels; noise with a yearly part; a new cohort | `Level(450, by="region")`, `Noise(300, per=None)`: no new code; a `target=` argument to `fit` |
| 6, 7 | monthly data; drift | `by=` another column; a term whose `cov` falls with the distance in time |
| 8 | several quantities | a column for the quantity; a `Level` whose variance is a table |
| 10 to 13 | estimated variances | terms are plain values: an `estimate(data)` returns a new model with the numbers filled in, and everything else is unchanged |
| 14 | a tariff as mean | `Tariff("rate")`, a column: the known part of the mean; `Mean()` may be added to it |

## Simulation (owner's idea, 2027-01-02)
### Step 1: bar, written before any code (2027-01-02)
1. With seed 20261229 and the book's design the call gives `book/data/portfolio.csv` exactly, every column; the file, the seed and every number printed in the book stay unchanged. `make_portfolio.py` uses the library, not its own drawing code, and `make -C book check` passes.
2. Adding a term, a cohort or a year leaves all earlier draws unchanged (test).
3. Means, variances and covariances of many draws agree with those the model states, within simulation error, for each kind of term (a test with a fixed seed, seconds).
4. **Speed target:** 1,000 repeats of 10,000 cohorts with six years each (60,000 rows), level and noise, are drawn in under 10 s.
5. A fresh agent that sees only the README's new section can say what each call does.

### Step 1: the calls, written first
    truth = Tariff(200) + Level(900) + Noise(9000)
    data  = truth.simulate(portfolio, seed=1, shape=Gamma(4), shapes={"noise": Gamma(2, per="volume")})
    truth.fit(data).premium                                # ordinary Data; `portfolio` may be real data, its costs are ignored
    data["level"], data["noise"]                           # each term keeps its own column
    (Mean() + Level(900) + Noise(9000)).simulate(portfolio, seed=1, shape=Normal(), mean=200)
    for data in truth.simulate_many(portfolio, 1000, seed=1, shape=Gamma(4)): ...     # the fast way, other numbers

- `shape` is required: the shape of every term. `shapes` names the exceptions by their column. `Gamma(4)`: a gamma variable with shape 4, centred and scaled to the term's variance (skewness 1); `Gamma(2, per="volume")`: shape 2 x volume; `Normal()`.
- A term's column is `level`, `noise`, `shock`, or `name=`: `Level(450, by="region", name="group")`. The draws are tied to this name and to the labels (cohort, year, region), never to a position, which gives bar 2.
- `simulate` uses one stream for each draw (`random.Random("seed/name/cohort/year")`, as the book's design does). `simulate_many` uses numpy and is a different method by name, so it is always clear which was used.
- Simulation is in its own file (`simulate.py`). Fitting and pricing do not import it and depend on no shape.

### Step 1: outcome, 2027-01-02
1. *Met.* `make_portfolio.py` now states the model and calls `simulate`; `portfolio.csv` came out byte for byte at the first run, so the file, the seed and the book's numbers are unchanged. No sentence was added to Appendix B: the model has seven terms, and the call does not read well in a sentence.
2. *Met* (test): a new term, a new year and a new cohort that sorts first leave the earlier draws as they were. `simulate_many` keeps this for new terms only.
3. *Met* (test): every mean and covariance within five standard errors of `model.cov`, for each kind of term alone and all together; 20,000 repeats of `simulate_many`, 3,000 seeds of `simulate`. The library's tests take about 11 s.
4. *Met.* 2.8 s for the 1,000 repeats on a 4-core container. One `simulate` of the same 60,000 rows takes 0.7 s.
5. *Met.* A fresh agent (AI) with only the README's section said what each call does and wrote two new ones. It could not tell which arguments are required, what `simulate_many` takes or returns, or which columns the portfolio needs; a sentence on each was added, not read by a new agent.

The one change in the core: each error term has a `column` name, which `name=` changes. Fitting and pricing do not use it.

**Step 2, to think about, not agreed:** a practitioner fits a model, simulates from the fit, fits again, many times, and looks at the spread of the variances, the factors and the premiums. It needs `estimate` (Part III).
Open: whether plain `simulate` and `estimate` are enough or a helper is wanted; how to show that the answer depends on the assumed shape; what happens when an estimated level variance is zero (simulating from it then shows no
differences between cohorts at all). An interval of this kind is right on average over cohorts, not for each one (Finding 105, S159). This is a tool for users; the book prints as few simulated results as possible.

## Not decided
- **The name.** `credible` is taken on PyPI by somebody else. It is fine inside the repo; before anything is posted there it has to change.
