"""python3 -m unittest discover -s python/tests      (from the repository's root; needs numpy only)"""
import re
import sys
import time
import unittest
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
from credible import Data, Gamma, Level, Mean, Model, Noise, Normal, Rule, Shock, Tariff, average, own_mean  # noqa: E402

close = np.testing.assert_allclose


def random_data(rng, cohorts=6):
    c = np.sort(rng.integers(0, cohorts, int(rng.integers(3, 25))))
    n = len(c)
    region = rng.integers(0, 3, cohorts)
    return Data(cohort=c, year=rng.integers(1, 5, n), volume=rng.uniform(.2, 20, n), cost=rng.normal(200, 60, n),
                loading=rng.choice([.5, 1, 1.5], cohorts)[c], region=np.array(["north", "south", "west"])[region][c],
                kind=rng.integers(0, 2, cohorts)[c], rate=rng.uniform(150, 250, cohorts)[c])


def models(rng):
    a, b, c, s, y = rng.uniform(1, 50, 5)
    base = Level(a) + Noise(20 * s)
    for mean in (Mean(), Tariff(200), Tariff("rate"), Tariff("rate") + Mean()):
        for more in ((), (Noise(y, per=None),), (Shock(b, loading="loading"),), (Level(b, by="region"),), (Level(b, by="region"), Level(c, by="kind"), Shock(y)),
                     (Shock(b, loading="loading", by=("region", "year")),)):
            yield mean + Model(base.parts + more)


def by_hand(model, data):
    """Corollary `cor:formula`, written out with inverses and loops: nothing shared with the library but the terms' numbers."""
    n = len(data); K = np.zeros((n, n)); J = np.unique(data["cohort"]); L = np.zeros((n, len(J))); var = np.zeros(len(J))
    first = [int(np.flatnonzero(data["cohort"] == j)[0]) for j in J]
    for t in model.terms:
        for i in range(n):
            if isinstance(t, Noise):
                K[i, i] += t.size / (1 if t.per is None else data["volume"][i])
                continue
            load = data[t.loading] if t.loading else np.ones(n)
            same = lambda i, k: all(data[b][i] == data[b][k] for b in ([t.by] if isinstance(t.by, str) else t.by))
            for k in range(n):
                K[i, k] += t.variance * load[i] * load[k] * same(i, k)
            if isinstance(t, Level):
                for q, f in enumerate(first):
                    L[i, q] += t.variance * same(i, f)
        if isinstance(t, Level):
            var += t.variance
    known = sum((data["rate"] if p.rate == "rate" else np.full(n, 200.) for p in model.parts if isinstance(p, Tariff)), np.zeros(n))
    V = np.linalg.inv(K); D = V @ L; error = var - (L * D).sum(0); y = data["cost"] - known
    if any(isinstance(p, Mean) for p in model.parts):
        one = np.ones(n); s = one @ V @ one; r = 1 - one @ D
        D = D + np.outer(V @ one, r / s); error = error + r ** 2 / s
    return known[first] + D.T @ y, error, D.T


class Against(unittest.TestCase):
    def test_fast_slow_and_by_hand(self):
        rng = np.random.default_rng(1)
        for _ in range(15):
            data = random_data(rng)
            for model in models(rng):
                fast, slow = model.fit(data), model.fit(data, fast=False)
                premium, error, D = by_hand(model, data)
                for f in (fast, slow):
                    close(f.premium, premium, rtol=1e-7); close(f.mse, error, rtol=1e-7); close(f.weights, D, atol=1e-7)
                    close(f.constant + f.weights @ data["cost"], premium, rtol=1e-7)
                close(model.mse(fast), error, rtol=1e-6)

    def test_error_is_best_plus_price(self):
        rng = np.random.default_rng(2)
        for _ in range(10):
            data = random_data(rng)
            for model in models(rng):
                z = rng.uniform(-1, 2, len(data.cohorts))
                for rule in (own_mean(data), average(data), average(data, weight=None), average(data, by="region"), z * own_mean(data) + (1 - z) * average(data)):
                    close(model.mse(rule), model.fit(data).mse + model.price(rule), rtol=1e-6)
                    self.assertTrue((model.price(rule) >= 0).all())

    def test_order_of_rows_and_size_of_variances(self):
        rng = np.random.default_rng(3)
        data = random_data(rng); mixed = data[rng.permutation(len(data))]
        for model in models(rng):
            close(model.fit(data).premium, model.fit(mixed).premium, rtol=1e-8)
            tiny = Model([type(p)(**{**p.__dict__, "variance": p.variance * 1e-12}) if hasattr(p, "variance") else Noise(p.size * 1e-12, p.per) if isinstance(p, Noise) else p for p in model.parts])
            for fast in (True, False):
                close(tiny.fit(data, fast).premium, model.fit(data).premium, rtol=1e-6)

    def test_speed(self):
        rng = np.random.default_rng(4); n = 600_000
        data = Data(cohort=np.repeat(np.arange(n // 6), 6), volume=rng.uniform(1, 9, n), cost=rng.normal(200, 50, n))
        start = time.perf_counter(); best = (Mean() + Level(900) + Noise(9000)).fit(data)
        best.premium, best.mse, best.factor
        self.assertLess(time.perf_counter() - start, 5)         # about 0.2 s; the margin is for a busy machine


class Calls(unittest.TestCase):
    data = Data(cohort=["a", "a", "b"], year=[1, 2, 1], volume=[2, 3, 5], cost=[100, 200, 300])

    def test_one_cohort_gives_numbers(self):
        best = (Tariff(200) + Level(900) + Noise(9000)).fit(dict(volume=[10], cost=[218]))
        self.assertEqual((best.premium, best.factor, best.mse), (209, .5, 450))
        self.assertIsInstance(best.premium, float)

    def test_mixing(self):
        own, all_ = own_mean(self.data), average(self.data)
        close((0.25 * own + 0.75 * all_).premium, .25 * own.premium + .75 * all_.premium)
        close((np.array([.5, 1]) * own + np.array([10, 0])).premium, np.array([.5, 1]) * own.premium + [10, 0])
        close((1 - own / 2).premium, 1 - own.premium / 2); close((own - all_).premium, own.premium - all_.premium)
        self.assertEqual(own["b"].premium, 300)
        model = Mean() + Level(900) + Noise(9000)
        close(model.mse(own["b"]), model.mse(own)[1]); close(model.price(own["b"]), model.price(own)[1]); close(model.loss(own["b"]), model.loss(own)[1])
        close(model.fit(self.data)["b"].weights, model.fit(self.data).weights[1])

    def test_singular(self):
        """No noise at all, and a row given twice: K cannot be inverted, the premium is still found."""
        twice = self.data.combine([[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 0]])
        model = Mean() + Level(900) + Noise(9000)
        close(model.fit(twice).premium, model.fit(self.data).premium); close(model.fit(twice).mse, model.fit(self.data).mse)
        close((Mean() + Level(900)).fit(self.data)["b"].mse, 0, atol=1e-9)

    def test_readme(self):
        names = {}
        for block in re.findall(r"```python\n(.*?)```", (ROOT / "python" / "README.md").read_text(), re.S):
            exec(block.replace("print(best)", "str(best)"), names)
        self.assertGreater(names["truth"].price(names["model"].fit(names["data"])).min(), 0)

    def test_repr(self):
        model = (Tariff("rate") + Level(900) + Level(450, by="region", name="group") + Shock(400, loading="load")
                 + Noise(300, per=None, name="yearly") + Shock(600, by=("region", "year"), name="rshock"))
        self.assertEqual(eval(repr(model)), model)
        self.assertIn("cohort", repr((Mean() + Level(900) + Noise(9000)).fit(self.data)))

    def test_errors_say_what_is_wrong(self):
        model = Mean() + Level(900) + Noise(9000)
        for call, words in ((lambda: (Level(900) + Noise(9000)).fit(self.data), "Mean()"),
                            (lambda: model.fit(dict(volume=[1, 0], cost=[1, 2])), "positive"),
                            (lambda: Level(-1), "not negative"),
                            (lambda: model.mse(.5 * own_mean(self.data)), "sum to one"),
                            (lambda: (model + Level(450, by="year")).fit(self.data), "varies within a cohort"),
                            (lambda: (model + Shock(400)).factor(self.data), "no credibility factor"),
                            (lambda: Data(volume=[1, 2], cost=[1]), "same length"),
                            (lambda: Mean() + Mean(), "at most one")):
            with self.assertRaisesRegex(ValueError, re.escape(words)):
                call()
        with self.assertRaisesRegex(KeyError, "no column 'region'"):
            (model + Level(450, by="region")).fit(self.data)
        with self.assertRaisesRegex(KeyError, "no column 'cohort'"):
            own_mean(self.data.combine([[1, 0, 0]], volume=[2]))


class Simulation(unittest.TestCase):
    """The book's own file is the other test: `book/data/make_portfolio.py --check`."""
    shapes = dict(shape=Gamma(4), shapes={"noise": Gamma(2, per="volume")})
    portfolio = Data(cohort=[1, 1, 1, 2, 2, 3, 3, 3], year=[1, 2, 2, 1, 2, 1, 2, 3], volume=[2, 3, .5, 5, 1, 1.5, 4, 2],
                     loading=[1, 1, 1, .5, .5, 1.5, 1.5, 1.5], region=[1, 1, 1, 1, 1, 2, 2, 2], cost=[1] * 8)
    model = (Tariff(200) + Level(900) + Noise(9000) + Shock(400, loading="loading") + Noise(300, per=None, name="yearly")
             + Level(450, by="region", name="group") + Shock(600, by=("region", "year"), name="rshock"))

    def test_adding_changes_no_earlier_draw(self):
        small = (Tariff(200) + Level(900) + Noise(9000)).simulate(self.portfolio, seed=7, **self.shapes)
        more = self.model.simulate(self.portfolio, seed=7, **self.shapes)
        close(more["level"], small["level"], rtol=0); close(more["noise"], small["noise"], rtol=0)
        new = dict(cohort=[1, 0], year=[4, 1], volume=[7, 7], loading=[1, 1], region=[1, 0], cost=[0, 0])
        bigger = Data({k: np.append(v, new[k]) for k, v in self.portfolio.columns.items()})     # a new year, and a new cohort that sorts first
        grown = self.model.simulate(bigger, seed=7, **self.shapes)
        for column in ("level", "noise", "shock", "yearly", "group", "rshock", "cost"):
            close(grown[column][:8], more[column], rtol=0)

    def test_data(self):
        d = self.model.simulate(self.portfolio, seed=7, **self.shapes)
        close(d["cost"], d["mean"] + d["level"] + d["noise"] + d["shock"] + d["yearly"] + d["group"] + d["rshock"])
        for i in range(8):
            for k in range(8):
                same = d["region"][i] == d["region"][k] and d["year"][i] == d["year"][k]
                self.assertEqual(d["rshock"][i] == d["rshock"][k], same)
        self.assertEqual(len(self.model.fit(d).premium), 3)
        again = self.model.simulate(Data({**self.portfolio.columns, "cost": np.arange(8.), "cohort": self.portfolio["cohort"] * 1.0}),
                                    seed=7, **self.shapes)
        close(again["cost"], d["cost"], rtol=0)                # old costs are ignored, and cohort 1.0 is cohort 1
        unknown = Mean() + Level(900) + Noise(9000)
        close(unknown.simulate(self.portfolio, seed=7, shape=Normal(), mean=150)["mean"], 150)
        one = (Tariff(200) + Noise(9000)).simulate(dict(volume=[2, 2]), seed=1, shape=Gamma(2, per="volume"))
        self.assertNotEqual(one["noise"][0], one["noise"][1])
        self.assertTrue(np.isfinite((Tariff(200) + Noise(9000)).simulate(dict(volume=[12345.6]), seed=1, shape=Gamma(2, per="volume"))["cost"]).all())

    def moments(self, model, draws, mean=200):
        """Every mean and covariance of the drawn costs within five standard errors of the model's."""
        y = np.array([d["cost"] for d in draws]) - mean
        n = len(y)
        self.assertLess(np.abs(y.mean(0) / (y.std(0) / n ** .5)).max(), 5)
        product = y[:, :, None] * y[:, None, :]
        off = (product.mean(0) - model.cov(self.portfolio)) / (product.std(0) / n ** .5)
        self.assertLess(np.abs(off).max(), 5)

    def test_moments(self):
        """Each kind of term alone, then all together, drawn both ways."""
        for term in (*self.model.terms, self.model):
            model = term if isinstance(term, Model) else Tariff(200) + term
            shapes = {k: v for k, v in self.shapes["shapes"].items() if k in [t.column for t in model.terms]}
            self.moments(model, model.simulate_many(self.portfolio, 20_000, seed=1, shape=Gamma(4), shapes=shapes))
            self.moments(model, (model.simulate(self.portfolio, seed=s, shape=Gamma(4), shapes=shapes) for s in range(3000)))
        self.moments(self.model, self.model.simulate_many(self.portfolio, 20_000, seed=2, shape=Normal()))

    def test_many(self):
        two = list(self.model.simulate_many(self.portfolio, 2, seed=3, **self.shapes))
        three = list(self.model.simulate_many(self.portfolio, 3, seed=3, **self.shapes))
        close(two[1]["cost"], three[1]["cost"], rtol=0)
        self.assertFalse(np.allclose(two[0]["cost"], two[1]["cost"]))
        n = 60_000
        data = dict(cohort=np.repeat(np.arange(n // 6), 6), year=np.tile(np.arange(6), n // 6), volume=np.full(n, 2.0))
        start = time.perf_counter()
        for d in (Tariff(200) + Level(900) + Noise(9000)).simulate_many(data, 50, seed=1, **self.shapes):
            d["cost"]
        self.assertLess(time.perf_counter() - start, 5)        # under 0.5 s alone; the margin is for a busy machine

    def test_errors_say_what_is_wrong(self):
        model = Tariff(200) + Level(900) + Noise(9000)
        for call, words in ((lambda: (Mean() + Noise(1)).simulate(self.portfolio, seed=1, shape=Normal()), "mean=200"),
                            (lambda: model.simulate(self.portfolio, seed=1, shape=Normal(), mean=1), "no use"),
                            (lambda: model.simulate_many(self.portfolio, 2, seed=1, shape=Normal(), shapes={"nois": Normal()}), "'nois'"),
                            (lambda: (model + Level(1)).simulate(self.portfolio, seed=1, shape=Normal()), "two terms"),
                            (lambda: (model + Level(1, by="region", name="region")).simulate(self.portfolio, seed=1, shape=Normal()), "name="),
                            (lambda: model.simulate(self.portfolio, seed=1, shape=Gamma(2, per="volume")), "share one draw"),
                            (lambda: model.simulate(self.portfolio.means(), seed=1, shape=Normal()), "single observations")):
            with self.assertRaisesRegex(ValueError, re.escape(words)):
                call()


class LaterChapters(unittest.TestCase):
    """The design's own test: printed numbers of chapters 3 to 5 from the same calls, with nothing added to the core."""

    @classmethod
    def setUpClass(cls):
        cls.data = Data.read(ROOT / "book" / "data" / "portfolio.csv")
        cls.N = {}
        for c in ("ch03", "ch04", "ch05"):
            cls.N[c] = dict(re.findall(r"\\defnum\{(.+?)\}\{(.+?)\}", (ROOT / "book" / "numbers" / f"{c}.tex").read_text()))

    def costs(self, *columns, keep=None):
        d = self.data if keep is None else self.data[keep]
        return Data(d.columns, cost=sum((d[c] for c in columns), d["mean"]))

    def printed(self, chapter, key, values, start=1):
        for j, x in enumerate(np.atleast_1d(values), start):
            said = self.N[chapter][key.format(j)].replace(r"\ensuremath{-}", "-")
            self.assertEqual(f"{x:.{len(said.partition('.')[2])}f}", said, key.format(j))

    model = Mean() + Level(900) + Noise(9000)
    shock = model + Shock(400, loading="loading")

    def test_chapter_3(self):
        corner = (self.data["cohort"] <= 3) & (self.data["year"] <= 4)
        d = self.costs("level", "noise", keep=corner); best = self.model.fit(d)
        self.printed("ch03", "P{}", best.premium); self.printed("ch03", "m{}", best.mse)
        means = self.costs("level", "noise", "shock", keep=corner).means(); best, old = self.shock.fit(means), self.model.fit(means)
        self.printed("ch03", "sm{}", best.mse); self.printed("ch03", "so{}", self.shock.mse(old)); self.printed("ch03", "sp{}", self.shock.price(old))
        self.printed("ch03", "sP{}", best.premium); self.printed("ch03", "sB{}", old.premium)

    def test_chapter_4(self):
        d = self.costs("level", "noise", "shock"); old = self.model.fit(d)
        self.printed("ch04", "p{}.c", self.shock.fit(d).mse); self.printed("ch04", "p{}.m", self.shock.fit(d.means()).mse)
        self.printed("ch04", "p{}.f", self.shock.mse(old)); self.printed("ch04", "p{}.loss", 100 * self.shock.loss(old)); self.printed("ch04", "p{}.z", old.factor)
        self.printed("ch04", "p{}.o", self.shock.mse(own_mean(d)))

    def test_chapter_5_histories(self):
        d = self.costs("level", "noise", "yearly", keep=(self.data["first"] <= self.data["year"]) & (self.data["year"] <= self.data["last"]))
        model = self.model + Noise(300, per=None); best, old = model.fit(d), self.model.fit(d)
        for key, x in (("z", best.factor), ("P", best.premium), ("m", best.mse), ("zc", old.factor), ("Pc", old.premium), ("mc", model.mse(old)), ("said", old.mse), ("loss", 100 * model.loss(old))):
            self.printed("ch05", "v.h{}." + key, x)

    def test_chapter_5_groups_and_crossed(self):
        region, kind = Level(450, by="region"), Level(200, by="type")
        d = self.costs("level", "noise", "group"); model = self.model + region; ignores = Mean() + Level(1350) + Noise(9000)
        self.printed("ch05", "v.g.p{}.P", model.fit(d).premium); self.printed("ch05", "v.g.p{}.m", model.fit(d).mse)
        self.printed("ch05", "v.g.p{}.ign.m", model.mse(ignores.fit(d))); self.printed("ch05", "v.g.p{}.ign.loss", 100 * model.loss(ignores.fit(d)))
        d = self.costs("level", "noise", "group", "group2"); model = model + kind; ignores = Mean() + Level(1550) + Noise(9000)
        self.printed("ch05", "v.w.p{}.P", model.fit(d).premium); self.printed("ch05", "v.w.p{}.m", model.fit(d).mse)
        self.printed("ch05", "v.w.p{}.ign.loss", 100 * model.loss(ignores.fit(d)))


if __name__ == "__main__":
    unittest.main()
