"""python3 -m unittest discover -s python/tests      (from the repository's root; needs numpy only)"""
import re
import sys
import time
import unittest
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
from credible import Data, Level, Mean, Model, Noise, Rule, Shock, Tariff, average, own_mean  # noqa: E402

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
        for more in ((), (Noise(y, per=None),), (Shock(b, loading="loading"),), (Level(b, by="region"),), (Level(b, by="region"), Level(c, by="kind"), Shock(y))):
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
            for k in range(n):
                K[i, k] += t.variance * load[i] * load[k] * (data[t.by][i] == data[t.by][k])
            if isinstance(t, Level):
                for q, f in enumerate(first):
                    L[i, q] += t.variance * (data[t.by][i] == data[t.by][f])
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
        model = Tariff("rate") + Level(900) + Level(450, by="region") + Shock(400, loading="load") + Noise(300, per=None)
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
