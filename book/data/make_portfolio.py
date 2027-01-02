"""Makes portfolio.csv, the simulated portfolio of the book. Design: DESIGN.md, written before the first run.
The draws are made by the library that goes with the book (`python/`, `Model.simulate`); needs numpy.

Usage: python3 make_portfolio.py [--check]     (--check: compare with the file on disk, write nothing)
"""
import csv, io, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "python"))
from credible import Data, Gamma, Level, Noise, Shock, Tariff  # noqa: E402

SEED = 20261229
MU, TAU2, SIGMA2, OMEGA2 = 200.0, 900.0, 9000.0, 400.0
SIGMA02, GAMMA12, GAMMA22 = 300.0, 450.0, 200.0
OMEGAR2 = 600.0
# (region, type) of each cohort, and the first and last year used in the section on histories
PLACE = {1: (1, 1), 2: (2, 1), 3: (1, 2), 4: (3, 1), 5: (2, 3), 6: (1, 3), 7: (3, 3), 8: (3, 2), 9: (1, 4), 10: (2, 4)}
FIRST = {1: 5}
VOLUME = {1: (8, 9, 11, 12, 13, 13), 2: (2, 2.5, 2.5, 3, 3, 3.5), 3: (.5, .5, .5, 1, 1, 1),
          4: (20, 20, 21, 22, 22, 23), 5: (5, 5, 4.5, 4, 4, 3.5), 6: (1, 1.5, 1.5, 2, 2, 2.5),
          7: (3, 3.5, 4, 4, 4.5, 5), 8: (.5, 1, 1, 1.5, 1.5, 2), 9: (6, 6, 6.5, 7, 7, 7.5),
          10: (1.5, 1.5, 1.5, 1, 1, 1)}
LOADING = {1: 1, 2: .5, 3: 1.5, 4: 1, 5: 1.5, 6: 1, 7: .5, 8: 1, 9: 1.5, 10: .5}


TRUTH = (Tariff(MU) + Level(TAU2) + Noise(SIGMA2) + Shock(OMEGA2, loading="loading")
         + Noise(SIGMA02, per=None, name="yearly")
         + Level(GAMMA12, by="region", name="group") + Level(GAMMA22, by="type", name="group2")
         + Shock(OMEGAR2, by=("region", "year"), name="rshock"))
# every term is a gamma variable with shape 4, but for the noise, whose shape is twice the volume
SHAPE, SHAPES = Gamma(4), {"noise": Gamma(2, per="volume")}


def portfolio():
    """Who is observed when, with what volume: one row for each cohort and year."""
    rows = [(j, t, w, LOADING[j], *PLACE[j], FIRST.get(j, 1), 6) for j, vol in VOLUME.items() for t, w in enumerate(vol, 1)]
    return Data(dict(zip(("cohort", "year", "volume", "loading", "region", "type", "first", "last"), zip(*rows))))


def rows():
    d = TRUTH.simulate(portfolio(), seed=SEED, shape=SHAPE, shapes=SHAPES)
    columns = ("cohort", "year", "volume", "loading", "mean", "level", "noise", "shock",
               "region", "type", "first", "last", "yearly", "group", "group2", "rshock")
    form = dict.fromkeys(("mean", "level", "noise", "shock", "yearly", "group", "group2", "rshock"), "{:.2f}")
    yield columns
    yield from zip(*([form.get(c, "{:g}").format(x) for x in d[c].tolist()] for c in columns))


def text():
    out = io.StringIO()
    csv.writer(out, lineterminator="\n").writerows(rows())
    return out.getvalue()


if __name__ == "__main__":
    path = Path(__file__).with_name("portfolio.csv")
    if "--check" in sys.argv:
        ok = path.read_text() == text()
        print("portfolio.csv", "is what the script makes" if ok else "DIFFERS from what the script makes")
        sys.exit(not ok)
    path.write_text(text())
    print("wrote", path)
