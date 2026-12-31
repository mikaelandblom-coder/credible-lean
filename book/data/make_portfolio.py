"""Makes portfolio.csv, the simulated portfolio of the book. Design: DESIGN.md, written before the first run.

Usage: python3 make_portfolio.py [--check]     (--check: compare with the file on disk, write nothing)
"""
import csv, io, math, random, sys
from pathlib import Path

SEED = 20261229
MU, TAU2, SIGMA2, OMEGA2 = 200.0, 900.0, 9000.0, 400.0
SIGMA02, GAMMA12, GAMMA22 = 300.0, 450.0, 200.0
# (region, type) of each cohort, and the first and last year used in the section on histories
PLACE = {1: (1, 1), 2: (2, 1), 3: (1, 2), 4: (3, 1), 5: (2, 3), 6: (1, 3), 7: (3, 3), 8: (3, 2), 9: (1, 4), 10: (2, 4)}
FIRST = {1: 5}
VOLUME = {1: (8, 9, 11, 12, 13, 13), 2: (2, 2.5, 2.5, 3, 3, 3.5), 3: (.5, .5, .5, 1, 1, 1),
          4: (20, 20, 21, 22, 22, 23), 5: (5, 5, 4.5, 4, 4, 3.5), 6: (1, 1.5, 1.5, 2, 2, 2.5),
          7: (3, 3.5, 4, 4, 4.5, 5), 8: (.5, 1, 1, 1.5, 1.5, 2), 9: (6, 6, 6.5, 7, 7, 7.5),
          10: (1.5, 1.5, 1.5, 1, 1, 1)}
LOADING = {1: 1, 2: .5, 3: 1.5, 4: 1, 5: 1.5, 6: 1, 7: .5, 8: 1, 9: 1.5, 10: .5}


def draw(term, cohort, year, shape):
    """A centred gamma variable with integer shape, scaled to variance 1, from its own stream."""
    r = random.Random(f"{SEED}/{term}/{cohort}/{year}")
    g = -sum(math.log(1.0 - r.random()) for _ in range(shape))
    return (g - shape) / math.sqrt(shape)


def rows():
    level = {j: math.sqrt(TAU2) * draw("level", j, 0, 4) for j in VOLUME}
    shock = {t: math.sqrt(OMEGA2) * draw("shock", 0, t, 4) for t in range(1, 7)}
    group = {k: math.sqrt(GAMMA12) * draw("group", k, 0, 4) for k in range(1, 4)}
    group2 = {m: math.sqrt(GAMMA22) * draw("group2", m, 0, 4) for m in range(1, 5)}
    for j, vol in VOLUME.items():
        region, kind = PLACE[j]
        for t, w in enumerate(vol, 1):
            noise = math.sqrt(SIGMA2 / w) * draw("noise", j, t, round(2 * w))
            yearly = math.sqrt(SIGMA02) * draw("yearly", j, t, 4)
            yield (j, t, f"{w:g}", f"{LOADING[j]:g}", f"{MU:.2f}", f"{level[j]:.2f}", f"{noise:.2f}",
                   f"{LOADING[j] * shock[t]:.2f}", region, kind, FIRST.get(j, 1), 6,
                   f"{yearly:.2f}", f"{group[region]:.2f}", f"{group2[kind]:.2f}")


def text():
    out = io.StringIO()
    w = csv.writer(out, lineterminator="\n")
    w.writerow(("cohort", "year", "volume", "loading", "mean", "level", "noise", "shock",
                "region", "type", "first", "last", "yearly", "group", "group2"))
    w.writerows(rows())
    return out.getvalue()


if __name__ == "__main__":
    path = Path(__file__).with_name("portfolio.csv")
    if "--check" in sys.argv:
        ok = path.read_text() == text()
        print("portfolio.csv", "is what the script makes" if ok else "DIFFERS from what the script makes")
        sys.exit(not ok)
    path.write_text(text())
    print("wrote", path)
