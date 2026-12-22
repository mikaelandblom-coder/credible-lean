"""Article 2, Section 7: the derived numbers, from the outputs of article2-numbers.js (S180) and
article2-price.py (S200). No simulation of its own.
  1  The repaired fit of Table 2, normal data, unequal histories: error with known parameters and fitted
     (units of tau^2 = 1), and the increase of the root mean squared error.
  2  Balanced Buhlmann-Straub, normal data, truncated fit: gain of the true-parameter rate over the
     portfolio average, (1 - 1/J) z, against the price of fitting, P (1 - z) (units of tau^2).
  3  The data yardstick: MSE ratio 1 + r = discarding the share r / ((1 + r) z) of the data (known mean).
Run: python3 studies/runs/article2-reading.py
"""
import math, re
from pathlib import Path

HERE = Path(__file__).parent
numbers = (HERE / "article2-numbers.out.txt").read_text()
price = (HERE / "article2-price.out.txt").read_text()

print("1. Repaired fit, normal data, unequal histories (tau^2 = 1)")
for cohort in (0, 5):
    block = numbers.split(f"target cohort {cohort} (")[1]
    for model in ("M2", "shock"):
        row = re.search(rf"^{model}\s+normal unequal\s+\|(.*)$", block, re.M).group(1).split("|")
        known = float(row[0])
        excess = float(row[2].split("±")[0])
        print(f"   {model:5s} cohort {cohort}: known {known:.3f}, price {excess:.1f} %, fitted {known * (1 + excess / 100):.3f},"
              f" root MSE +{100 * (math.sqrt(1 + excess / 100) - 1):.1f} %")

print("2. Balanced Buhlmann-Straub, normal data, truncated fit, T = 5: gain over the portfolio average | price (units of tau^2)")
for J, z, p in re.findall(r"J=\s*(\d+) T=5 z=([\d.]+):\s+[\d.]+ \|\s+[\d.]+ \|\s+([\d.]+) \|", price):
    J, z, p = int(J), float(z), float(p) / 100
    gain, cost = (1 - 1 / J) * z, p * (1 - z)
    print(f"   J={J:2d} z={z}: gain {gain:.3f} | price {cost:.3f} | {'fitted rate beats the average' if cost < gain else 'the average is better'}")

print("3. Data yardstick (error of the rule with a known mean), J = 10, T = 5, z = 0.5")
r, z = 0.183, 0.5
q = r / ((1 + r) * z)
print(f"   price {100 * r:.1f} % of (1 - z) tau^2 = discarding {100 * q:.0f} % of the data ({5 * q:.1f} of 5 periods), root MSE +{100 * (math.sqrt(1 + r) - 1):.1f} %")
