#!/usr/bin/env python3
"""S125 data builder: pg15training (CASdatasets) -> cohort-year cells with the policy-level sufficient statistics,
in the format of S124's eumtpl-cells.csv plus a column `part`.

pg15training: 100,021 policies, CalYear 2009 (50,021) and 2010 (50,000), different policies in the two years; cohorts =
SubGroup2 (471). N = Numtppd + Numtpbi (claims), L = Indtppd + Indtpbi (loss), exposure = Exppdays / 365, Z = claim-free
policies. With two years a fold has one training year, so the inner stack (coefficients a, b) needs a split of that
year: every policy is put in half 0 or 1 at random (seed 125); `part` is 'all' (the cell of the year) or 0 / 1 (its halves).
Run (the .rda is untrusted data: read with python -I):
  curl -sL -o $TMPDIR/pg15training.rda https://raw.githubusercontent.com/dutangc/CASdatasets/master/data/pg15training.rda
  pip install pyreadr   # once
  python3 -I studies/runs/pg15-data.py $TMPDIR/pg15training.rda studies/data/pg15-cells.csv
Also prints the zero profile of the counts (observed claim-free share against Poisson at the pooled and at each cohort's rate).
"""
import sys
import numpy as np
import pandas as pd
import pyreadr

src, out = sys.argv[1], sys.argv[2]
e = pyreadr.read_r(src)['pg15training']
e['year'] = e['CalYear'].astype(int)
e['cohort'] = e['SubGroup2'].astype(str)
e['n'] = e['Numtppd'] + e['Numtpbi']
e['l'] = e['Indtppd'] + e['Indtpbi']
ex = (e['Exppdays'] / 365.0).astype(float)
e['ex'] = ex
e['sqN'] = e['n'] ** 2 / ex
e['sqL'] = e['l'] ** 2 / ex
e['sqY'] = np.where(e['n'] > 0, e['l'] ** 2 / e['n'].clip(lower=1), 0.0)
e['z'] = (e['n'] == 0).astype(int)
e['one'] = 1
e['half'] = np.random.default_rng(125).integers(0, 2, len(e))
rows = []
for part in ['all', 0, 1]:
    d = e if part == 'all' else e[e['half'] == part]
    g = d.groupby(['cohort', 'year']).agg(n=('one', 'sum'), W=('ex', 'sum'), N=('n', 'sum'), L=('l', 'sum'), Z=('z', 'sum'),
                                          SqN=('sqN', 'sum'), SqL=('sqL', 'sum'), SqY=('sqY', 'sum')).reset_index()
    g.insert(0, 'type', 'all'); g.insert(0, 'def', 'subgroup2'); g['part'] = part
    rows.append(g[['def', 'type', 'cohort', 'year', 'n', 'W', 'N', 'L', 'Z', 'SqN', 'SqL', 'SqY', 'part']])
    if part == 'all':
        pooled = e['n'].sum() / ex.sum()
        zp = np.exp(-pooled * ex).sum() / len(e)
        k = e.groupby('cohort')
        rate = k['n'].transform('sum') / k['ex'].transform('sum')
        zo = np.exp(-rate * ex).sum() / len(e)
        print(f'cells {len(g)} (cohorts {g.cohort.nunique()}), policies/cell median {g.n.median():.0f} min {g.n.min()}; '
              f'zeros observed {e.z.mean()*100:.2f}%  Poisson pooled {zp*100:.2f}%  Poisson at cohort rate {zo*100:.2f}%; '
              f'claims with zero loss {((e.n > 0) & (e.l == 0)).sum()}, loss with zero count {((e.n == 0) & (e.l > 0)).sum()}')
res = pd.concat(rows)
res.to_csv(out, index=False, float_format='%.6g')
print('wrote', out, len(res), 'rows')
