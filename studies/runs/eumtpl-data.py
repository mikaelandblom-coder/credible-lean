#!/usr/bin/env python3
"""S124 data builder: euMTPL (CASdatasets, GPL >= 2) -> cohort-year cells with the policy-level sufficient statistics.

euMTPL: 2,373,197 policy-years of a European MTPL portfolio, calendar years 7, 8, 9 (policy_id unique per row: the
policies of one year are not followed into the next), claim counts and costs for four claim types (nc, cg, fcg, cd).
For each cohort definition and claim type, one row per (cohort, year):
  n policies, W exposure, N claims, L loss, Z claim-free policies, and the sums that give the within-cell noise
  from the policies themselves: SqN = sum n_i^2/e_i, SqL = sum l_i^2/e_i, SqY = sum_{n_i>0} l_i^2/n_i.
Run (the .rda is untrusted data: read with python -I):
  curl -sL -o $TMPDIR/euMTPL.rda https://raw.githubusercontent.com/dutangc/CASdatasets/master/data/euMTPL.rda
  pip install pyreadr   # once
  python3 -I studies/runs/eumtpl-data.py $TMPDIR/euMTPL.rda studies/data/eumtpl-cells.csv
Also prints the zero profile of the counts (observed claim-free share against Poisson at the pooled rate and at each
cohort's own rate).
"""
import sys
import numpy as np
import pandas as pd
import pyreadr

src, out = sys.argv[1], sys.argv[2]
e = pyreadr.read_r(src)['euMTPL']
e['year'] = e['year'].astype(int)
TYPES = {'all': ['nc', 'cg', 'fcg', 'cd'], 'cd': ['cd']}
fuel = e['fuel_type'].astype(str)
e['fuel4'] = np.where(fuel.isin(['B', 'D', 'G']), fuel, 'X')
e['prov'] = e['province'].astype(str)
COHORTS = {'province': ['prov'], 'prov_gender_fuel': ['prov', 'gender', 'fuel4']}
rows = []
for tname, ts in TYPES.items():
    e['n'] = e[[f'num_{t}' for t in ts]].sum(axis=1)
    e['l'] = e[[f'cost_{t}' for t in ts]].sum(axis=1)
    ex = e['exposure'].astype(float)
    e['sqN'] = e['n'] ** 2 / ex
    e['sqL'] = e['l'] ** 2 / ex
    e['sqY'] = np.where(e['n'] > 0, e['l'] ** 2 / e['n'].clip(lower=1), 0.0)
    e['z'] = (e['n'] == 0).astype(int)
    e['one'] = 1
    for cname, keys in COHORTS.items():
        g = e.groupby(keys + ['year'], observed=True).agg(
            n=('one', 'sum'), W=('exposure', 'sum'), N=('n', 'sum'), L=('l', 'sum'), Z=('z', 'sum'),
            SqN=('sqN', 'sum'), SqL=('sqL', 'sum'), SqY=('sqY', 'sum')).reset_index()
        g['cohort'] = g[keys].astype(str).agg('|'.join, axis=1)
        g['def'] = cname
        g['type'] = tname
        rows.append(g[['def', 'type', 'cohort', 'year', 'n', 'W', 'N', 'L', 'Z', 'SqN', 'SqL', 'SqY']])
        # zero profile
        pooled = e['n'].sum() / ex.sum()
        zp = np.exp(-pooled * ex).sum() / len(e)
        k = e.groupby(keys, observed=True)
        rate = (k['n'].transform('sum') / k['exposure'].transform('sum'))
        zo = np.exp(-rate * ex).sum() / len(e)
        print(f'{cname:18s} {tname:4s} cells {len(g):5d} (cohorts {g.cohort.nunique()}), policies/cell median {g.n.median():.0f} '
              f'min {g.n.min()}; zeros observed {e.z.mean()*100:.2f}%  Poisson pooled {zp*100:.2f}%  Poisson at cohort rate {zo*100:.2f}%')
res = pd.concat(rows)
res.to_csv(out, index=False, float_format='%.6g')
print('wrote', out, len(res), 'rows')
