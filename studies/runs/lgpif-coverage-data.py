"""LGPIF by coverage (Frees' Wisconsin property fund, 2006-2010): the six coverages with their amounts and yearly
claims, from the CRAN package `assessor` (data/LGPIF.rda, GPL >= 3; via its GitHub mirror cran/assessor).
Writes studies/data/lgpif/LGPIF-coverages.csv (gitignored). Needs `pip install pyreadr`. Called by
lgpif-coverage.js when the CSV is missing. Note: the package docs call CoverageXX a log amount; it is the amount
in $M (CoverageBC equals BCcov/1e6 of PropertyFundInsample.csv in 5,623 of 5,639 rows)."""
import os, sys, urllib.request
import pyreadr
d = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'lgpif')
os.makedirs(d, exist_ok=True)
rda = os.path.join(d, 'LGPIF.rda')
if not os.path.exists(rda):
    urllib.request.urlretrieve('https://raw.githubusercontent.com/cran/assessor/master/data/LGPIF.rda', rda)
df = list(pyreadr.read_r(rda).values())[0]
C = ['BC', 'IM', 'PN', 'PO', 'CN', 'CO']
df[['PolicyNum', 'Year'] + ['Coverage' + c for c in C] + ['Claim' + c for c in C] + ['Freq' + c for c in C]] \
    .to_csv(os.path.join(d, 'LGPIF-coverages.csv'), index=False)
print('wrote', os.path.join(d, 'LGPIF-coverages.csv'), len(df), 'rows', file=sys.stderr)
