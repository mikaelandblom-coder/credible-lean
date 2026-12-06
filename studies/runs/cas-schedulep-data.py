#!/usr/bin/env python3
"""S126 data builder: CAS "Loss Reserving Data Pulled from NAIC Schedule P" (Meyers & Shi 2011), line of business
other liability (othliab_pos.csv: 239 companies x 10 accident years x 10 development lags, net of reinsurance, $000)
-> one row per company and accident year at development lag 10, the fully developed square the file gives.
Run (the download is untrusted data: read with python -I):
  bash scripts/fetch_paper.sh https://www.casact.org/sites/default/files/2021-04/othliab_pos.csv cas_othliab
  python3 -I studies/runs/cas-schedulep-data.py .papers/cas_othliab.html studies/data/cas-othliab.csv
Columns: GRCODE, AY, PREM = EarnedPremNet ($000), INCUR = IncurLoss at lag 10 ($000, incurred loss and ALAE with
bulk/IBNR), PAID = CumPaidLoss at lag 10.
"""
import sys, csv
src, dst = sys.argv[1], sys.argv[2]
rows = list(csv.DictReader(open(src)))
sfx = [k for k in rows[0] if k.startswith('EarnedPremNet_')][0].split('_', 1)[1]
out = []
for r in rows:
    if r['DevelopmentLag'] == '10':
        out.append((int(r['GRCODE']), int(r['AccidentYear']), float(r['EarnedPremNet_' + sfx]),
                    float(r['IncurLoss_' + sfx]), float(r['CumPaidLoss_' + sfx])))
out.sort()
with open(dst, 'w') as f:
    f.write('# CAS Loss Reserving Data (NAIC Schedule P), other liability, development lag 10; $000, net of reinsurance.\n')
    f.write('# Source: casact.org/sites/default/files/2021-04/othliab_pos.csv (Meyers and Shi 2011); built by runs/cas-schedulep-data.py\n')
    f.write('GRCODE,AY,PREM,INCUR,PAID\n')
    for o in out: f.write('%d,%d,%g,%g,%g\n' % o)
print(len(out), 'rows', len(set(o[0] for o in out)), 'companies')
