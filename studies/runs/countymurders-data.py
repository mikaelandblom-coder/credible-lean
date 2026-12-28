#!/usr/bin/env python3
"""Cuts studies/data/countymurders.csv (county, state, year, murders, population) out of the PyPI package
`wooldridge` 0.5.0 (dataset `countymurders`: US Census Bureau and FBI Uniform Crime Reports, 1980-1996, as its
description says; not checked against those sources). Nothing is filtered or changed.
  pip download --no-deps wooldridge==0.5.0 -d <empty dir>
  python3 -I studies/runs/countymurders-data.py <empty dir>/wooldridge-0.5.0-py3-none-any.whl"""
import bz2, csv, io, pathlib, sys, zipfile

text = bz2.decompress(zipfile.ZipFile(sys.argv[1]).read('wooldridge/datasets/countymurders.csv.bz2')).decode()
rows = sorted((int(r['statefips']), int(r['countyid']), int(r['year']), int(r['murders']), int(r['popul']))
              for r in csv.DictReader(io.StringIO(text)))
out = pathlib.Path(__file__).resolve().parent.parent / 'data' / 'countymurders.csv'
with out.open('w', newline='') as f:
    f.write('# US county murders 1980-1996, from the PyPI package wooldridge 0.5.0 (countymurders); see runs/countymurders-data.py\n')
    w = csv.writer(f, lineterminator='\n')
    w.writerow(['state', 'county', 'year', 'murders', 'popul'])
    w.writerows(rows)
print(len(rows), 'rows')
