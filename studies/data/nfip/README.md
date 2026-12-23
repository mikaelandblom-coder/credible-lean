# Florida NFIP county-year sums (S215, S216)

`florida-county-year.csv`: 67 counties × 2010–2025. `policy_years`, `coverage_musd` (building + contents coverage-years,
$ million), `claims` (paid claims), `paid_usd` (building + contents + compliance, nominal, as of November 2026), `lat`,
`lon` (policy-year weighted county centre). Built by `studies/runs/nfip-prep.py`; no policy or claim rows.

`florida-county-zone-year.csv` (S216): the same sums by zone group of the rated flood zone (`V`, `A`, `X` = all
others), without `lat`, `lon`; written by the same script.

Source: OpenFEMA, datasets *NFIP Redacted Policies* (`https://www.fema.gov/api/open/v3/NfipPolicies`) and *NFIP
Redacted Claims* (`https://www.fema.gov/api/open/v3/NfipClaims`), accessed 2026-12-23. This product uses the Federal
Emergency Management Agency's OpenFEMA API, but is not endorsed by FEMA. The Federal Government or FEMA cannot vouch
for the data or analyses derived from these data after the data have been retrieved from the Agency's website(s).
