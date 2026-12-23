"""Florida NFIP county-year sums for studies/runs/nfip-county.js (S215).
Input: OpenFEMA's parquet files NfipPoliciesV3 and NfipClaimsV3 (about 2.6 GB, not in the repo), from
  https://www.fema.gov/about/reports-and-data/openfema/v3/Nfip{Policies,Claims}V3.parquet
Run:  python3 nfip-prep.py <dir with NfipPolicies.parquet and NfipClaims.parquet> <out.csv>   (needs duckdb)
Rules (studies/literature.md §10cx): policy-years per county and calendar year = days from the effective date to the
cancellation date, else the termination date, as a share of the year, times policyCount; coverage-years = the same
share times building + contents coverage (a policy's total, so not times policyCount). County = first five characters
of censusGeoid (policies), countyCode (claims); paid = building + contents + compliance, claims with paid > 0.
Latitude, longitude: policy-year weighted mean of the (one-decimal) policy coordinates over 2010-2025.
"""
import sys, duckdb

src, out = sys.argv[1], sys.argv[2]
c = duckdb.connect()
c.execute(f"""create table pol as
  select substr(censusGeoid,1,5) co, policyEffectiveDate a,
         coalesce(cancellationDateOfFloodPolicy, policyTerminationDate) b, policyCount n,
         coalesce(totalBuildingInsuranceCoverage,0) + coalesce(totalContentsInsuranceCoverage,0) cov,
         latitude::double lat, longitude::double lon
  from '{src}/NfipPolicies.parquet' where propertyState='FL' and censusGeoid like '12%'""")
c.execute("""create table ex as
  with s as (
    select co, y, greatest(0, date_diff('day', greatest(a, make_date(y,1,1)), least(b, make_date(y+1,1,1))))
             / date_diff('day', make_date(y,1,1), make_date(y+1,1,1))::double f, n, cov, lat, lon
    from pol, range(2010, 2026) r(y) where a < make_date(y+1,1,1) and b > make_date(y,1,1))
  select co, y, sum(f*n) py, sum(f*cov) cy, sum(f*n*lat) slat, sum(f*n*lon) slon,
         sum(case when lat is not null then f*n end) wll from s group by 1,2""")
c.execute(f"""create table cl as
  select countyCode co, yearOfLoss::int y, count(*) claims,
         sum(coalesce(amountPaidOnBuildingClaim,0) + coalesce(amountPaidOnContentsClaim,0)
             + coalesce(amountPaidOnIncreasedCostOfComplianceClaim,0))::double paid
  from '{src}/NfipClaims.parquet'
  where state='FL' and yearOfLoss between 2010 and 2025 and coalesce(amountPaidOnBuildingClaim,0)
        + coalesce(amountPaidOnContentsClaim,0) + coalesce(amountPaidOnIncreasedCostOfComplianceClaim,0) > 0
  group by 1,2""")
# Dade (12025) was renamed Miami-Dade (12086); any county without 16 years of exposure is reported and dropped.
print('county codes without 16 years of exposure:', c.sql("select co, count(*), sum(py) from ex group by 1 having count(*) < 16 order by 1").fetchall())
c.execute("""create table keep as select co from ex group by 1 having count(*) = 16 and min(py) >= 1""")
lost = c.sql("select sum(paid) filter (co is null or co not in (select co from keep)), sum(paid), "
             "sum(claims) filter (co is null or co not in (select co from keep)), sum(claims) from cl").fetchall()[0]
print('paid outside the kept counties: %.0f of %.0f; claims %s of %s' % lost)
c.execute(f"""copy (
  with ll as (select co, sum(slat)/sum(wll) lat, sum(slon)/sum(wll) lon from ex group by 1)
  select ex.co fips, ex.y as "year", round(py,2) policy_years, round(cy/1e6,4) coverage_musd,
         coalesce(claims,0) claims, round(coalesce(paid,0),0)::bigint paid_usd,
         round(lat,3) lat, round(lon,3) lon
  from ex join keep using (co) join ll using (co) left join cl on cl.co=ex.co and cl.y=ex.y
  order by 1,2) to '{out}' (header)""")
print(c.sql(f"select count(distinct fips) counties, count(*) n from '{out}'").fetchall())
print(c.sql(f"select year, round(sum(policy_years)) py, round(sum(coverage_musd)*1e6/sum(policy_years)) cov_per_py, "
            f"sum(claims) claims, round(sum(paid_usd)/1e6) paid_musd, round(sum(paid_usd)/sum(policy_years),1) cost "
            f"from '{out}' group by 1 order by 1"))
