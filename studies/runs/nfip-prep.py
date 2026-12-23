"""Florida NFIP county-year sums for studies/runs/nfip-county.js (S215).
Input: OpenFEMA's parquet files NfipPoliciesV3 and NfipClaimsV3 (about 2.6 GB, not in the repo), from
  https://www.fema.gov/about/reports-and-data/openfema/v3/Nfip{Policies,Claims}V3.parquet
Run:  python3 nfip-prep.py <dir with NfipPolicies.parquet and NfipClaims.parquet> <out.csv> [<zone-out.csv>]   (needs duckdb)
Rules (studies/literature.md §10cx): policy-years per county and calendar year = days from the effective date to the
cancellation date, else the termination date, as a share of the year, times policyCount; coverage-years = the same
share times building + contents coverage (a policy's total, so not times policyCount). County = first five characters
of censusGeoid (policies), countyCode (claims); paid = building + contents + compliance, claims with paid > 0.
Latitude, longitude: policy-year weighted mean of the (one-decimal) policy coordinates over 2010-2025.
Second file (S216): the same sums by county x zone group x year. Zone group from ratedFloodZone (the zone the policy
was rated in, on the policy and the claim): V = codes beginning V (coastal, wave action), A = codes beginning A (the
rest of the special flood hazard area, A99 included), X = all others (X, B, C, D, blank). Same kept counties.
A county x zone x year appears if it has exposure or a paid claim.
"""
import sys, duckdb

src, out = sys.argv[1], sys.argv[2]
zout = sys.argv[3] if len(sys.argv) > 3 else None
ZG = "case when ratedFloodZone like 'V%' then 'V' when ratedFloodZone like 'A%' then 'A' else 'X' end"
c = duckdb.connect()
c.execute(f"""create table pol as
  select substr(censusGeoid,1,5) co, {ZG} zg, policyEffectiveDate a,
         coalesce(cancellationDateOfFloodPolicy, policyTerminationDate) b, policyCount n,
         coalesce(totalBuildingInsuranceCoverage,0) + coalesce(totalContentsInsuranceCoverage,0) cov,
         latitude::double lat, longitude::double lon
  from '{src}/NfipPolicies.parquet' where propertyState='FL' and censusGeoid like '12%'""")
c.execute("""create table exz as
  with s as (
    select co, zg, y, greatest(0, date_diff('day', greatest(a, make_date(y,1,1)), least(b, make_date(y+1,1,1))))
             / date_diff('day', make_date(y,1,1), make_date(y+1,1,1))::double f, n, cov, lat, lon
    from pol, range(2010, 2026) r(y) where a < make_date(y+1,1,1) and b > make_date(y,1,1))
  select co, zg, y, sum(f*n) py, sum(f*cov) cy, sum(f*n*lat) slat, sum(f*n*lon) slon,
         sum(case when lat is not null then f*n end) wll from s group by 1,2,3""")
c.execute("""create table ex as select co, y, sum(py) py, sum(cy) cy, sum(slat) slat, sum(slon) slon, sum(wll) wll
  from exz group by 1,2""")
c.execute(f"""create table clz as
  select countyCode co, {ZG} zg, yearOfLoss::int y, count(*) claims,
         sum(coalesce(amountPaidOnBuildingClaim,0) + coalesce(amountPaidOnContentsClaim,0)
             + coalesce(amountPaidOnIncreasedCostOfComplianceClaim,0))::double paid
  from '{src}/NfipClaims.parquet'
  where state='FL' and yearOfLoss between 2010 and 2025 and coalesce(amountPaidOnBuildingClaim,0)
        + coalesce(amountPaidOnContentsClaim,0) + coalesce(amountPaidOnIncreasedCostOfComplianceClaim,0) > 0
  group by 1,2,3""")
c.execute("""create table cl as select co, y, sum(claims)::bigint claims, sum(paid) paid from clz group by 1,2""")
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
if zout:
    c.execute(f"""copy (
      select coalesce(e.co, l.co) fips, coalesce(e.zg, l.zg) "zone", coalesce(e.y, l.y) "year",
             round(coalesce(py,0),2) policy_years, round(coalesce(cy,0)/1e6,4) coverage_musd,
             coalesce(claims,0)::bigint claims, round(coalesce(paid,0),0)::bigint paid_usd
      from (select * from exz where py > 0 and co in (select co from keep)) e
      full join (select * from clz where co in (select co from keep)) l on l.co=e.co and l.zg=e.zg and l.y=e.y
      order by 1,2,3) to '{zout}' (header)""")
    print(c.sql(f"select zone, count(*) cell_years, round(sum(policy_years)) py, round(sum(paid_usd)/1e6) paid_musd, "
                f"round(sum(paid_usd) filter (policy_years < 1)/1e6, 2) paid_py_below_1, "
                f"round(sum(paid_usd) filter (policy_years = 0)/1e6, 2) paid_no_py, "
                f"count(*) filter (policy_years < 1) n_below_1 from '{zout}' group by 1 order by 1"))
