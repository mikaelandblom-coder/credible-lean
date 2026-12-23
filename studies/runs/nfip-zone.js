// S216: does a flood-zone tariff carry the loss level that county rates could not (S215)? Florida NFIP, county × zone
// group × year 2010–2025, held out by year. Data: studies/data/nfip/florida-county-zone-year.csv (nfip-prep.py).
//
// PROTOCOL, written and committed before any fit was run (2026-12-23).
//   Seen before writing it: S215's results; statewide paid by raw rated zone before and after 2021 (A and V carry most);
//     exposure by zone group and year; that no paid claim sits in a county × zone × year without exposure.
//   Zone groups (NFIP's rated zone): V (coastal), A (rest of the special flood hazard area), X (all others).
//   Cells: 67 counties × zone group (no V inland). Volume: policy-years. Ratio: paid loss per policy-year.
//   Loss scale: S215's (header of nfip-county.js). PRIMARY "relative": fit-year ratios divided by that year's state
//     ratio; held-out predictions scaled to the year's state total, error in units of the state's ratio, each held-out
//     year counts once. SECONDARY "dollar": coverage-index dollars, not rescaled. No cap, nothing dropped.
//   Held out: leave one year out (primary), and fit on the 10 or 5 years before.
//   Fits, none with a hand-set parameter (credibility is Bühlmann–Straub, τ̂² ≤ 0 truncated to 0):
//     state      the state rate (= 100 in the tables)
//     county     S215's Bühlmann–Straub on counties, the county rate in every zone
//     zone       zone tariff: each zone group's pooled rate
//     z+county   tariff × county factor, BS on county loss / tariff-expected loss (weights: expected loss)
//     z+county it the same, tariff and county factors refitted in turn until they settle
//     z+cell     tariff × county × zone factor, one BS over all cells
//     z+cell/zone the same, BS separately in each zone group (own variances)
//     z+both     two-level (hierarchical) BS: county factor, and county × zone factor around it
//   Scores: policy-year-weighted squared error (primary) and Poisson deviance. PRIMARY unit: the county × zone cell
//     (what a tariff prices). Secondary unit: the county (S215's), predictions added up with the held-out year's
//     exposure mix. SE of differences with held-out years as replicates, against the state rate and the zone tariff.
//   Questions: (1) zone against state; (2) each z+… against zone.
//   Which years carry it: each held-out year's share of the state rate's error and of the zone tariff's gain, and the
//     scores without the two years with the largest absolute share of that gain (this rule, not a chosen year).
//   Also: whether county factors on top of the tariff persist (correlation between odd/even years, first/last eight).
// Run: node studies/runs/nfip-zone.js [WIN=0]
'use strict';
