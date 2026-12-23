# Article 8: status

**Retired 2026-12-23: folded into article 10** (`../a10/article.tex`, Section 6), which was retired the same day; the material is now in the paper, §8 "Size belongs in the factor, and drift moves the best factor". The files stay because article 3 cites `a8/`. Not carried over: the split with a price for wrong year weights and the lag-1 noise.

| Stage | State |
|---|---|
| 1 Claim, prior art, score | **done 2026-12-23: below the gate**, 15 as it stood, 16 after the one attempt (gate 18 with N ≥ 3) |
| 2 Draft with hand proofs | **stopped by the gate**, not started. The question 0.19 against 0.44 is answered (S217). Errors found in the old draft are corrected in it (`CHANGELOG.md`) |
| 3 Independent checks | not started |
| 4 Refutation, fixes, rescore | not started |

**Decided (owner, 2026-12-23):** fold into article 10 (`next/article10-brief.md`); number 8 is retired when article 10's draft holds the material. No further work here.

## Score (fresh Opus scorer, read this sheet and the criteria, not the author)

| | N | P | G | S | F | Total |
|---|---|---|---|---|---|---|
| A, as it stood | 2 | 4 | 2 | 3 | 4 | **15** |
| B, with claims 4–8 | 2 | 4 | 4 | 3 | 3 | **16** |

N for B is the least certain; 3 would give 17. Strongest objection: the theory is a few lines from Meyers (1985) and the data do not show the harm: the border on the large side is never crossed, and on the small side one
interval of three excludes zero.

**Open objections (if the material is used).** Claim 6 needs a `τ²` that does not vary with size and `κ < 1`, and "exactly" holds only if volume varies freely at each size, so a company outside the range need not lose.
The factor 7 uses κ = 0.29 (Part 1 of S218), one third gives 8. Claim 8 holds for year weights `w^κ` and is a share of the noise `N*`; the price in the rate's error carries `z²`; 7–15 % and 118 % are actual losses, not the bound.
In claim 3, `ρ` is the covariance of scored and fitted level over `τ²`, not a correlation. Meyers' sentence on small and large insureds is argued from a loss limit that rises with premium. Level variance falling with size
(Gillam's `f/E`) would look the same in the between-company exponent.

**The lag-1 noise, 0.19 against 0.44 (S217).** It belongs to lag 1, not to accident year 1997. Dividing by the developed share presumes a year seen at 24 % is four times as noisy as a mature one; in a large company it is about 1.5 times,
because about 65 % of the year's own deviation shows at once. About half of that deviation is common to all companies. Finding 123 said "carried whole"; corrected.

## Claim sheet (stage 1, 2026-12-23)

**Question.** A company ten times larger is less noisy, but by less than ten. Where does size enter a credibility rate, and what does one noise level for all sizes cost?

### Version A: the draft as it stands
1. *Split.* Uncorrelated companies, known collective mean, noise `σ_j²/w_jt`: the error of a rule with year weights `v` and factor `z` is best + `(τ²+N*)(z−z*)²` + `z²(Nᵛ−N*)`. Size goes in `σ_j²`, hence in `z`; year weights stay proportional to volume.
2. *Evidence.* One public triangle (CAS workers' compensation, 83 companies): noise falls like `1/w` within a company, like `c^(-1/3)` between companies; one exponent for both wins for small and loses for large companies on held-out years.
3. *Drift.* If the scored level differs from the fitted one, the best factor moves from `z*` to `ρz*`.

### Version B: A plus the one attempt to add substance
4. *Any reference.* The split holds with any reference `B` in place of the known mean (a wrong tariff, an average of other companies, correlated levels), if its error is uncorrelated with the company's
   own noise; `τ²` becomes `T = E(B − μ_j)²`. Any year variances `s_t²`; best year weights `1/s_t²`. (Lean: known mean, `mse_vRule`; the general reference by hand, four lines; S219 checks it.)
5. *The border.* With `k_j = σ_j²/T`, `r = k/k_j` and volume `W`: one `k` gives a rate worse than the reference iff `r < 1/2` and `W/k_j < 1 − 2r`; worse than the company's own mean iff `r > 2` and `W/k_j > r/(r − 2)`.
   Worst cases over all volumes: `1/(4r(1−r))` times the reference's error, `r²/(4(r−1))` times the own mean's. (By hand, from `BlendMoments.errVar_le_zero_iff`, `errVar_le_one_iff`; S219.)
6. *Size span.* If the noise level grows like `c^(1−κ)`, one `k` is safe against both simple rates, whatever the volumes, exactly for companies within a factor `2^(1/(1−κ))` of the size where it is right (same `τ²` for all sizes).
   On the triangle (κ = 0.29): a factor 7 from smallest to largest safe size; the companies span a factor 1300.
7. *Evidence, new protocol runs (S218).* At fitted moments, the one-`k` rule is worse than the company's own mean for 38 of 83 companies (bootstrap 95 %: 0 to 71), worse than the collective mean for none.
   Held out, smallest third, one-`k` rule against own mean: +7 % [−40, +94], −15 % [−53, +88], +101 % [+8, +275] in three overlapping splits. Largest third against the collective mean: no difference seen (+0.5, +0.3, −7.6 %).
   Size in the factor alone against one `k`: smallest third −14, −17, −34 % (only the last interval excludes 0); with actual lag-10 outcomes as target the middle third is worse in all three splits (+4, +12, +6 %, each within noise).
8. *Year weights (S218).* For year weights `w^κ` the year-weight price is at most `(1+R^(1−κ))²/(4R^(1−κ)) − 1` of the noise, `R` the largest over the smallest yearly premium (Kantorovich's inequality); on the triangle 7–15 % in the median, 118 % at most.

### Overlap within the series
- Article 1: the vertex form (Lemma 4.1) and inverse-variance weights (Lemma 3.1) are its results; claim 1 is both, applied to one company. Articles 2: none beyond the setting.
- Article 3: the year-weight price is its Theorem 3.1(ii) for one company. The CAS prices of young years are its Section 5.
- Article 9 (planned) and 10: claim 5 is the one-company case of the theorem 10 is about (Findings 133, 134).

### Prior art (read 2026-12-23, full text, casact.org; `studies/literature.md` §10cy)
- **Meyers (1985)**, PCAS 72, workers' compensation / liability experience rating. The variance falls slower than `1/E`, so `E/(E+K)` gives credibilities "too small for the small insureds, and too large for the large insureds";
  proposes `E/(EJ+K)`. Efficiency of a wrong `Z` is `2Z − Z²/Z_m`, **negative iff `Z > 2Z_m`**: the reference half of claim 5's border (known mean), and the factor price of claim 1.
- **Gillam (1992)**, PCAS 79: the NCCI plan makes `K` a function of size, `K = E(CE+D)/(E+F)`, fitted by testing; "smaller sizes deserved more credibility and the larger sizes deserved much less".
- **Mahler (1986)**, PCAS 73: a wrong `k` costs at most `(T−1)²/(4T)` against the best rule. **Mahler (1998)**, PCAS 85: covariances with parameter uncertainty, risk heterogeneity and drift; credibility by size; years of different volume.
- **Morris (2026)**: one `K` under-credits small accounts on held-out commercial auto data (abstract). **Smyth and Jørgensen (2002)**: dispersion modelled on covariates.
- Own-experience half of claim 5: classical for ridge regression (§10cs, §10cv). Not found: claim 5's volume conditions and worst cases as formulas, claim 6, the split of factor and year weights with different size exponents within and between companies.
