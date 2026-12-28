# Article 4, a new lead: leave it out, estimate it freely, or give it credibility?

Claim sheet, 2026-12-28. No draft. By hand, checked numerically (floating point) on random worlds (S261, exploration, `studies/runs/three-choices.py`).

**Verdict after review (`sceptic`, same day): the algebra stands, the novelty does not.** Claim 1 is Finding 146 averaged over the effects (`Target.mse_drop_sub_mse_keep`); claim 3 is Finding 134 (d) used twice (`Core.predMse_blup_le_of_ref`); the best rule against leaving out is Finding 124. What is new is the three side by side, with one proof. That is a *synthesis article*, not a research article under the gate. One clause of claim 2 was false and is corrected below.

**The question.** A year, a zone, a group, a tariff factor or a month moves many cohorts together. An actuary can leave it out, estimate one free number per level (as a GLM factor), or give it credibility (a random effect). Which, and what does the wrong choice cost?

**Setting.** `K` the covariance matrix without the term, any design `X`, second moments only. The term is `Af`, one column per level, `f` with mean 0, uncorrelated with the target `θ` and the noise, `Cov f = G`. The target may load it: `θ + gᵀf`. `d₀` the best weights without the term, `e₀` their error in a world without it. `u = Aᵀd₀ − g`: how far those weights miss the target's own exposure to each level. `M = (AᵀPA)⁻¹`, `P = K⁻¹ − K⁻¹X(XᵀK⁻¹X)⁻¹XᵀK⁻¹`: the covariance matrix of the freely estimated effects (needs `[X A]` of full column rank; with a common mean and a column per level it never has, so contrasts are the normal case, and the free choice exists only if its target can be estimated: not for a level without data, nor for a long-run level with `g = 0`).

| Choice | Error above `e₀` |
|---|---|
| left out | `uᵀGu` |
| free | `uᵀMu` |
| credibility, `G` known | `min over t of tᵀMt + (u − t)ᵀG(u − t)` |

*Why, in three lines.* Let a rule's level totals move by `t` from `d₀`'s. The cheapest way to do that costs `tᵀMt`, and what is left of the exposure costs `(u − t)ᵀG(u − t)`. Leaving out is `t = 0`, free is `t = u`, credibility is the best `t`.

**Claims.**
1. *Border, iff:* leaving out beats estimating freely exactly when `uᵀGu < uᵀMu`. With one variance `β` for the term: `β < uᵀMu / uᵀu`, computed from `K`, the design and the target; with several levels the border differs between targets. The number of levels alone does not decide it.
2. *Credibility is never worse than either* (`G` known), and with one level contrast it saves at most half of the cheaper one. With several it can save much more. *Corrected:* I first wrote "and then the levels carry very unequal information"; false. `M = I`, `G = diag(100, 0.01)`, `u = (0.1, 1)`: left out 1.01, free 1.01, credibility 0.020. What must be very unequal is `G` measured against `M` (the eigenvalues of `M⁻¹G` on the contrasts); if `G` is a multiple of `M` the saving is at most half for any number of levels.
3. *A working `cG` is safe:* for `c ≤ 2` never worse than leaving the term out, for `c ≥ ½` never worse than free. So it is never worse than either simple choice if the size is within a factor two, `K` and the pattern of `G` are right, and `cG` is not fitted on the same data. *Not* if each level's variance is separately within a factor two: `G = I`, working `diag(½, 2)`, `u = (1, −2)` can cost up to 1.56 times leaving out (reviewer; compare Finding 137).
4. *Free of charge:* `u = 0` (a complete table with equal volumes, years that are alike in `K`, and a level averaged over the same years): the three agree. Not with serially correlated noise, nor for one year's target.

**It covers** a common year or calendar effect, groups, a crossed column, the monthly factor, and a tariff factor on an additive scale. So groups, crossed levels and tariffs come under one theorem, which is what article 4 lacked.

**Against it.**
- `G` and `K` are given. With `G` fitted, credibility can lose to both; claim 3 says how wrong the size may be, not how often a fit is that good.
- The algebra is short: completing a square, and a known kind of matrix (a parallel sum). Claim 1 is the mean-square criterion for a restriction (Toro-Vizcarrondo and Wallace 1968, not read) with a random effect and a target. Claim 3 is Findings 133 and 134 on the level effects; the free side is ridge regression with prior information (Swindel 1976).
- "Left out" keeps the other variances as they are; in practice a refitted `τ²` takes up part of the term (Finding 146).
- Multiplicative tariffs only through the change of units (paper §8); a GLM's log-link is not covered.
- No real data for the three-way comparison yet. S196 gives two of the three on CAS paid: leaving the accident-year effect out costs 0.9 to 10 % (median, by model), a free mean per year 0.1 % where there is no effect.

**Prior art, one round** (SciSpace and web, abstracts only): many simulations of fixed against random herd-year effects in animal breeding (Oikawa and Sato 1997; Babot et al. 2003), Cantet (1997) on leaving random effects out, Dixon (2016) on blocks. No exact three-way comparison and no border found. **Not searched enough to claim novelty.** To read first: Cantet (1997), Toro-Vizcarrondo and Wallace (1968).

**Score: not set.** Before the review the author's guess was 18 to 20 with N 3. Withdrawn: with 124, 134 and 146 as our own prior results and Toro-Vizcarrondo and Wallace (1968) and Swindel (1976) behind them, N 2 is the likely score, and that is below the gate whatever the total.

**What could still be saved:** the synthesis (the owner parked that kind of article the same day; the bar proposed in `notes/decisions.md` asks for one proof for several results, which this has). It would need a real portfolio with all three choices computed, and the reading above. **The open question that would be research:** the same three-way comparison with the term's variance *fitted* from few levels; close to article 2 (Theorem 5.1), so it might belong there.
