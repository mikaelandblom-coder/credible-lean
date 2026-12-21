# Comparing models fairly on real data

Working note, 2026-12-21 (owner's question: is ordinary CV biased, is nested CV the answer, is there a
general result, is simulation cheating?). The student's version is the section "Comparing models on data" of
`studies/thesis-topics/proposal.tex`; literature in `studies/literature.md` §10cl, §10i, §10x.

## 1. What the repo has

| Question | Result |
|---|---|
| Is a held-out score unbiased, also for a rule that was *chosen*? | Yes, if the choice did not see that year and its noise is independent of the fit: `CrossFit.integral_heldOutScore` |
| Is the winner's own score unbiased? | No, `E min ≤ min E`: `CrossFit.integral_min_score_le` |
| How often do held-out years find the better fit? | Rarely: Findings 60, 65; S103 |
| Does choosing on held-out years pay? | Groups: usually not (S96); mix weight: not on one year (S64) |
| Rolling origin with tests on monthly data | `app/monthly.js` (`rollingOrigin`, `dmTest`, `compareFits`), `notes/card-data.md` Step 7b |

Nested selection and simulating from each fitted rival: simulated in S198 (§4). Not done: a model confidence set.

## 2. The cost of choosing: first, crude bound (derived, not in Lean; superseded by §5)

Rules `k = 1..m`, fixed before the held-out period. Level error `L_k = Σ vⱼ(p_kj − μⱼ)²`, score
`S_k = Σ vⱼ(p_kj − μⱼ − εⱼ)²`, `ε` mean zero given the fits, any distribution, any covariance `Σ` across cohorts.
Then `S_k = L_k + C + ξ_k` with `C = Σ vⱼεⱼ²` common and `ξ_k = −2Σ vⱼ(p_kj − μⱼ)εⱼ`.
Let `k*` minimize `L`, `k̂` minimize `S`. From `S_k̂ ≤ S_k*`:

`L_k̂ − L_k* ≤ ξ_k* − ξ_k̂ ≤ max_k |ξ_k* − ξ_k| ≤ (Σ_{k≠k*} (ξ_k* − ξ_k)²)^{1/2}`,

and by Jensen `E L_k̂ − L_k* ≤ (Σ_{k≠k*} Var(ξ_k − ξ_k*))^{1/2}`, with
`Var(ξ_k − ξ_l) = 4 dᵀVΣV d`, `d = p_k − p_l`, `V = diag v`.

- *Reading.* The cost is first order in how much the predictions differ: near-equal rules cost nothing to confuse.
  A common shock in `Σ` does not diversify over cohorts unless `Σ vⱼdⱼ = 0`.
- *Check* (scratch, not a study): 300 worlds, `m` = 2–20, skewed noise with a common shock: regret at most 0.21 of the bound,
  0.06 on average. So it holds and is conservative.
- *Limits.* One period, or an average over periods with fixed rules. With refitting at each origin the rules change, and
  noise that persists over periods breaks `E[ε | fits] = 0`. The idea is standard; the log-type versions are in
  van der Vaart, Dudoit & van der Laan (2006).

## 3. Simulation

A world built from one model favours that model, S197 included. Use simulation for the power of the procedure, for the regret of
each candidate in the worlds of its rivals, and for worlds none of them describes; never as evidence for which model fits the cards.

## 4. What a simulation at the card size showed (S198)

Five fits, 5–80 cards, 5–12 years, eight worlds; `studies/runs/nested-selection.js`, numbers in `studies/LOG.md`.

- **The nested score is honest about the procedure, not about today.** No optimism from choosing, but it averages
  choices made with shorter histories: typically well above the deployed fit's true error, and further from it than
  the winner's own score. With fully developed 12-month windows it does not exist before about 6 years.
- **The winner's optimism is small** against the noise in a score: at most a quarter of the level error in the median
  (5 cards), near zero at 80 cards and 8 years.
- **Choosing is insurance.** It costs when the full fit is right and saves when the full fit's structure is wrong
  (median 28 % above the best fit, against 0 % for the full fit; worst 1380 % against 419 %).
- **It cannot see a recent change**, and a long history outvotes an old one. Look at the origins over time, not only
  at their mean.
- **The bound of §2 holds and is useless here**: at most 8 % of it was used, and it does not cover the next year.

## 5. A general statement: choosing costs only the noise the rules disagree on (proved: Finding 125, `Credibility/Selection/ModelChoice.lean`)

**Setting.** Any set `A` of rules (a list, or a whole curve such as mix weights), each a vector of predictions `p ∈ ℝᴶ`. Norm
`|x|² = Σ vⱼxⱼ²`, `v` the volume shares. `X` is whatever the rules are scored on (an average of held-out periods); `m` is what
we want to predict (next year's levels, say). `L(p) = |p − m|²`. The chosen `p̂` minimizes `|p − X|²` over `A`; `p*` minimizes `L`.
`U` is the span of the differences `p − p*`, `P` the projection on `U`, `r = dim U ≤ min(#A − 1, J)`.

**Claim 1 (every data set, no probability).** `√L(p̂) ≤ √L(p*) + 2|P(X − m)|`.

*Proof.* `|p̂ − X|² ≤ |p* − X|²`; expand around `m`: `L(p̂) − L(p*) ≤ 2⟨p̂ − p*, X − m⟩ ≤ 2|p̂ − p*|·|P(X − m)|
≤ 2(√L(p̂) + √L(p*))|P(X − m)|`. Divide by `√L(p̂) + √L(p*)`. Sharp: on a line put `m = 0`, `p* = b`, `X = −N`,
`p̂ = −(b + 2N)`, a tie.

**Claim 2 (second moments, any distribution).** Rules fixed given the past, `X = μ + ε̄`, `ε̄` the mean of `n` periods' noise,
uncorrelated across periods, with mean zero given the rules, one period's covariance `diag(sⱼ²/wⱼ) + c11ᵀ`, `wⱼ = vⱼW`, `sⱼ² ≤ s²`. Then

`E|P(X − m)|² ≤ r s²/(W n) + c|P1|²/n + |P(μ − m)|²`, and `E L(p̂) ≤ (√L(p*) + 2(E|P(X − m)|²)^{1/2})²`.

(In the norm's coordinates the noise is `s²/W` in every direction and the shock has one direction, `|P1| ≤ 1`.)

**What it says.**
- *Bad candidates cost nothing in themselves.* Only the number of independent directions `r` counts, not how bad the rivals are, nor how
  many rules lie on one curve. §2's bound grew with both.
- *Many cards make choosing cheap.* Estimating the cards' own means from `T` periods costs `J s²/(W T)`; choosing costs of
  the order `r s²/(W n)`: the ratio is about `(r/J)(T/n)`. This agrees with S198's 70 / 21 / 8 % at 5 / 20 / 80 cards.
- *A common shock does not diversify* over cards, only over periods: `c/n`.
- *A change enters whole*, `|P(μ − m)|²`, and neither cards nor periods shrink it. Scoring on the last `h` periods trades `r s²/(W h) + c/h`
  against the change since then: the choice between old and recent years.
- **Balance the rules before comparing them.** If all rules have the same volume-weighted mean (`Σ vⱼpⱼ` equal), then
  `P1 = 0`: a common shock and a common additive change drop out, and the choice does not depend on them at all, in any data set. So choose the cards'
  relativities on balanced rules, and the portfolio's level as a separate question with its own few data points (one per year).

**Limits.** An upper bound, not a prediction of the cost: in the check below the allowed excess is about half of §2's in the median, still
some fifty times the actual one. If fixed rules have seen the scored noise, `r` is replaced by `J` (`|P x| ≤ |x|`).
**Rules refitted at each origin are not covered** (corrected 2026-12-21: this note first said `J` replaces `r` there too). Their
predictions differ by period, so Claim 1 applies to the periods stacked, and `|P x| ≤ |x|` then leaves
`J s²/W + c`, which does not fall with the number of periods `n`. Noise that persists adds its covariances over periods. A change proportional to the level (a frequency break) is common only up
to the spread of the levels. The balance point needs the same weights in the score and in the mean.

**Check:** `notes/model_comparison.py`: 1500 random worlds, 600 000 draws, skewed noise, shocks and changes: Claim 1 never violated, Claim 2
holds within Monte Carlo error, no balanced choice moved by a common shift.

**Known pieces.** The argument is the standard one for least squares over a set; oracle inequalities for lists of estimators usually assume Gaussian or
bounded noise and get `log #A` (literature §10cl). Not found in this form in one short search: covariance with a common
shock, change included, and balance as the remedy. In Lean since 2026-12-21: Claim 1
`ModelChoice.sqrt_wdist_le`, Claim 2 `integral_wdist_choice_le_periods`, balance `forall_wdist_le_add_const_iff`. Open: rules refitted at each origin.
