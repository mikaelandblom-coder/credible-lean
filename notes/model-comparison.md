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

## 2. The cost of choosing (derived, not in Lean)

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

