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

Not done: *nested* selection over several models (the choice repeated at every origin), a model confidence set,
simulating from each fitted rival.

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
