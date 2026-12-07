# External review of the paper, 2026-12-07 (Google Deep Review)

An automated review of `paper/paper.tex` (the PDF of 2026-12-07), pasted by the owner and triaged
in a Default chat. Page numbers are the reviewer's; line numbers are `paper/paper.tex` on that date.
Each item: what to do, and whether it was checked. Tick items off (delete them) as a catch-up chat fixes them.

## A. Fixes (checked, or plainly right): paper catch-up

17. **§10 novelty table** (done 2026-12-07 for Findings 35, 38–40, 55, 63, 71–73, 76–80, 91, from the literature notes, abstracts only).
    Still open: Finding 65 (a better level estimate gains little held out): no literature check on file; add its row only after one.

## B. Check before changing

4. **References the reviewer suggests:** Wen & Liu (2026), "A new credibility estimation of process
   variance with applications"; Riegel (2026), "A chain ladder method using prior information on
   calendar year effects". Unverified (automated reviewers can invent references). Look them up
   (SciSpace, open access only) and log in `studies/literature.md` before citing.

## C. Research leads (owner decides; ranked by use to a pricing actuary)

1. **Crop breakdown test (study, Default).** §9.4: on raw 5-year crop data the one-ρ fit breaks
   down (deviance about 3× the pool's), read as "a year effect loading by year index, not by σ̂_j;
   not tested". Run the constant-loading shock model `C` (§8.4) on the same data.
2. **Cost of aggregating to cohort means (Lean, Opus).** With volume shares `w_jt/w_*t` moving
   over time, the cell-level BLUP over all `J·T` cells can hedge period shocks better than the
   cohort-mean BLUP. Closed-form excess via Handbook (24); lossless under proportional volumes
   `w_jt = u_j p_t` or no cross-cohort correlation (conjecture).
3. **Price `b_j ≥ 0` (study, then maybe Lean).** Constraining the portfolio weights removes
   `z_j < 0` for every `J`; compare against correlation damping on `K̂` in short, near-singular
   histories.
4. **H4 (S13), in-sample shock cancellation (Opus).** The only "Hypothesis" in Appendix D; not in
   §11. First step: sign of the cross term `E[AB]` as a function of the damping θ in `J`
   equicorrelated cohorts with a common period shock.
5. **Multiplicative blend on the Wisconsin fund.** Run Handbook (30) with volumes `w m^{2−p}` on
   LGPIF (§9.3 says not run); state how S98–S99 combined γ_Q with the multiplicative GLM.
6. Lower value, not proposed: Jewell (1974) in Lean; positioning the Lean work against Mathlib;
   generic perturbation bounds for `c_j`, `d*_jj`; Fisher-z / rank variance proxies for ρ̂ under
   infinite kurtosis (S42) unless S42 matters in practice.
7. §11 omits several open items from Appendix D (H4/S13; S19, S23, S25, S42, S59, S80, S83, S101;
   reserving: T7/S137, counts × severity SE, pattern pooling S143). Add a short list.
