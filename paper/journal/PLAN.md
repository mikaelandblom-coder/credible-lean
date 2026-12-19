# Journal article: plan (for the owner to approve)

Draft of 2026-12-13. Roadmap step 2f (`notes/roadmap.md`). Inputs: the review triage
`paper/reviews/2026-12-13-chatgpt-review.md` (A, B, C, F), `paper/ARXIV.md` §1, and the
paper `paper/paper.tex` (sections named below). Source: `paper/journal/article.tex`.

## What the article is

- **One focused theory article**, about 20 pages plus appendix proofs, versioned (owner, 2026-12-14; was
  "frozen once submitted"; changes in `paper/journal/CHANGELOG.md`), no syncing with `paper.tex`. It goes to SSRN first as a working paper, then arXiv (owner, 2026-12-14; 2026-12-13: no journal submission planned for now).
- **Self-contained** (`paper/ARXIV.md` §1): every result it uses is stated in it; every
  theorem and proposition has a hand-written proof (main text if short, else Appendix A),
  taken from the blueprint's informal proofs. No "Finding n", "S n" or "Handbook (n)"
  citations. It cites the paper (Zenodo concept DOI 10.5281/zenodo.24054631, with the version
  number) as the full account, and the Lean release by its version and DOI.
- **Lead with three contributions** (review A1, F): (i) the factor for any positive definite
  `K`, when it leaves [0,1], and the own-data weight `c_j` to report; (ii) the exact price of
  the blend form against the BLUP and when it is zero; (iii) balance, short. Then one
  paragraph on the formalization. No "Part I"; an independent title.
- **Voice:** journal style ("we", definitions before use, numbered theorems), not the
  paper's "you". Notation: the paper's (Appendix "Notation"), so later articles share it.
- **Builds alone with pdfLaTeX:** own preamble, standard packages only, references typed
  by hand (no `.bib`), version line fixed text. CI builds it in an empty folder and
  publishes the draft PDF at `/latest/?article` (added with this plan).

## Title

Chosen (owner, 2026-12-15): *Bühlmann–Straub credibility with correlated cohorts: factor, efficiency and balance.* It replaces the title of 2026-12-14 (*Optimal credibility blending under correlated cohort noise: factor, efficiency and balance*): the Bühlmann–Straub name is what an actuary searches for. Later articles in the series share the prefix (`paper/journal/SERIES.md`). Earlier candidates:

1. *Optimal credibility blending under correlated cohort errors* (the reviewer's).
2. *The credibility factor under correlated noise: range, price and balance.*

## Outline (pages approximate)

| § | Section | Content (paper section → article) | Proofs | pp. |
|---|---------|-----------------------------------|--------|-----|
| 1 | Introduction | Problem and the travel-card example (paper §1); three contributions; novelty table; formalization paragraph; relation to the thesis and the paper; outline | – | 3 |
| 2 | Model and the matrix `K` | Model eq. (paper §2.1), assumptions table (trimmed), `K = L + N`, `K_ij = σ²_ij ρ_ij + τ²δ_ij`; Prop: `K ≻ 0` if `τ² > 0` and `(ρ_ij) ⪰ 0`; remarks: `J ≥ 2` needed, PSD not PD (thesis gap), moments exist iff `(ρ_ij) ⪰ 0` | Prop 2.1 short, main text | 2 |
| 3 | Weights | Thm: inverse-variance weights within a cohort; Thm: GLS weights `b = K⁻¹1/1ᵀK⁻¹1`, `s² = 1/1ᵀK⁻¹1`; Lemma: `Kb = s²1` (every cohort covaries equally with `μ̂`); remark: negative weights, minimum-variance portfolio | classical; 2–3 lines each, main text | 1.5 |
| 4 | The optimal factor | Thm: vertex form for any two unbiased estimates (thesis eq. 7); **Thm A**: `z_j = (L_jj − (Lb)_j)/(K_jj − s²)`, so `(1−b_j)τ²/(τ²+v_j−s²)` for `L = τ²I`, any `K ≻ 0`; Cor: diagonal `K` gives Bühlmann–Straub; two cohorts; equal covariances (`b = z/z_*`); remark: fails for three cohorts with unequal covariances, the converse for `J = 3` (stated, proof cited to paper and Lean); **Prop: the cost of ignoring correlation** (plain Bühlmann–Straub on correlated cohorts: two cohorts at most `1/(1 − ρ²)` times the best error; in general a bound from the extreme eigenvalues of the noise correlation table, Wielandt/Kantorovich; its stated MSE is off to first order) (paper §3.3) | main text and App. A | 3 |
| 5 | When `z` leaves [0,1] | Two cohorts: `z_1 > 1` iff `σ_1 < σ_2ρ` below the singularity; singularity `ρ*` and when it is reachable; sign flip; the blend is smooth (`z_1(1−b_1) = τ²/D`); **Thm B**: `|c_j − b_j| ≤ τ²/λ_min(K)` for any `J`; three-cohort negative `z` with `b_j > 1`; Prop: clipping a held-out `ẑ` never hurts iff `z* ∈ [0,1]`; recommendation: report `c_j`, don't clip | App. A (all short) | 2.5 |
| 6 | The price of the blend form | BLUP `d* = K⁻¹ℓ + (1 − 1ᵀK⁻¹ℓ)b` (Goldberger); Pythagoras `mse(d) = mse(d*) + (d−d*)ᵀK(d−d*)`; **Thm C**: price of the blend = that quadratic form, zero iff `K_ij` is constant over `i ≠ j` (so: no correlation, two cohorts, equal covariances); Cor: moving a share θ to the BLUP leaves `(1−θ)²`; Prop: one common correlation makes the BLUP a three-term blend (Sherman–Morrison) | App. A | 2.5 |
| 7 | Balance | **Thm D**: blend balanced for volumes `u` iff `u_j(1−z_j) ∝ b_j`; Cor: diagonal `K` → precisions; Bühlmann–Straub → exposures; balancing volumes can be negative under correlation; Thm: best balanced correction (Wang–Fuller–Qu form), common shift best when `κ_j` constant (independent cohorts); counterexample under correlation; **Thm E**: the shift loses at most the volume-weighted price of the blend form | App. A | 2 |
| 8 | Estimation, in one page | Pair estimators of the noise covariances from same-period cross products (Poon and Lu) and of `τ²`; unbiased for any distribution, `T ≥ 2`, `J ≥ 2`; unequal histories: the per-pair count replaces `T − 2`; plug-in `K̂` repaired by truncating `τ̂²` and damping; pointer to the paper for the rest (fit with no hand-set parameters, price of fitting) | statements; proof sketch App. A, full proofs cited to Lean | 1 |
| 8b | Immature years as pricing data | Pricing on estimated ultimates is a predictor from aggregated cells (`K_x = G K_D Gᵀ`), with an exact price against the BLUP from the cells; a chain-ladder ultimate enters as an observation with volume `w·p` and loses nothing; a Bornhuetter–Ferguson ultimate fed in with its standard error as if independent shrinks twice (`cov(e_BF, U) = −(1−p)τ²`); treating young years as exact understates their noise; a development pattern pooled over cohorts is a shock they share and creates cross-cohort covariance (paper §6.7, "Ultimates as pricing data") | App. A | 2 |
| 9 | A three-cohort example | `τ² = 1`, `v = (0.25, 1, 4)`, `ρ = 0.8`: `K`, table of `b_j, z_j, c_j`, blend MSE, BLUP MSE, excess (34%, 23%, 1%), weight vectors (paper §3.4, "One example with everything, by hand"; recomputed 2026-12-13) | numbers | 1.5 |
| 10 | Conclusion | What changes in practice (four lines); what the paper adds (extensions, four data sets, with the empirical caveat: they do not show that correlation improves individual rates, paper §9); follow-up articles | – | 1 |
| – | Statement on the use of AI | Paper §1.1 "Who did what, and what was checked by hand", adapted (release, which theorems the owner has checked once done) | – | 0.5 |
| A | Proofs | Hand proofs of §§4–8, from the blueprint (chapters 01, 03, 05, 07, 10) | – | 4 |
| B | Lean concordance | Each numbered result → Lean declaration(s), release tag | – | 1 |
| – | References | About 20–25, from `paper/references.tex` | – | 1 |

Total about 28 pages with appendices; trim candidates if length bites: the
three-term BLUP (§6), the clipping proposition (§5), the estimation page (§8).

### Results and their sources

| Article | Blueprint (informal proof) | Lean | Thesis |
|---------|---------------------------|------|--------|
| Prop 2.1 `K ≻ 0` | ch. 02 (model) | `Model.K_posDef` family | §2.3–2.5 |
| GLS weights, `Kb = s²1` | 03-weights `thm:glsWeight_optimal`, `lem:mulVec_glsWeight` | `glsWeight_optimal`, `mulVec_glsWeight` | eqs. (23)–(25) |
| Vertex form | 01-blend `lem:errVar_eq` | `BlendMoments.errVar_eq` | eqs. (6)–(7) |
| Thm A | 03-weights `thm:Core_levelMoments_bestZ_eq`, `thm:Core_bestZ_eq` | `Core.levelMoments_bestZ_eq`, `Core.bestZ_eq` | eq. (26) |
| Special cases | 03-weights `thm:Core_diag`, `thm:Core_b_eq_of_equalCov`; 05-two | `Core.b_of_diag`, `Core.b_eq_of_equalCov`, `TwoCohorts.*` | §2.6–2.7 |
| `z_1 > 1`, singularity, sign | 05-two `thm:z1_gt_one_iff`, `thm:singularity_reachable_iff`, `thm:z1_neg_iff` | `TwoCohorts.*` | §2.7, eqs. (32)–(34) |
| Smooth blend, Thm B | 05-two `thm:two_blend_continuous`, `cor:Core_bestZ_bounded_eig` | `TwoCohorts.bestZ_mul_one_sub_b1`, `Core.abs_bestZ_mul_one_sub_le_eigenvalues` | new |
| Clipping | 01-blend `thm:clipZ` | `BlendMoments.errVar_clipZ_le` | eq. (34) |
| BLUP, Thm C | 10-moments `thm:Core_blup_optimal`, `thm:Core_blend_price`, `cor:Core_blend_blup_equalCol` | `Core.blupWeight_optimal`, `Core.errVar_eq_blupWeight_add`, `Core.exists_blendWeight_eq_blupWeight_iff` | new |
| Three-term BLUP | 10-moments `thm:Core_blup_rankOne` | `Core.blupWeight_diag_add_rankOne` | new |
| Thm D | 07-balance `thm:Core_balance`, `cor:Core_balance_diag` | `Core.balanced_iff`, `Core.balanced_iff_of_diag` | §2.9 |
| Shift, Thm E | 07-balance `thm:Core_bestCorrection`; 10-moments `thm:Core_commonShift_price` | `Core.bestCorrection_optimal`, `Core.commonShift_le_add_blendPrice` | new |
| Estimators | 06-estimation; 09-unequal | `Unequal.KHat_unbiasedMean` etc. | §2.8 |

Lean names are to be checked against the release when Appendix B is written
(`scripts/handbook_check.py`-style check by hand or a small script).

### Novelty table (introduction)

Rows (review A4), each "what was known / what is added":
Bühlmann–Straub (1970) · Poon and Lu (2015), Poon (2013) · Goldberger (1962) ·
small-area benchmarking (Wang, Fuller and Qu 2008). Taken from the paper's §10 table
("Novelty, claim by claim"), cut to the article's three contributions.

## What stays out

Higher moments and the plug-in error decomposition; all extensions (unequal histories
beyond the estimator count, groups, crossed levels, monthly factor, vector levels,
reserving as such (the chain-ladder/Bornhuetter–Ferguson blend `Z*`, standard errors of ultimates, Kalman: a second article); only its pricing side, §8b, is in;
choosing cohorts; the four data sets (one sentence with the caveat); studies and the app.

## Decisions (owner, 2026-12-13)

- **arXiv only, for now.** No journal submission planned (hobby project, no time for a
  referee process). The article stays self-contained, as arXiv asks; journal
  formatting, page limits and the "citation of the release last" step are dropped. A
  journal can still be tried later from the same file.
  *Superseded in part by the decision of 2026-12-14 below: SSRN first, arXiv later; the article
  is versioned, not frozen.*
- **SSRN first, arXiv later; versioned (owner, 2026-12-14).** The article is posted on SSRN as
  "Working paper, comments welcome" (`paper/journal/SSRN.md`); arXiv after the owner's hand check
  of statement groups 5, 8, 10, 11, 12 (step 8). "Frozen" became "versioned": each revision gets
  a fixed version line (version, date, commit) and an entry in `paper/journal/CHANGELOG.md`
  (newest first). Order of work: `paper/ARXIV.md` §6.
- **No hand-check promise (owner, 2026-12-16).** The owner read the whole article and annotated it
  (`paper/reviews/2026-12-16-owner-article-review.md`) but does not promise a line-by-line hand
  check; the AI statement no longer names one. Whether arXiv still waits for one (step 8) is open.
- **Title:** option 2 above, unless the content changes significantly.
- **Data:** none. A later version may add real card data from the future master thesis.

- **The thesis** (Andblom 2023) is cited in the introduction and the references; theorems
  that restate a thesis result give its equation number ("thesis eq. (26)").
- **Cost of ignoring correlation:** in, as a proposition in §4.
- **Extension:** the pricing side of reserving, immature years as pricing data (§8b):
  ultimates, not capital, so it bears directly on a pricing actuary whose young years are
  underdeveloped (owner). The reserving blend itself stays for a second article.

## Open questions for the owner

1. ~~**arXiv primary category**~~ Decided (owner, 2026-12-13): **q-fin.RM** primary, **math.ST** as cross-list.
2. **A credibility expert to check the novelty claims** (review A4), if one can be found.
3. **Groundwork for later articles** (Default chat, 2026-12-14; candidate, not decided). **(i) and (iii) done 2026-12-14**: (i) is now Proposition 4.4 (`prop:zL`, with its Appendix A row); (iii) is a notation paragraph in §8; (ii) stays with article 3. The
   series (`SERIES.md`) builds on this article; three places where later articles would
   otherwise rebuild: (i) the factor with a general level covariance `L` is only the
   remark `rem:zreg` after the factor theorem: promote it to a numbered result so article 4 (extensions) can
   cite it (cheap; Lean already has it, `Core.levelMoments_bestZ_eq`); (ii) the BLUP is
   over cohort averages only, while article 3 needs the predictor from period cells
   (leave to article 3, as it would grow this one); (iii) §8 fixes no notation for `K̂`
   and the per-pair counts that article 2 will use (optional, a few lines).
4. ~~**Server**~~ Decided (owner, 2026-12-14): SSRN first as a working paper, arXiv later; facts in
   `paper/ARXIV.md` §4, checklist `paper/journal/SSRN.md`.

## Steps

1. Plan (this file) — owner approves or edits.
2. Introduction drafted in `article.tex` (done 2026-12-13, as a first draft), with the
   section skeleton, the AI statement and references for the introduction.
3. §§2–4 and their proofs (Sonnet: transcription from the blueprint and the paper). **Done 2026-12-13**: all proofs in the main text (none moved to Appendix A); also in §4: the BLUP lemma (needed for the proposition on ignoring correlation, reused in §6), the three-cohort converse with its proof, the two-cohort and common-shock cases as one corollary.
4. §§5–7 and their proofs (Sonnet; Opus only if a proof needs re-deriving). **Done 2026-12-13**: all proofs in the main text. Two cohorts: full trichotomy for `z_1` in terms of `ρ` and `ρ*`, `c_1 = 1 − σ_1(σ_1 − ρσ_2)/D` (so `c_1 > 1` iff `σ_1 < ρσ_2`, singularity or not); Thm B stated two-sided, `0 ≤ c_j − b_j ≤ τ²/λ_min(K) ≤ 1`; three-cohort example `z_1 = −1`; Thm C with the iff proof (constant-residual lemma); Thm E stated with the exact excess of the shift, `Σ u_j(ψ_j − ψ̄)²/V`, then the two bounds up to the price. New in the article (not in the blueprint as such): the exact excess formula and `c_j ≥ b_j`; both follow in two lines from the blueprint's lemmas, but Appendix B should say which Lean declarations they rest on. Open for the read-through (step 6): the introduction says "under correlation no positive volume measure may balance the best blend"; §7 proves it only when some `b_j < 0` and all `z_j < 1`, so soften the sentence.
5. §§8–10, Appendix B (Sonnet). **Done 2026-12-13**: sections are numbered 8 Estimation, 9 Immature years (the plan's 8b), 10 Example, 11 Conclusion; Appendix B is a table of each numbered result with its Lean declarations (every name checked against `progress.py --proved`) and says which statements go beyond the blueprint. The example's numbers were recomputed (excess 33.6%, 23.5%, 1.0%). New in the article, not in the blueprint as such: the damping proposition as stated (positive semidefinite `N̂` with positive diagonal), Prop. 9.1 for a general row covariance `R`, Prop. 9.2(ii) (the weight on the data after double shrinkage, positive iff `pv < (2−p)τ²`, so BF can *over*-weight very noisy data), and 9.3 without `E ρ = 1`. For the read-through (step 6): the introduction says that every theorem, proposition, lemma and corollary is proved in Lean, which Appendix B qualifies (shift excess, `c_j ≥ b_j`, the limit in Prop. 5.3, Prop. 4.8(c), Prop. 9.2(ii)); Appendix A is empty since all proofs are in the text, so delete it and the intro's sentence that points to it; the paper's "How the fitted predictor reads" gives cohort 1's three-term BLUP weights as 0.80, −0.25, 0.45, while recomputation gives 0.952, −0.254, 0.301 (0.80 is the Bühlmann–Straub factor).
6. Abstract (≤ 1920 characters, for arXiv too) and a read-through against `ARXIV.md` §1. **Done 2026-12-13**: abstract (1896 characters with markup); the introduction now says "nearly every" result is proved in Lean and points to Appendix A (the Lean appendix, since the empty proofs appendix is deleted); contribution 3 says the best blend can be unbalanced for every positive measure when some `b_j < 0` and all `z_j < 1`. Read-through: no Finding/S/Handbook citations, no relative links, builds alone with pdfLaTeX (27 pages, no warnings). Left for step 8: release tag in Appendix A and the Zenodo version in the reference to the paper (both `[to be fixed]`), and the header comments naming repo files (strip them before the arXiv upload).
7. Owner's statement check (review C) and update of the AI statement. **Done 2026-12-13**: the owner skipped the hand check; all results were reviewed by AI (Opus) only, see `paper/journal/statement-check.md` and Finding 112; the AI statement says so. Left: blueprint remark and Pending lines for Finding 112; mark uncovered parts "paper only" in Appendix A.
8. External review (roadmap 2f), fixes, release v4.0.0, the article cites it, then arXiv.
   *2026-12-14, polish before review:* abstract, introduction and conclusion item 4 say a year's own ultimate is best predicted by BF with the credibility prior (Cor 9.3; abstract 1913 characters); "every theorem, proposition, lemma and corollary" is in Lean (all 28 numbered statements are in Appendix A; checked by script); `statement-check.md` has a Sonnet section for Thm 5.5, Prop 4.8(c), Prop 5.7, Prop 9.2(ii), Cor 9.3 and the AI statement says so; date line 14 December. Still open: release tag and Zenodo version, strip header comments before arXiv.
   *2026-12-14, step 8 prepared:* Appendix A names release `v4.0.0` and the reference says Version 4.0.0 (concept DOI unchanged; the version DOI exists only after the release); the strip list for arXiv is in `paper/ARXIV.md` §2. Still open: the owner's external review and fixes, then tagging `v4.0.0` (`notes/release-v4.md`), the arXiv upload.
   *2026-12-14, external review 1 (ChatGPT):* triage in `paper/reviews/2026-12-14-chatgpt-article-review.md`. Fixed: abstract's `z_1 > 1` condition, the two-cohort zero price outside the singularity (five places; Remark 6.3 proves the price is positive at `b = e_j`), Remark 6.6 on `ρ ≥ −1/(J−1)`. Pending: (a) ~~Lean lemma for the positive price at `b = e_j`, cited in Appendix A~~ **done 2026-12-14** (`Core.blendWeight_ne_blupWeight_of_glsWeight_eq_single`; needs `J ≥ 2`, since with one cohort `e_j` is the BLUP, so Remark 6.3 now says "with at least two cohorts"); (b) owner: move §9 out? (c) owner: hand-check statement groups 5, 8, 10, 11, 12 and update the AI statement; (d) abstract rewrite after (b); (e) title. Review 2 still to come.
   *2026-12-14, owner's decisions on review 1:* (b) §9 moved out, kept as written in `paper/journal/next/immature-years.tex` for a later article (intro, outline, conclusion, Appendix A, AI statement and the Mack reference updated; the article now has §9 Example, §10 Conclusion); (d) abstract rewritten around three contributions (1745 characters); (c) the owner will hand-check statement groups 5, 8, 10, 11, 12 before publishing; (a) the Lean lemma is the owner's separate chat; (e) title: the reviewer's, chosen by the owner. Ready for review 2.
   *2026-12-14, review 2 (Google Deep Review) triaged and applied:* `paper/reviews/2026-12-14-deep-review-article.md` (two-stage scope after Lemma 3.1, Remark 4.9 direction, Prop 8.2 `ẑ_j` defined iff `b̂ ≠ e_j`, takeaways, stale AI-statement text). Still open: the owner's hand check of groups 5, 8, 10, 11, 12; ~~Bühlmann–Straub page numbers to confirm~~ **confirmed 2026-12-14** (vol. 70, pp. 111–133, from two open reference lists; `studies/literature.md` §10bw); tag `v4.0.0`; arXiv.
   *2026-12-14, SSRN decision applied (Default chat, docs only):* title page of `article.tex` carries the working-paper label, version line (version 1; commit named after the commit) and the invitation to comment (issue tracker); the AI statement says no statement is yet checked by hand and names the five groups to be checked first; `paper/journal/SSRN.md` and `paper/journal/CHANGELOG.md` new; "frozen" changed to "versioned" here and in `paper/ARXIV.md`. Open: build check on `main` (CI), the owner's SSRN account, upload and the form items marked "to check on ssrn.com".
   *2026-12-15, owner's decisions applied (Default chat):* new title; abstract rewritten for a plain-text read; Appendix B (Lean table) moved to `paper/journal/concordance.md`; formalization paragraph cut; conclusion names the planned articles; citing and cadence in `SSRN.md` §3b. Not built in the session (no TeX): check the CI step "Build the journal article" after the push, and the section numbers in `concordance.md` against the PDF.
   *2026-12-19, review 3 (Gemini, on version 1) applied directly, no triage file:* no math errors, every example recomputed; fixes listed in `CHANGELOG.md`, lessons in `SERIES.md` "Lessons from feedback". Its call for a human audit of the Lean statements is step 8's open hand check (groups 5, 8, 10, 11, 12).
