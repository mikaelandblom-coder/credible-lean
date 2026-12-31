# Plan for the book (draft 4, 2026-12-29)

*Status:* Part I (chapters 1 to 4) is written and checked by AI; Parts II to IV are not begun. §10 says what they need and which flaws of this plan are now visible. "Owner" marks what the owner has decided (`notes/decisions.md`, 2026-12-29); the rest is Claude's proposal.
Working title: *Credibility from error terms*.

## 1. What it is for
- **For us** (owner): a long-run project in which writing is how we learn. The articles exposed gaps that updating the paper did not. A chapter that
  shows a result to be false, already known or still open has done its job.
- **For a pricing actuary** (owner): "how do I do this, and can I trust it?" The proofs are in the book, for the reader who wants to check.
- **Promise:** one model language, one identity, and every rule compared through it. Bühlmann–Straub, then correlation, then the extensions.
  Known results are welcome and credited; the book claims coherence, not novelty.

## 2. The theory, rebuilt
The owner: we have full flexibility now, so rethink how the theory is built. Three ways to start were weighed:

| Start from | For | Against |
|---|---|---|
| A risk parameter `Θ` (the textbooks) | Familiar | Correlation between cohorts is awkward to state |
| A matrix `K` and a blend with factor `z` (thesis, paper, Lean) | Everything is ready | The blend is assumed before it is justified; `K` must be invertible; every simpler rule gets its own algebra |
| **Error terms and covariances between premiums (proposed)** | One short argument covers the best rule, simpler rules and fitted rules | A step more abstract; needs a good example first |

**Step 1. Error terms.** Data are a mean plus a sum of error terms: `y = Xβ + e₁ + e₂ + …`, each centred, with only variances and covariances assumed.
Cohort level, noise, common shock, group level, drift: each is one more term. When the terms are uncorrelated with each other their covariances add,
`K = θ₁V₁ + θ₂V₂ + …`. A new model is a new list of terms, and the same list says what has to be estimated.

**Step 2. The best rule.** (*Revised after the pilot:* `P` runs over any class closed under free mixing, `P + t(Q − P)` for all real `t`; unbiased linear premiums are one such class. The price is then `E(P − P*)²`, a variance when the means agree.) Let `m` be the target and `P` any unbiased linear premium. `P*` is best exactly when its error is uncorrelated with every difference `P − P*`: otherwise a
little of that difference would improve it. Expanding the square then gives, at once,

> `MSE(P) = MSE(P*) + Var(P − P*)`.

In words: **the price of a simpler rule is the variance of the difference between the two premiums.** No matrix has to be inverted, so `K` may be singular (the premium `P*` is unique, its
weights need not be). With matrices this is `(d − d*)ᵀK(d − d*)`, and the formula for `d*` is how one computes it.

**Step 3. Simpler rules form a staircase.** The same argument holds inside a smaller class (rules on a line or plane: a blend, weights that ignore something). Going from the best rule to the best in a class, and
on to a rule in that class, the prices add. The credibility factor `z` is then a *result*: for independent cohorts the best rule happens to be a blend. Under correlation it usually is not, and the staircase says what the blend costs.

**Step 4. Fitted rules.** For any rule `P̂` with finite variance, also one whose weights or model were chosen from the data,

> `MSE(P̂) = MSE(P*) + E(P̂ − P*)² + 2E[(P* − m)(P̂ − P*)]`.

The last term is zero under normal data when the fit uses only differences that do not depend on the unknown mean (Kackar and Harville 1981, as recalled by Das, Jiang and Rao 2004, (1.5), read). Otherwise it can matter: in one quick
simulated setting with skewed data it cancelled most of the middle term (−0.036 against 0.040; −0.0001 ± 0.0001 with normal data; `notes/book_core_check.py`, exploration). So Part III has one question: how large are these two terms?

*Correction to drafts 1 and 2:* they said the identity stops at fitted rules and at choosing a model from the data. The two-term form does; the three-term form covers both. What it does not give is the size of the terms.

**Status.** Known mathematics: the projection argument is classical, its sources are to be traced. In Lean: step 2 in matrix form for positive definite `K` (`Core.predMse_eq_blup_add`), step 3 (`Core.predMse_affine_eq_add`),
step 4 (`Core.Target.integral_sq_plugIn`; normal case `plugIn_mse_of_normal`). Step 2 as covariances of premiums, with `K` singular: in Lean since 2026-12-30 (`Core/PremiumClass.lean`, `Moments/BestPremium.lean`).

## 3. Notation: settle first
*Settled 2026-12-29* in the book's Appendix A (`book/chapters/notation.tex`): `Y_jt`, `μ` for true levels only, `v_j` and `c_ij` for the errors of the means, `K` single observations, `K̄` cohort means, `κ = σ²/τ²`, `φ` dispersion, `ψ` share within a group. The list below is the original one.
Start from the paper's table (`paper/paper.tex`, "Notation"). To fix before the pilot:
1. **Observed and true look alike:** `μ_jt` is observed, `μ_j` is true. Proposal: `Y_jt` for observations, `μ` only for true levels.
2. **Letters used twice:** `φ` (share within a group; dispersion) and `κ` (`σ²/τ²`; cumulants). One meaning each.
3. **`σ_ij²` is not a square** when `i ≠ j`. Proposal: a covariance gets its own letter.
4. **`K` depends on the data used:** single observations or cohort means. Each chapter says which in its first line.

Lean names stay as they are. An appendix translates between the book and Bühlmann and Gisler; the translation to Lean is kept outside the book. The Python library follows the book.

## 4. A chapter
In this order, so that an actuary can stop halfway: (1) the question; (2) the answer in words; (3) a small example by hand; (4) how to do it;
(5) theorems with proofs, long ones at the end of the chapter; (6) **what is open**; (7) sources and credit.

No page or word limits (owner). The test is whether a paragraph helps the reader understand, use or check something; if not, it goes.
Each chapter lists the chapters it needs, so a reviewer can take one alone.

### One data set through the whole book (owner's idea)
A simulated portfolio, published with its script, used in every chapter. The truth is known, so a reader can check every number and see how far each estimate is off.
- **Built like the model.** Each error term is its own column: cohort level, noise, common shock, group level, drift. An observation is the mean plus the
  columns a chapter uses. Chapter 3 needs level and noise; chapter 6 adds the shock. So no chapter has to handle every feature at once, and what a new term changes can be seen directly.
- **Views, not copies.** Months add up to years. A corner of three cohorts and four years is small enough for the examples by hand.
- **Grown with the book.** It starts with what the pilot needs. Each term has its own random stream, so a new column leaves the old ones unchanged.
- **What does not fit the sum:** single large claims, claims development and a multiplicative tariff. These need extra tables for the same cohorts, consistent with their true levels where possible; designed with chapters 8, 9 and 14.
- **Noise is skewed, not normal,** so that the examples do not suggest an assumption the theory does not make.
- **Rules.** Design and seed are written down before any result is seen. We change the data set when a chapter needs a feature, never because a result looks bad; each change gets a
  version and a line in the log. The numbers in the text come from a script, so a change updates them all.
- **Limits.** It is one draw: a method may win or lose on it by luck, so it illustrates and never ranks methods. It also cannot show that the model fits reality; that is what the real portfolios in chapter 15 are for.

## 5. Chapters (rough)
| Part | Chapters | Main sources (blueprint chapter) |
|---|---|---|
| I. The core | 1 One rate, too little data · 2 **Error terms and the best rule (pilot)** · 3 Where the credibility factor comes from: Bühlmann–Straub, and what correlation changes · 4 The staircase: simpler rules, their price and the total | 01–05, 07, 10 |
| II. More error terms | 5 Unequal histories, groups and crossed levels · 6 Common shocks and monthly data · 7 Trends and drifting levels · 8 Several quantities and large claims · 9 Reserving | 09, 11–14, 17, 18, 22, 23 |
| III. Not knowing the parameters | 10 Estimating variances and correlations · 11 Covariance tables that are valid · 12 What estimation costs · 13 Choosing: merging, cohorts, which model | 06, 08, 15, 16, 19, 21, 24, 25 |
| IV. In use | 14 Credibility on top of a tariff · 15 Real portfolios from start to finish | 15; paper, "Four public data sets" |
| Appendices | Matrix tools · beyond second moments (cumulants, normal noise) · notation | 10, 20 |

**Lean stays outside the book** (owner): no appendix. The preface says in a few lines what is machine-checked and refers to a list in the repo, ordered by the book's result numbers.

**Left out:** the project's history, rankings seen only in simulation, the app, and results that need an obscure assumption (they stay in `FINDINGS.md`).

## 6. What a statement may rest on
- Each result is marked **proved** (printed proof, and Lean checks the statement), **proved on paper only**, **from a source** (cited), or **open**.
- Real data support a statement about those portfolios only. Simulation illustrates, or shows that something can happen; it never carries a claim (owner).
- Open questions are welcome (owner). Each says what is known, what was tried and what would settle it. If the practical question "which should I use?" is open, the how-to page says so.
- Lean does not check the printed proof. A fresh `sceptic` compares each one with its Lean statement: same conditions, no missing step.
- Credit is by result. Where we have not looked for the source, the text says "not traced". Any claim of novelty needs its row in `studies/novelty.md`.
- The book stands alone: everything needed to check a result or number is in it or in a public source.

## 7. How we work
- **The learning log:** each chapter ends with a dated entry in this note: gaps found, conditions that were missing, claims that fell, new questions. An error is also logged as a Finding.
- **Test what the reader has.** The agent that checks proofs and numbers gets the built PDF and nothing else: no data file, no source, no explanation. What the book promises
  about itself (one letter, one meaning; every number can be checked; what Lean has checked) is a claim like any other and is tested in the same pass.
- **Recent work first** (2026-12-31, after the owner's question about old references): before a chapter is written, a topic search of the last ten years. The §12 list was drawn from what the book already cited, which can only lead backwards.
- **No waiting for the owner's reading** (owner). The AI statement says what the owner has read and what only AI has checked.
- One chapter per chat or a few. Opus for printed proofs and new mathematics, Sonnet for the rest. A new question is logged as open first, and followed up only if we choose to.
- Chapters are never final, but releases are: numbered, so a reviewer can say which version they read.
- **Replacing the paper and the handbook** (owner: in the long run). `notes/book-coverage.md` lists every handbook result, paper section and result of articles 2 and 3, with where the book has it or why not.
  Finishing a chapter includes settling its lines there. The old documents are not touched; one whose lines are all settled is archived whole. (Owner, 2026-12-30; replaces "the old section shrinks to a pointer".)
  Before the handbook or paper goes, the companion's links to it must point to the archived version, since CI checks those labels.
- **Cleaning up the repo** (owner: a new release before anything is removed; a larger clean-up once the book has matured). Nothing is removed until a release holds it and a chapter covers it.
  Files that posted articles link to stay where they are (`paper/journal/concordance.md`). The pilot removes nothing, so it need not wait for the release.
- **Later:** the Python library, after Part I has settled the notation; posting, not decided.

## 8. The pilot: chapter 2
Contents: steps 1 and 2 of section 2, the matrix form for computing, one example by hand on the first version of the data set. No blend and no fitting.

**Bar, set before writing:**
1. Every printed proof is complete: after one round of fixes a fresh `sceptic` finds no missing step or condition.
2. A reader with only the chapter and the data set can recompute every number in the example: a fresh agent does so, given nothing else.
3. Writing it teaches us something: at least one gap, missing condition or new question that matters, named in the log.

**Outcome, 2026-12-29.**
1. *Proofs: met at the second attempt.* First sceptic: no wrong theorem and no fatal gap, but the chapter failed as written (conditions missing in a remark and in the prose, three status lines that claimed too much for Lean).
   After one round of fixes a fresh sceptic found no missing step or false statement in the proofs, but one proposition did not name its setting; read strictly that is a missing condition, so the point was **not** counted as met.
   Fixed, and a third, fresh sceptic found the list of gaps in numbered statements and proofs empty. *Changed in the template:* every numbered result names its setting; a status line says exactly which part Lean has; "best" always says in which class.
2. *Numbers: met.* A fresh agent with only the chapter's pages and the data recomputed 131 of 131. It had to guess in 8 places (which columns are added, whether the shock is already multiplied by its loading, ...); those are now spelled out.
   Two numbers were added after that run (649.40 and 648.96); the agent had computed both on its own.
3. *Learning: met.* See the learning log: the core theorem needs neither linearity nor unbiasedness but does need free mixing; separately estimated covariances can be incompatible; best weights depend on the unknown mean when the variance does.

If 1 or 2 fails, change the template before the next chapter. If only 3 fails, that is one chapter on well-trodden ground: judge the point again after chapter 3.

## 9. Decisions
Owner, 2026-12-29: `Y_jt` for observations, `μ` only for true levels; the pilot and its bar; articles 2 and 3 become chapter material (article 2, what fitting costs: chapters 12 and 13; article 3, cohort means and
immature years: chapters 4 and 9); routine catch-ups of the paper and handbook stop, errors are still corrected; article 1, version 2, is finished as planned.

Later the same day ("Sounds great"): the route in section 2, error terms and premium differences, with the blend as a result. The pilot starts in a new chat, which may go on with the rest of Part I if the pilot meets its bar.

## 10. After Part I (2026-12-29)
**Files.** `book/`: `book.tex`, `preamble.tex`, `chapters/`, `numbers/chNN.py` (every printed number; `make check` compares), `data/` (design, script, table). `make` builds `book.pdf`, which is not committed.
Results against Lean, and what Lean should prove: `notes/book-results.md`.

**The core stands on two facts:** the test and the price, for any class closed under mixing. Chapters 2 to 4 use nothing else that is general. Three steps from §2 are in the book; the fourth (fitted rules) opens Part III.

**What Part II needs from the foundation**
- Cohorts with different years, and drift: Definition `def:means` has no years. The data must be single observations, and Proposition `prop:means` (nothing is lost by taking means) stops holding with drift and shocks. Decide per chapter whether `K` or `K̄` is used.
- Correlated or grouped levels: the target covariance `ℓ` is no longer `τ²` in one place. `thm:linear` covers it; the formulas of chapter 3 do not.
- Reserving and a tariff as mean: several unknown parameters, `Xβ`. Chapter 2 has it; chapters 3 and 4 have one mean only.
- New columns in the data set: group level, drift, months. Each with its own random stream, design written first.

**What Part III needs**
- The three-term identity for fitted rules, with its proof and the condition under which the last term is zero.
- An estimated table must be a possible covariance matrix, target included (Finding 210).
- A stated precision that survives a wrong table. In Part I the rate is robust and its quoted error is not (off by a factor of up to 2 in our own portfolio).
- Noise variance that grows with the claims level: best weights then depend on the unknown mean (open question in chapter 2). For claim counts this is the normal case, so it should not wait until chapter 8.

**Flaws of this plan that now show**
- Chapter 4 carries three subjects: the staircase, wrong tables, the total. If it grows, wrong tables should become a chapter of their own; they are what a practitioner fears most.
- The noise variance `σ²/w` is assumed in every example, and Part II has no chapter on it. Proposal: the first section of chapter 5, or a short chapter before it.
- The bar tests proofs and numbers, not whether an actuary understands the text. No human has read a chapter. The first such reading will probably change more than another round of `sceptic`.
- "Every number recomputed by a fresh agent" catches arithmetic and unclear definitions, but not a badly chosen example. The sentence "small correlations cost little" passed it; the `sceptic` found it.

**Proposals for the owner (steering files, not touched)**
- CI: done 2026-12-30 (owner agreed). The step "Build the book" checks the data and numbers and builds the PDF, at `/latest/?book`.
- `CLAUDE.md` and the skills name the book and say what is no longer maintained: done 2026-12-30 (`CLAUDE.md`, "Book only").
- Papers wanted as PDF: Mowbray (1914) for chapter 1. (Bühlmann and Straub 1970 read in the German original 2026-12-30, §10fm.) (De Vylder 1976, Wen, Wu and Zhou 2009, Bates and Granger 1969 and Whitney 1918 read 2026-12-30, `studies/literature.md` §10fg.)

## 11. How it looks (owner, 2026-12-30)
- **Figures only where they help.** A figure must show something that is hard to see in the text or a table; "a chapter should have a chart" is no reason. Part I has six, and each has a job:
  the two errors of one cohort; error against volume (credibility as `κ` extra units); the price as a right triangle; the pull towards the collective estimate; the steps of the staircase; four rules for all ten cohorts.
  Considered and left out: the loss for a wrong `κ`, the wrong-table bounds, the year shock weights, the total. Their tables say it already.
- Coordinates come from `book/numbers/figs.py` (in `make check`) or from an exact formula in the figure file (`book/figures/`). Colours mean the same everywhere: teal = credibility, gold = own mean, grey = tariff or collective figure.
- Look in `book/design.tex`: navy and teal from the cover, a line beside results, a tint behind the steps of "How to do it", white paper. Wrap the steps in the environment `howto`; the line comes by itself.
- Cover: the owner's picture, made with ChatGPT from a description by Claude (said in the preface); title and author are set in LaTeX.

## 12. Reading list for Parts I and II (2026-12-30; PDFs wanted from the owner)
Drawn from what the book cites and `studies/literature.md` has not read in full; no new search by topic. DOIs from SciSpace records, Cleveland's from OpenAlex. Corrected the same day: Cleveland's DOI was first given from memory and was wrong (…422),
and Swindel (1976) was listed although its 1974 report version had been read in full (`studies/literature.md` §10cv).
Project Euclid answers this environment with a bot check.
**Part I** (could change a credit or a sentence; Goldberger, Rao 1952, Zyskind, Harville and the published Swindel arrived and were read the same day, `studies/literature.md` §10fk; Cleveland and Schaible too, §10fl):
- Lehmann and Scheffé (1950), Sankhya 10, 305-340, or Stein (1950), Ann. Math. Stat. 21, 406 (only to settle who had the test first)
Read in full 2026-12-30 (`studies/literature.md` §10fn): Taylor (1979), Sundt (1981), De Vylder (1982).
**Part II, groups and crossed levels (ch. 5):**
- Jewell (1975), collateral data, hierarchical model
- Norberg (1986), 10.1080/03461238.1986.10413807
- Dannenburg (1995), crossed classification credibility models
- Goulet (2001), 10.1016/S0167-6687(00)00075-5
**Drift (ch. 7):**
- Gerber and Jones (1975), Trans. Soc. Actuaries 27
- Sundt (1983), 10.1080/03461238.1983.10408696
- De Jong and Zehnwirth (1983), 10.1016/0167-6687(83)90026-4
- Read in full 2026-12-31 (`studies/literature.md` §10fp): Ahn, Jeong, Lu and Wüthrich (2025), Boor (2015)
**Recent, from topic searches 2026-12-31** (§10fp; abstracts only so far):
- *Part I:* Yan and Song (2022), 10.1016/j.insmatheco.2022.02.003 (no open copy: PDF wanted; read before Part I is called done)
- *Ch. 5:* Desjardins, Dionne and Lu (2023), 10.1002/jae.2949; Taylor (2018), evolutionary hierarchical credibility, 10.1017/asb.2017.31 (also ch. 7)
- *Ch. 7:* Ahn, Jeong and Lu (2021), on the ordering of credibility factors, arXiv 2109.07956; Chen, Cheung, Choi and Yam (2020), 10.1016/j.insmatheco.2020.04.015 (no open copy: PDF wanted)
- *Ch. 8:* Jeong (2024), 10.1016/j.insmatheco.2023.12.007 (draft on SSRN 4432932: PDF wanted)
- *Ch. 10:* Lee, Kim and Ahn (2020), arXiv 1811.04522
**Reserving (ch. 9):**
- Read in full 2026-12-30 (`studies/literature.md` §10fo): Mack (2008), Hesselager and Witting (1988)

## Learning log
- 2026-12-29, while planning: writing the core as covariances of premiums removes the condition that `K` is invertible, and shows that fitted and chosen rules obey one identity.
- 2026-12-29, chapter 2 (pilot):
  - **More general than planned.** The test and the price formula hold in every class of premiums closed under mixing (`P + t(Q − P)` for all real `t`): unbiased linear, linear with a known mean, all functions of the data, blends. Neither linearity nor
    unbiasedness is used. So one theorem gives the Bayes premium, credibility and every step of the staircase, as nested classes.
  - **A missing condition: free mixing.** With non-negative weights the class is only convex, and the price formula becomes an inequality (the extra error is at least the mean squared difference). Plan and earlier notes did not say so.
  - **A trap with singular `K`.** `K`, `ℓ` and `v` must be moments of the same variables. Written down or estimated separately they can be incompatible, and then no best rule exists (`K = 0`, `ℓ = (1, 0)`). With an invertible `K` the mistake does not show.
  - **Best weights depend on the unknown mean** when the noise variance does, as for claim counts. An open question in the chapter; it matters in practice.
  - On the example the own mean is closer to the truth than the best premium: a useful reminder of what one draw shows.
- 2026-12-29, chapter 3 (bar points 1 and 2 met; 115 of 115 numbers; the first sceptic found no gap in a proof but 15 false or loose sentences around them):
  - **A claim in our own story was wrong.** "With unequal covariances no single collective estimate serves everybody" is false. There is a wider family in which one collective figure serves all cohorts, and it is *not* the best estimate of the overall level.
    The chapter now has the exact condition (`prop:onecollective`, six lines, on paper only). The theorem "the best rule is a blend iff ..." stands: it defines a blend with the best estimate of the level.
  - **"Small correlations cost little" is not a rule.** In the corner of the data ignoring the shock costs 0.6 %; with 100 cohorts and a correlation of 0.10 within half of them it costs about 30 %. The number of cohorts that share the error matters as much as the correlation.
  - **The credibility factor needs the variance minus the covariance.** A shared error that changes from year to year is part of what one measures as noise; leave it in and the factor is too low.
  - The best rule can put a negative weight on a correlated neighbour although the correlation is only one third (example with seven cohorts).
  - Reading status slipped in the first draft: three sources were called read that the log does not show as read. Check every "read" against `studies/literature.md`.
- 2026-12-29, chapter 4 (bar points 1 and 2 met: no gap in a proof in either round; 186 of 189 numbers on the first reading, 3 only after a guess about which rule was meant, now spelled out and recomputed again):
  - **The wrong-table bound needs only free mixing,** no matrices, no unbiasedness: ten lines from the price theorem. Known in kriging (Stein, Cleveland) and for one risk (Mahler).
  - **The quoted precision is the weak spot, not the rate.** In the portfolio with the shock the classical rates lose at most 3.4 %, but the error that the classical formula quotes for itself is too small by a factor of up to 2.
  - **A factor belongs to its collective figure.** With the volume-weighted average the factor must be computed again; in the example keeping the old one costs more than the simpler average does. The first draft gave the reason backwards.
  - "A wrong table costs little" holds for slightly wrong tables only. At correlation 0.8 the rate is 1.74 times as bad and the quoted error 1.41 times too small.
  - Two credits were missing although we had read the papers (Mahler 1986, Neuhaus 1996). Search `studies/literature.md` by *result*, not by author, before writing the credit section.
  - A new number script silently overwrote four numbers of chapter 2; the build now stops on a name used twice.
- 2026-12-29, chapter 1 (bar point 2 met: 106 of 106 numbers. Point 1 met only at the **fourth** check, after three rounds of fixes; no theorem was false in any round):
  - **What kept failing was conditions, not proofs.** Checks 2 and 3 found the link between variance and volume standing in the running text and not in the statement, and a corollary that did not say which premium it spoke of. The easiest chapter needed the most rounds: familiar
    material invites sentences without their conditions. For the next chapters: put the whole setting in one definition, and have every result name it.
  - **Full credibility can be rescued.** With the full-credibility volume at `8κ` the square-root rule loses at most 12.5 % against the best mixture, the same largest loss as `κ` wrong by a factor two. Found by our own algebra, then found in Mahler (1986), a paper we already cited: read a source's main text, not only the appendix we came for.
  - **A cohort far from the tariff is worse off with credibility** as soon as its level differs by more than `√(2τ² + v)` (known, Hull and Kolesár 2026). "Best" is an average over cohorts, and the book now says so in its first chapter.
  - Three "not traced" or "always" lines were wrong against our own log.
- 2026-12-29, Part I read as a whole: the order holds. Changed: a road map in the preface, `v` had two meanings, chapter 4 now points back to chapter 1 for a wrong `κ`. Repetition is mild (the wrong `κ` in chapters 1 and 4, for one cohort and for a portfolio) and kept, because chapter 1 must stand alone.
- 2026-12-30, outside AI review of Part I (Google's deep review; the owner asked for it). No theorem was found false. Applied: a wrong symbol in `prop:known`; `g` had two meanings (the weights of
  several targets are now `ξ`); the yearly volumes were not in the book; the status line of `prop:safe` did not say what Lean compares with; a check for compatible moments; why `cor:wrong` (c) needs
  equal mistakes; what Parts II to IV hold.
  - **New:** in relative terms a known volume does not improve on `√(κ₁κ₂)` when `μ` is known. The open question at the end of chapter 1 is now about the portfolio total with unknown `μ`.
  - **Why our own checks missed it.** The number checker was given the data file, so it could not see that the book lacks the volumes; and nobody tested what the book says about itself. Looking for more of the same kind found one that the review missed: the twelve costs with the shock (chapter 2) were not printed either. Hence "Test what the reader has" in section 7.
  - Not applied: the limits for mean-dependent variances, which the open question in chapter 2 already asks for, and a constant noise variance over the years, which `prop:means` already assumes.
- 2026-12-30, "Test what the reader has": a fresh `sceptic` with only the built PDF of commit 966252c. Nearly all printed numbers recomputed (about 400 by its own estimate), no mismatch; no broken proof of a numbered result.
  - **One false sentence** (chapter 4, a table off by 20 %): the condition of `cor:wrong` (c) was dropped in the prose after the theorem (Finding 211). Again a condition lost outside a statement, as in chapter 1.
  - **Two promises not kept:** "a letter has one meaning throughout" (now limited to the letters in the table; a, A became θ₋, θ₊, h_j became f_j, δ became η, the drift reserve is ζ) and "each open question says what is known and what would settle it" (four did not).
  - Also fixed: two "Needs" boxes, an identity of the unwritten Part III used without stating it, a status line, three small wordings. **Not changed:** one wording of "checked in Lean" (the preface now says the two forms mean the same).
  - The fixes have had no separate reader; `make check` covers the numbers.
- 2026-12-30, five Part I sources read in full (`studies/literature.md` §10fk). One false credit: chapter 3 gave Goldberger "any covariance matrix"; he assumes it positive definite. A scope written from an abstract. Also gained: chapter 1's two one-cohort conditions are in Swindel,
  and the existence and uniqueness of weights for a mean with singular `K` are in Harville. The rule in the literature skill (from an abstract, report only what it states) already covers the cause.

