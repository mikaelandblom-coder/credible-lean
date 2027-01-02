# Plan for the book (draft 4, 2026-12-29)

*Status:* Part I (chapters 1 to 4) is written and checked by AI; chapter 5 is written (2026-12-31) but not yet checked by a separate reader (§13, steps 4 and 5), chapter 6 is written and was read by three separate AI reviewers (2027-01-02, §14; their corrections have had no separate reader), the rest of Parts II to IV is not begun. §10 says what they need and which flaws of this plan are now visible. "Owner" marks what the owner has decided (`notes/decisions.md`, 2026-12-29); the rest is Claude's proposal.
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
**Order since 2026-12-31 (owner: the old order confused a new reader; chapter 1 is the pilot, chapters 2 to 5 follow after the owner has read it):**
(1) the question; (2) introduction: setting, assumptions, notation, in words first and with a few numbers; (3) theorems with proofs, each followed by "In words"; (4) example, which applies the theorems;
(5) summary: what it means, key formulas, "How to do it", "Before you trust the answer"; (6) what is open; (7) sources and credit. A chapter with several subjects goes subject by subject, each with its theorems and then its example.
An unnumbered Introduction before chapter 1 explains the field, the words and the core symbols. Status messages are in `notes/book-status.md`; under a result stands only "Lean: checked / in part / no" (`\Lyes`, `\Lpart`, `\Lno`).

*The old order, still in chapters 2 to 5:* so that an actuary can stop halfway: (1) the question; (2) the answer in words; (3) a small example by hand; (4) how to do it;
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

### Data, chapter by chapter (2027-01-02)
Owner: the data grow with the chapters; replace a feature rather than stack it where that is easier; perhaps many features at once in a late chapter. The rest is Claude's proposal.
- **The base stays, the feature changes.** Every example has level and noise. A chapter or section adds *one* feature to that base, and the next one puts its own in its place. So the examples can be done by hand, and every difference from the base has one cause.
- **The portfolio grows in size first:** one cohort (ch. 1), three (ch. 2 and 3), ten (ch. 4). Then features: shock (ch. 3, 4, 6), a yearly part of the noise, groups, two crossed groupings (ch. 5, one at a time), drift (ch. 7).
- **Each chapter prints its data** and says in one sentence what is the same as before and what is new. Appendix B is reference only.
- **Everything at once, twice.** (a) At the end of Part II, variances known: a model with all the terms that fit together, by computer and not by hand. Leave out one term at a time and print its price; that says which features matter in this portfolio.
  (b) In Part IV, variances estimated, on real data (ch. 15). Ten cohorts, three regions and four types are too few to estimate that many variances (`book/data/DESIGN.md`), so a simulated example of (b) needs a larger portfolio, drawn with the library's `simulate`.

## 5. Chapters (rough)
| Part | Chapters | Main sources (blueprint chapter) |
|---|---|---|
| I. The core | 1 One rate, too little data · 2 **Error terms and the best rule (pilot)** · 3 Where the credibility factor comes from: Bühlmann–Straub, and what correlation changes · 4 The staircase: simpler rules, their price and the total | 01–05, 07, 10 |
| II. More error terms | 5 Unequal histories, groups and crossed levels · 6 Common shocks · 7 Trends, drifting levels and monthly data · 8 Several quantities and large claims · 9 Reserving | 09, 11–14, 17, 18, 22, 23 |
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
- **A newcomer reads first** (2026-12-31). A fresh agent with only the built pages, told to know first-year mathematics and no insurance, reads front to back and lists every word or symbol used before it is explained and every place where it had to jump.
  Reason: the bar tested proofs and numbers only, so an order that no newcomer could follow passed every check until the owner read it. It does not replace a human reader.
- **Try to break the prose, not only the formulas** (2026-12-31, after chapter 5). Before the reviewers see a chapter, each general sentence of its running text gets a line in the random cases of `numbers/chNN.py`, with uneven volumes, groups of one, very large groups and cohorts that share no year among them. That includes each step of "How to do it", carried out as written, and each open question: try to answer it with two cohorts first (chapter 6). A sentence read off an upper bound says what *cannot* happen; what *does* happen needs its own proof or example.
- **Recent work first** (2026-12-31, after the owner's question about old references): before a chapter is written, a topic search of the last ten years. The §12 list was drawn from what the book already cited, which can only lead backwards.
- **No waiting for the owner's reading** (owner). The AI statement says what the owner has read and what only AI has checked.
- One chapter per chat or a few. Opus for printed proofs and new mathematics, Sonnet for the rest. A new question is logged as open first, and followed up only if we choose to.
- Chapters are never final, but releases are: numbered, so a reviewer can say which version they read.
- **Replacing the paper and the handbook** (owner: in the long run). `notes/book-coverage.md` lists every handbook result, paper section and result of articles 2 and 3, with where the book has it or why not.
  Finishing a chapter includes settling its lines there. The old documents are not touched; one whose lines are all settled is archived whole. (Owner, 2026-12-30; replaces "the old section shrinks to a pointer".)
  Before the handbook or paper goes, the companion's links to it must point to the archived version, since CI checks those labels.
- **Cleaning up the repo** (owner: a new release before anything is removed; a larger clean-up once the book has matured). Nothing is removed until a release holds it and a chapter covers it.
  Files that posted articles link to stay where they are (`paper/journal/concordance.md`). The pilot removes nothing, so it need not wait for the release.
- **The Python library** is built alongside the book since 2027-01-02 (owner): `notes/python-library.md`. **Later:** posting, not decided.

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
- Cohorts with different years, and drift: Definition `def:means` has no years. The data must be single observations, and Proposition `prop:means` (nothing is lost by taking means) stops holding with drift and shocks. Decide per chapter whether `K` or `K̄` is used. *Chapter 5: `K̄`, with precision-weighted means (§13).*
- Correlated or grouped levels: the target covariance `ℓ` is no longer `τ²` in one place. `thm:linear` covers it; the formulas of chapter 3 do not.
- Reserving and a tariff as mean: several unknown parameters, `Xβ`. Chapter 2 has it; chapters 3 and 4 have one mean only.
- New columns in the data set: group level, drift, months. Each with its own random stream, design written first.

**What Part III needs**
- The three-term identity for fitted rules, with its proof and the condition under which the last term is zero.
- An estimated table must be a possible covariance matrix, target included (Finding 210).
- A stated precision that survives a wrong table. In Part I the rate is robust and its quoted error is not (off by a factor of up to 2 in our own portfolio).
- Noise variance that grows with the claims level: best weights then depend on the unknown mean (open question in chapter 2). For claim counts this is the normal case, so it should not wait until chapter 8. *Placed 2026-12-31: chapter 10, first section (§13).*

**Flaws of this plan that now show**
- Chapter 4 carries three subjects: the staircase, wrong tables, the total. If it grows, wrong tables should become a chapter of their own; they are what a practitioner fears most.
- The noise variance `σ²/w` is assumed in every example, and Part II has no chapter on it. Proposal: the first section of chapter 5, or a short chapter before it. *Settled 2026-12-31: the first section of chapter 5 (§13).*
- The bar tests proofs and numbers, not whether an actuary understands the text. No human has read a chapter. The first such reading will probably change more than another round of `sceptic`.
- "Every number recomputed by a fresh agent" catches arithmetic and unclear definitions, but not a badly chosen example. The sentence "small correlations cost little" passed it; the `sceptic` found it.

**Proposals for the owner (steering files, not touched)**
- CI: done 2026-12-30 (owner agreed). The step "Build the book" checks the data and numbers and builds the PDF, at `/latest/?book`.
- `CLAUDE.md` and the skills name the book and say what is no longer maintained: done 2026-12-30 (`CLAUDE.md`, "Book only").
- (Mowbray 1914 read 2027-01-02, §10fs.) (Bühlmann and Straub 1970 read in the German original 2026-12-30, §10fm.) (De Vylder 1976, Wen, Wu and Zhou 2009, Bates and Granger 1969 and Whitney 1918 read 2026-12-30, `studies/literature.md` §10fg.)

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
- (Jewell 1975 read 2027-01-02, §10ft.)
- (Norberg 1986 and Goulet 2001 read 2027-01-02, §10fv.)
- Dannenburg (1995), crossed classification credibility models
**Drift (ch. 7):**
- Gerber and Jones (1975), Trans. Soc. Actuaries 27
- (Sundt 1983 and De Jong and Zehnwirth 1983 read 2027-01-02, §10fv.)
- Read in full 2026-12-31 (`studies/literature.md` §10fp): Ahn, Jeong, Lu and Wüthrich (2025), Boor (2015)
**Recent, from topic searches 2026-12-31** (§10fp):
- Read 2026-12-31 (`studies/literature.md` §10fq), none changes chapters 1 to 4: Yan and Song (2022); Ahn, Jeong and Lu (2021) (preprint); Chen, Cheung, Choi and Yam (2020); Jeong (2024) (its Corollary 3 needs equal Tweedie powers); Lee, Kim and Ahn (2020) (preprint); Desjardins, Dionne and Lu (working paper of 2021, CIRRELT 2021-08; ch. 5).
- Seen 2026-12-31 in three searches for chapter 5 (§10fr), abstracts only; none has to be read before the chapter is written.
- (Taylor 2018, ch. 5 and 7, read 2027-01-02, §10fv.)
**Reserving (ch. 9):**
- Read in full 2026-12-30 (`studies/literature.md` §10fo): Mack (2008), Hesselager and Witting (1988)

## 13. Chapter 5: the plan (2026-12-31)
*Unequal histories, groups and crossed levels.* Needs chapters 2 and 3; the total also chapter 4. All variances known. Written 2026-12-31 (`book/chapters/ch05.tex`). The numbers below are exact mean squared errors that follow from the design,
first computed in a scratch script (not committed) and recomputed by `numbers/ch05.py` on 2026-12-31: all agree except the share of negative redraws, corrected below.

**The question.** Some cohorts have one year of data and others six, some are neighbours and others are not. How much is each history worth, and who should borrow from whom?
**The answer in words.** First reduce each cohort to one mean and the variance of its error; that step does not ask who is related to whom. Then let the levels decide who borrows from whom. With groups the borrowing goes in two steps, cohort to group
and group to portfolio, each with its own credibility factor. With two crossed groupings it does not go in steps in general, and one solves the system of chapter 2.

### Settled: where the noise variance is treated
**In the first section of chapter 5, not in a chapter of its own.**
- With noise `σ²/w` and nothing else, unequal histories change nothing: `cor:bscells` already allows any years. A history matters beyond its volume only when a year has noise that volume does not remove. So the noise variance *is* the subject "unequal histories".
- With known variances it needs one proposition and one corollary. That is a section. If the writing shows that it needs more than that and one example, make it a chapter and say so here.
- It is the first new term in "More error terms", and the simplest: it is uncorrelated between cohorts and between years.

| Question about the noise variance | Where |
|---|---|
| A part that does not shrink with volume; own `σ_j²`; any known variance per cell | ch. 5, first section |
| It depends on the cohort's *random* level | in ch. 2 (after `prop:add`): the average variance is used. Ch. 5 repeats it in one sentence |
| It depends on the *unknown* mean (claim counts; `q:variance`) | ch. 10, first section. The weights then use an estimated mean, so the rule is no longer linear |
| It follows a *known* tariff | ch. 14; the first section of ch. 5 covers it once the numbers are given |
| Yearly noise shared by cohorts | ch. 6. Precision-weighted means then stop being enough |
| Estimating it | ch. 10 |

### Sections
1. **What a year is worth.** `Var(e_jt) = σ²/w_jt + σ₀²`. With `w₀ = σ²/σ₀²` a year counts as the effective volume `w w₀/(w + w₀)`, never more than `w₀`, and every formula of chapter 3 holds with effective volumes in place of volumes. The factor of a cohort with `T` years stays below `T w₀/(T w₀ + κ)`.
2. **Groups, by hand** (the corner). 3. **How to do it**: the steps for groups; the system for anything else; a cohort or cell without data. 4. **Crossed levels**: the corner is a 2 × 2 table with one empty cell. 5. **Before you trust the answer.** 6. **Theorems and proofs.** 7. **What is open.** 8. **Sources and credit.**

### Results, with what we have
"Checked" means numerically against a direct solution, not proved. Nothing here is claimed as new.

| | Statement | Proof | Lean |
|---|---|---|---|
| 1 | **Precision-weighted means are enough:** uncorrelated noise with any known variances `1/p_jt`, any level covariances, any combination of the levels as target | that of `prop:means`, with `p` for `w` and 1 for `σ²` | have it, as we read it: `Core.forall_predMse_meanWeights_le` with those values |
| 2 | Corollary: effective volume, and the ceiling on the factor | two lines from 1 and `thm:bs` | the algebra of `w₀`: missing |
| 3 | **Groups in two steps.** `z_j = τ²/(τ² + v_j)`; group mean with weights `z_j`, `z_k•` their sum; `Z_k = γ²/(γ² + τ²/z_k•)`; `μ̂` with weights `Z_k`; group rate `G_k = Z_k Ȳ_k + (1 − Z_k)μ̂`; premium `z_j Ȳ_j + (1 − z_j)G_k`. `MSE(G_k) = γ²(1 − Z_k) + γ²(1 − Z_k)²/Z•` and `MSE = τ²(1 − z_j) + (1 − z_j)² MSE(G_k)` | the test of chapter 3; checked | weights of the collective estimate: `glsWeight_KG`, `glsWeight_blockDiag`; the premium in two steps and its error: missing |
| 4 | Corollary: a new cohort in group `k` gets `G_k`, with error `τ² + MSE(G_k)` | from 3 | missing |
| 5 | **The total comes out right for any level covariances:** uncorrelated errors of the means with variance `σ²/w_j•` give `Σ w_j• P_j* = Σ w_j• Ȳ_j`. Not so within one region, nor with real volumes once `σ₀² > 0` (then for effective volumes) | four lines: `Q = Σ w_j•(Ȳ_j − P_j*)` is a contrast that has the same covariance with every `Ȳ_i`, so `Var Q = 0`; checked in 300 random cases | only the case of uncorrelated levels seen (`bs_balance`) |
| 6 | **Crossed levels:** the covariances, and the system. No chain of factors in general; in a full table with equal noise one factor each for rows, columns and cells | `thm:linear`; the balanced table by the test | `Models/Crossed.lean`: `blup_balanced`, `K_posDef`; an empty cell: `missing_blup` (equal noise) |

Price of leaving groups out: `thm:price`. "Each region on its own" is best in the smaller class that is unbiased whatever the region levels are, so it is a step of the staircase (`thm:stairs`) and the limit `γ² → ∞`.
**Before you trust the answer** must say: (a) `τ²` in `z_j` is the variance *within* a group, `γ² + τ²` the total; (b) a group helps through its neighbours' data, so a group with one small cohort helps little; (c) groups chosen by looking at the same data are chapter 13;
(d) a few regions say little about `γ²` (chapter 10).
**Open questions to state:** when a crossed table can be solved in steps; what a wrong grouping costs (known for a wrong table: `thm:wrong`; the sharp size for groups not looked for).

### Settled: the data columns (design version 2)
Seven new columns, appended last, so every existing number stays. Written into `book/data/DESIGN.md` and committed **before** the script is run.

| Column | Meaning | Law | Variance |
|---|---|---|---|
| `region`, `type` | labels, 1 to 3 and 1 to 4 | given | |
| `first`, `last` | the years the cohort is observed in the section on histories | given | |
| `yearly` | second part of the noise `e_jt` | shape 4, one draw per cohort and year | `σ₀² = 300` |
| `group` | level of the region | shape 4, one draw per region | `γ₁² = 450` |
| `group2` | level of the type | shape 4, one draw per type | `γ₂² = 200` |

| | Type 1 | Type 2 | Type 3 | Type 4 |
|---|---|---|---|---|
| Region 1 | 1 | 3 | 6 | 9 |
| Region 2 | 2 | *empty* | 5 | 10 |
| Region 3 | 4 | 8 | 7 | *empty* |

- **One new term at a time:** section 1 uses `mean + level + noise + yearly`, the groups `mean + level + noise + group`, crossed levels add `group2`. `level` keeps its variance 900 and is now the part that a cohort has alone. No chapter 1 to 4 number moves.
- **Histories:** cohort 1 starts in year 5, all others have six years. Cohort 1 then has volume 26 in two years and cohort 5 has 26 in six. Classically both get the factor 0.722; with `yearly` 0.645 and 0.694, and the errors (known mean) are 320 and 275 where the classical formula says 250 for both.
- **Why `σ₀² = 300`:** `w₀ = 30`, so volumes 6, 7.5 and 20 count as 5, 6 and 12. No other variance has this value, nor 450 or 200, so a mix-up of two variances shows in the numbers.
- **Why `γ₁² = 450`:** the corner (cohorts 1 and 3 in one region, 2 in another; own factors 0.8, 0.2, 0.5) gets group factors 1/3 and 1/5, collective weights 5/8 and 3/8, and errors 207, 675 and 1152 for cohorts 1, 2 and 3. A new cohort: 1575 in region 1, 1800 in region 2. `γ₁² = 900` would also be easy by hand but would hide a mix-up with `τ²`.
- **Why this table:** cohort 3, small, has the large cohort 1 as neighbour; each region has a large and a small cohort; the corner is a 2 × 2 table with one empty cell; the tables stay connected.
- **Streams:** `group/<region>/0`, `group2/<type>/0`, `yearly/<cohort>/<year>`.
- **Can go negative.** With the new terms the design no longer guarantees positive costs. In 20,000 redraws with other random numbers some cell was negative in 0.74 % (region and type), 0.19 % (region alone) and 0.07 % (yearly) (corrected 2026-12-31: 0.75 % was given for "groups" but is that of region and type). No cell of the file is negative.
- **Too small for chapter 10:** three regions and four types cannot show how well `γ²` is estimated. That chapter needs a larger table.

**What the portfolio shows, known before the draw.** Groups are no large win here: a rule that ignores them (total level variance, one collective estimate) has 0.6 to 8.1 % more error, most for the small cohorts, and "each region on its own" 1.1 to 9.8 %.
For a new cohort the same rule has 12 to 14 % more error than the group rate, and for the two empty cells 12 % more than the best rule from row and column. With `yearly` the classical *rate* of cohort 4 is only 2 % worse than the best, but the error it states is 65 where the true one is 108 (known mean): again the stated precision is the weak spot, as in chapter 4.
The chapter says this as it is; the variances are not raised to make groups look better.

### Notation to add
`σ₀²`, `w₀`; effective volume `w^e` (a tilde already means "believed"); `Z_k`, `z_k•`, `G_k`; for two groupings `g⁽¹⁾, g⁽²⁾` with `γ₁², γ₂²`, and plain `g_k, γ²` when there is one. No new letter for the second noise part: it belongs to `e_jt`.

### Sources
- *Read, enough to write:* Taylor (1979) (two steps at any depth; do not use his Theorem 5 as printed), Goulet (1998) §8 (crossed model, no closed form; secondary for Dannenburg), Meyers (1985), read in part (noise that volume does not remove, factor `E/(EJ + K)`), Desjardins, Dionne and Lu (2021), Jeong (2024).
- *Read 2027-01-02* (§10fv): Norberg (1986), Goulet (2001), Taylor (2018), Bühlmann and Gisler (2005) ch. 6 and §§9.1–9.4. The errors of result 3 are their Theorem 6.9. (Jewell read the same day.) *Not read:* Dannenburg (1995).
- *Result 5, corrected 2026-12-31:* this line said "not traced". Our own log (§10fi) has it: Gisler (1987), read in full, states it for the hierarchical model and credits Bühlmann. The chapter credits him; any level covariances and the converse are our own few lines from the test, not claimed as new. Searches: §10fr.

### Added while writing
On paper only, compared by `numbers/ch05.py` with direct solutions in 300 random cases: the error is the own weight times `v_j` for any level covariances (`thm:levels` (a)); the total is right *only* for multiples of `1/v_j` ((b), converse); a bound on the price of leaving groups out, from the groups' share of the level variance and the largest group (`prop:ignore`; 1.33 where at most 1.08 occurs, so not sharp).
After the check: whatever the group sizes the loss is at most the factor `(1 + ψ)/(1 − ψ)`, sharp for a new cohort (`prop:ignore` (c), Finding 212).
Printed with proof and also in Lean: the full table (`thm:fulltable`) and the empty cell of a 2 × 2 table (`prop:emptycell`).

### Order of work
1. `DESIGN.md` version 2, commit; then script, file, Appendix B, commit (done). 2. `numbers/ch05.py` (done 2026-12-31; macros `\N{v.…}`: `h` histories, `c` and `g` groups in the corner and the portfolio, `x` and `w` crossed). 3. The chapter (done 2026-12-31). 4. Its lines in `notes/book-coverage.md` settled, the Lean items added to `notes/book-results.md` (items 13 to 20) (done 2026-12-31).
5. (Done 2026-12-31, see the learning log.) The bar of chapter 2: a fresh `sceptic` on proofs and conditions; every number recomputed from the built PDF alone; something learned. In chapter 1 conditions failed most often, so one definition holds the whole setting of each section and every result names it.

**Model:** Opus for the proofs of 3, 5 and 6; Sonnet can do step 1, the script and the bookkeeping.

## 14. Chapter 6: the plan (2027-01-02)
*Common shocks: a noise term shared by cohorts in the same year.* Needs chapters 2 to 4, and chapter 5 for the region shock. All variances and loadings known. **Written 2027-01-02; the outcome stands at the end of this section.** The numbers below are exact mean squared errors that follow from the design,
computed in a scratch script (not committed); `numbers/ch06.py` must recompute them, and where they differ the script is right.

**The question.** A bad winter, a claims index or a court ruling moves many cohorts in the same year. Should the rates change, should the year be taken out first, and how sure are we afterwards?
**The answer in words.** If a year hits everybody equally, a rule pays for it only through the weight it gives to each year. So a shock hardly changes who gets which rate, unless a cohort has few or uneven years; what it changes is how wrong the whole level can be, and more cohorts do not help, only more years.
Taking the year out first is the best rule among those that give all years the same weight. It is safe when the shock is large and a small waste when it is small *(the second half is false in general, see the outcome)*. If a shock hits cohorts differently, or only one region, neither ignoring it nor subtracting the year's average is right, and one solves the system of chapter 2.

### Settled: what is in the chapter and what is not
**One kind of term: noise that several cohorts share in one year, new each year, added to the cost.** The data are single observations (`K`), not means; the means get their own result.

| Question about a shared movement | Where |
|---|---|
| The same for all cohorts; with known loadings; in one region only | ch. 6 |
| It multiplies the cost | ch. 6, as covariances only (result 8). As with `q:variance`, they contain the unknown mean; fitting is ch. 10 |
| It lasts more than a year (drift, autocorrelation, a cycle) | ch. 7 |
| It is a cohort's own yearly noise (`σ₀²`) | ch. 5, done. Ch. 6 says in one sentence that it can be added |
| Estimating `ω²` and loadings; what a shock does to an estimated `σ²` and `τ²` | ch. 10 (Findings 143, 182, 203 (c)) and 12 |
| Calendar-year effects in a triangle | ch. 9 |
| How large shocks are in real portfolios | ch. 15 |

- **Rates are for the true level.** A year's shock is an error and not part of the target. Next year's *cost* has its own shock on top (result 9).
- **The order of §4 since 2026-12-31**, subject by subject: equal shock, loadings, region.
- **Decided by the owner 2027-01-02: monthly data goes to chapter 7** (§5 is changed). Nothing in the results needs a period to be a year. What is special about months is a season (a mean with several parameters) and a factor that lasts from month to month, which belongs with drift in chapter 7.
  The lines for `season`, `factor`, `factorL`, `factorScale`, `factor_extra` and `relativity_factor` in `notes/book-coverage.md` now say ch. 7.

### Sections
1. **The question. 2. Introduction:** the setting in one definition (the shock, its loadings, who shares it), why volume does not remove a shock, and the year totals of a rule (how much weight it gives to each year, all cohorts together).
3. **A shock that is the same for all:** results 1 to 5, then the corner and the portfolio, and cohort 1 with its short history.
4. **A shock that hits differently:** results 6 and 8, then the portfolio with its loadings.
5. **A shock in one region:** result 7, by hand in the corner, set beside chapter 5's region *level*.
6. **Summary:** key formulas; "How to do it" (who shares it? equal? even years? then classical, year taken out, or the system); "Before you trust the answer". 7. **What is open.** 8. **Sources and credit.**

### Results, with what we have
"Checked" means numerically against a direct solution, not proved: 1 to 3 in up to 600 random cases, half of them with gaps in the histories, 5 and 7 in 300 each. 4 follows from 1 and 3; 6, 9 and 10 were not tested again. Nothing here is claimed as new. "No search" means that only the searches of §10fu were made, which were not about these statements. `p_t` is the sum of a rule's weights in year `t`; `T` counts the years with data; `M₀(P)` is the error of a rule `P` without the shock.

| | Statement | Proof | Lean | Credit |
|---|---|---|---|---|
| 1 | **Only the year totals pay.** Equal shock, any histories and volumes: `MSE(P) = M₀(P) + ω² Σ p_t²` for every unbiased rule. So no unbiased linear rule has an error below `ω²/T`, however many cohorts | one line from `prop:add`; then `Σ p_t = 1` and Cauchy–Schwarz | the first part: `Core.predMse_add_sandwich` (`Core/Blup.lean`), any shared columns; the floor: missing | floor: Finding 205 (c), which is for a normal shock and any estimate |
| 2 | **When ignoring the shock is free.** The classical rule stays best for `ω² > 0` **iff** its year totals are all equal. Otherwise ignoring costs at most `ω²(Σ p_t² − 1/T)` | the test of `thm:linear`; the bound from 1 | missing as stated; near: Finding 124, `Core.isGreatest_predMse_sub_blup_add_sandwich` (the exact price as a maximum) | zero price: Rao's class, Haslett and Puntanen (abstracts, §10cj). No search for the bound |
| 3 | **Take the year out first, made exact.** `P^F` is best among the rules with all `p_t = 1/T`. It does not depend on `ω²`; `MSE(P^F) = M₀(P^F) + ω²/T`; it costs at most `M₀(P^F) − M₀(classical)`, however large the shock; the best rule tends to it as `ω² → ∞`. It is the best rule with one free mean per year, set at the average year | the class is closed under mixing, so `thm:price` applies; then 1 | the free means, any histories with data in every year: have it, `PooledPattern.blup_add_perMat` at `x₀ = 1/T` (for the full table `Shock.blup_cellCov_add_perDesign`; Finding 124); the bound and the limit: missing | Bühlmann and Gisler (2005, §9.3) *remark* that one may first filter out the overall development; our log has no formula or price from them |
| 4 | **Ignore it or take it out?** Ignoring is the better of the two iff `ω² < (M₀(P^F) − M₀(classical))/(Σ p_t² − 1/T)`, `p_t` those of the classical rule. Exact | both errors are straight lines in `ω²` (1 and 3) | missing | No search. Finding 203 (c) is another border: parameters fitted, equal volumes, differences between cohorts |
| 5 | **Same growth for all.** `w_jt = W_j u_t`, `Σ u_t = 1`, `W = Σ W_j`, equal shock: best premium = classical premium `+ Σ_t (p_t − u_t) Ȳ_•t`, the **same** correction for every cohort, with `Ȳ_•t` the year's volume-weighted average and `p_t` proportional to `1/(ω² + σ²/(W u_t))`. So differences between rates are classical, and only the level weighs the years anew. `P^F` is the same with `p_t = 1/T`. The border of 4 is one number for all: `(σ²/W)(Σ 1/(T²u_t) − 1)/(Σ u_t² − 1/T)` | by the test; checked | differences: near `YearShift.blup_shift_sub` (Finding 143, means); the correction: missing | No search |
| 6 | **Loadings.** `MSE = M₀ + ω² Σ_t (Σ_j λ_j d_jt)²`. With unequal loadings a rule can remove the shock altogether, so the floor of 1 is gone; the price is paid in noise. Subtracting the year's average leaves `(λ_j − average) s_t` | as 1; the general rule is `thm:linear` | `Shock.K_posDef`, `Shock.cellCov_posDef`; own weight above one: `Core.one_lt_ownWeight_iff` (Finding 130; 114 is the two-cohort case) | Finding 205 (d) |
| 7 | **A shock in one region.** On the means, with covariance `c_k` between all pairs in region `k` and 0 between regions, `z_j = τ²/(τ² + v_j − c_k)`, and `G_k` as in `thm:groups` with `c_k` for `γ²`: best premium `= μ̂ + z_j(Ȳ_j − G_k)`. For a region *level* it is `G_k + z_j(Ȳ_j − G_k)`. **Same table, same figures: a shared level is kept, a shared error is subtracted** | test of `thm:linear`; checked for `v_j > c_k > 0` | the collective weights: `Model.glsWeight_KG`, `Model.s2_KG`; the premium: missing | short step from `thm:groups` (Jewell 1975; Bühlmann and Gisler 2005, ch. 6). No search |
| 8 | **A shock that multiplies.** `Y_jt = μ_j(1 + s_t) + e_jt`, `s_t` with variance `ω̃²` and independent of uncorrelated levels: pairs of cohorts share `μ²ω̃²`, the same for all, and each cohort has `τ²ω̃²` more of its own each year, which acts like `σ₀²` | by hand, and one simulated check | missing | no search; same purpose: Taylor and Vu (2021), shocks that follow the cells' means |
| 9 | **Next year's cost:** same premium, error `+ λ_j²ω² + σ²/w` | `prop:targets` (b) | `Target.sqErr_add_noise` | |
| 10 | **When are the means enough?** With volume-weighted means and shared shocks, for every cohort's level, iff each cohort that is hit has the same volume every year. Proportional growth is not enough | test of `thm:linear` on single observations | have it, same years for all cohorts: `Shock.blup_cells_eq_cohortAgg_mulVec_blupWeight_iff` (Findings 119, 120), any weights | prediction sufficiency: Isotalo and Puntanen (2006) |

Results 2 to 4 need that the rule ignored is the best one without the shock, with the right `τ²` and `σ²`. If they are *estimated* from data with a shock in them, the classical rule is another rule (ch. 10 and 12); the chapter says so beside result 2, not only at the end.
**Before you trust the answer** must say: (a) the error that the classical formula states leaves out at least `ω²/T` (equal shock), and that part does not shrink with volume or cohorts; (b) an estimate of `σ²` from each cohort's own history contains the shock; (c) equal *loadings*, not equal correlations;
(d) taking the year's average out is right for equal loadings only; (e) the total of the best rates is in general not the observed cost (`thm:levels` (b) needs uncorrelated errors), and `thm:total` gives the correction; (f) a few years say little about `ω²`.
**Open questions to state:** the sharp price of treating loadings as equal when they are not; the border of 4 when volumes do not grow in proportion (in our portfolio it is nearly one number for all cohorts: why?); whether real loadings are close to equal (`ch. 3` asks it).
**To correct in chapter 3 when this is written:** its question "Which shared errors are equal?" says that a shock proportional to the cost level has loadings as unequal as the levels. That holds with the levels given; averaged over unknown levels, as everywhere in the book, the covariances are equal (result 8). Not a false theorem, but it points the reader the wrong way. The same paragraph ends in "; ".

### Settled: the data columns (design version 3)
**The equal shock and the loadings need no new column.** One new column, for the region. Written into `book/data/DESIGN.md` and committed **before** it is drawn; appended last, so every existing number stays.

| Part of the chapter | An observation |
|---|---|
| the same for all | `mean + level + noise +` the `shock` *of cohort 1* in that year, for every cohort (its loading is 1, so that is `s_t`; dividing by the loading would differ in the last decimal) |
| short history | the same, in the years `first` to `last` (only cohort 1 is cut, to years 5 and 6) |
| loadings | `mean + level + noise + shock` |
| one region | `mean + level + noise + rshock`, *not* `group`: one feature at a time |

| New column | Meaning | Law | Variance |
|---|---|---|---|
| `rshock` | shock of the region in that year, loading 1 | `ω_r (G4 − 4)/2`, one draw per region and year, stream `rshock/<region>/<year>` | `ω_r² = 600` |

- **Why 600:** no other variance has this value, so a mix-up shows. In the corner (cohorts 1 and 3 in one region) the shared variance of the two means is `c = 156`, and the own factors stay at 0.802 and 0.199, near the 0.8 and 0.2 of before: what changes is what is done with them. Cohort 3's weight on its neighbour, cohort 1, is 0.427 without a shared term, 0.408 if the 156 is a shared error and 0.449 if the same 156 is a shared level. *(Corrected 2027-01-02: this line said 0.469, which was wrong.)*
- **The corner is exact for result 7, the whole portfolio is not:** with uneven volumes the covariances within a region differ a little. The chapter computes the portfolio with the system and says so.
- **Costs can be negative** with the new column, as in version 2: count the share in redraws with other random numbers before the draw, and write it down. A negative cost in the file stays.
- **Too small for chapter 10:** six years and three regions cannot show how well `ω²` is estimated.

**What the portfolio shows, known before the draw** (`ω² = 400`; price in per cent of the best rule's error, from single observations)

| | Ignore the shock | Take the year out | Best rule from the means |
|---|---|---|---|
| same for all, ten cohorts, six years | 0.01 to 0.7 | 0.00 to 0.13 | 0.01 to 0.7 |
| the same, corner (four years) | 0.1 to 0.3 | 0.3 to 0.9 | 0.1 to 0.3 |
| the same, cohort 1 with two years only | **15.1** | 3.4 | |
| loadings 0.5, 1, 1.5 | 0.4 to 3.4 | 0.5 to 3.3 | 0.01 to 0.7 |
| one region (`ω_r² = 600`) | 0.4 to 7.5 | 0.4 to 7.4 | 0.1 to 0.6 |

- **The stated error is the weak spot again.** Same for all: the classical formula says 66 for cohort 4 and 121 for cohort 1; the true errors are 133 and 189. The floor is `400/6 = 67`.
- **The border (4)** lies between 164 and 172 for all ten cohorts, near the noise variance of a year's average over the portfolio (145 to 189). In the corner it is 652 to 702, so there ignoring the shock of 400 beats taking the year out. Both sides of the border are in the book's own data.
- **Where a shock does matter for the rate: uneven years.** With two years, cohort 1's classical rule puts 0.42 on each of years 5 and 6 and about 0.04 on each of the others. It is the best example in the chapter; result 2's bound explains it.
- **With loadings, taking the average out gains nothing much,** and removing the shock completely (known loadings) costs 98 to 732 %: ten cohorts cannot pay for it. With `ω² = 6400` ignoring costs up to 95 %, complete removal 34 to 83 %.
- The chapter says this as it is: with even histories an equal shock of a tenth of the mean is not worth modelling *for the rate*. The variances are not raised to make it look better. A table over `ω²` (100, 400, 1600, 6400) shows the rest.

### Notation to add
`p_t` (year total of a rule), `u_t` and `W_j` (proportional volumes; say that `W = w_••`), `P^F`; `s_kt`, `ω_r²`, `c_k` (region shock); `ω̃²` only inside result 8. `s_t`, `λ_j`, `ω²` are in Appendix A already. Appendix A and the table of error terms in chapter 2 get a line for the region shock.

### Sources
- *Read, enough to write:* Bühlmann and Gisler (2005) §9.3, the remark (§10fv); Poon and Lu (2015), noise correlated between risks within a year, the nearest credibility model (§10q); Bühlmann and Moriconi (2015), the same covariances with equal loadings, by accident and calendar year (§10be); Wen, Wu and Zhou (2009) and Yeo and Valdez (2006), one *lasting* common effect, so chapter 3's subject and not this one;
  Zhang, Cui and Chen (2017), §2 and Lemma 2.1 only: their "time effect" is within a risk, not shared in a year; Taylor and Vu (2021); Gisler (1987) for the total.
- *Another field:* years are blocks and cohorts are treatments. Taking the year out is the analysis within blocks, and giving the year credibility is recovery of inter-block information: Shah (1964, read), Piepho, Williams and Ogutu (2013, read), Brown and Cohen (1974). Worth a paragraph, and the first place to look for results 2 to 4.
- *Not read:* Bühlmann and Gisler ch. 10 (the multivariate model they name as the other way out); Haslett and Puntanen (abstracts only). Wanted from the owner if a credit turns on them.
- *Before the chapter calls anything more than "ours, not searched":* the gate of `notes/prior-art-gate.md` for results 2 to 5 and 7. For a textbook result with "we have not searched" in the credit line it is not needed.

### Order of work
1. The owner's answer on monthly data. 2. `DESIGN.md` version 3, commit; then script, file, Appendix B, commit. 3. `numbers/ch06.py`, with each general sentence of the prose as a line in its random cases (§7), cohorts with one year and very uneven volumes among them. 4. The chapter, in the new order. 5. `notes/book-coverage.md` (`totalVar`, `blup`, `blup_equicorr`, `sharedPrice`, `threeChoices`, `unequal`, `groups`, `twostage`, `shock`, `totals`, `cor:free`, `rem:shock`) and the Lean items in `notes/book-results.md`.
6. The bar of chapter 2, and a newcomer first (§7).

### Outcome, 2027-01-02
- **Results 1 to 10 are proved in print as stated in the table; none of them was false.** Two *sentences* of ours were:
  - "It is safe when the shock is large and a small waste when it is small" (taking the year out, in the answer above). **False in general.** Each year gets weight `1/T`, also one with almost no data: two cohorts with volumes 10, 10 and 0.05, `ω² = 100`, best 424, ignoring 424, year taken out 10,283. The bound in result 3 is right; it can be large.
  - The weight 0.469 (above) was 0.449.
- **Sharper than planned.** The price of ignoring never decreases in `ω²` and that of taking the year out never increases (results 2, 3). With volumes in proportion the border of result 4 is a *weighted average of the noise variances of the yearly averages* (result 5). A region with both a level and a shock divides its difference in the proportion of the two variances (`cor:both`). The year figures have a form that can be done by hand (`cor:yearfigures`).
- Added to the data: nothing beyond `rshock`. 200,000 redraws with other random numbers: a negative cost in 0.41 % of portfolios with the region shock, none in the file.

- **The bar.** A newcomer, then a `sceptic` and a separate recalculation, each with the built PDF only. No false theorem and no gap in a proof; about 440 numbers, none wrong. The running text had five false or misleading sentences; see the learning log. All corrected; the corrections have had no separate reader.
- **Lean:** items 21 to 25 of `notes/book-results.md` done 2027-01-02, every printed statement holds as it stands. `cor:yearfigures` and `prop:multiply` added the same day, also unchanged: no result of the chapter is on paper only. `RegionShock` covers the weights of `GroupsTwoStep` (no shared error, one `γ²`), so the latter could become corollaries: a refactor for its own chat.

**Model:** Opus for the proofs of 2 to 5 and 7; Sonnet can do step 2, the script and the bookkeeping. **Lean later:** 1 to 4 are short and hold for every history, so they come first; then 7, then 5.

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
- 2026-12-31, planning chapter 5: unequal histories are a question about the noise variance, not about missing years. And the total comes out right for *any* covariances of the levels as long as the noise is `σ²/w`: `cor:balance` is stated for uncorrelated levels only, which is narrower than needed (not wrong).
- 2026-12-31, writing chapter 5 (checked the same day, next entry):
  - **With uncorrelated errors the best rule states its own error:** the weight on the own mean times that mean's error variance, whatever the levels' covariances. A check anyone can do on a finished rate.
  - **With two crossed groupings a weight can be negative although all errors are uncorrelated** (`prop:emptycell`); with one grouping it cannot.
  - The plan called result 5 "not traced" while our log had the source: again a credit that a search of the log by *result* finds.
- 2026-12-31, chapter 5 checked. Bar point 2 met: about 300 numbers from the PDF alone, none wrong. Point 1 nearly: two fresh sceptics in turn found no false theorem and no gap in a proof, but the second still found a step in the text that no proposition covered and five sentences without their condition. Those are fixed and have had no separate reader.
  - **`prop:effective` was too narrow for its use.** It covered combinations of the levels; the chapter then used it for `μ`, a group's level and cohorts without data. Now any target uncorrelated with the noise, with its own three-line proof.
  - **Leaving a grouping out has a price with a ceiling:** at most `(1 + ψ)/(1 − ψ)`, however large the groups, `ψ` being the groups' share of the level variance; twice at `ψ = 1/3`. The first draft said the opposite, "in large groups it can be expensive", because the *bound* grows (Finding 212). Asking what the loss itself does gave a better theorem than the bound.
  - **"More years are better" is false for uneven years:** with `w₀ = 30`, two years of 13 are worth 18.1, six years of 25 and five times 0.2 only 14.6. Again read off an upper bound.
  - Also corrected after the first reviewer: `prop:ignore` (b) could be read against `MSE(G_k)`, which has a second meaning without `τ²`; the region that "pays more" (true with factor weights, not always with volumes); six dropped conditions in the prose; three letters that broke the notation table; the costs behind Table 5.1 were not in the book (Table B.3).
  - **What let it through.** Two causes. The script tested every formula in random cases but no sentence, and two sentences took an upper bound for the thing itself. Hence "Try to break the prose" in section 7. The formulas' check found nothing wrong, and neither reviewer found a false proof.
- 2027-01-02, chapter 1 rewritten in the new order, with an Introduction:
  - **The order was the fault, not the proofs.** `z` and `κ` were used four sections before they were defined; no theorem had to change.
  - The newcomer still found about 30 places (claim, portfolio, "tariff" against "general figure", "the other guarantee"); most in parts 1 to 5 are fixed. Left on purpose: the open questions, the sources and the road map use the field's words.
  - The `sceptic` found seven defects in the new prose and none in the numbers: euros per policy-year against volume in thousands, "best" without its criterion, positive variances never stated. New prose needs the same check as new theorems.
  - Left: the numbers come late (page 11). One number now follows the first theorem; whether more are needed is for the owner's reading.
- 2027-01-02, planning chapter 6 (by hand and checked numerically, nothing proved in print or in Lean):
  - **An equal shock acts only through the year totals of a rule.** That one line gives the floor `ω²/T`, when ignoring the shock is free, and what "first take the year out" is: the best rule in a class that is closed under mixing, so chapter 2's theorem prices it. The plan had expected a chapter of matrix formulas.
  - **A short history is where a shock costs something for the rate** (15 % for cohort 1 with two years, at most 0.7 % with six). In the portfolio examples of chapters 3 and 4 all cohorts have the same years, so this did not show.
  - **A shared level is kept and a shared error is subtracted, with the same figures** (`G_k + z(Ȳ − G_k)` against `μ̂ + z(Ȳ − G_k)`): chapters 5 and 6 are one table read in two ways.
  - Chapter 3's open question on shocks proportional to the cost level points the wrong way (§14, result 8).
- 2027-01-02, chapter 6 written and checked (results 1 to 10 of §14 proved in print, none false; the outcome is in §14):
  - **"Taking the year out is a small waste when the shock is small" is false,** our own sentence in the plan. It is dear when a year has little volume (10,283 against 424), and, found by the `sceptic`, when the years are not linked by common cohorts: with two cohorts seen in one different year each, the border is exactly `τ² + σ²/w`, however large the volume (`ex:unlinked`).
    That also answered a question the chapter had called open ("is the border always the noise of a year?"): no. What is open now is how well the years must be linked.
  - **False in the first draft, found by the reviewers:** step 6 told the reader to add `ω²Σp_t²` to the *classical* error for any rule (right only for the classical weights); the best year weights "lie in between" volume and equal weights (not for every year); "the loss from using means is below one per cent" (13.3 % for the short history); "equality decides whether a shock matters" (the short history again); the rule of thumb for the border in the how-to. Also six dropped conditions.
  - **What let it through.** The theorems were tested in random cases and the how-to was not; two sentences generalized from the even tables and forgot the chapter's own uneven example. Section 7, "Try to break the prose", now names the how-to steps, histories without a common year, and open questions.
  - **New to us:** in volumes that grow together the border is a weighted average of the noise variances of the yearly averages; the price of ignoring never falls with `ω²`, that of taking the year out never rises; a region with both a level and a shock splits its difference in the proportion of the two variances. Not searched for, not claimed as new.
