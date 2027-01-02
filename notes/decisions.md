# Decisions

What the owner decided, why, and what is waiting for an answer. Kept by the `catch-up` skill (`.claude/skills/catch-up/SKILL.md`), newest
first. Only the owner's own answers count as decided. Standing rules go to `CLAUDE.md` or a skill, not here.

**Last catch-up:** 2026-12-28, at commit 4eb4eab (articles only: status, and which key results have no article).

## Open: waiting for the owner
- 2027-01-02: **Does the new order work?** The Introduction and chapter 1 are rewritten as a pilot; chapters 2 to 5 wait for the owner's reading.
- 2026-12-28: **Next new article: credibility on a GLM tariff?** (Findings 138, 139, 151, 160; 146 as a possible extra; asked in the chat "Article status and refinement plan".) Proposed: a claim sheet and a score first, no draft. Needed before that: Ohlsson (2008) and
  Ohlsson and Johansson (2010, ch. 4), unread. The owner asked for the five closed articles most worth reading, to read selected parts of them: Ohlsson (2008), Isotalo and Puntanen (2006), Efron and Morris (1973), Efron and Morris (1972),
  Kackar and Harville (1984). Try first in a Default chat (seen in a web search 2026-12-28, not opened): Ohlsson's Stockholm report 2006:3, a preprint of a paper accepted by the same journal (`www2.math.su.se/matstat/reports/seriea/2006/rep3/report.pdf`),
  and Isotalo's dissertation (`trepo.tuni.fi/bitstream/10024/67741/1/978-951-44-7018-9.pdf`).
  *Later the same day:* the owner attached all five; read in full (`studies/literature.md` §10ee), files not kept. The owner then attached the 2010 book; the parts of chapter 4 that matter are read, file not kept. None of the four Findings is in either. Then Sundt (1987), two papers: the repair in Finding 138 is in his ASTIN paper, so 138 is no longer ours to claim (N81); 139, 151 and 160 stand. ~~Next step: claim sheet and score.~~
  *Done the same day at the owner's request:* `paper/journal/next/tariff-claims.md`. **Score 16, below the gate (18).** The bus data were fetched (CASdatasets, S258) but do not show the underpricing. Waits for the new math (decided below).
- SSRN had not answered about article 1 on 2026-12-28 (owner). **Approved, reported by the owner 2027-01-02** (abstract 7843078). Version 2 now waits only for the owner's read and the upload steps (`paper/journal/article1-next-version.md`, "How").
- 2026-12-27: **The theory of roadmap 2q after Finding 202:** park it? (asked in the chat "Next work priorities"; the study asked about at the same time is decided, below)
- 2026-12-26: **Theory map:** publish it at `/map/` beside the old graph? (asked in the chat "Interactive blueprint dependency graph")

## To do, no decision needed
- Credit backlog (2026-12-27), in Sonnet chats, a batch at a time: first match the papers read in full to our Findings (no new searching), then search for the most important Findings
  still not assessed and the classics outside the Findings (e.g. optimality of GLS weights, `Core.glsWeight_optimal`).

## Decided
- 2027-01-02: **Monthly data moves from the book's chapter 6 to chapter 7** (trends and drift). Claude's proposal; its reason: nothing about a common shock needs a period to be a year; what is special about months is a season and a factor that lasts from month to month.
- 2027-01-02 (owner, "Yes, mark article 3 as retired"): **Article 3 is retired; only article 1 goes on.** If novel results turn up while writing the book, the question of an article is taken up again then.
  The owner asked whether the same holds for article 2; Claude read the decision of 2026-12-29 (both become chapter material) as yes and retired it too. The owner wants the web page to be clear on this: `/latest/` now lists retired drafts apart.
- 2027-01-02 (owner): **The book's data grow with the chapters,** and each chapter prints what it uses. The owner adds: sometimes replace a feature rather than stack it, and perhaps fit many at the same time in a late chapter.
  Worked out in `notes/book-plan.md` §4, "Data, chapter by chapter" (the details there are Claude's proposal).
- 2027-01-02 (owner, "I like step 1"): **The library gets `simulate` with a seed,** and it must reproduce the book's data set. What it is for beyond that (owner): a practitioner who has fitted a model can simulate from it to study
  parameter uncertainty. Simulated results in the book are limited as much as possible. How the second use should look needs more thought (`notes/python-library.md`, "Simulation").
- 2027-01-02 (owner, "Yes start the new chat"): **A Python library is built alongside the book,** first for chapters 1 and 2, with an "In Python" box in chapter 1's example. What the owner asked of it: every call neat and easy to read;
  built for speed and modularity; code reused to a large degree, for maintenance; a long-run project, so early investment pays. Replaces "Later: the Python library" (`notes/book-plan.md` §7).
- 2026-12-31 (owner, "Yes please"): **New order of a chapter in the book**: question, introduction with definitions and notation, theorems and proofs, example, summary with key formulas; status messages outside the book; an Introduction for newcomers. Pilot: chapter 1 (`notes/book-plan.md` §4).
- 2026-12-30 (owner, "Yes"): **The handbook, paper and articles 2 and 3 are ticked off in one checklist outside them,** `notes/book-coverage.md`, and archived whole when their lines are settled. No shrinking to pointers.
  Article 1 and the companion stay. Archiving the retired articles 8 and 10 is a separate small job, not started. What is marked `out` in the list is Claude's proposal.
- 2026-12-30 (owner): **Release v4.1.0** (`notes/release-v4.1.md`) before all attention goes, "very soon", to the book. After that the other documents are no longer maintained,
  except article 1, which is updated if it is approved. No bump of Lean or Mathlib for this release. Whether errors found later are still corrected there (as decided 2026-12-29) was not said.
- 2026-12-30 (owner, asked with buttons): **In the documents no longer maintained, wrong claims are still fixed** (a false statement, number or credit, or an app giving wrong output), and nothing else: no new content, no catch-ups.
  `CLAUDE.md` ("Book only"), the skills and the SessionStart "Pending" line now say so. No file removed.
- 2026-12-30 (owner): **The book is the main document**, though moving the paper's material over will take a while. README says so.
- 2026-12-30: **The look of the book:** figures only where they help illustrate, not for the sake of a chart; one accent colour; white paper; the owner's AI-made cover picture. Rules in `notes/book-plan.md` §11.
- 2026-12-30 (owner, "Yes to both"): **The book is built by CI** and opens at `/latest/?book`; **next is Lean on the core price theorem** (`notes/book-results.md`, section 2), then Part II.
- 2026-12-29 (owner, "Sounds great"): **The book builds the theory from error terms and covariances between premiums**, with the blend as a result (`notes/book-plan.md`, section 2). The pilot runs unattended overnight, with an ambitious scope.
- 2026-12-29 (owner, "Your 3 decisions make sense"): **The book:** `Y_jt` for observations; chapter 2 as pilot, with its bar; articles 2 and 3 become chapter material, and routine catch-ups of the paper and handbook stop (errors are still corrected).
  Also: no Lean appendix, the Lean list stays outside the book and is referred to; the theory may be rebuilt from scratch; a new release before anything is removed from the repo, and a larger clean-up once the book has matured.
- 2026-12-29 (owner): **The book is reopened for planning**, high level first. Reason: the articles turned out not to be very novel. What the owner said:
  professional tone; need not follow the 2023 thesis; unify the theory under one error-term notation, and keep expanding it; known results are welcome; self-contained, with at most a short part on the repo;
  neat proofs that are easy to follow; results grouped in chapters so that reviewers can take one part; no statement on simulation alone, simulations only illustrate; useful to a practitioner, without too much text.
  *Reader:* mainly a pricing actuary, but the proofs are there, so that a mathematically trained reader can trust the theorems. *Replaces* the paper and the handbook, in the long run.
  *No reading constraint:* work does not wait for the owner's reading (Claude had proposed that it should; the owner: the articles taught us a lot without it).
  *Code:* a library for others is a long-term goal, Python rather than JS or R, for ease of use, speed and code that is easy to write and read. The JS library stays what the repo runs on (2026-12-26).
  *Not decided:* the pilot chapter and its bar, what happens to articles 2 and 3, where the book is posted.
  *Later the same day:* a plan is drafted at the owner's request, `notes/book-plan.md`. The owner adds: we are ourselves a very important user (a bigger version of what the articles taught us); stating what is open is fine; a long-run project.
  *Then:* no page or word limits; one simulated data set through all chapters, so that an outside reviewer can check, changed as the book needs it. Design proposed by Claude: plan, section 4.
- 2026-12-29 (owner): **Article 1, version 2, is to be ready soon after the literature behind its novelty claims has been reviewed.** Asked whether to cancel version 1 at SSRN; Claude advised keeping it (cancelling is harder to undo) and the owner did not ask to cancel.
  The literature for article 1 is done the same day (`studies/literature.md` §10fd). The `sceptic` round and the score (18, N 2, exempt) too. Left: the owner's read, and SSRN's approval of version 1. A new intro paper once there is a book: raised by the owner, not decided.
- 2026-12-29 (owner): **Article 1, version 2, need not pass the score gate:** it corrects a posted article. The score is still taken and recorded.
- 2026-12-29 (owner): **Explore the new math for article 2:** skewed claims with noise variances estimated from the same claims (extends Theorem 5.2, Finding 207). In a new Opus chat, prior art first.
- 2026-12-29 (owner): **Article 1, version 2, is what we work on for now**, maybe as an introduction to the framework. (Said with "as it seems to survive"; its novelty claims did not, §10fb: the reason that holds is that the posted version claims too much and that an introduction does not need novelty.)
- 2026-12-29 (owner): **New step 3b in the prior-art gate:** write the shortest derivation from the closest paper before "not found" (`notes/prior-art-gate.md`).
- 2026-12-29 (owner): **The whole theory in article format, "a bit like a book", is parked** until we know how well our articles survive the full novelty review. (Reopened the "synthesis article" parked 2026-12-28; new reason: writing articles found gaps that updating the paper did not.)
  Claude's proposal, if it comes back: turn the paper into the book chapter by chapter, no sixth document; printed proofs, credit table and outside review per chapter, no novelty score. Pilot: the shared-covariance extensions (closed article 4, paper §8), after articles 2 and 3.
  Bar set beforehand: the pilot finds at least one gap that matters, and the paper gets no longer; otherwise stop.
- 2026-12-29 (owner, "Yes to both"): **"How many years" is parked and "can a bigger claim lower the premium?" is dropped** (`notes/next-goal.md`, §§4, 8, 10). Agreed with Claude's reasons: the first is Sundt's (1988) rule and what is left is a constant; the second is true but too small to matter. Return to the first with real data of 10 or more years per cohort. The night run of 2026-12-28 ends without a new main goal.
- 2026-12-28 (owner): article 2 stays one article; its Section 7 moves to the main paper (done).
- 2026-12-28 (owner): the skewed-claims theorem goes into article 2 (done: Theorem 5.2, Finding 207).
- 2026-12-28: **Article 4 closed; its content goes to the paper (§8).** Owner: paper, unless a synthesis points to new results not generally known; it does not, except the comparison with a variance *fitted* from few levels, which is open and not started. Nothing moves to article 2, whose length is at risk (F 3). Article 2's question on skewed claims: go.
- 2026-12-28: **A gate before proofs** ("Yes to all"): three fields searched and the closest paper read in full before Lean or a novelty claim. **And a check of the old claims**, ten first, those in articles 1 to 3 before others. Gate, protocol, measure and record: `notes/prior-art-gate.md`.
- 2026-12-28: **New math on the tariff question first**, literature before proofs, in a new Default chat (`paper/journal/next/tariff-claims.md`, "A sharper lead"). Whether there is a tariff article, and what goes into article 4, waits for its outcome. *Outcome (2026-12-28):* Finding 206, by hand: half true, the repair known (Ma & Jørgensen 2007). The owner's decision is open.
- 2026-12-28: **A separate kind of "synthesis article"** (credit for restating known theory in one framework): parked. Claude's proposal, if it comes back: not counted as novelty, not for pieces already scored; own bar set first: every result credited in a table, and the unification must give one proof for several results, a missing condition, or a result in a new case.
- 2026-12-28: **No extra study of volume `w` against `w·p` before article 3.** Agreed with Claude's reason: the exact border is in the article (Finding 201, Proposition 5.5), and the data at hand have already been looked at.
- 2026-12-28: **Five package and app questions**, all as recommended by the app catch-up: (1) the error of a total from the yearly totals (204) goes into the package, opt-in, with its limits printed; not on the page; (2) no new study now of the default on claim counts with 30 cohorts or more (202, S254), until there is a real portfolio not used before;
  (3) one fitted weight against `corrBS/3` (150): closed, not tested; (4) the safe stated total error (165): closed, not built; (5) the range of `k` (`E.kRange`, 141): not on the page, stays in the package.
- 2026-12-28: **The goal "when is an estimated correlation worth modelling" is parked**, rates and total, after all its stages (Findings 203 to 205, S255 to S257). Record and when to return: `notes/estimated-correlation.md`, "Parked". Next: catch-up of the thesis proposal.
- 2026-12-27: **New main goal: when is an *estimated* correlation worth modelling, for the rates and for the total?** Plan: `notes/estimated-correlation.md`. The owner chose it from three proposals ("I like the first suggestion"),
  does not mind the usage and does not expect it to work at the first try. The first round (literature and derivations) runs unattended with ultracode, started by the owner: an exception to "no agents for studies" (2026-12-25).
- 2026-12-27: **The study of the default's `τ̂²` step** (S254): the owner wanted it, with the protocol written in the chat "Next work priorities" and run in a Sonnet chat. Outcome by the protocol's rule: neither candidate passes, `corrBS/3` stays.
- 2026-12-27: **Article 3 gets the border for volume `w` against `w·p`** (Finding 201, `notes/roadmap.md` 2r), with a short printed proof; done in a new Default chat.
- 2026-12-27: **Article 3 goes to SSRN, if SSRN approves article 1** and the owner has read article 3 ("I'll try to read article 3 and post it on SSRN as well"). This replaces alphaXiv as the plan for article 3
  (`paper/journal/ALPHAXIV.md`). So its date depends on SSRN's answer. Whether a journal comes later was not answered.
- 2026-12-27: **The range for `k` stays in the package** (`E.kRange`), not on the app page. Claude's reason, which the owner chose: with few cohorts the range is too narrow.
- 2026-12-27: **Article 1, version 2 is prepared now**, as a separate file, and uploaded after SSRN has approved version 1. The submitted version is kept as it is.
- 2026-12-27: **Who deserves the credit is recorded by result.** Every new Finding has a credit line, every new paper entry says which Findings it bears on, and
  `scripts/credit_check.py` (CI) enforces both; the backlog may only shrink. Agreed with Claude's reason: we logged by paper, but a reader asks by result.
  **Bar, set before use:** by 2027-01-27 no new Finding lacks the line, and the Findings with no assessment, 87 on 2026-12-27 (69 with nothing, 18 that only name a work;
  `scripts/prior_work.py --check`), are at most 43. If missed, the rule is dropped or changed. The script's own count starts at 107: it also has the 20 whose entry discusses prior work without a status.
- 2026-12-27: **Everything in an article must be reproducible by an outside reader without the repo.** The rule is in the `documents` skill, with a line in `CLAUDE.md`. Articles 2 and 3 do not meet it yet.
- 2026-12-26: **New order in `notes/roadmap.md` §5** agreed: article 3, article 1 version 2, our code library, article 2, catch-ups; the rest later. The ultimates thread (2a) is no longer called the active one.
- 2026-12-26: **No R version:** the owner would rather work on our own code library than also build something in R, unless Claude thought everything should move to R. Claude did not: the fits,
  their tests, the app and the study scripts all run on the JS library, so a move means redoing and rechecking them for no new result.
- 2026-12-26: **Second check of articles 2 and 3** (`notes/audit-articles-2-3.md`, "Second check"): the owner agreed to all changes, 4.1 to 5.6; applied the same day.
- 2026-12-26: **Audit of articles 2 and 3:** the owner agreed to all proposed changes (`notes/audit-articles-2-3.md`); applied the same day. What was read of each cited work is taken from `studies/literature.md`, not asked.
- 2026-12-26: **Three from the app catch-up.** (1) The default fit says when its total is off and names `E.keepTotal`, only without a fitted correlation (Finding 198); no rate
  changes. (2) Bühlmann–Straub with a year-centred `σ̂²` (Finding 143) is built as an opt-in fit, with a study protocol first. (3) Articles that Project Euclid serves free
  may be fetched. Agreed with Claude's reasons.
- 2026-12-26: **`check.py` and `new_finding.py` are dropped**, not built. Agreed with Claude's reason: bookkeeping and checks are about 4 % of what the last five Lean chats
  read and 8 % of their calls. A new tool only when a chat shows a cost that keeps coming back.
- 2026-12-26: **`scripts/brief.py` is removed** after its trial (`notes/brief-trial.md`, "Result" and "Verdict"). Agreed with Claude's reason: the reading bar was missed
  (median 106,421 characters against 100,000, whichever chats are counted), and the most it could save was 2 to 3 % of a chat.
- 2026-12-26: **The random `τ̂²` thread is parked** (Findings 194, 195, 197; `notes/roadmap.md` 2g (c)). Agreed with Claude's reason: what is left (three or more correlated
  cohorts of unequal volume, a kurtosis cap, sharp constants) is narrow and unlikely to change what an actuary does.
- 2026-12-25: **The lean-lsp tools are removed** after their trial (`notes/lean-lsp-trial.md`, "Verdict"). **`scripts/brief.py` is built instead**: one page on a finding, with Lean
  statements but no proofs. Agreed with Claude's reason: the cost is reading and re-reading, not Lean's output. `check.py` and `new_finding.py` wait until it has been judged. *(Judged and removed, and these two dropped, 2026-12-26.)*
- 2026-12-25: **The theory of what it costs to choose `k` is parked** (Findings 164–190, `notes/roadmap.md` 2m–2p). Agreed with Claude's reasons: the practical gain so
  far is the warning that the default has no guarantee and the budget that gives one (170, 186); the gain test says yes on none of ten real tables (S237).
- 2026-12-25: **The budget becomes an option in the package, not the default**, with a line in the report when it binds (`studies/PLAN.md`, item "Findings 170, 186, S234"). Agreed
  with Claude's reasons: a proved guarantee at a small simulated cost, but no real data show the case it protects against.
- 2026-12-25: **Next Opus task:** when does pulling a cohort's noise variance towards the pooled one help (`notes/roadmap.md` 2q)? Agreed with Claude's reason: the default does it on simulation alone.
- 2026-12-25: `CLAUDE.md` is split into skills; a `sceptic` agent and this catch-up are added. No agents for Lean proofs or studies: the owner wants to
  follow and steer those chats. Reason: less of the owner's time spent asking the same questions.
- 2026-12-27: **Unpublished articles are not frozen.** Article 3 was only parked, because there seemed to be no more to do; if we find something to improve in an unpublished article, we do it. Only posted articles are frozen.
