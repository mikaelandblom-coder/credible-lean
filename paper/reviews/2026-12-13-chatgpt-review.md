# External review of the paper, 2026-12-13 (ChatGPT)

A review of `paper/paper.tex` (PDF of about 2026-12-12, 94 pp.), pasted by the owner and
triaged in a Default chat on 2026-12-13. The reviewer did not audit the Lean repository. It
is mainly advice on a journal version; it overlaps C13 of `2026-12-08-chatgpt-review.md`.
Input for step 2f of `notes/roadmap.md` ("plan and draft the journal paper").

**Verdict in one line:** publishable; extract one focused theory article (about 20 pp.)
from the 94-page paper; the risk is that a reader has to work to see what is new.

## A. What the reviewer proposes

1. **One focused article:** *Optimal credibility blending under correlated cohort errors*.
   Three contributions: (i) the factor `z_j` for any positive definite `K`, why it leaves
   [0,1], and `c_j = b_j + z_j(1-b_j)` (Findings 3, 17); (ii) the exact price of the blend
   form against the BLUP and when it is zero (Finding 18); (iii) balance, short (Finding 16,
   `u_j(1-z_j) ∝ b_j`). These are the same rows as "new here" in the paper's novelty table
   (§10, "Novelty, claim by claim"), found independently.
2. **Structure:** intro with contributions; model and `K`; GLS portfolio weights; the
   optimal blend; `z` outside [0,1]; comparison with the BLUP; balance; the three-cohort
   example (§3, table with `b_j, z_j, c_j`, blend, BLUP) as the one illustration; conclusion;
   proofs in appendices, Lean as supplement.
3. **Leave out:** estimation (to a second paper), higher moments, extensions, open
   directions; at most one data set; related work condensed.
4. **Novelty table in the introduction:** Bühlmann–Straub, Poon & Lu (2015), Goldberger
   (1962), small-area benchmarking, each against what is added. Have a credibility expert
   check the novelty claims.
5. **Self-contained:** conventional proofs in the article, no dependence on handbook,
   blueprint or app; a versioned release with the Lean source (fits `notes/release-v4.md`).
6. **Empirical modesty:** say the four data sets do not show that correlation improves
   individual rates. Already in §9 ("What the four agree on"); keep it.
7. **arXiv:** math.ST primary, q-fin.RM cross-list; upload the LaTeX source. The repo plan
   (`paper/outline.md`, "Publication plan") has q-fin.RM primary: minor, owner decides.
8. **AI use:** the author must be able to defend every theorem, citation and number; check
   the journal's AI-disclosure policy.
9. **Order:** the theory article first, an estimation/practice article second.

## B. Triage (this chat)

- **Agree:** 1, 2, 4, 5, 6, 8; write the new abstract and introduction from scratch.
- **Differ on 3:** keep about one page of estimation (pair estimator, per-pair counts for
  unequal histories, Finding 9): an actuarial referee will ask where `K` comes from.
- **New work 5 implies:** `paper.tex` has no proofs by design; the article needs
  hand-written proofs of its results. Source: the blueprint's informal proofs.
- **Source:** the article as its own frozen LaTeX file (e.g. `paper/journal/`), not a
  filtered copy of `paper.tex`; no syncing after submission.

## C. Owner decisions (2026-12-13 discussion)

- **How many papers.** Not four. Plan: `paper.tex` stays the comprehensive document (arXiv
  preprint, cited by the article as the full account); **one** journal article. A second
  article (estimation, reserving or the formalization) only later and only if wanted.
- **Human verification.** The owner wrote nothing in the repo beyond the 2023 thesis and its
  defence; the owner directed the work and has skimmed parts of it several times, but has not
  checked results by hand. Proposed: before submission, the owner checks the *statements* (definitions and
  theorem statements in Lean and their wording in the article) for the article's results,
  and re-derives its few key formulas by hand; the future master thesis may add a further
  human check. Until then the article (and arXiv version) carries an honest author statement
  on AI use and on what was and was not checked by hand. Draft text: see D.
- **Order (owner, 2026-12-13, later in the same chat):** arXiv first, with `paper.tex` as
  is plus the author statement; no hand check required for that. The journal article and the
  owner's statement check come later, and are optional.
- **Superseded (owner, 2026-12-13, a later chat):** arXiv gets the **journal article**, not
  `paper.tex`. The paper is a living document with its repo navigation (restored); the
  article is frozen once published and self-contained. The paper keeps the author statement
  (§1.1). Checklist: `paper/ARXIV.md`.

## D. Draft author statement (for the article; owner to edit)

> The author wrote the 2023 thesis this work starts from, and designed and directed what
> followed. The derivations, Lean proofs, simulations and all of the text since were produced with an AI assistant (Claude, Anthropic) under the
> author's direction. Every result stated as proved is machine-checked in Lean 4 with
> Mathlib (release vX, DOI ...): Lean guarantees that each proof is correct for its formal
> statement. The author has checked that the formal statements of Theorems ... say what
> the article claims [only once done]. The proofs in the appendix have [not] been checked
> by hand line by line. Numerical results were reproduced by simulation, and the paper was
> reviewed by AI systems from other vendors (ChatGPT, Google); neither replaces peer review.

What each check covers: Lean covers the proof given the statement; it does not cover
whether a definition models what the words say. Simulations check formulas numerically in
the worlds visited. AI reviews from other vendors are independent of the AI that wrote the
work and do catch real errors (the 2026-12-08 review found a wrong abstract claim), but they
read the prose, not the Lean, share some blind spots, and are not peer review. The remaining human check is the statements, which is
small (a few definitions and theorem statements per result).

## E. arXiv's policy, as read 2026-12-13 (arXiv/arxiv-docs, commit of 2026-12-04)

- **AI use** (`source/help/moderation/index.md`, "Policy for authors' use of generative AI
  language tools"): (1) report significant use of text-to-text generative AI, as with other
  tools, in the methods; (2) every author "take[s] full responsibility for all its contents,
  irrespective of how the contents were generated", errors and wrong references included;
  (3) no AI as author. No ban, no requirement of a hand check.
- **Moderation** (same file): not peer review; may decline work lacking originality or
  significance, not meeting scholarly standards of form, or "in need of significant review
  and revision"; "general scrupulousness and care of preparation are required"; avoid
  extraneous personal statements; works should be self-contained.
- **Endorsement** (`source/help/endorsement.md`): first-time submitters may need a personal
  endorser (e.g. a former advisor active on arXiv); an institutional email speeds it up.
- **Consequence for the plan:** the author statement in D fits (1)–(3). The responsibility
  in (2) is the owner's whatever the statement says, which is the argument for the statement
  check in C before or soon after posting. The project-log tone of `paper.tex` ("See" lines,
  repo navigation) may need trimming for "self-contained" and "scholarly standards".

## F. Owner's own notes (2026-12-13) and triage

- **Lead with the most impressive results; mention the repo and the Lean work.** Agree: the
  three contributions in A1, plus one paragraph on the formalization (every result
  machine-checked, CI, axioms check, versioned release). **Not** "Mathlib contributions":
  there are none (CLAUDE.md, "No upstream contributions"); say instead that the proofs build
  on Mathlib and that general lemmas are kept in the repo in Mathlib style.
- **A series, followed up neatly.** One article now, designed so others can follow: the
  comprehensive `paper.tex` (arXiv) as the umbrella every article cites; shared notation
  (`paper.tex` Appendix "Notation"); one versioned release per article; independent titles
  rather than "Part I" (a numbered part commits a journal to the next). Candidate follow-ups,
  in order: estimation of `K` in practice; reserving and the Kalman form; the formalization
  (ITP/CPP or *Annals of Formalized Mathematics*).
- **The unified theory** (`notes/unification.md`, "one covariance matrix from pricing to
  reserving"): the frame for the umbrella paper and the introduction of each article (one
  paragraph: "this is the core of a framework where ..."), not the content of the first article.
- **Short introduction about the author?** No section about the author in a journal or
  arXiv paper. Instead: affiliation line ("independent researcher"), one sentence in the
  introduction that the work starts from the author's master thesis (Stockholm University,
  2023:2), and the author statement of D.
