# Audit of articles 2 and 3 before posting

**Started 2026-12-26.** Question (owner): what is wrong in `paper/journal/a2/article.tex` and `paper/journal/a3/article.tex` (both at commit 3577923)?
"Nothing found" is a full result. This part, down to "Results", was committed before any checking. One thing came first: the chat that runs the
audit read both articles, their concordances and the list of Findings once, to make this list.

## What is checked

**Q1. Numbered results: true as stated, and does the proof hold at every step?**

| Id | Item | How |
|---|---|---|
| A1 | a2 Theorem 4.1, one threshold (with Appendix A, steps 0–5, other estimators, estimated scale) | re-derived from the statement alone, before the printed proof is read; new code; then the printed proof step by step |
| A2 | a2 Theorem 5.1 (a)–(c), Table 1 | same |
| A3 | a2 Theorem 6.1, exact price | same |
| A4 | a2 Theorem 6.2, against the average; own mean; Tables 3, 4 | same |
| A5 | a2 Theorem 6.3, any volumes; own-mean version; which estimators it covers | same |
| A6 | a2 §4 remarks: estimated table, damping, Remark 4.2 (skewed claims) | proof read, new code |
| A7 | a2 Theorems 3.1, 3.2, Remark 3.3, Proposition 3.4 | proof read step by step, new code |
| A8 | a2 Theorem 7.1, Corollary 7.2, Theorem 7.3, §7 text, Appendix B | same |
| B1 | a3 Lemmas 2.1–2.3, Theorem 3.1, Corollary 3.2, Remark 3.3, §4 | same |
| B2 | a3 Proposition 5.1, 5.2, Corollary 5.3, Remark 5.4, pattern price and tilt | same |

**Q2. Lean:** A9 (a2) and B3 (a3): every declaration in the two concordances exists, and its statement is read next to the article's sentence. No build.

**Q3. Claims and numbers:** A10, B4: abstract, introduction, examples, tables and conclusion against the results they rest on. A11, B5: every printed
number against its script's saved output, a sample recomputed with new code.

**Q4. Findings 164–198** (F1: 164–181, F2: 182–198): each one against both articles: contradicts, weakens, strengthens, or nothing.

**Q5. Novelty and citations** (N1: a2, N2: a3): each "new", "not found", "known" and each description of a cited work against `studies/novelty.md`, against
`studies/literature.md` (what was read, and how fully), and, where an open copy exists, the source; bibliographic data; published versions of drafts.

## What counts as an error
A sentence, formula, number, table entry or reference that is false, or says more than its support: a statement with a counterexample; a proof step that does not
follow; a condition used but not stated; a Lean statement narrower than the sentence that cites it; a summary stronger than its result; a number that its
script or a recomputation does not give at the printed precision; a novelty or citation claim beyond what was read. Not errors: style, length, a result one could add, a
limitation the article already states where the claim is made.

## Severity
- **S1** a numbered result is false as stated, or its proof fails and is not repaired in a few lines; or the headline advice does not follow.
- **S2** a claim or condition that would mislead a reader about what is shown (abstract, summaries, novelty, a missing condition, a wrong Lean link), or a wrong number that changes a conclusion.
- **S3** a repairable gap in a proof, a wrong number that changes no conclusion, an unclear statement with a false reading.
- **S4** typo, broken reference, stale citation, formatting.

## Procedure
1. Checkers get one item each, with a working copy of the article outside the repo and the evidence in the repo. They read and compute only. A1–A5 get the bare statements first.
2. Each reported problem goes to a fresh agent that tries to refute it, told only the claim and where the evidence is. Small ones may share an agent. Verdicts: **stands**, **refuted**, **undecided**; all stay in this note.
3. The chat that runs the audit compares each surviving problem with the article in the repo, and settles disagreements by its own check, marked as such.
4. A sealed description, fixed before checking, with sha256 `bcc3e581a6ecab10068c8fba8e49a1ee99bdcec07f6f93c5fe18a68b60af70a8`, is printed at the end of this note.
5. Edits to the articles: typos, broken references, stale citations only. Changes to claims, theorems and proofs are listed with exact wording for the owner.

At most 40 agents. No Lean builds, no `.lean` edits.

## Results
*(interim, 2026-12-26: 19 of 20 checkers have reported, A5 has not; no reported problem has been tried by a refuter yet)*

### Per item (checkers)

| Id | Verdict of the checker | Evidence | Not checked |
|---|---|---|---|
| A1 | Theorem 4.1 true, proof holds | derived blind; 8 families of covariance matrices, up to 250+ cohorts; exact quadrature for J = 2 | |
| A2 | Theorem 5.1 true, proof holds | derived blind; 141,393 points for (c); Table 1 recomputed | |
| A3 | Theorem 6.1 true; the printed proof has a gap for J ≤ 3 (P8) | derived blind; new code | |
| A4 | Theorem 6.2 true, proof holds; Tables 3 and 4 right | derived blind; new code | |
| A5 | *(running)* | | |
| A6 | estimated table, damping and Remark 4.2: three sentences reported (P1–P3) | new code; Lean read | |
| A7 | Theorems 3.1, 3.2, Remark 3.3, Proposition 3.4 hold | proof read step by step; new code | |
| A8 | Theorem 7.1, Corollary 7.2, Theorem 7.3 hold; Table 5 reproduced | proof read; new code | |
| A9 | all 35 declarations exist, no `sorry` or axiom in them | text search and reading | no build |
| A10 | summaries: scope of the advice reported (P5, P6 and others) | article read against its results | |
| A11 | numbers right except P9 and small ones | saved outputs; a sample recomputed | |
| B1 | Lemmas 2.1–2.3, Theorem 3.1, Corollary 3.2 hold; one sentence of Remark 3.3 reported | over 3,600 exact cases | |
| B2 | §5: all results hold | 400 + 200 random instances | |
| B3 | no Lean statement contradicts the article; hand steps missing from the concordance | statements read | no build |
| B4 | headline advice: a result against it is not reported in the article (P4) | the article's own saved output | |
| B5 | numbers right except rounding and wording | saved outputs; a sample recomputed | |
| F1, F2 | no Finding 164–198 contradicts a numbered result; some touch sentences | each Finding read against both articles | |
| N1 | a2: no false citation; the 0.84 threshold not found elsewhere in a short search | literature notes, short search | works not open to us |
| N2 | a3: earlier work not cited | open copies | works not open to us |

### Problems reported (short; wording and verdicts follow when the refuters are done)
P1 a2 Remark 4.2, the example as worded lacks the stated property. P2 a2 §4, "never above that of the average" for damped tables. P3 a2 open question 1,
gamma levels cannot reach the h quoted. P4 a3, the volume w·p rule under a year effect. P5 a2, always fitting has a large relative loss when differences are small.
P6 a2 introduction drops "many cohorts". P7 a2 §7.4 and "a shock cancels" lack a condition. P8 a2 Theorem 6.1, J ≤ 3. P9 a2, 23 % is a grid edge.
P10 a3, uncited earlier work. About 45 smaller ones.
