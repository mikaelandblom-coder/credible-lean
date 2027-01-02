# What has been checked in the book, and by whom

Kept outside the book since 2027-01-02 (owner: the long status message does not belong in a chapter). Chapters 2 to 5 still carry theirs
(`book/chapters/status02.tex` to `status05.tex`); each moves here when its chapter is rewritten. The preface says in the book that no human has read it in full.
Which result Lean covers: `notes/book-results.md`.

## Introduction (new 2027-01-02)
Read once by a fresh AI reader playing a newcomer and once by a `sceptic`, both with the built pages only. Their points were applied; nobody has read the corrections.
Not checked by either: what it says about chapters 2 to 5. The three historical sentences follow chapter 1's credit section.

## Chapter 1
- **Order and prose rewritten 2026-12-31 to 2027-01-02.** All statements and proofs are word for word the old ones (compared by script); corollary 1.5 and proposition 1.6 changed places.
  The `sceptic` recomputed the numbers of the example and its tables, found none wrong, and found seven defects of wording in the new prose (units, lost conditions); all fixed. Nobody has read the corrections.
- *Before that (the old status message):* proofs by four separate AI reviewers in turn, the last found no missing step or condition in the numbered results; numbers recomputed by a separate AI reader with only the chapter and the data, and the final version by the last reviewer.
  Figures and an outside AI review of Part I (2026-12-30) led to small changes; a further AI reader with only the built PDF recomputed nearly all printed numbers, no mismatch, no broken proof.
- No human has read the chapter in full.

## Chapter 6 (new 2027-01-02)
- **Newcomer** (fresh AI reader, built PDF only): found two false sentences and about 25 places that were hard to follow. The false ones and most of the others are fixed.
- **Numbers** (separate AI reader, built PDF only): about 440 recomputed from its own covariance matrices, none wrong. Two sentences about the numbers claimed too much; fixed. The costs with the region shock can be checked only in part, because the shocks are not printed.
- **Proofs and prose** (`sceptic`, built PDF only): every proof read line by line and the results tested in random cases, no gap and no false statement. Two false sentences (the same two), one misleading rule in "How to do it", an open question with an easy answer, and several dropped conditions; all fixed.
- **Not checked by anybody but the writer:** the corrections, Example `ex:unlinked` added with them (its formula and numbers are asserted in `book/numbers/ch06.py`), and what the last section says about the literature (taken from `studies/literature.md`; three references' volume and pages looked up on the web).
- No human has read it.
