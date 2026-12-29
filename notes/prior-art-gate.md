# Prior art before proofs: the gate, its record, and the check of old claims

Owner, 2026-12-28 ("Yes to all"). Why: claims were lost in two ways. A paper was logged but not read before the proof (Findings 139, 142, 120), or it was not found, because the search used one field's words
(129, 138, N71). Evidence: `studies/literature.md` §10eh, "The test".

## The gate
For a statement we would call new, or spend a proof on because it seems new. Not for thesis results, corollaries and lemmas of what we have, refactors, or a known result we formalize and credit.
1. **Say it without our words**, in one or two sentences, before searching.
2. **Search in at least three fields' vocabulary.** Actuarial (credibility, experience rating); mixed models and small areas (BLUP, EBLUP, benchmarking); and at least one more that fits: meta-analysis, field trials and breeding,
   econometrics and finance (portfolio weights, forecast combination), multilevel models, decision theory (Stein, ridge), survey sampling, time series and filtering. Search our own log first (`scripts/lit_refs.py --find`).
3. **Read the closest paper in full**; name what it has and what it lacks. No open copy: ask the owner for the PDF.
   **3b. Write the shortest derivation from it** (owner, 2026-12-29). Before "not found": start from the closest paper's theorem **or its proof** and write the shortest route to our claim. A few lines: the status is "short step", whether or not a paper states it.
   Otherwise say which step is not a few lines; only that step is ours. Asking only "does a paper state it?" let N5, N6 and N24 through (`studies/literature.md` §10fb). Measure: of the next ten "not found" that had this step, at most one falls in a second review.
4. **Log it**: an entry in `studies/literature.md` and a row in the record below, before the proof starts.

Until all steps are done the work is *exploration*: no Lean, no "not found" in `FINDINGS.md`, no novelty claim. By hand and numerically it may go on. If the closest paper cannot be had, the owner decides whether to go on; the row then says "closest unread".

## Record of the gate
Measure, set before the first use: of the first ten claims that pass, **at most one** may later turn out to be known or a short step. At two, change the gate. "Later" means after the row is written; what the gate itself finds is the gate working.

| # | Date | Claim (Finding, N-row) | Fields searched | Closest, read in full | Outcome since |
|---|---|---|---|---|---|
| – | 2026-12-28 | Skewed claims, many independent cohorts: summed by volume, always fitting against testing first as for normal data (Finding 207, N84) | small areas, meta-analysis, preliminary tests and shrinkage, empirical Bayes, credibility | Withers & Nadarajah (2011, J. Stat. Comput. Simul.); also their sister paper, Chen, Lahiri & Rao (2025), Datta, Hall & Mandal (2011) | Passed 2026-12-28. Second review 2026-12-29: one reviewer calls the limit a short step; kept as not found, weakly (§10fb). **Later the same day split:** the limit is a short step from Stigler (1990), a paper this gate had listed and not read; the uniform statement stands (§10fc). **Counts as the one allowed miss** |
| – | 2026-12-29 | The same with noise variances estimated from the same claims (Finding 208) | small areas and mixed models, meta-analysis, analysis of variance, econometrics and empirical Bayes, credibility (§10fe) | none new; closest are our own Theorem 5.2 and Wang & Fuller (2003), read before | **Short step** by step 3b, not claimed as new |

No row: the twelve candidates for a next main goal (2026-12-28/29; steps 1 and 2 for all, a full reading for three; `notes/next-goal.md`, `studies/literature.md` §10fa). None is claimed as new. One (a bigger claim that lowers a rate) was worked out by hand as exploration with its closest paper unread, Grimmett & Ridenhour (1996), and dropped because it does not matter in practice (S265).

## Check of the old claims
Protocol, written 2026-12-28 before any of these ten was looked at for this purpose. For each: gate steps 1 to 3 on the claim as its N-row states it. A claim has **fallen** if its status must change to `known` or `short step`,
or if a part the article calls its own turns out to be in print. "Closest paper not to be had" is its own answer, neither fallen nor standing.
**Stop rule:** review after ten. At most one fallen: stop, and check the rest only when we build on them. Two or more: ask the owner about the next ten.

Chosen by rule, not by suspicion: all claims still "not found" that articles 1 to 3 make, except N5, checked today; then four we would build on next (Claude's choice).
Not part of the count: N5 (stands in part) and N10 (fell to a short step), both 2026-12-28, §10ei; they came from the test that led here.

| Claim | Where | Result |
|---|---|---|
| N1 | article 1 | **Fell: short step** from Boor (1992), §10ej |
| N3 | article 1 | **Fell: short step** from the BLUP formula, §10el |
| N6 | article 1 | **Fell 2026-12-29: short step** from Poon and Lu (2015), §10fb (was "unclear, for Opus", §10em) |
| N24 | article 2 | **Fell 2026-12-29 in the second review: short step** in the limit (Kackar and Harville, Hjort), §10fb; the uniform theorem is N86, not found. *First verdict:* **Stands (not found):** Candel (2004) read in full, its yardstick is the own mean, §10en; 0.8399 stays Hjort's |
| N72 | article 3 | **Fell: short step** (double shrinkage and deregression, Garrick et al. 2009), §10eo |
| N74 | article 3 | **Split 2026-12-29 in the second review:** whole rate not found, weak; worst case and low guess a short step from Cochran (1954), now N87, §10fb. *First verdict:* **Stands (not found):** Dickens (1990) read in full, does not imply it, §10ep |
| N4 | to build on | **Fell: short step** from Stein (1999) on contrasts, §10eq |
| N20 | to build on | **Stands (not found):** Kan and Zhou (2007) read in full, DeMiguel et al. (2009) in part; neither implies it, §10er |
| N66 | to build on | **Stands (not found):** Strand (1974) read in full, fixed coefficients only, §10es |
| N78 | to build on | **Stands in part:** (a) a short step, (c) not found, nearest works in abstract only, §10et |

**Outcome (2026-12-28, all ten done):** four fell (N1, N3, N72, N4), all to a short step; none was found word for word in print. Four waited for a PDF (N24, N74, N20, N66), one was unclear (N6), one stands in part (N78). None stood outright.
**Stop rule:** two or more fell, so ask the owner about the next ten.
**Update, the same day (the owner attached five PDFs):** Dickens (1990), Strand (1974), Candel (2004) and Schmidt (1977) were read in full and DeMiguel, Garlappi and Uppal (2009) in part. None of them implies a claim, so no further claim fell. N24, N74 and N66 now stand as "not found"; N6 stays unclear, for an Opus chat; N20 still waited for one PDF, Kan and Zhou (2007).
**Last PDF, the same day:** Kan and Zhou read in full; N20 stands as "not found". **Score:** four fell (N1, N3, N72, N4); four stand as not found (N24, N74, N20, N66); N78 stands in part; N6 is unclear. No paper is waited for. The four "fell" verdicts are one chat's own judgment; no second review has tried to break them.

## Check of the old claims, second ten
The owner asked for it on 2026-12-28. Same protocol, same meaning of "fallen", and the same stop rule, counted for these ten alone. Chosen by rule before any was looked at for this purpose (only the one-line rows were seen): every claim still "not found"
that a `novelty:` tag puts in the paper or an article (handbook included) and that the first round did not take up. That is exactly ten; take them in this order, the article's first.

| Claim | Where | Result |
|---|---|---|
| N84 | article 2 | Stood in this check (§10eu); **split 2026-12-29:** the limit a short step from Stigler (1990), the uniform statement not found, §10fc |
| N2 | paper | **Fell: short step** (model in print in meta-analysis; estimators one line from Poon's pair estimators), §10ev |
| N7 | paper | **Stands in part:** pooling = k-means is a short step; the blend not found, W. D. Fisher (1953) read in full, §10ew |
| N9 | paper | **Fell in part: short step** (38: the term is in Sugasawa and Kubokawa 2017, eq. (3.7), as a special case); 39 and 40 not found, now N85, §10ex |
| N11 | paper | **Fell: short step** (the closed form under normal noise is Ito and Kubokawa 2021, Theorem 2; §10ey) |
| N12 | paper | **Unclear, for Opus** (conjugacy); Frees (2003) read in full, does not imply it. Bound of Finding 73 not found, §10ez |
| N13 | paper | |
| N14 | paper | |
| N15 | paper | |
| N83 | paper | **Fell: short step** from Copas (1983), §10fc |

**Where the second ten stands (2026-12-29):** seven checked (N84, N2, N7, N9, N11, N12, N83), three not yet (N13, N14, N15). *(N83 fell and N84 was split later the same day, §10fc.)* N2, N11 and one of N9's three findings fell; N84 stands; N7 stands for the blend (its pooling half is a short step);
N12 is unclear, for an Opus chat. W. D. Fisher (1953) and Frees (2003), from the owner, were read in full; no paper is waited for. The verdicts are each one chat's own judgment, with no second review.

## Second review of the claims in articles 1 to 3 (2026-12-29)
Asked for in the task of 2026-12-29: settle N6 and try to overturn eleven verdicts, in both directions. Four `sceptic` agents, given the claim and the places of the evidence only; derivations and reading in `studies/literature.md` §10fb.

**Result.** The six "short step" verdicts (N1, N3, N23, N27, N71, N72) all stand; three rows had lost a condition (N3, N23, N71). Of the four "not found", N5 and N24 fell, N74 was split, and N84 stays, weakly. N6 fell. Nothing moved the other way.
**Later the same day, the three closest papers read in full (PDFs from the owner):** N6 and N71 are **known** (Andronov 2022; Piepho et al. 2012); Cunen, Walløe and Hjort (2020) does not touch N24 or N86. So one of the six "short step" verdicts did move after all, on a paper that had been seen in abstract only.
**The first ten, counted again:** six fell (N1, N3, N6, N24, N72, N4); N74 and N78 stand in part; N20 and N66 stand and have had no second review. N5, outside the count, fell too.

**Why the first round missed them, and one fix (adopted by the owner the same day: step 3b above).** N5, N6 and N24 were checked by asking whether a paper *states* the claim; none does. The question that broke them was the other one: starting from the closest paper's theorem **or its proof**, how many lines is it? For N5 and N24 the papers needed had been read in full before the verdict. Proposed step 3b of the gate: before "not found", write the shortest derivation from the closest paper and count its lines. Measure: of the next ten "not found" that had step 3b, at most one falls in a second review.
