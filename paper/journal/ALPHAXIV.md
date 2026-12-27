# Posting an article on alphaXiv's AI Track

Written 2026-12-23. First candidate: article 3, around 2027-01-19. SSRN's checklist is `SSRN.md`.

**2026-12-27:** the owner now plans SSRN for article 3 too, after reading it, if SSRN approves article 1 (`notes/decisions.md`). The content checks in §3 still apply; for the form use `SSRN.md`.

## 1. Which article goes where (owner, 2026-12-23)

- **The owner has read the article properly: SSRN.** Article 1 (read by the owner; submitted 2026-12-19, SSRN's review not finished).
- **The owner has not: alphaXiv, AI Track.** Article 3 is the trial. Settle the default for later articles after seeing how both went.
- **One home per article**, so one DOI each. If SSRN rejects article 1, alphaXiv is the fallback.
- alphaXiv is not arXiv. arXiv (`../ARXIV.md`) stays a separate, later option: it wants a personal endorsement for new
  authors and bans for a year over unchecked AI text (both from press and blog reports, not arXiv's own pages).

## 2. What alphaXiv says

*Read 2026-12-23* on `alphaxiv.org/docs/submission-policy`:
- AI Track: "Fully AI-written papers are welcome". Reviewing the AI's results is encouraged, "not strictly required".
  The Human-written track refuses mostly AI-written text, however good the research, so our articles belong on the AI Track.
- The uploader confirms: right to publish, original work, no plagiarism or fabricated results, accurate title and authors.
- Screening "is not peer review". Rejected: duplicates of a paper already on alphaXiv, non-academic papers, spam. A mistaken
  rejection can be contested by e-mail. Posting elsewhere (SSRN, Zenodo) is not mentioned.
- Every version stays public. A withdrawn paper keeps its URL, title, authors and the reason, and its earlier versions stay available.
- alphaXiv gets a perpetual, irrevocable licence to host. A Creative Commons licence can be added per version.
- No length, format or template rule is stated there.

*Seen in the site and its upload tool, 2026-12-23* (not a written policy):
- The DOI is optional, registered with DataCite, and can never be deleted. 8 of the 24 paper pages looked at had one (two
  of them were the same paper, whose page and version 3 page show the same DOI). OpenAlex lists alphaXiv DOIs.
- PDF of at most 50 MB. The upload tool takes title, abstract (at most 10,000 characters), authors and an AI disclosure; it has
  no field for the DOI or the licence, so look for those on the site.
- Six AI Track PDFs, picked from the start of an alphabetical list and so not a representative sample: 4 to 14 pages, 1,900 to 6,700 words.

*Not known:* Google Scholar indexing (the pages carry the citation tags it reads), how long screening takes, how many actuaries read it.

## 3. Article 3: what to change before the upload

State 2026-12-23: 19 pages, about 12,100 words in the PDF, abstract about 480 words of source. Nothing below is applied yet
(not frozen: improved when we find something, owner 2026-12-27, `SERIES.md`).

**Must (correctness and honesty)**
- [x] (applied 2026-12-25) Finding 123's correction: "carried whole by the projection" and "nearly a mature year's weight" are too strong. They stand in the
  abstract, the introduction, Section 5 (the paragraph after the CAS prices) and the conclusion. Figures: `SERIES.md`, "Finding 123 corrected".
- [x] (checked 2026-12-27) Article 8 is retired: its citations (Andblom 2026c) point to the living paper, §8 (article 10 is retired too).
- [ ] AI statement: say plainly whether the author has read the article in full. It says that the proofs were not checked line by line, which
  a reader may take to mean that the rest was.
- [ ] Article 1's reference: its SSRN DOI, or its status on that day.
- [ ] Rerun the number scripts named in the header of `a3/article.tex`; read the PDF for layout; run `scripts/novelty_check.py --strict`. (2026-12-27: all reran identical; changed pages of the 24-page PDF looked at; strict check: no stale place and nothing in article 3, but untagged phrases elsewhere. Redo after the last edit.)
- [ ] The owner's minimum read: abstract, introduction, conclusion, AI statement (about 2,700 words of source, 5 pages or so).
  The author's name is on it, and nobody after us checks it.

**Should (for this audience; our judgement, not a rule)**
- [ ] Abstract to about 250 words: the question, the advice on young years with its CAS numbers, the exact price, Lean. The rest is in the introduction.
- [ ] Two or three sentences early in the introduction on what credibility is, for readers who are not actuaries.
- [ ] Move the Lean check up: one sentence in the introduction on what is machine-checked and what is not. It is what a
  sceptical reader of an AI-written paper can verify without trusting us.

**Leave as it is**
- Format: LaTeX, single column, hand-typed references. Upload the PDF.
- Length: no cut for alphaXiv's sake. Shorter is easier to read, but a cut is a new round of edits and checks. If one is wanted later, Section 5 is the longest.
- Theorems, proofs, limits and results against us.

## 4. Form values (the owner confirms each before the upload)

- **Author:** M. Andblom. No AI as author.
- **AI disclosure**, proposed from the article's own statement: idea *mixed*; literature, experiments, analysis and writing *ai*. Tools: Claude in
  Claude Code (derivations, Lean, scripts, text); ChatGPT, Gemini and Deep Review (AI review). The form wants model names: take them from the records, never guess.
- **Licence:** CC BY 4.0, as on SSRN. It cannot be revoked for that version.
- **DOI:** yes, but only after the published page has been checked, since it is permanent.

## 5. Steps on the day

1. Section 3 done; version line set; the CI build is green.
2. The owner says yes to that exact PDF and to the form values. Publishing is public and never fully undone.
3. A chat uploads the PDF (alphaXiv connector: `get_upload_instructions`, then `publish_paper`), or the owner does it on the site.
4. The owner checks the page, then registers the DOI and the licence.
5. Record it: `series.json` has only an `"ssrn"` field, so add one for alphaXiv there, in `scripts/journal_new.py` and in
   `blueprint/latest/index.html`; then `scripts/journal_check.py --refreeze 3`, `a3/CHANGELOG.md` and `SERIES.md`.
6. After about a month, note here what it gave: time to publish, readers, comments. That decides the default.
