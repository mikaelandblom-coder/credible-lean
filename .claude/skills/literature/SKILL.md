---
name: literature
description: Load before searching for, fetching, reading or citing a paper, writing in studies/literature.md or studies/novelty.md, claiming that something is new, or using the weekly scan digest.
---

# Literature

Moved from `CLAUDE.md` 2026-12-25, wording unchanged; `CLAUDE.md` still applies in full.

## Literature and upstream
- Look up before asking (owner, 2026-12-20): before asking the owner for a reference, or
  saying the repo has nothing on a topic, run `python3 scripts/lit_refs.py --find <words>`
  (authors, title words or topic; all words must match). It searches `literature.md`, the
  weekly digests (candidates not yet used) and `FINDINGS.md`. The owner remembers papers by
  topic or title, not number.
- Prior art before proofs (owner, 2026-12-28): a claim meant as new passes the gate in `notes/prior-art-gate.md` first: said without
  our words, searched in at least three fields' vocabulary, the closest paper read in full, the shortest derivation from its theorem or proof written down (step 3b; a few lines means "short step"), a row in the record. An abstract is
  never enough for "not found"; name the closest unread paper to the owner and ask for the PDF. From an abstract,
  report only what it states, in its own terms: don't gloss its symbols or words (2026-12-30: a D-ratio was logged as a
  reported share and went into five places).
- Writing an entry in `studies/literature.md`: cite as `**Authors (year)**, *Title*, venue/arXiv id`
  (the index takes the title from the italics right after the year), add a "For us:" line
  (used, compare, or not used, and why; for the whole repo, not only the task that led to the paper: book, articles, paper,
  handbook, app, Findings, open questions; owner, 2026-12-22), and put the new section in the topic map at the top;
  then `lit_refs.py --index`. `--check` (CI) fails on a repeated section number or an
  unmapped section.
- Worth formalizing? (owner, 2026-12-29): for a paper read in full, ask whether something in it is worth having in Lean to support
  later work, and end the "For us:" part (before "Credits:") with one line, `Lean:` and one of: `have it (declaration)`, after a
  grep of `Credibility/`; `roadmap (step)`, when it is missing and you can name a later statement, study or document that would
  use it; `no (why, in a few words)`. "Might be useful" with no named use is a no. A roadmap item gives the goal, the credit, what
  Lean already has and what would need it; the proof waits until then. A known result may be formalized with credit, without
  the prior-art gate, as long as nothing is called new. Papers read before this date: only when reread.
- Credits (owner, 2026-12-27): every paper entry, a bullet that starts `**Authors (year)**`, ends with which of our results it bears
  on: `Credits: Finding 133 (short step), Finding 141 (closest).` or `Credits: none.` Kinds: `known` (the result is in the paper),
  `short step` (a few lines from it), `closest` (nearest work, not the result); `other (words)` for a result that is not a Finding.
  Look through **all** Findings, not only the one the paper was read for: `lit_refs.py --find <topic>`, the index of `FINDINGS.md`,
  the page `/prior-work/`. Judge only from what was read. In the same commit, put the paper in that Finding's credit line or its
  row in `studies/novelty.md`; `scripts/credit_check.py` lists the ones still to carry over (a queue) and fails (CI) when a new
  entry has no Credits. Older entries and Findings without one are in `studies/credit-backlog.json`, which may only shrink:
  add the line, then `credit_check.py --prune`. Rereading an old paper is the moment to add its Credits.
- Stale novelty (owner, 2026-12-23): every claim that something is new, or was not found in print, has a row in
  `studies/novelty.md` and a dated tag beside each place that makes it (paper, handbook, blueprint, `FINDINGS.md`, notes,
  articles). When prior art turns up, change the row in the same commit as the `literature.md` entry;
  `scripts/novelty_check.py` (SessionStart and CI) then lists every place left to correct. Set a tag's date only after its
  text is corrected. Run it with `--strict <article.tex>` before posting an article.
- Drafts and published versions (owner, 2026-12-23; SSRN, arXiv, any preprint): cite the published
  version when there is one. If only the draft was read, the `literature.md` entry says so, and a specific claim
  (theorem number, result) is checked against the published version before a document relies on it. With no published
  version, cite the draft as "working paper" with its date and SSRN/arXiv number. Before an
  article is posted, recheck whether its cited drafts have been published.
- SSRN: search with `WebSearch` (`allowed_domains: ["papers.ssrn.com"]`) or OpenAlex (source
  `S4210172589`); the site refuses automated fetches, so read an open copy elsewhere or ask the owner to attach the PDF.
- Weekly scan (owner, 2026-12-06): a scheduled task follows `studies/weekly/SCAN.md`
  and commits a digest `studies/weekly/<date>.md` to `main`. A paper you use moves from the
  digest into `studies/literature.md`; tune the scan by editing `SCAN.md`.
- Literature work belongs in **Default** (owner, 2026-12-09): its network allowlist
  holds the paper hosts; don't duplicate them in **lean**. A Lean chat that needs a
  paper says so and leaves the reading to a Default chat.
- ResearchGate (owner, 2026-12-09; `www.researchgate.net` is on the Default allowlist): only
  full texts the author uploaded themselves (no "request full-text" pages, no publisher
  PDFs re-hosted), fetched by URL; the site may refuse automated fetches, then the owner
  downloads the PDF and attaches it to the chat.
- Fetch open-access copies only (preprints, theses, repositories; never
  library or publisher PDFs; exceptions: free ASTIN Bulletin articles on
  `cambridge.org`, article page → `citation_pdf_url`, owner 2026-12-09; articles that Project Euclid,
  `projecteuclid.org`, serves free without a login, owner 2026-12-26): `bash scripts/fetch_paper.sh <url> [name]`
  (saves to `.papers/`, gitignored, with a `.txt`). If its host is blocked,
  propose adding it to the environment.
- **Never save a PDF** (owner, 2026-12-30): not in the repo, and no copy kept anywhere else. Delete what `fetch_paper.sh`
  put in `.papers/` once it is read, or pipe a download straight into `pdftotext - -`; read an attached PDF where it lies.
- Never commit other people's papers (PDFs, full text, long extracts) to the repo,
  from anyone (owner, 2026-12-12): only references and our own notes. `.papers/` is gitignored.
- Connectors: for the literature rule, search with SciSpace (`search`, `fetch`:
  credibility and actuarial journals, older papers) and alphaXiv
  (`discover_papers`, `get_paper_content`: arXiv only, recent shrinkage and
  small-area work). Open access only (check `open_access_url`). Log what each
  found in `studies/literature.md`; §10ao shows how they behave.
- No upstream contributions or posts: don't draft Zulip posts, GitHub
  comments or Mathlib PRs (Mathlib bans LLM-written contributions, and the
  owner's account was suspended over one). Reading public Mathlib to reuse its
  progress is fine. General lemmas stay in this repo, named and stated as if
  they were in Mathlib.
