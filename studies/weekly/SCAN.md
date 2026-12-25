# Weekly paper scan

Instructions for the scheduled weekly run (created 2026-12-06 by the owner's request: the
owner reads a general weekly actuarial report and wants to know which new papers are *useful
for this project*). Edit this file to change what the run does; the schedule only says
"follow `studies/weekly/SCAN.md`". Digests live next to it as `YYYY-MM-DD.md`, newest last.

The run is docs-only: no `lake`, no `.lean` edits, no changes to `studies/literature.md`
(the chat that actually uses a paper moves its entry there). It runs in the Default
environment; the allowed hosts include `arxiv.org`, `api.openalex.org`,
`api.semanticscholar.org`. If a host is blocked, say which one in the digest and carry on.

## 1. Get ready
- The repo must be on `main`, current (`git pull --rebase origin main`). If the session has no
  checkout, attach and clone `mikaelandblom-coder/credible-lean` (push access), work on `main`.
- Read, by grep and line ranges only (never whole): `.claude/skills/handoff/SKILL.md` ("Direction"),
  `.claude/skills/literature/SKILL.md`, the open "Pending" and "Parked" items in `studies/PLAN.md`, the headings of
  `FINDINGS.md` and `notes/roadmap.md`, `notes/layout.md`.
- Window: from the date of the newest `studies/weekly/*.md` (its file name) to today
  (`date +%F`). No digest yet: the last 7 days. A missed week is therefore caught up, not lost.

## 2. Search (cast wide, triage hard)
Sources, all open access only (no publisher or library PDFs):
1. **OpenAlex** (`curl -G https://api.openalex.org/works`, a generic client name, no personal
   details). Two queries, both with `from_publication_date:<window start>`:
   - actuarial journals, everything, by ISSN, ~15 per week, triage all by title:
     `primary_location.source.issn:0515-0361|0167-6687|0346-1238|1092-0277|2190-9733|1940-6452|1748-4995|2227-9091|0022-4367`
     (ASTIN Bulletin, Insurance: Math. & Economics, Scand. Actuarial J., North American Actuarial J.,
     European Actuarial J., Variance, Annals of Actuarial Science, Risks, J. Risk & Insurance;
     tested 2026-12-06: 55-65 papers a month, over half in *Risks*).
   - topic, `title_and_abstract.search:` with the terms below (alone this is noisy: drop
     machine-learning, biology and social-science hits unless the method is a shrinkage or
     mixed-model one).
2. **alphaXiv** `discover_papers` (arXiv: stat.ME, stat.AP, q-fin.RM, math.ST) and
   **SciSpace** `search` (year filter is coarse: check every date yourself). The scheduled task
   stores no connectors, so these tools are usually absent: then use the OpenAlex topic query
   (keep hits whose `primary_location.landing_page_url` contains arxiv.org), and the Semantic Scholar API (`api.semanticscholar.org/graph/v1/paper/search`,
   `publicationDateOrYear=<start>:`), and say "no connectors" under "Blocked or thin".
3. **SSRN working papers** (added 2026-12-23), through OpenAlex; `ssrn.com` itself refuses automated
   fetches (403). Query: `filter=primary_location.source.id:S4210172589,from_publication_date:<60 days
   ago>,title_and_abstract.search:"credibility theory"|"credibility premium"|"credibility model"|"experience
   rating"|"small area estimation"|"insurance pricing"|"ratemaking"|"claims reserving"|"empirical Bayes"`.
   The 60 days are on purpose: new SSRN papers reach OpenAlex late (tested 2026-12-23: none from
   December, about 8 since September). Drop what earlier digests have. If `WebSearch` is available, also run one search with
   `allowed_domains: ["papers.ssrn.com"]`: it finds papers OpenAlex lacks. These are abstract only
   unless an open copy exists elsewhere (try arXiv by title). Published since? Cite that version
   (`literature` skill, "Drafts and published versions").
4. Papers cited by, or citing, a paper already in `studies/literature.md` are worth one look.

Topic terms (the repo's own subjects): credibility, Bühlmann–Straub, hierarchical / regression /
multivariate / evolutionary credibility, correlated or dependent cohorts, BLUP / EBLUP / small-area
estimation, empirical Bayes, shrinkage of means or covariance matrices (portfolio, Ledoit–Wolf style),
variance-component estimation (REML, MINQUE, Henderson), plug-in / estimated-parameter MSE,
experience rating, bonus-malus, frequency × severity, claim-size layers and large-loss capping,
tariff relativities, GLM with credibility, state-space and time-trend models for loss rates,
selection bias in choosing cohorts, small or unequal volumes. Out of scope unless the *method*
transfers: life/pension/finance, pure deep-learning, fraud detection, climate/cat modelling.

## 3. Triage
Drop what was already seen: grep each title, DOI and arXiv id in `studies/literature.md` and the
earlier digests. Read abstracts of the rest. For the (at most) five most promising, read more:
open-access full text via `bash scripts/fetch_paper.sh <url>` (saves under `.papers/`, gitignored)
and look at the model, the assumptions, the data and the claim. Say honestly per paper whether
you saw **abstract only** or **read**. Never write up a result you did not see.

Rate each kept paper (`handoff` skill, "Direction"):
- **Who uses it?** The pricing question it answers, in one line. None: label *exploration*.
- **Assumption**: typical data (unequal volumes, short histories, skewed claims) or a corner?
- **Touches**: the repo file, finding, S-number or open Pending item it bears on.
- **Verdict**: **ACT** (a concrete next chat is worth it), **COMPARE** (cite or contrast in the
  paper/handbook/literature notes), **WATCH** (interesting, not yet), **SKIP**.
"Nothing useful this week" is a fine and frequent outcome: do not pad. A paper that *contradicts*
or *pre-empts* one of our Findings or the paper's "New here" list is the most valuable catch: flag
it first.

## 3b. Lean and Mathlib (added 2026-12-12)
Read-only, no `lake`, no `.lean` edits (Default environment; `lean-lang.org` and
`raw.githubusercontent.com` and anonymous `git clone` of public repos work; `github.com` pages and
`gh api` for repos not attached to the session do not).
1. Pin: `lean-toolchain` and the Mathlib `rev` in `lakefile.toml` (`lean` skill, "Versions").
2. Newest toolchain: `curl -s https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain`.
3. Release notes of every Lean version after the pin up to the newest:
   `https://lean-lang.org/doc/reference/latest/releases/v<X.Y.Z>/` (HTML: strip tags, keep
   "Highlights" and "Breaking Changes"; a release candidate says so at the top).
4. Mathlib change log = `git log` of a light clone (GitHub's API and web pages are refused for
   repos not attached to the session; anonymous git reads of public repos work, ~5 s, 70 MB):
   `cd / && git clone -q --filter=blob:none --no-checkout --single-branch --branch master
   https://github.com/leanprover-community/mathlib4 /home/user/leanprover-community/mathlib4`
   (first run `find . -maxdepth 1 -name '*:*'` in the folder you clone from; see `add_repo`'s
   message). Then, in the clone: `git rev-list --count <pin>..master`, and
   `git log --format='%h %ad %s' --date=short <pin>..master -- <paths>` for the paths we lean on
   (`Mathlib/Analysis/Matrix`, `Mathlib/LinearAlgebra/Matrix`, `Mathlib/MeasureTheory`,
   `Mathlib/Probability`, and the files named in `notes/layout.md`). Also grep the whole range for
   `deprecated`, `rename`, `generalize`, and for the names our `Credibility/*.lean` files use
   (e.g. `MemLp`, `condExp`, `PosDef`, `PosSemidef`). `git show <sha>:<path>` reads a file at a
   revision. No checkout, no `lake`.
Report only what could make the formalization cleaner or break it: a lemma we proved ourselves
that Mathlib now has (grep our `.lean` files for the name), a breaking change that touches our
tactics (`simp`, `grind`, `positivity`, `omega`, docstring syntax), build-time gains. Never
propose a bump on its own; a bump invalidates the build cache (`lean` skill). "Nothing relevant"
is fine. A concrete item gets verdict **ACT** with a Lean-environment prompt.

## 4. Write the digest
`studies/weekly/<today>.md`, readable on a phone, under about 60 lines:
- Header: window, sources searched, counts (seen / read abstract / read in full).
- **Top picks** (at most 3): title, authors, year, link (open access), the idea in two plain
  sentences, then the rating lines above.
- **Also seen** (one line each, only WATCH and COMPARE).
- **Skipped**: the count and the two most common reasons, not a list.
- **Lean and Mathlib** (3-5 lines): pin vs newest toolchain, and the items from section 3b, or
  "nothing relevant".
- **Blocked or thin**: any host refused, any source that returned nothing.

## 5. Commit and report
- `git pull --rebase origin main`, commit only the digest ("Weekly paper scan <date>"), push to
  `main`, fast-forward only. If you are on a generated branch push `HEAD:main`. Never force-push.
- Final reply, short, for a phone: one line of counts; the top picks with verdicts; if one is
  **ACT**, a ready-to-paste next-chat prompt for the lead pick as its own block (self-contained:
  name files, findings and S-numbers, state what the next chat cannot get from the repo, and
  point at the digest). **Outside** that block: who uses it, how common the assumption is, does
  it generalize, and **Model:** Opus or Sonnet with a few words why. If nothing is ACT, no prompt.
