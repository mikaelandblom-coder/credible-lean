# Decisions

What the owner decided, why, and what is waiting for an answer. Kept by the `catch-up` skill (`.claude/skills/catch-up/SKILL.md`), newest
first. Only the owner's own answers count as decided. Standing rules go to `CLAUDE.md` or a skill, not here.

**Last catch-up:** 2026-12-25, at commit c173429.

## Open: waiting for the owner
Nothing.

## To do, no decision needed
- (2026-12-25) Check Findings 164–190 against articles 2 and 3 and note the result in `paper/journal/SERIES.md` ("Where recent results go"); no such record was found. Before article 3 is posted.
- (2026-12-25) Article 3 still cites the retired article 8 (`Andblom 2026c`, three lines); `SERIES.md` says where to point instead.

## Decided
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
