# Trial of lean-lsp-mcp: baseline and plan (2026-12-25)

Tool: <https://github.com/oOo0oOo/lean-lsp-mcp> (MIT, "beta" per its README). Set up 2026-12-25 (step 1 below), load checked the same day; the first trial chat never had the tools ("Trial run" below).

## Baseline: one Lean chat (roadmap 2q, Finding 191; transcript session_01XPXm16KyuuMErL7XdRw2mG)

Threshold set before counting: builds plus lemma searches at least 25 % of usage
(token cost per model call where recorded).

| Measure | Lean runs | Declaration searches | Whole chat |
|---|---|---|---|
| Tool calls | 14 (26 `lake` runs) | 6 | 59 |
| Time | at most 323 s | not separated | 1,489 s |
| Tool output, characters | about 21,000 (split by hand) | at most 62,000 | 373,000 |
| Usage of the issuing model calls | 52 % | 12 % | 35 calls |

- By the threshold as set: 64 % (61 to 66 % over other price weights), so a trial.
- Post hoc: that overstates what the tool can change, since those calls also write proofs and documents.
  Write-compile-fix calls: 33 % of usage, about 17 % being re-read history. Lean and search output
  with re-reading: about 4 %. Searches seen were greps of this repo, none of Mathlib.
- Weights (assumed usual ratios, not checked for the model): cache read 0.1, one-hour write 2,
  five-minute write 1.25, output 5. Output tokens are recorded only as a total and were spread by
  the length each call wrote.

## Trial (proposed)

1. Setup chat (lean): add it through `.mcp.json`, version pinned, remote search tools off
   (`LEAN_MCP_DISABLED_TOOLS=lean_leansearch,lean_loogle,lean_leanfinder,lean_hammer_premise`).
   Its README asks for `uv`, a finished `lake build` before the server starts, and `rg` for local search.
2. The next real Lean task, in a new chat, is the trial.
3. Proposed bar, set before the trial: keep it if write-compile-fix calls (builds and the tool's own
   calls together) take under 17 % of usage, half the baseline; otherwise remove it. One chat against
   one chat, on different tasks, shows only a large difference.

## Step 1 done (2026-12-25, a chat in lean; no `.lean` file changed)

- `.mcp.json` starts `scripts/lean_mcp.sh`, which runs `uvx` with `lean-lsp-mcp==0.33.0` and
  `--exclude-newer 2026-12-25` (holds its dependencies too). Four remote search tools off.
  Tool time limit 600 s (this cloud session sets `MCP_TOOL_TIMEOUT` to 60 s).
- Without `lake` or a built Mathlib the script exits at once, so a Default chat should only show a
  failed server, and no Mathlib is fetched (the Python client would run `cache get` otherwise).
- The script does not wait for `lake build`. The server starts `lake serve` at the first file
  tool call, so run `lake build` and let it finish before that call.
- Run here, by an MCP client of my own with the `.mcp.json` command (not by Claude Code): start
  and tool list 2.5 s with an empty `uv` cache; 18 tools, none of the four; first
  `lean_diagnostic_messages` 35 s, a second file 14 s, no errors reported; `lean_local_search`
  found a repo lemma. The two Default-like cases (no `lake`, no built Mathlib) exit 1 as intended.
- From the Claude Code docs (not tried): a cloud session loads a repo's `.mcp.json` without asking
  for approval, only when it has a single repository and is not a project thread; a server that
  fails to start leaves the session running without its tools.

## Check in Claude Code (2026-12-25, a fresh chat in lean; no `.lean` file changed; not the trial)

One chat, two file calls, after the session's background `lake build` had finished (no errors; it
built 78 `Credibility` modules on top of the snapshot).

- The server loaded from `.mcp.json`; its tools turned up in ToolSearch. It was already running
  while `lake build` still was.
- The four remote search tools did not turn up, neither by name nor in a keyword search.
- `lean_diagnostic_messages` on `Credibility/Core/BuhlmannStraub.lean`, the first call: 11.0 s by
  the transcript's timestamps, success, no diagnostics.
- A second call, on `Credibility/ForMathlib/Matrix/Hadamard.lean`: 6.6 s, two unused-`simp`-argument
  warnings at lines 29 and 30, the places the build log gives. So it does report diagnostics.
- Permission: the session was in auto mode, no stored rule allows these tools that the chat saw,
  and both calls ran with no refusal. The owner: the phone did not ask for permission.

## Check in Default (2026-12-25)

A fresh Default chat (started by another session, one repository):

- The chat started and worked as before (the SessionStart hook ran and printed "skipping Lean setup";
  shell, git and search calls worked). `lean-lsp` was reported only as failed (`CONNECTION_CLOSED`);
  ToolSearch found no `lean-lsp` tools.
- No Mathlib fetched: no `.lake/`, no `~/.elan`, no `~/.cache/mathlib`, no `lake` on the PATH. `uv`
  and `uvx` are installed there but `~/.cache/uv` did not exist, so the script stopped before `uvx`.

Still to check:
- Whether permission modes other than auto ask.
- A file call made before `lake build` has finished.
- Memory with several files open (not measured; 15 GB machine).

The script runs for anyone who opens the repo in Claude Code and approves the server. Lean code
passed to `lean_run_code` or `lean_multi_attempt` runs on the machine outside the Bash
permission rules.

## Trial run (2026-12-25, session_01XPXm15EL4Be8YQXjCnwFr5): the tools never loaded

Task: roadmap 2q, first item left (Finding 192). **No trial took place.**

- **lean-lsp tools used: none.** The session's clone started at `d182d93`, 13 commits behind `origin/main` and older than
  `.mcp.json`. After `git pull` the file and `scripts/lean_mcp.sh` were there, but two ToolSearch calls (one after the
  pull) found no Lean tool. Inferred, not tested: Claude Code reads `.mcp.json` only at the start.
- Why the clone was old was not found out. The earlier check chat had the tools, so it does not always happen.
- So nothing can be said here about slow, wrong or stale answers of the tools.
- Done instead with `lake env lean <file>` (about 8 to 20 s a run) and `lake build`; Mathlib and repo lemmas by grep.
- Failures on the way, none caused by the tools: the pull changed `Credibility.lean` during the background `lake build`,
  which then failed (a later full build passed); a wrong rename of a deprecated lemma broke one build.
- New Lean proofs were written (two files, no `sorry`). Still no comparison for the tools: this chat had none. It could
  serve as a second baseline without them; it also ran simulations and one reviewer agent.
- **For the next attempt:** first check that `.mcp.json` is in the clone and that ToolSearch finds `lean-lsp`; if not,
  stop and start another chat before spending the task.

## Trial run 2 (2026-12-25, session_01XPXm16TGTZzykLeMioUMUW): the tools were there and were used

Task: roadmap 2q, first item left by Finding 192 (a larger pull); outcome Finding 193. The tools turned up in ToolSearch at the start; the background `lake build` had finished before the first call, and nothing was pulled
while it ran. Times and sizes are from the transcript.

| Tool | Calls | Used for | Time per call |
|---|---|---|---|
| `lean_diagnostic_messages` | 9 | the write-compile-fix loop on three files, two of them new | 2 to 32 s (the first 32 s) |
| `lean_goal` | 1 | the state after a `norm_num` step; the proof had already gone through, so it changed nothing | 19 s, sent together with a diagnostics call on the same file |
| `lake build` (Bash) | 3 | one file after its import changed (26 s); two full builds, the last before the checks | full build 20 s in its own log; the last one is part of a 100 s call with the other checks |

- Loaded but never called: `lean_multi_attempt`, `lean_local_search`, `lean_verify`, `lean_hover_info`, `lean_file_outline`, `lean_run_code`. Lemmas were found by grep or known; axioms were checked by `scripts/CheckAxioms.lean`.
- **Failed:** no call failed or timed out (`timeout_s` was set to 55 each time, under the 60 s limit of the session).
- **Slow:** nothing beyond the times above.
- **Wrong or stale:** nothing seen. Files were edited on disk between calls, and each answer fitted the new text. After the import of `ShrinkPoisson` changed, that import was built with `lake` first; whether the tool alone would have coped was not tried.
  The files reported clean also passed the full `lake build`.
- **Output:** up to 6,800 characters a call, because an error prints the whole context; one failed `lake build` gave 4,900 after filtering, mostly replayed warnings of other files.
- **Lean errors met** (ours, not the tools'): a changed `MemLp` projection, one declaration over the heartbeat limit (split in two), three rewrites that did not match, a tactic that ran on too many goals, one `fun_prop` goal unfolded too far.
- **New Lean proofs were written:** yes, no `sorry`: `Price/ShrinkLarge.lean` and `Price/ShrinkUndecided.lean` (new), and two results added to `Distribution/ShrinkPoisson.lean`.
- For the comparison: this chat also ran seven short Python calculations, two literature searches and the ledger for a finding. No subagent was used. The usage share and the verdict are left to a separate chat.

## Verdict (2026-12-25, a Sonnet chat in Default): **remove**, by the bar set before the trial

The bar: keep if write-compile-fix calls (builds and the tool's own calls) take under **17 %** of usage. In trial run 2
they took **46 %** (35 to 53 % by which calls are counted, 30 to 56 % with the price weights varied too). The
baseline's figure was 33 %. No count and no weight tried comes near 17 %. The files are unchanged; the owner decides.

**Counting.** Same script logic and weights as the baseline, recovered from the chat that wrote it
(session_01XPXm18ZhDeXkYBNpHL5xii); it reproduces the baseline's 64, 52, 12 and 33.1 % exactly. Both transcripts are
complete: their cache reads and writes add up to the session records. As in the baseline, output tokens are known only
as a total and are spread by the length each call wrote. A "call" is one model call; all of it is counted, also the
proof text or other work sent along with a build.

**Which calls count is a judgement.** The baseline's 33 % was a hand-picked list of eight tool calls: the edit-and-compile
bursts, among them the first writing of the files, without the end-of-chat checks and two other builds. No rule was
written down, so here are five counts for the trial:

| Calls counted in trial run 2 | Model calls | Share | Over the other weights |
|---|---|---|---|
| Only those issuing a `lean-lsp` call | 8 | 35.5 % | 30 to 39 % |
| and the one build inside the fix loop | 9 | 39.4 % | 33 to 43 % |
| and the call that first wrote `ShrinkLarge.lean` | 10 | 46.4 % | 39 to 51 % |
| All builds and `lean-lsp` calls (the bar's words) | 11 | **45.9 %** | 41 to 49 % |
| All of these and the first write | 12 | 52.8 % | 47 to 56 % |

The same spread for the baseline: 33.1 % as counted, 39.6 % with its two other builds, 51.7 % with every `lake` run.
Lines two and three are closest to the baseline's hand pick; line four is the bar read literally.
Weights varied: no output, output twice, cache read 0.05 and 0.25.

**Line by line** (trial counts for searches and output sizes are upper bounds: whole outputs of mixed commands).

| Measure | Baseline (Finding 191) | Trial run 2 (Finding 193) |
|---|---|---|
| Tool calls, whole chat | 59 | 55 |
| Model calls | 35 (5 by a subagent) | 25 |
| Lean tool calls | 14 (26 `lake` runs) | 13 (10 `lean-lsp`; 3 Bash with 7 `lake` runs) |
| Time in Lean calls | at most 323 s | at most about 310 s (tool 159 s, Bash about 150 s) |
| Chat time | 1,489 s | 1,781 s (both include a wait for CI) |
| Lean output, characters | about 21,000 (split by hand) | at most 29,700 |
| Lemma searches (greps) | 6, none in Mathlib | 6, at least one in Mathlib (picked in this count) |
| Search output, characters | at most 62,000 | at most 44,000 |
| Tool output, whole chat | 373,000 | 226,000 |
| Usage: calls issuing Lean runs | 52 % | 46 % |
| Usage: calls issuing searches | 12 % | 32 % |
| Usage: either | 64 % | 62 % |
| Usage: write-compile-fix | 33 % | 39 to 46 % |
| of which history (cache read and write) | 17 % | 23 to 28 % |
| Lean and search output, with re-reading | about 4.5 % | about 5 % |

The search shares are mostly the cost of the proof text sent in the same calls, not of searching.

**What one chat against one chat shows.** The bar asked for half the share, and nothing like that happened. It does
not show that the tool costs more: the tasks differ, the trial chat was shorter (so each proof call weighs more), it
had no subagent, its Opus effort was medium (the baseline's is not recorded), and 17 % of its usage came after the
work (trial record, handoff, CI wait, next session), which only lowers the shares above. Nor does it show the tool is
useless. What was seen:
- The tool replaced `lake` in the loop without failures, but the loop kept its shape: edit, check, fix, about as many
  rounds as a build would take (inferred from the call list, not tested against the same task).
- A faster or shorter check saves little here: Lean output with its re-reading was about 2 % of the trial chat. The
  cost is the model calls themselves (history re-read and proof text written).
- `lean_multi_attempt` and `lean_local_search` were never called and `lean_goal` once, so the trial judges the tool as
  it was used, mostly for diagnostics. Whether trying tactics through it saves calls on a hard goal is untested.
- The bar's measure counts the writing of proofs together with checking them, so a tool that only speeds checking
  could hardly have halved it. This was thought of after seeing the result (*post hoc*) and does not change the verdict.

**If removed:** delete `.mcp.json` and `scripts/lean_mcp.sh`.

**Removed 2026-12-25** (owner): both files are deleted. To try again, restore them from commit `999d06c`.
