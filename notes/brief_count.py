#!/usr/bin/env python3
"""Count what a Lean chat read before it first wrote Lean (measure of notes/brief-trial.md).

    python3 -I notes/brief_count.py DIR

DIR holds every saved page of `list_events` (kinds user, assistant; limit 100) for one session,
paged back with `before_id` until a page has no `has_more`.
"""
import glob
import json
import re
import sys

events, complete = [], False
for f in glob.glob(sys.argv[1] + "/*.txt"):
    s = open(f).read()
    page = json.loads(s[s.index('{"ccr"'):s.rindex("}") + 1])["ccr"]
    events += page["data"]
    complete |= not page.get("has_more")

calls, sizes = [], {}
for e in sorted(events, key=lambda e: e["created_at"]):
    o = e.get("user") or e.get("assistant")
    m = o.get("internal_anthropic_catchall", o).get("message", o.get("message"))
    content = m.get("content") if m else None
    for b in content if isinstance(content, list) else []:
        if b["type"] == "tool_use":
            calls.append((b["id"], b["name"], b["input"]))
        elif b["type"] == "tool_result":
            t = b.get("content")
            sizes[b["tool_use_id"]] = len(t) if isinstance(t, str) else sum(len(x.get("text", "")) for x in t or [])


def writes_lean(name, i):
    if name in ("Write", "Edit"):
        return i.get("file_path", "").endswith(".lean")
    c = i.get("command", "")
    return name == "Bash" and ".lean" in c and bool(
        re.search(r">\s*\S+\.lean\b|write_text|open\([^)]*['\"]w", c) or "python3" in c and ".write(" in c)


total = search = briefs = 0
for n, (uid, name, i) in enumerate(calls):
    if writes_lean(name, i):
        break
    total += sizes.get(uid, 0)
    briefs += "brief.py" in i.get("command", "")
    if name.startswith("mcp__") and "claude-code-remote" not in name or name.startswith("Web"):
        search += sizes.get(uid, 0)
else:
    n = None
print(f"complete transcript: {complete}; first Lean write: tool call {n}; brief.py runs before it: {briefs}")
print(f"measure {total}; of it literature and web search {search}; rest {total - search}")
if n is not None:
    print("first write:", calls[n][1], str(calls[n][2])[:200])
