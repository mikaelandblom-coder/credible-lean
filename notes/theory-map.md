# Theory map: an interactive replacement for the dependency graph (prototype, 2026-12-26)

`scripts/blueprint_map.py` reads the blueprint chapters and writes `blueprint/web/map/` (`index.html` from
`blueprint/map/index.html`, plus `data.json`). No list is kept by hand: a new chapter, statement or `\uses` shows up
at the next build. Needs only Python; about half a second. Not built by CI yet (the owner decides).

- Tree (the first view; owner, 2026-12-26: like a game's skill tree, a cloud that shows its logic when you zoom in): every
  statement hangs on one main link, the deepest statement it uses, in its own chapter if possible; its other links appear
  when it is chosen. Within a chapter, further out means built on more. Size: how many statements rest on it.
- Three centres (owner, 2026-12-26: "is K the true central point?", then "multiple centres, like classes"): the data, the
  best rule `d*`, the estimates. Each is a few starting statements (`CENTRES` in the script, the only names given by hand);
  what rests on them is computed from `\uses`. Colours mix like light for statements resting on several. A chapter sits at
  the centre most of its statements rest on and leans towards the others; under a fifth on any centre: the loose group.
- Chapters: the same statements in reading order. Choosing one, in either view, colours everything it rests on and
  everything that rests on it.
- Prior work (button, and a section in each sheet): only what the repo records. Works named with a year in the statement, proof
  or Lean docstring; thesis equation numbers; `studies/novelty.md` rows tagged on a remark that `\uses` the statement.
  2026-12-26: 30, 69 and 108 statements; **1,164 of 1,371 have none**. The page says that this does not make them new.
  The extraction finds mentions, not verified attributions. `scripts/blueprint_map.py --check` prints the counts.
- Flowchart: the chosen statement with what it uses above and what uses it below, 1 to 6 steps. Large rows show the
  most used statements first. Dashed links are implied by a longer route shown.
- Sheet: statement, proof, links to the Lean source and the blueprint.

**Why these centres** (2026-12-26, 1,371 statements; exploration, the groups were chosen after looking at the links):
- `K` is not the centre: 147 statements (11 %) rest on `def:K`. The three general forms of the best rule together: 611 (45 %).
- Unguided search over the 60 most used statements: the best pair is `def:glsWeight` + `def:Model` (48 %), the best three add
  `def:Blup` (59 %). Two of the three are forms of the best rule, so the links alone support two centres, data and rule.
- With the groups as drawn: data 420, rule 671, estimates 308; together 73 %. The estimates are the weak one: they add 105
  to the 65 % of the other two (2,000 draws of seven random hubs among the 150 most used: mean 31, largest 125). A first,
  narrower group (three statements, without the variance of the estimators) reached 69 % together and was widened.
- 369 statements rest on none, among them nearly all of "choosing cohorts from the data" (95 %) and most of tapering and
  damping (82 %). The counts follow `\uses`; a missing link lowers them.

**Bar, set before use:** keep it if, four weeks after it goes on the site, the owner opens it rather than
`dep_graph_document.html`, and no commit has been needed only to keep it in step with the blueprint. Otherwise remove
the script, the page and this note. New TeX commands outside formulas give a warning, not a failure.

Found while building it: `thm:ShrinkBorder` labels two theorems in `24-price.tex` ("When shrinking pays, for a quadratic
loss" and "The border with a fitted pool"), so the dependency graph draws them as one. The second has no `\uses` and no
other statement uses it: with a label of its own, `blueprint_check.py --components` should report it as an island.
Open: a new label and a real edge.
