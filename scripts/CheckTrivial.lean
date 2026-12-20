import Lean

/-!
Scan for theorems that assume their own conclusion (studies/literature.md §10ce:
`theorem tsls_consistent (h : IVConsistencyAssumption ..) : Consistent .. := h.consistent`).
CLAUDE.md "Rules": theorem statements are the spec; a statement that takes its
conclusion as a hypothesis is a weakened statement in disguise.

    lake build
    lake env lean --run scripts/CheckTrivial.lean

Looks at every theorem of the `Credibility` library whose proof does not use
`sorry` directly. After introducing all binders (`forallTelescope`), it reports

* `HYP=CONCL`   a Prop hypothesis whose type is the conclusion (syntactically,
                or defeq at reducible transparency);
* `HYP.FIELD`   a hypothesis whose type is a structure (`And`, `Exists`-free
                structures, named assumption bundles) with a field whose type is
                the conclusion;
* `PROOF=HYP`   the proof term is a Prop hypothesis, or a chain of projections
                (`h.1`, `h.field`, `And.left h`, `id h`) of one;
* `PROOF=ARG.FIELD` the proof term is a projection of a *non-Prop* argument
                (`theorem foo (M : Model) : P M := M.field`). Expected false
                positives (exposing a structure field as a lemma), listed
                separately so they can be reviewed rather than hidden.

A hit in the first three classes must be reviewed by hand: either log it in
`FINDINGS.md` as a weakened statement, or add it to `exempt` below with a reason.
Exit code 1 if a hit of those classes is not exempt; `PROOF=ARG.FIELD` hits are
printed but never fail the run. Exempt names that no longer hit are reported
(stale entries), but do not fail.
-/

open Lean Meta

/-- Reviewed hits that are legitimate. `name` is the full declaration name; the
reason says why the statement is not weakened. -/
def exempt : List (Name × String) := []

structure Hit where
  name : Name
  cls : String
  detail : String
  file : String
  line : Nat

/-- Strip `id`, `mdata` wrappers. -/
partial def peel : Expr → Expr
  | .mdata _ e => peel e
  | e =>
    if e.isAppOfArity ``id 2 then peel e.appArg! else e

/-- If `e` is a hypothesis (free variable) or a chain of projections of one,
the free variable and the number of projections. -/
partial def projRoot? (env : Environment) (e : Expr) : Option (FVarId × Nat) :=
  match peel e with
  | .fvar f => some (f, 0)
  | .proj _ _ s => (projRoot? env s).map fun (f, d) => (f, d + 1)
  | e@(.app ..) =>
    match e.getAppFn with
    | .const c _ =>
      if env.isProjectionFn c then (projRoot? env e.appArg!).map fun (f, d) => (f, d + 1) else none
    | _ => none
  | _ => none

def scanTheorem (n : Name) (info : TheoremVal) (file : String) (line : Nat) :
    MetaM (Array Hit) := do
  let env ← getEnv
  let ref ← IO.mkRef (#[] : Array Hit)
  let mk (cls detail : String) : Hit := { name := n, cls, detail, file, line }
  -- statement-level checks
  forallTelescope info.type fun xs concl => do
    let concl ← instantiateMVars concl
    for x in xs do
      let h ← inferType x
      let h ← instantiateMVars h
      unless (← isProp h) do continue
      if h == concl then
        ref.modify (·.push (mk "HYP=CONCL" s!"hypothesis {← x.fvarId!.getUserName} is syntactically the conclusion"))
      else if ← withReducible (isDefEq h concl) then
        ref.modify (·.push (mk "HYP=CONCL" s!"hypothesis {← x.fvarId!.getUserName} is defeq (reducible) to the conclusion"))
      else
        -- a structure-typed hypothesis with a field equal to the conclusion
        let hw ← whnfR h
        if let .const sn _ := hw.getAppFn then
          if isStructure env sn then
            for f in getStructureFieldsFlattened env sn (includeSubobjectFields := false) do
              let some p ← (try some <$> mkProjection x f catch _ => pure none) | continue
              let ft ← instantiateMVars (← inferType p)
              if ft == concl || (← withReducible (isDefEq ft concl)) then
                ref.modify (·.push
                  (mk "HYP.FIELD" s!"hypothesis {← x.fvarId!.getUserName} : {sn} has field {f} = conclusion"))
  -- proof-term checks
  lambdaTelescope info.value fun xs body => do
    if let some (f, d) := projRoot? env body then
      if xs.any (·.fvarId! == f) then
        let ty ← inferType (.fvar f)
        let nm ← f.getUserName
        if ← isProp ty then
          let what := if d == 0 then "is the hypothesis" else s!"is {d} projection(s) of hypothesis"
          ref.modify (·.push (mk "PROOF=HYP" s!"proof {what} {nm}"))
        else if d > 0 then
          ref.modify (·.push (mk "PROOF=ARG.FIELD" s!"proof is {d} projection(s) of argument {nm}"))
  ref.get

def main (args : List String) : IO UInt32 := do
  -- optional module name (default `Credibility`); used to self-test on a scratch module
  let root : Name := (args.head?.map String.toName).getD `Credibility
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024)
  let mut hits : Array Hit := #[]
  let mut scanned := 0
  for (n, ci) in env.constants.toList do
    let .thmInfo v := ci | continue
    if n.isInternal || n.isInternalDetail then continue
    let last := n.getString!
    if env.isProjectionFn n then continue  -- auto-generated field accessor of a structure
    if last.startsWith "eq_" || last.startsWith "proof_" then continue
    let some i := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[i.toNat]!
    unless root.isPrefixOf modName do continue
    if v.value.getUsedConstants.contains ``sorryAx then continue
    scanned := scanned + 1
    let file := (modName.toString.replace "." "/") ++ ".lean"
    let line ← do
      let (r, _) ← (findDeclarationRanges? n : CoreM _).toIO
        { fileName := "", fileMap := default } { env }
      pure (r.map (·.range.pos.line) |>.getD 0)
    let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0 }
    let (hs, _) ← (scanTheorem n v file line : MetaM _).run'.toIO ctx { env }
    hits := hits ++ hs
  let sorted := hits.qsort fun a b => a.file < b.file || (a.file == b.file && (a.line < b.line || (a.line == b.line && a.name.toString < b.name.toString)))
  let info := sorted.filter (·.cls == "PROOF=ARG.FIELD")
  let real := sorted.filter (·.cls != "PROOF=ARG.FIELD")
  let mut bad := 0
  let mut exemptHit : List Name := []
  IO.println s!"{scanned} sorry-free theorems scanned"
  IO.println s!"\n== hits needing review ({real.size}) =="
  for h in real do
    match exempt.lookup h.name with
    | some why =>
      exemptHit := h.name :: exemptHit
      IO.println s!"EXEMPT {h.file}:{h.line}: {h.name} [{h.cls}] {h.detail} -- {why}"
    | none =>
      bad := bad + 1
      IO.println s!"HIT    {h.file}:{h.line}: {h.name} [{h.cls}] {h.detail}"
  IO.println s!"\n== projections of non-Prop arguments (expected, not failing) ({info.size}) =="
  for h in info do
    IO.println s!"info   {h.file}:{h.line}: {h.name} {h.detail}"
  for (n, _) in exempt do
    unless exemptHit.contains n do IO.eprintln s!"stale exempt entry: {n}"
  IO.println s!"\n{bad} unreviewed hit(s)"
  return if bad == 0 then 0 else 1
