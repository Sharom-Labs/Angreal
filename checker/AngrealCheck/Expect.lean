import AngrealCheck.Check

/-! Expected statements: the caller names theorems the file must add, each
with the type it must have, as Lean source.

The expected type is elaborated in the base environment (the imports of the
request's header, nothing the file declares), so the file cannot change what
the expected type means: not by declaring constants, notation, instances or
options. Then the kernel decides whether the file's theorem proves it, by
checking a theorem whose type is the expected type and whose value is the
file's theorem, on the kernel environment the file's constants were replayed
onto. That succeeds exactly when the two types are definitionally equal by
the kernel's own conversion check, which is what Lean itself accepts when a
proof of one is used as a proof of the other. -/

open Lean Elab Meta

namespace AngrealCheck

/-- A theorem the file must add: its name as written, and its type as Lean
source. -/
structure Expected where
  name : Name
  type : String

/-- The `expect` field of a request, if present. -/
def expectedOf (req : Json) : Except String (Array Expected) := do
  let some entries := (req.getObjVal? "expect").toOption | return #[]
  let .ok entries := entries.getArr? | throw "`expect` must be an array"
  entries.mapM fun e => do
    let .ok name := e.getObjValAs? String "name" | throw "each `expect` entry needs a `name`"
    let .ok type := e.getObjValAs? String "type" | throw "each `expect` entry needs a `type`"
    if name.isEmpty then throw "an `expect` name is empty"
    return { name := name.toName, type }

/-- Elaborates `src` as a type in the base environment, universe metavariables
turned into parameters. -/
def elabExpectedType (base : Base) (src : String) : IO (Except String (Expr × List Name)) := do
  let stx ← match Parser.runParserCategory base.env `term src "<expected type>" with
    | .ok stx => pure stx
    | .error e => return .error s!"does not parse: {e}"
  let elaborate : TermElabM (Expr × List Name) := Term.withoutErrToSorry do
    let e ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← Term.levelMVarToParam (← instantiateMVars e))
    if e.hasMVar then throwError "has unassigned metavariables: {e}"
    if e.hasSorry then throwError "contains sorry"
    return (e, (collectLevelParams {} e).params.toList)
  let ctx : Core.Context := {
    fileName := "<expected type>", fileMap := FileMap.ofString src, options := base.opts }
  try
    let (r, s) ← (elaborate.run'.run').toIO ctx { env := base.env }
    let errors := (s.messages.reported.toList ++ s.messages.unreported.toList).filter
      (·.severity matches .error)
    if let some m := errors.head? then
      return .error s!"does not elaborate: {← m.data.toString}"
    return .ok r
  catch e =>
    return .error s!"does not elaborate: {e}"

/-- Why the file does not satisfy `e`, if it does not. `index` makes the name
of the checking theorem unique. -/
def checkExpected (base : Base) (o : Outcome) (e : Expected) (index : Nat) :
    IO (Option String) := do
  let candidates := o.added.toArray.filter fun (n, _) => n == e.name || privateToUserName n == e.name
  let some (n, ci) := candidates[0]? | return some s!"expected theorem {e.name} was not added"
  unless ci matches .thmInfo _ do
    return some s!"expected theorem {e.name} is not a theorem"
  let type ← match ← elabExpectedType base e.type with
    | .ok type => pure type
    | .error why => return some s!"the expected type of {e.name} {why}"
  -- Only meaningful on the replayed constants; a failed replay already fails.
  let some kernel := o.replayed? | return none
  let (type, levels) := type
  let decl := Declaration.thmDecl {
    name := .num `_angreal_expected index, levelParams := levels, type
    value := mkConst n (levels.map mkLevelParam) }
  match kernel.addDeclCore 0 0 decl none with
  | .ok _ => return none
  | .error ex =>
    let why ← (ex.toMessageData base.opts).toString
    -- Name the file's theorem, not the checking theorem, in the kernel's message.
    let why := why.replace s!"'{decl.getNames.head!}'" s!"'{e.name}'"
    return some s!"{e.name} does not have the expected type: {why}"

/-- Adds the failures of `expected` to `o`. -/
def checkAllExpected (base : Base) (o : Outcome) (expected : Array Expected) : IO Outcome := do
  let mut failures := o.failures
  for e in expected, i in [0:expected.size] do
    if let some why ← checkExpected base o e i then
      failures := failures.push why
  return { o with failures, ok := o.ok && failures.size == o.failures.size }

end AngrealCheck
