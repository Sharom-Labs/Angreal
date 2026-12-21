import AngrealCheck.Header

/-! Checking one file against an imported base environment.

Each check starts from the same `Environment` value. Environments are
persistent, so declarations added by one check are never visible to the next.
Every constant a check adds is then replayed through the kernel onto the base
kernel environment, and its axioms are collected. -/

open Lean Elab

namespace AngrealCheck

/-- An imported environment, shared by every check with the same header. -/
structure Base where
  key : String
  env : Environment
  opts : Options
  /-- Messages from importing (an import error, deprecations). -/
  messages : List Message
  importMs : Nat
  /-- Every imported file outside the toolchain, with its modification time
  and size at import. -/
  stamps : Array (System.FilePath × IO.FS.SystemTime × UInt64)

/-- The main module name of checked files. -/
def mainModule : Name := `AngrealCheck.Request

/-- Imports the header of `p`. The environment is marked persistent: a base
lives as long as its worker. -/
def load (p : Parsed) (opts : Options) : IO Base := do
  let start ← IO.monoMsNow
  let (env, log) ← processHeader p.header opts {} p.inputCtx
    (leakEnv := true) (mainModule := mainModule)
  let importMs := (← IO.monoMsNow) - start
  -- The toolchain's own files do not change under a fixed version.
  let toolchain := (← findSysroot).toString
  let stamps ← env.header.regions.filterMapM fun r => do
    if r.filePath.toString.startsWith toolchain then return none
    let m ← r.filePath.metadata
    return some (r.filePath, m.modified, m.byteSize)
  return { key := headerKey p.header, env, opts,
           messages := log.reported.toList ++ log.unreported.toList, importMs, stamps }

/-- An imported file that changed on disk since the base was imported (a
rebuilt module), if any: the base no longer matches what `lean` would load. -/
def Base.changedImport? (base : Base) : IO (Option System.FilePath) := do
  for (path, modified, size) in base.stamps do
    let same ← try
        let m ← path.metadata
        pure (m.modified == modified && m.byteSize == size)
      catch _ => pure false
    unless same do return some path
  return none

/-- The axioms Lean accepts without comment. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private abbrev EnvM := StateM Environment

private instance : MonadEnv EnvM where
  getEnv := get
  modifyEnv := modify

private def axiomsOf (env : Environment) (n : Name) : Array Name :=
  ((collectAxioms n : EnvM (Array Name)).run' env)

private def severityText : MessageSeverity → String
  | .error => "error"
  | .warning => "warning"
  | .information => "information"

def messageJson (m : Message) : IO Json := do
  let text ← m.data.toString
  let mut fields : List (String × Json) := [
    ("severity", toJson (severityText m.severity)),
    ("line", toJson m.pos.line), ("column", toJson m.pos.column), ("text", toJson text)]
  if let some e := m.endPos then
    fields := fields ++ [("end_line", toJson e.line), ("end_column", toJson e.column)]
  return Json.mkObj fields

/-- The outcome of one check. -/
structure Outcome where
  ok : Bool
  messages : List Message
  /-- Declarations the file added (internal details left out): name as
  written, whether it is private, kind, and axioms. -/
  declarations : Array (Name × Bool × String × Array Name)
  /-- Why the file was not accepted, beyond its error messages. -/
  failures : Array String
  elaborateMs : Nat
  replayMs : Nat
  /-- The constants the file added, by their real names. -/
  added : Std.HashMap Name ConstantInfo := {}
  /-- The base kernel environment with the added constants replayed onto it,
  if the replay succeeded. -/
  replayed? : Option Kernel.Environment := none

def Outcome.fields (o : Outcome) : IO (List (String × Json)) := do
  let messages ← o.messages.mapM messageJson
  let decls := o.declarations.map fun (n, priv, kind, axioms) => Json.mkObj [
    ("name", toJson (toString n)), ("private", toJson priv), ("kind", toJson kind),
    ("axioms", Json.arr (axioms.map fun a => toJson (toString a)))]
  return [("ok", toJson o.ok), ("messages", Json.arr messages.toArray),
          ("declarations", Json.arr decls), ("failures", Json.arr (o.failures.map Json.str)),
          ("elaborate_ms", toJson o.elaborateMs), ("replay_ms", toJson o.replayMs)]

/-- Elaborates the body of `p` on `base`, then re-checks what it added. -/
def check (base : Base) (p : Parsed) : IO Outcome := do
  let start ← IO.monoMsNow
  let cmdState := Command.mkState base.env {} base.opts
  let s ← IO.processCommands p.inputCtx p.parserState cmdState
  let env := s.commandState.env
  let log := s.commandState.messages
  let messages := base.messages ++ p.messages.toList ++ log.reported.toList ++ log.unreported.toList
  let elaborated ← IO.monoMsNow
  let mut failures : Array String := #[]
  if messages.any (·.severity matches .error) then
    failures := failures.push "Lean reported errors"
  -- What the file added: everything in the second stage of the constant map
  -- that the base does not already have.
  let baseKernel := base.env.toKernelEnv
  let baseConsts := baseKernel.constants
  let mut added : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in env.constants.map₂.toList do
    if baseConsts.contains n then
      failures := failures.push s!"replaces the existing constant {n}"
    else
      added := added.insert n ci
  -- Independent kernel check of every added constant, in dependency order.
  let replayed? ← try
      pure (some (← baseKernel.replay added))
    catch e =>
      failures := failures.push s!"kernel replay failed: {e}"
      pure none
  let replayed ← IO.monoMsNow
  let names := added.toArray.map (·.1) |>.qsort Name.lt
  let mut declarations := #[]
  for n in names do
    let ci := added[n]!
    -- Names as written: in a `module` file, declarations are private unless
    -- `public`, and private names carry the main module.
    let shown := privateToUserName n
    if ci matches .axiomInfo _ then
      failures := failures.push s!"declares the axiom {shown}"
    -- Judge by the real names (a private axiom may be written `propext`);
    -- show the written ones.
    let axioms := axiomsOf env n
    let extra := axioms.filter (!standardAxioms.contains ·)
    unless extra.isEmpty do
      failures := failures.push s!"{shown} uses {extra.toList.map privateToUserName}"
    unless shown.isInternalDetail do
      declarations := declarations.push
        (shown, isPrivateName n, kindOf ci, axioms.map privateToUserName)
  return { ok := failures.isEmpty, messages, declarations, failures,
           elaborateMs := elaborated - start, replayMs := replayed - elaborated,
           added, replayed? }

end AngrealCheck
