import Lean

/-! Splitting a request's file at its header, and the key that decides
whether two files can share one imported environment. -/

open Lean Elab

namespace AngrealCheck

/-- A file parsed up to the end of its header. -/
structure Parsed where
  inputCtx : Parser.InputContext
  header : HeaderSyntax
  parserState : Parser.ModuleParserState
  messages : MessageLog

def parse (text fileName : String) : IO Parsed := do
  let inputCtx := Parser.mkInputContext text fileName
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  return { inputCtx, header, parserState, messages }

private def importText (i : Import) : String :=
  let pub := if i.isExported then "public " else ""
  let metaWord := if i.isMeta then "meta " else ""
  let all := if i.importAll then "all " else ""
  s!"{pub}{metaWord}import {all}{i.module}"

/-- Two files share an environment exactly when their keys are equal: the
same module flag and the same imports, in order, with the same modifiers. -/
def headerKey (h : HeaderSyntax) : String :=
  let mode := if h.isModule then "module" else "non-module"
  "\n".intercalate (mode :: (h.imports.map importText).toList)

/-- `-D name=value` options, as `lean -D` takes them. A `weak.` prefix is
dropped: options are only read by the code that declares them. -/
def parseOption (arg : String) : Option (Name × DataValue) :=
  match arg.splitOn "=" with
  | [] | [_] => none
  | key :: rest =>
    let value := "=".intercalate rest
    let key := if key.startsWith "weak." then (key.drop 5).toString else key
    let data : DataValue :=
      if value == "true" then .ofBool true
      else if value == "false" then .ofBool false
      else match value.toNat? with
        | some n => .ofNat n
        | none => .ofString value
    some (key.toName, data)

end AngrealCheck
