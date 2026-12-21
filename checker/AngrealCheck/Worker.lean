import AngrealCheck.Expect

/-! The worker: one imported environment, many checks.

It reads one JSON request per line from standard input and writes one
response line, prefixed with `responsePrefix`, to standard output. Anything
else on standard output (an imported initializer or an elaborated program
printing) is not a response; the supervisor passes it to standard error. -/

open Lean Elab

namespace AngrealCheck

/-- Marks a response line on a worker's standard output. -/
def responsePrefix : String := "\x1eangreal-check "

/-- The text and file name of a request: `text`, or else the file at `path`. -/
def requestText (req : Json) : IO (String × String) := do
  match req.getObjValAs? String "text", req.getObjValAs? String "path" with
  | .ok text, _ =>
    return (text, (req.getObjValAs? String "path").toOption.getD "<request>")
  | _, .ok path => return (← IO.FS.readFile path, path)
  | _, _ => throw <| IO.userError "a request needs `text` or `path`"

/-- Options every check uses, on top of the command line's. -/
def checkOptions (opts : Options) : Options :=
  -- Elaborate synchronously, so every message and kernel check is finished
  -- when the commands are; keep only the environment of finished commands.
  let opts := Elab.async.set opts false
  Lean.internal.cmdlineSnapshots.set opts true

private def failure (id : Json) (text : String) : Json :=
  Json.mkObj [("id", id), ("ok", toJson false), ("failures", Json.arr #[Json.str text])]

/-- A refusal because this worker's base does not fit the request; the
supervisor answers it by starting a new worker. -/
private def reload (id : Json) (text : String) : Json :=
  Json.mkObj [("id", id), ("ok", toJson false), ("reload", toJson true),
              ("failures", Json.arr #[Json.str text])]

/-- Handles one request line, loading the base on the first. -/
def handle (opts : Options) (base? : IO.Ref (Option Base)) (line : String) : IO Json := do
  let req ← match Json.parse line with
    | .ok req => pure req
    | .error e => return failure Json.null s!"malformed request: {e}"
  let id := (req.getObjVal? "id").toOption.getD Json.null
  try
    let start ← IO.monoMsNow
    let (text, fileName) ← requestText req
    let expected ← match expectedOf req with
      | .ok expected => pure expected
      | .error e => return failure id s!"malformed request: {e}"
    let p ← parse text fileName
    let key := headerKey p.header
    let mut loaded := false
    let base ← match ← base?.get with
      | some base =>
        if base.key != key then
          return reload id "the header differs from the one this worker imported"
        pure base
      | none =>
        let base ← load p opts
        base?.set base
        loaded := true
        pure base
    -- Meanwhile, make sure no imported file was rebuilt, before or during
    -- the check; if one was, this base no longer matches what `lean` loads.
    let fresh ← IO.asTask base.changedImport?
    let outcome ← checkAllExpected base (← check base p) expected
    if let .ok (some path) := fresh.get then
      return reload id s!"an imported file changed since it was imported: {path}"
    let total := (← IO.monoMsNow) - start
    let mut fields := [("id", id)] ++ (← outcome.fields) ++ [("total_ms", toJson total)]
    if loaded then
      fields := fields ++ [("import_ms", toJson base.importMs)]
    return Json.mkObj fields
  catch e =>
    return failure id s!"{e}"

def workerMain (opts : Options) : IO UInt32 := do
  -- Responses go to the real standard output; whatever Lean code run by a
  -- check prints on this thread goes to standard error instead, and it reads
  -- an empty standard input.
  let out ← IO.setStdout (← IO.getStderr)
  let input ← IO.setStdin (IO.FS.Stream.ofBuffer (← IO.mkRef {}))
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let opts := checkOptions opts
  let base? ← IO.mkRef none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    let response ← handle opts base? line
    out.putStrLn (responsePrefix ++ response.compress)
    out.flush
  return 0

end AngrealCheck
