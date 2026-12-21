import AngrealCheck.Worker

/-! The supervisor: routes each request to a worker for its header.

A worker imports one header. A request with a different header replaces the
worker with a new process: imported regions cannot be freed safely inside a
process. The supervisor also enforces each request's time limit by killing
the worker, and survives a worker that crashes. -/

open Lean

namespace AngrealCheck

abbrev WorkerProcess := IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit }

structure Worker where
  key : String
  process : WorkerProcess

/-- The time limit of a request without `timeout_ms`, import included. -/
def defaultTimeoutMs : Nat := 600000

private def failure (id : Json) (text : String) : Json :=
  Json.mkObj [("id", id), ("ok", toJson false), ("failures", Json.arr #[Json.str text])]

private def stop (w : Worker) : IO Unit := do
  try w.process.kill catch _ => pure ()
  discard <| w.process.wait

private def spawn (key : String) (workerArgs : Array String) : IO Worker := do
  let process ← IO.Process.spawn {
    cmd := (← IO.appPath).toString, args := #["--worker"] ++ workerArgs,
    stdin := .piped, stdout := .piped, stderr := .inherit }
  return { key, process }

/-- Sleeps `ms`, waking every 50 ms to see whether it was cancelled. -/
private partial def sleepCancellably (ms : Nat) : IO Unit := do
  if ms == 0 || (← IO.checkCanceled) then return
  let step := min ms 50
  IO.sleep step.toUInt32
  sleepCancellably (ms - step)

/-- The worker's next response line, without its prefix; other lines go to
standard error. `none` at end of output. -/
private partial def readResponse (w : WorkerProcess) : IO (Option String) := do
  let line ← w.stdout.getLine
  if line.isEmpty then return none
  if line.startsWith responsePrefix then
    return some (line.drop responsePrefix.length).toString.trimAscii.toString
  (← IO.getStderr).putStr line
  readResponse w

/-- Sends `line` to `w` and waits for its response at most `ms`. -/
private def exchange (w : Worker) (line : String) (ms : Nat) : IO (Option String ⊕ Unit) := do
  w.process.stdin.putStrLn line
  w.process.stdin.flush
  let reader ← IO.asTask (readResponse w.process) .dedicated
  let timer ← IO.asTask (sleepCancellably ms) .dedicated
  let reader' := reader.map fun r => Sum.inl r
  let timer' := timer.map fun _ => Sum.inr ()
  match ← IO.waitAny [reader', timer'] with
  | .inl (.ok r) => IO.cancel timer; return .inl r
  | .inl (.error _) => IO.cancel timer; return .inl none
  | .inr () => return .inr ()

/-- Answers one request line, starting or replacing the worker as needed. -/
private partial def route (workerArgs : Array String) (worker? : IO.Ref (Option Worker))
    (line : String) (retried := false) : IO Json := do
  let req ← match Json.parse line with
    | .ok req => pure req
    | .error e => return failure Json.null s!"malformed request: {e}"
  let id := (req.getObjVal? "id").toOption.getD Json.null
  let ms := (req.getObjValAs? Nat "timeout_ms").toOption.getD defaultTimeoutMs
  let key ← try
      let (text, fileName) ← requestText req
      pure (headerKey (← parse text fileName).header)
    catch e => return failure id s!"{e}"
  let w ← match ← worker?.get with
    | some w => if w.key == key then pure w else do stop w; spawn key workerArgs
    | none => spawn key workerArgs
  worker?.set (some w)
  -- On any failure of the worker itself, discard it: the next request gets a
  -- fresh one.
  let discard (text : String) : IO Json := do
    stop w
    worker?.set none
    return failure id text
  match ← exchange w line ms with
  | .inl (some text) =>
    match Json.parse text with
    | .ok json =>
      -- The worker's base no longer fits (an imported file was rebuilt):
      -- check the request once more in a new worker.
      if (json.getObjValAs? Bool "reload").toOption == some true then
        stop w
        worker?.set none
        if retried then return json
        return ← route workerArgs worker? line (retried := true)
      return json
    | .error e => discard s!"unreadable worker response: {e}"
  | .inl none => discard "the worker exited without answering"
  | .inr () => discard s!"time limit of {ms} ms exceeded"

def supervisorMain (workerArgs : Array String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let worker? ← IO.mkRef (none : Option Worker)
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let response ← route workerArgs worker? line
    stdout.putStrLn response.compress
    stdout.flush
  if let some w ← worker?.get then stop w
  return 0

end AngrealCheck
