module

public meta import Angreal.Protocol
public meta import Lean.CoreM
public meta import Std.Sync.Mutex
public meta import Lean.Util.Path

public meta section

open Lean
namespace Angreal

register_option angreal.oracle : String := {
  defValue := "sage"
  descr := "Expected name of the Angreal oracle" }
register_option angreal.oracleCommand : String := {
  defValue := ""
  descr := "Executable for the selected Angreal oracle (not a shell command)" }
register_option angreal.timeoutMs : Nat := {
  defValue := 10000
  descr := "Deadline in milliseconds for each Angreal request" }
register_option angreal.handshakeTimeoutMs : Nat := {
  defValue := 30000
  descr := "Deadline in milliseconds for starting an Angreal oracle and its handshake" }
register_option angreal.cache : Bool := {
  defValue := true
  descr := "Read and write checked certificates in the project cache" }
register_option angreal.httpUrl : String := {
  defValue := ""
  descr := "HTTP endpoint for Angreal (v0 client does not implement HTTP)" }
register_option angreal.allowInternet : Bool := {
  defValue := false
  descr := "Explicitly opt into sending requests to the configured HTTP endpoint" }

private def stdio : IO.Process.StdioConfig := ⟨.piped, .piped, .null⟩
private abbrev Child := IO.Process.Child stdio

private structure Launch where
  name : String
  command : String
  args : Array String
  project : System.FilePath
  deriving BEq

private structure Session where
  launch : Launch
  child : Child
  identity : OracleIdentity
  nextId : IO.Ref Nat

private initialize activeSession : Std.Mutex (Option Session) ← Std.Mutex.new none

/-- The Lake workspace that owns the file being elaborated: the nearest directory
with a lakefile, or the workspace above it when that directory is a dependency
under `.lake/packages`. Falls back to the working directory. -/
private def projectRoot : CoreM System.FilePath := do
  let workingDirectory ← IO.currentDir
  let file : System.FilePath := ⟨← getFileName⟩
  let file := if file.isAbsolute then file else workingDirectory / file
  let mut directory := file.parent
  for _ in [:file.components.length] do
    let some current := directory | break
    if (← (current / "lakefile.lean").pathExists) || (← (current / "lakefile.toml").pathExists) then
      let parts := current.components
      for i in [:parts.length] do
        if parts[i]! == ".lake" && parts[i + 1]? == some "packages" then
          return System.mkFilePath (parts.take i)
      return current
    if current.parent == some current then break
    directory := current.parent
  return workingDirectory

/-- The Sage oracle shipped with this package, found from where Lean loaded
`Angreal.Transport`: `<package>/.lake/build/lib/lean/Angreal/Transport.olean`. -/
private def bundledSageScript : CoreM System.FilePath := do
  let olean ← try findOLean `Angreal.Transport
    catch error => throwError "angreal: cannot locate the Angreal package: {error.toMessageData}"
  let mut package := olean
  for _ in [:6] do
    package := package.parent.getD package
  let script := package / "oracles" / "sage" / "oracle.py"
  unless ← script.pathExists do throwError "angreal: bundled Sage oracle not found at {script}"
  return script

private def configuration (project : System.FilePath) : CoreM Launch := do
  let options ← getOptions
  unless (angreal.httpUrl.get options).isEmpty do
    unless angreal.allowInternet.get options do
      throwError "angreal: HTTP is disabled; set angreal.allowInternet true to opt in"
    throwError "angreal: HTTP transport is not implemented in v0; configure a local oracle"
  let name := angreal.oracle.get options
  let command := angreal.oracleCommand.get options
  if !command.isEmpty then return ⟨name, command, #[], project⟩
  if name == "sage" then
    let script ← bundledSageScript
    return ⟨name, "/usr/local/bin/sage", #["-python", script.toString], project⟩
  throwError "angreal: set angreal.oracleCommand to the executable for '{name}'"

private def readFrame (handle : IO.FS.Handle) : IO ByteArray := do
  let mut buffer := ByteArray.empty
  for _ in [:maxFrame] do
    let byte ← handle.read 1
    if byte.isEmpty then
      throw <| IO.userError "oracle closed stdout (crashed or sent an incomplete frame)"
    if byte[0]! == 10 then return buffer
    buffer := buffer.push byte[0]!
  throw <| IO.userError "oracle response exceeds 1 MiB"

private def terminate (child : Child) : BaseIO Unit := do
  let _ ← IO.asTask (prio := .dedicated) do
    if (← child.tryWait).isNone then
      if !System.Platform.isWindows then
        -- The child has its own process group. SIGKILL also stops a backend
        -- that ignores SIGTERM, and closes pipes held by its workers.
        let killed ← try
          let result ← IO.Process.output { cmd := "/bin/kill", args := #["-KILL", "--", s!"-{child.pid}"] }
          pure (result.exitCode == 0)
        catch _ => pure false
        unless killed do child.kill
      else
        child.kill
    discard child.wait

private def exchange (child : Child) (message : Json) (timeout : Nat) : CoreM Json := do
  let request := message.compress ++ "\n"
  if request.utf8ByteSize > maxFrame then throwError "angreal: request exceeds 1 MiB"
  let start ← IO.monoMsNow
  let task ← IO.asTask (prio := .dedicated) do
    child.stdin.putStr request
    child.stdin.flush
    readFrame child.stdout
  repeat
    Core.checkInterrupted
    if ← IO.hasFinished task then
      match task.get with
      | .ok frame =>
        match parseFrame frame with
        | .ok message => return message
        | .error error => throwError "angreal: malformed JSON from oracle: {error}"
      | .error error => throwError "angreal: oracle transport failed: {error}"
    if (← IO.monoMsNow) - start >= timeout then
      throwError "angreal: oracle timed out after {timeout} ms"
    IO.sleep 5
  unreachable!

private def checked (result : Except String α) : CoreM α :=
  match result with
  | .ok value => pure value
  | .error error => throwError "angreal: {error}"

private def startSession (launch : Launch) : CoreM Session := do
  let child ← try
    IO.Process.spawn {
      toStdioConfig := stdio
      cmd := launch.command
      args := launch.args
      cwd := some launch.project
      setsid := true }
  catch error => throwError "angreal: could not start '{launch.command}': {error.toMessageData}"
  let accepted ← IO.mkRef false
  try
    let hello ← exchange child (envelope "hello" "0") (angreal.handshakeTimeoutMs.get (← getOptions))
    let identity ← checked (parseHello hello launch.name)
    let nextId ← IO.mkRef 1
    accepted.set true
    return ⟨launch, child, identity, nextId⟩
  finally
    unless ← accepted.get do terminate child

structure Candidate where
  value : Json
  path : System.FilePath
  key : Json
  /-- The answering oracle's version; empty for a cache hit. -/
  version : String
  writeCache : Bool
  /-- Read from the cache rather than from the oracle. -/
  cached : Bool

/-- The key omits the oracle version so that a cache hit needs no running oracle:
every hit is checked again, and a rejected entry is dropped and refetched. -/
private def cacheKey (name : String) (input : Json) : Json :=
  Json.mkObj [("protocol", toJson protocol), ("kind", toJson idealMembership),
    ("name", toJson name), ("input", input)]

private def readCache (path : System.FilePath) (key : Json) : IO (Option Json) := do
  try
    let handle ← IO.FS.Handle.mk path .read
    let bytes ← handle.read (USize.ofNat (maxFrame * 2 + 1))
    if bytes.size > maxFrame * 2 then return none
    let .ok entry := parseFrame bytes | return none
    let .ok storedKey := field entry "key" | return none
    unless storedKey.compress == key.compress do return none
    return (field entry "certificate").toOption
  catch _ => return none

/-- Write only after `linear_combination` accepts the certificate. A cache failure
is not an oracle or proof failure. The full key is checked on every read. -/
def cacheAccepted (candidate : Candidate) : IO Unit := do
  unless candidate.writeCache do return
  let some directory := candidate.path.parent | return
  let temporary := directory / s!"tmp-{← IO.monoNanosNow}"
  try
    IO.FS.createDirAll directory
    IO.FS.writeFile temporary (Json.mkObj [("key", candidate.key),
      ("version", toJson candidate.version), ("certificate", candidate.value)]).compress
    IO.FS.rename temporary candidate.path
  catch _ =>
    try IO.FS.removeFile temporary catch _ => pure ()

/-- Remove a cached certificate that Lean rejected, so the oracle is asked again. -/
def dropCached (candidate : Candidate) : IO Unit := do
  if candidate.cached then
    try IO.FS.removeFile candidate.path catch _ => pure ()

/-- Serialize exchanges so concurrent elaborators cannot consume another tactic's
response. Switching configuration retires the previous child. -/
def requestCertificate (input : Json) (variables hypotheses : Nat) (readCached := true) :
    CoreM Candidate := do
  let options ← getOptions
  let useCache := angreal.cache.get options
  let key := cacheKey (angreal.oracle.get options) input
  let project ← projectRoot
  let path := project / ".lake" / "angreal" / s!"{hash key.compress}.json"
  -- Consult the cache before starting anything, so a fully cached file needs no oracle.
  if useCache && readCached then
    if let some value ← readCache path key then
      if (parseCertificate variables hypotheses value).isOk then
        return ⟨value, path, key, "", false, true⟩
  let launch ← configuration project
  repeat
    Core.checkInterrupted
    let result ← activeSession.tryAtomically (m := CoreM) do
      let previous ← get
      let session ← match previous with
        | some live =>
          if live.launch == launch && (← live.child.tryWait).isNone then pure live
          else
            set (none : Option Session)
            terminate live.child
            startSession launch
        | none => startSession launch
      set (some session)
      let id ← session.nextId.modifyGet fun n => (toString n, n + 1)
      let correlated ← IO.mkRef false
      let answer ← try
        let message ← exchange session.child (envelope "request" id
          [("kind", toJson idealMembership), ("input", input)]) (angreal.timeoutMs.get options)
        let answer ← checked (parseAnswer message id)
        if let .certificate value := answer then
          discard <| checked (parseCertificate variables hypotheses value)
        correlated.set true
        pure answer
      finally
        -- Lean cancellation bypasses `catch`, but must still reset the stream.
        unless ← correlated.get do
          set (none : Option Session)
          terminate session.child
      match answer with
      | .certificate value => return .ok ⟨value, path, key, session.identity.version, useCache, false⟩
      | .rejected reason => return .error reason
    match result with
    | some answer => return ← checked answer
    | none => IO.sleep 5
  unreachable!

end Angreal
