# Resident proof checker (direction approved 2026-12-21)

Importing Mathlib and the OSR modules a certificate needs costs about 3–6 s
and 3 GB per Lean process; checking a certificate usually costs 0.4–2.5 s.
A resident checker pays the import once per header and then checks many
files against the loaded environment, each from a fresh copy of it.

Users: Verin, checking its own results against OSR rule proofs, and OSR
provers iterating on one file (`just check-file`).

## Feasibility (answered 2026-12-21, Lean v4.36.0)

**Community REPL** (leanprover-community/repl, Apache-2.0, tag `v4.36.0`
exists, tracks every Lean release within days):

- `module` files work: it parses the header with `Parser.parseHeader` and
  imports with `Lean.Elab.processHeader`, which reads `module`, `public
  import`, `import all` and `meta import` from the syntax and imports at the
  `.exported` level for a module, as `lean` does.
- Reuse works: `{"cmd": body, "env": n}` elaborates from command state `n`,
  an immutable value, so one command never sees another's declarations.
  The caller must split the header from the body itself.
- Pickles do not help: `pickle` stores only the imports and the new
  constants; `unpickle` imports again and inserts the constants **without
  kernel checking**, and loses environment-extension entries (its own docs).
  The REPL calls the private `lake_environment_add` export for this and
  describes itself as "on a deprecation path".
- Missing for us: no kernel replay, no axiom audit (it reports `sorry`s, not
  axioms), no main module name (`processHeader` without `mainModule`, which
  Lean documents as incompatible with the module system), every recorded
  state is kept until exit, and a header change imports again inside the same
  process, where imported regions are never freed.

**Lean's own API.** The smallest driver that does what we need is about the
size of the REPL's frontend, so we write it and take no dependency:

1. `Parser.parseHeader` on the request text; the header key is `isModule`
   plus the `Import` list (`HeaderSyntax.imports`).
2. First time for a key: `processHeader … (leakEnv := true) (mainModule := …)`
   (imports once; the environment is marked persistent).
3. Every request: `IO.processCommands inputCtx parserState
   (Command.mkState baseEnv headerMessages opts)` with `Elab.async false`.
   `Environment` is a persistent value, so each request starts from exactly
   the loaded base.
4. Re-check: every constant the request added (`constants.map₂`) is replayed
   through the kernel onto the base kernel environment
   (`Kernel.Environment.replay`, the `leanchecker` mechanism). This also
   catches declarations added with `debug.skipKernelTC` or by metaprograms
   that bypass `addDecl`.
5. Audit: `collectAxioms` per new declaration (imported declarations use the
   axioms recorded in their `.olean`), plus any new `axiom` declaration.

Lean 4.36 also ships `lean --incr-header-save FILE` / `--incr-load FILE`
(marked experimental): a snapshot of the post-import state, loaded by mapping
the saved regions instead of rebuilding the environment. It still costs one
process per file, so it would be a complement at best. Tried on
`modmode/Power.lean`: the save stopped using CPU after about 10 s and had
written nothing after 200 s, so it was killed and not pursued.

## Design

One executable in its own Lake package, `checker/` (working name
`angreal-check`, not yet approved). It links only Lean core, with the
interpreter that runs Mathlib's initializers, so building it builds nothing
of Mathlib. It finds `.olean` files through `LEAN_PATH`: run it under the
target project's `lake env`, or with that project's `LEAN_PATH`.
`-D name=value` options apply to every check, as with `lean -D`.

- **Supervisor** (default mode): reads requests, parses each header (cheap,
  no environment), and forwards the request to the worker for that header.
  A different header replaces the worker with a fresh process: imported
  regions cannot be freed safely inside a process, and a second import of
  the same modules is read into memory instead of mapped. The supervisor
  kills a worker that exceeds the request's time limit, exits, or answers
  garbage, and answers with a failure; the next request starts a new worker.
- **Worker** (`--worker`): imports on its first request and checks one
  request at a time against that base. Alongside each check it compares
  every imported file outside the toolchain (about 44,000 for Mathlib plus
  OSR) with its size and modification time at import; if one was rebuilt, it
  refuses and the supervisor checks the request again in a new worker. The
  worker's standard output carries only marked response lines; Lean code
  that prints is passed to standard error.

A request is **ok** only if: no error message; kernel replay of every new
constant succeeds and no new constant replaces an existing one; no new
`axiom`; and every new declaration's axioms are among `propext`,
`Classical.choice` and `Quot.sound`. So `sorry` (`sorryAx`) fails, and so
does `native_decide`, which on 4.36 adds an auxiliary axiom
(`n._native.native_decide.ax_1`) per use.

## Interface (approved 2026-12-21)

One JSON object per line on standard input; one per line on standard output,
in order.

```json
{"id": "1", "path": "/abs/File.lean"}
{"id": "2", "text": "module\n\nimport OSR.Integration\n...", "path": "Cert.lean", "timeout_ms": 60000}
```

`text` is a whole Lean file, header included; without it, the file at
`path` is read. `path` names the file in messages. `id` is echoed.
`timeout_ms` (default 600,000) covers the import if one is needed.

```json
{"id": "1", "ok": true, "failures": [],
 "messages": [{"severity": "warning", "line": 3, "column": 0, "end_line": 3, "end_column": 7, "text": "..."}],
 "declarations": [{"name": "cert_power", "private": true, "kind": "theorem", "axioms": ["propext", "Classical.choice", "Quot.sound"]}],
 "elaborate_ms": 270, "replay_ms": 70, "total_ms": 350, "import_ms": 6040}
```

`failures` gives the reasons for `ok: false` beyond the messages (a kernel
rejection, a new axiom, `X uses [sorryAx]`, a time limit, a crashed worker).
`declarations` leaves out internal details and gives names as written
(private names of a `module` file without their mangling). `import_ms` is
present only when the request started a worker.

### Expected statements (proposed 2026-12-21, not approved)

```json
{"id": "3", "path": "/abs/Cert.lean",
 "expect": [{"name": "cert_power", "type": "∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t"}]}
```

Each `expect` entry names a theorem the file must add and gives its type as
Lean source. The request is `ok` only if, for every entry, the file added a
theorem of that name (as written, so a private theorem of a `module` file
counts) and the kernel accepts it as a proof of that type. Otherwise
`failures` says which entry failed and why: not added (including a theorem
that was only imported), not a theorem (a `def`, say), the type does not
parse or elaborate, or the kernel's type mismatch.

- **Where the type is elaborated:** in the base environment, the imports of
  the request's header and nothing the file declares, with the checker's
  `-D` options. So the file cannot change what the expected type means: not
  with its own constants, notation, instances, `open`s or options. Names
  must be written in full, or opened inside the type (`open Real in ...`).
  Universe metavariables (`Sort _`) become universe parameters, given in
  order of appearance to the theorem.
- **How the types are compared:** definitional equality, decided by the
  kernel. The checker adds a theorem whose type is the expected type and
  whose value is the file's theorem to the kernel environment that the
  file's constants were replayed onto. The kernel accepts it exactly when
  the two types are definitionally equal, which is the same check Lean makes
  whenever one is used as a proof of the other, so it is sound: the file's
  theorem then proves the expected statement itself. The elaborator's
  `isDefEq` is not trusted for this, and syntactic equality would reject
  sound proofs over harmless differences (a beta-redex, an `id`, how
  instances were found) without adding any safety.

## Measurements (2026-12-21)

Four module-form OSR certificates (ArctanTwoStep, Power, ScaledPower, SinLog),
`LEAN_NUM_THREADS=4`, on the shared 8-core machine at load 6–7, warm file
cache. Plain `lean` is the fastest of two runs. "First" is the request that
started the worker (import plus check); "steady" is the median of 5–10 more.

| File | plain `lean` | `lean` peak RSS | first (import) | steady | worker RSS |
|---|---:|---:|---:|---:|---:|
| ArctanTwoStep | 8.3 s | 3,084 MiB | 8.5 s (7.1 s) | 0.66 s | 3,111 MiB |
| Power | 9.7 s | 3,423 MiB | 8.7 s (7.7 s) | 0.35 s | 3,434 MiB |
| SinLog (after Power) | 8.2 s | 3,425 MiB | 0.42 s (none) | 0.45 s | 3,446 MiB |
| ScaledPower | 7.3 s | 3,077 MiB | 7.1 s (6.0 s) | 0.32 s | 3,089 MiB |

Kernel replay is 0.07–0.10 s of each steady request. Forty more checks of
Power moved the worker from 3,430 to 3,440 MiB: no growth per request. The
OSR wrapper (`checker/osr/`) answers a repeated `check-file` in about 0.5 s
end to end.

## Known limits

- Elaborating a request runs its metaprograms (`#eval`, tactics, macros) in
  the worker, exactly as plain `lean` would. A metaprogram can mutate global
  `IO.Ref`s and so influence later requests in the same worker, read the
  worker's standard input from another thread, or do anything the process
  can. Kernel replay and the axiom audit keep leaked state from turning
  into an accepted false proof; they do not make the worker a sandbox.
- `#exit` ends elaboration; text after it is not checked. A caller that
  expects particular theorems should name them in `expect`.
- Rebuild detection compares sizes and modification times, not contents.
- A worker holds about 3 GB for as long as it lives; one header at a time.
- The supervisor's time limit covers the import, so a first request needs a
  generous one.
- A definitional-equality check can be slow when the two types differ only
  after much unfolding (real-number numerals, say); the request's time limit
  bounds it. Callers should send the statement in the form the certificate
  states it.
