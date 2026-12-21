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
process per file, so it is a complement, not a replacement.

## Design

One executable, `angreal-check`, in its own Lake package (`checker/`). It
links only Lean core (with the interpreter, which runs Mathlib's
initializers), never Mathlib, so building it builds nothing of Mathlib. It
finds `.olean` files through `LEAN_PATH`, so run it under the target
project's `lake env`.

- **Supervisor** (default mode): reads requests, parses each header (cheap,
  no environment), and forwards the request to a worker for that header. A
  different header replaces the worker with a fresh process: imported
  regions cannot be freed safely in-process, and a second import of the same
  modules is read into memory instead of mapped. The supervisor also kills a
  worker that exceeds the request's time limit or crashes, and answers with a
  failure; the next request starts a new worker.
- **Worker** (`--worker`): holds one base environment, checks requests as
  above, one at a time, and refuses a request with a different header.

A request is **ok** only if: no error message; kernel replay of every new
constant succeeds; no new `axiom`; and every new declaration's axioms are
among `propext`, `Classical.choice` and `Quot.sound`. So `sorry` (`sorryAx`)
and `native_decide` (`Lean.ofReduceBool`, `Lean.trustCompiler`) fail.

## Known limits

- Elaborating a request runs its metaprograms (`#eval`, tactics, macros) in
  the worker, exactly as plain `lean` would. A metaprogram can mutate global
  `IO.Ref`s and so influence later requests in the same worker, or do
  anything the process can. Kernel replay and the axiom audit keep a leaked
  state from turning into an accepted false proof; they do not make the
  worker a sandbox.
- `#exit` ends elaboration; text after it is not checked. A caller that
  expects particular theorems must look for them in the response.
