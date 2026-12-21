import Lake
open Lake DSL

-- The resident checker links Lean core only: Mathlib and other libraries are
-- loaded at run time from LEAN_PATH (run it under the target project's
-- `lake env`), so building it never builds Mathlib.
package «angreal-check»

lean_lib AngrealCheck

@[default_target]
lean_exe «angreal-check» where
  root := `Main
  -- Imported modules' initializers and `#eval` run in the interpreter.
  supportInterpreter := true
