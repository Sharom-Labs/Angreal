import Lake
open Lake DSL

package angreal

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib Angreal

-- Nondefault target: this deliberately exercises an oracle during `lake build`.
lean_lib AngrealExamples where
  roots := #[`Tests.Angreal]
