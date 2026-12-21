import AngrealCheck

/-! `angreal-check [-D name=value]...`: check Lean files against imported
environments that stay loaded between requests. See
`docs/design/resident-checker.md`. -/

open Lean

def main (args : List String) : IO UInt32 := do
  let worker := args.contains "--worker"
  let args := args.filter (· != "--worker")
  let mut opts : Options := {}
  let mut rest := args
  let mut passed : Array String := #[]
  while !rest.isEmpty do
    match rest with
    | "-D" :: kv :: more =>
      let some (k, v) := AngrealCheck.parseOption kv
        | IO.eprintln s!"angreal-check: bad option {kv}"; return 2
      opts := opts.insert k v
      passed := passed ++ #["-D", kv]
      rest := more
    | arg :: more =>
      if arg.startsWith "-D" && arg.length > 2 then
        rest := "-D" :: (arg.drop 2).toString :: more
      else
        IO.eprintln s!"angreal-check: unknown argument {arg}"; return 2
    | [] => rest := []
  if worker then AngrealCheck.workerMain opts else AngrealCheck.supervisorMain passed
