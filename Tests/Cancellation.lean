module

public meta import Lean.Elab.Tactic.Basic
import Angreal
import Mathlib.Algebra.Field.Rat

open Lean Elab Tactic

set_option angreal.oracle "fixture"
set_option angreal.cache false
set_option angreal.timeoutMs 30000

-- Wait until the hanging fixture has actually read the request before
-- signalling Lean cancellation. A timer alone would not establish that.
elab "cancel_inside_oracle" : tactic => do
  let some log ← IO.getEnv "ANGREAL_FIXTURE_LOG" | throwError "test needs fixture log"
  let token ← IO.CancelToken.new
  let worker : Task (Except IO.Error Unit) ← IO.asTask (prio := .dedicated) do
    let stop := (← IO.monoMsNow) + 10000
    while (← IO.monoMsNow) < stop do
      if ← (System.FilePath.mk log).pathExists then
        if (← IO.FS.readFile log).contains " 6 " then
          token.set
          return ()
      IO.sleep 5
    throw (IO.userError "the fixture never received the request")
  let interrupted ← tryCatchRuntimeEx (m := TacticM)
    (mapCoreM (withTheReader Core.Context (fun ctx => { ctx with cancelTk? := some token })) do
      evalTactic (← `(tactic| angreal))
      pure false)
    (fun error => if error.isInterrupt then pure true else throw error)
  unless interrupted do throwError "the oracle request did not report Lean cancellation"
  match worker.get with
  | .ok () => pure ()
  | .error error => throwError "{error}"

example (x : ℚ) (h : x = 0) : x ^ 6 = 0 := by
  cancel_inside_oracle
  linear_combination x ^ 5 * h

example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal
