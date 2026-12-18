module

import Angreal
import Mathlib.Algebra.Field.Rat

set_option angreal.oracle "fixture"
set_option angreal.oracleCommand "./Tests/fake_oracle.py"
set_option angreal.cache false

/-- error: angreal: Lean rejected the oracle certificate -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 3 = 0 := by angreal only [h]

/-- error: angreal: malformed JSON from oracle -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 4 = 0 := by angreal only [h]

example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]

/-- oracle closed stdout -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 5 = 0 := by angreal only [h]

example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]

/-- error: angreal: oracle timed out after 250 ms -/
#guard_msgs (substring := true) in
set_option angreal.timeoutMs 250 in
example (x : ℚ) (h : x = 0) : x ^ 6 = 0 := by angreal only [h]

example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]

/-- error: angreal: oracle error (resource_limit): fixture exhausted -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 7 = 0 := by angreal only [h]

/-- error: angreal: no certificate found -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 8 = 0 := by angreal only [h]

/-- error: angreal: uncorrelated response ID -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 9 = 0 := by angreal only [h]

/-- error: angreal: expected one cofactor per hypothesis -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 10 = 0 := by angreal only [h]

/-- error: angreal: rational coefficient exceeds 4096 characters -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 13 = 0 := by angreal only [h]

/-- error: angreal: malformed JSON from oracle: JSON number exponents are not supported -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 14 = 0 := by angreal only [h]

example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]

/-- incomplete frame -/
#guard_msgs (substring := true) in
example (x : ℚ) (h : x = 0) : x ^ 11 = 0 := by angreal only [h]

-- `↑⟨y, ⋯⟩` does not elaborate on its own. Its error must reject the
-- certificate, not close the goal with `sorry` because `k` contributes zero.
/-- error: angreal: Lean rejected the oracle certificate
certificate elaborated with errors -/
#guard_msgs in
example (x y : ℚ) (h : x = 0)
    (k : ((⟨y, rfl⟩ : {z : ℚ // z = y}) : ℚ) = ((⟨y, rfl⟩ : {z : ℚ // z = y}) : ℚ)) :
    x ^ 15 = 0 := by
  angreal only [h, k]

-- The handshake has its own deadline. A different command path forces a new child.
/-- error: angreal: oracle timed out after 1 ms -/
#guard_msgs (substring := true) in
set_option angreal.handshakeTimeoutMs 1 in
set_option angreal.oracleCommand "./Tests/../Tests/fake_oracle.py" in
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]

-- The handshake name must match the configured oracle; the session then restarts.
/-- error: angreal: expected oracle 'other', got 'fixture' -/
#guard_msgs (substring := true) in
set_option angreal.oracle "other" in
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]

example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]

/-- error: angreal: HTTP is disabled -/
#guard_msgs (substring := true) in
set_option angreal.httpUrl "https://example.invalid/" in
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]

/-- error: angreal: HTTP transport is not implemented -/
#guard_msgs (substring := true) in
set_option angreal.httpUrl "https://example.invalid/" in
set_option angreal.allowInternet true in
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by angreal only [h]

-- Well-formed but incorrect existential witnesses must be rejected too.
/-- error: angreal: Lean rejected the oracle certificate -/
#guard_msgs (substring := true) in
example (x : ℚ) : x ∣ x^3 := by angreal

/-- error: angreal: Lean rejected the oracle certificate -/
#guard_msgs (substring := true) in
example (x : ℚ) : IsCoprime x x := by angreal
