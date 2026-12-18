module

import Angreal
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Int.Defs

set_option angreal.cache false

-- Exercise the default handshake and PATH discovery, never the disk cache.
example (x y z : ℚ) (h₁ : x * y = 1) (h₂ : y * z = 1) : x = z := by
  angreal only [h₁, h₂]

example (x : ℚ) (h : 2 * x = 0) : x = 0 := by angreal only [h]

example {R : Type*} [CommRing R] (x : R) : x - 1 ∣ x^3 - 1 := by angreal
example {R : Type*} [CommRing R] (x : R) : IsCoprime x (x^2 + 1) := by angreal
example (x y : ℚ) (h : y = x^3) : x ∣ y := by angreal only [h]
example (x y : ℚ) (h : x + y = 1) : IsCoprime x y := by angreal only [h]

-- A zero polynomial is still a witness, not a missing cofactor.
example (x : ℤ) : x ∣ 0 := by angreal
example (x : ℤ) : IsCoprime 1 x := by angreal
example (x : ℚ) : 2*x ∣ x := by angreal

-- The same rational witness is not a proof of divisibility over ℤ.
/-- error: angreal: Lean rejected the oracle certificate -/
#guard_msgs (substring := true) in
example (x : ℤ) : 2*x ∣ x := by angreal

/-- error: angreal: no certificate found -/
#guard_msgs (substring := true) in
example (x y : ℚ) (_h : x + y = 1) : IsCoprime x y := by angreal only []

/-- error: angreal: no certificate found -/
#guard_msgs (substring := true) in
example (x y : ℚ) : x ∣ y := by angreal
