module

import Angreal
import Mathlib.Algebra.Field.Rat

example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by
  angreal

example (x : ℚ) (h : 2 * x = 0) : x = 0 := by
  angreal only [h]

example (x y z : ℚ) (h₁ : x * y = 1) (h₂ : y * z = 1) : x = z := by
  angreal only [h₁, h₂]

example {R : Type} [CommRing R] (x y : R) (h : x = y) : x ^ 2 = y ^ 2 := by
  angreal

example (x : ℚ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by
  angreal only []

-- Both arms of a tactic block remain available after the first is solved.
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 ∧ x ^ 3 = 0 := by
  constructor
  angreal only [h]
  angreal only [h]

/--
info: Try this:
  [apply] linear_combination (x) * h
-/
#guard_msgs in
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by
  angreal only [h]

-- The exact emitted line works without starting a backend.
set_option angreal.oracle "unconfigured" in
example (x : ℚ) (h : x = 0) : x ^ 2 = 0 := by
  linear_combination (x) * h

/--
info: Try this:
  [apply] (expose_names; linear_combination (x) * h)
-/
#guard_msgs in
example (x : ℚ) : x = 0 → x ^ 2 = 0 := by
  intro
  angreal

set_option angreal.oracle "unconfigured" in
example (x : ℚ) : x = 0 → x ^ 2 = 0 := by
  intro
  (expose_names; linear_combination (x) * h)
