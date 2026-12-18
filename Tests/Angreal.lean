module

import Angreal
import Mathlib.Algebra.Field.Rat

set_option angreal.oracle "sage"
set_option angreal.cache false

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

-- Renamed anonymous instance binders are not printed, so they need no `expose_names`.
/--
info: Try this:
  [apply] linear_combination (x + y) * h
-/
#guard_msgs in
example {R : Type} [CommRing R] (x y : R) (h : x = y) : x ^ 2 = y ^ 2 := by
  angreal only [h]

-- A renamed hypothesis inside a selected proof term still needs it.
/--
info: Try this:
  [apply] (expose_names; linear_combination (y + x) * Eq.symm h)
-/
#guard_msgs in
example (x y : ℚ) : x = y → y ^ 2 = x ^ 2 := by
  intro
  angreal only [‹x = y›.symm]

set_option angreal.oracle "unconfigured" in
example {R : Type} [CommRing R] (x y : R) (h : x = y) : x ^ 2 = y ^ 2 := by
  linear_combination (x + y) * h

def scaled (x : ℚ) (_nonneg : 0 ≤ x * x) : ℚ := x

-- Suggestions print proofs inside atoms rather than `⋯`, even when the user's
-- options would hide them.
/--
info: Try this:
  [apply] linear_combination (scaled x (mul_self_nonneg x)) * h
-/
#guard_msgs in
set_option pp.proofs false in
set_option pp.mvars false in
example (x : ℚ) (h : x = 0) : scaled x (mul_self_nonneg x) * x = 0 := by
  angreal only [h]

-- The second backend serves the same existential goals.
example (x : ℚ) : x + 1 ∣ x^2 - 1 := by angreal
example (x : ℚ) : IsCoprime (x^2 + 1) x := by angreal
