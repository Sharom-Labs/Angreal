/-
Examples adapted from MathlibTest/polyrith.lean before ee0f6ec07faa.
Copyright (c) 2022 Dhruv Bhatia. All rights reserved.
Released under Apache 2.0.
Authors: Dhruv Bhatia, Robert Y. Lewis, Mario Carneiro
-/
module

import Angreal
import Mathlib.Basic.Real.Basic

set_option angreal.cache false

example (x y : ℤ) (h₁ : 3*x + 2*y = 10) : 3*x + 2*y = 10 := by angreal
example (x y : ℚ) (h₁ : x*y + 2*x = 1) (h₂ : x = y) : x*y = -2*y + 1 := by angreal
example (x y : ℝ) (h₁ : x + 2 = -3) (h₂ : y = 10) : -y + 2*x + 4 = -16 := by angreal
example (x y z : ℝ) (ha : x + 2*y - z = 4) (hb : 2*x + y + z = -2)
    (hc : x + 2*y + z = 2) : -3*x - 3*y - 4*z = 2 := by angreal
example (w x y z : ℝ) (h₁ : x + 2.1*y + 2*z = 2) (h₂ : x + 8*z + 5*w = -6.5)
    (h₃ : x + y + 5*z + 5*w = 3) : x + 2.2*y + 2*z - 5*w = -8.5 := by angreal
example (a b c d : ℚ) (h₁ : a = 4) (h₂ : 3 = b) (h₃ : c*3 = d) (h₄ : -d = a) :
    2*a - 3 + 9*c + 3*d = 8 - b + 3*d - 3*a := by angreal

example («def evil» y : ℤ) (h₁ : 3*«def evil» + 2*y = 10) :
    3*«def evil» + 2*y = 10 := by angreal
example («¥» y : ℤ) (h₁ : 3*«¥» + 2*y = 10) :
    «¥» * (3*«¥» + 2*y) = 10 * «¥» := by angreal

example (a b : ℤ) (h : a = b) : a * a = a * b := by angreal
example (a b c : ℤ) (h : a = b) : a * c = b * c := by angreal
example (a b c : ℤ) (h₁ : a = b) (h₂ : b = 1) : c * a + b = c * b + 1 := by angreal
example (x y : ℚ) (h₁ : x + y = 3) (h₂ : 3*x = 7) :
    x*x*y + y*x*y + 6*x = 3*x*y + 14 := by angreal
example (x y z w : ℚ) (hzw : z = w) : x*z + 2*y*z = x*w + 2*y*w := by angreal

example (a b : ℝ) (ha : 2*a = 4) (hab : 2*b = a - b) (_ignore : 3 = a + b) :
    b = 2 / 3 := by angreal only [ha, hab]
example (a b c d : ℚ) (h : a + b = 0) (_h₂ : b + c = 0) (term : ∀ x y : ℚ, x + y = 0) :
    a + b + c + d = 0 := by angreal only [term c d, h]
example (a b qc : ℚ) (h : ∀ p q : ℚ, p = q) (hqc : qc = 2*qc) :
    3*a + qc = 3*b + 2*qc := by angreal only [h a b, hqc]
example (a b : ℚ) (bad : ∀ q : ℚ, q = 0) : a + b^3 = 0 := by
  angreal only [bad a, bad (b^2)]

example {R : Type*} [CommRing R] {a b c d e f : R} (h₁ : a*d = b*c) (h₂ : c*f = e*d) :
    c * (a*f - b*e) = 0 := by angreal
example {K : Type*} [Field K] [Invertible (2 : K)] [Invertible (3 : K)]
    {ω p q r s t : K} (hp : p ≠ 0) (hr : r ^ 2 = q ^ 2 + p ^ 3) (hs : s ^ 3 = q + r)
    (ht : t * s = p) (x : K) (hw : 1 + ω + ω ^ 2 = 0) :
    x ^ 3 + 3 * p * x - 2 * q =
      (x - (s - t)) * (x - (s * ω - t * ω ^ 2)) * (x - (s * ω ^ 2 - t * ω)) := by
  have hs_nonzero : s ≠ 0 := by
    intro hz
    apply hp
    angreal only [ht, hz]
  have hq : 2 * q = s ^ 3 - t ^ 3 := by
    rw [← mul_left_inj' (pow_ne_zero 3 hs_nonzero)]
    angreal only [hr, hs, ht]
  angreal only [ht, hw, hq]

example {K : Type*} [Field K] [CharZero K] {s : K} (hs : 3 * s + 1 = 4) : s = 1 := by angreal
example {x : ℤ} (h₁ : x + 4 = 2) : x = -2 := by angreal
example {w : ℚ} (h₁ : 3 * w + 1 = 4) : w = 1 := by angreal
example {x : ℤ} (h₁ : 2 * x + 3 = x) : x = -3 := by angreal
example {c : ℚ} (h₁ : 4 * c + 1 = 3 * c - 2) : c = -3 := by angreal
example (z : ℤ) (h₁ : z + 1 = 2) (h₂ : z + 2 = 2) : (1 : ℤ) = 2 := by angreal
example {R} [CommRing R] (x : R) (h₂ : (2 : R) = 0) : x + x = 0 := by angreal
example {R} [CommRing R] (h : (2 : R) = 4) : (0 : R) = 2 := by angreal

/-- error: angreal: no certificate found -/
#guard_msgs (substring := true) in
example (a b : ℤ) (h : a + b = 4) : a + b = 0 := by angreal only [h]

-- This historical example requires a radical-membership certificate, not an
-- ideal-membership certificate for the goal itself.
/-- error: angreal: no certificate found -/
#guard_msgs (substring := true) in
example (x y z : ℚ) (h : x = y) (h₂ : x * y = 0) : x + y*z = 0 := by angreal only [h, h₂]

-- Selecting an irrelevant equation must not silently add the useful one.
/-- error: angreal: no certificate found -/
#guard_msgs (substring := true) in
example (a b : ℚ) (_useful : a = 0) (other : b = 0) : a = 0 := by angreal only [other]
