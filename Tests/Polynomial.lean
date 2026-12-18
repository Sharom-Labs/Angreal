/- Integration examples for Angreal's ideal-membership contract. -/
module

import Angreal
import Mathlib.Basic.Real.Basic

set_option angreal.cache false

-- Solve linear systems with constants, and reuse the answers nonlinearly.
example (u v : ℤ) (sum : u + v = 13) (difference : u - v = 5) :
    2 * u = 18 := by angreal
example (u v : ℚ) (sum : u + v = 13) (difference : u - v = 5) :
    u * v = 36 := by angreal
example (u v w : ℝ) (h₁ : u + v = 1) (h₂ : v + w = 2) (h₃ : w + u = 9) :
    u - v = 7 := by angreal
example (u v w t : ℝ) (h₁ : 0.5 * u + v = 1) (h₂ : v + w = 5)
    (h₃ : w + t = 7) (h₄ : 2 * u + t = 8) : t = 4 / 3 := by angreal
example (w : ℤ) (hyp : w - 9 = -13) : -w = 4 := by angreal
example (b : ℚ) (hyp : 5 * b - 4 = 17) : b = 21 / 5 := by angreal
example {K : Type*} [Field K] [CharZero K] (b : K) (hyp : 4 * b + 3 = 10) :
    b = 7 / 4 := by angreal

-- Names with spaces or punctuation are still available in suggestions.
example («two words» : ℤ) (h : «two words» = 7) : «two words» ^ 2 = 49 := by angreal
example («a:b» z : ℤ) (h : «a:b» - z = 2) : «a:b» * z = z ^ 2 + 2 * z := by angreal

-- Replay with nonconstant cofactors and with abstract ring coefficients.
example (x y : ℤ) (h : x + y = 1) : x ^ 3 + 3*x^2*y + 3*x*y^2 + y^3 = 1 := by angreal
example (x y z : ℤ) (h₁ : x - y = 3) (h₂ : y - z = 4) : x^2 - 14*z = z^2 + 49 := by angreal
example {R : Type*} [CommRing R] (a b c d e f : R)
    (h₁ : a*b = c) (h₂ : d*e = f) : a*d*(b+e) = c*d+a*f := by angreal
example {K : Type*} [Field K] [Invertible (2 : K)] (t u v : K)
    (sum : u + v = 2*t) (product : u*v = t^2-1) (x : K) :
    (x-u)*(x-v) = (x-t)^2-1 := by angreal
example {R : Type*} [CommRing R] (b : R) (char : (3 : R) = 0) : b+b+b = 0 := by angreal
example {R : Type*} [CommRing R] (h : (1 : R) = 6) : (25 : R) = 0 := by angreal
example (z : ℤ) (h₁ : z = -3) (h₂ : z = -4) : (5 : ℤ) = 10 := by angreal

-- Explicit premises may be proof applications, not just hypotheses.
example (x y : ℚ) (shift : ∀ u : ℚ, u + x = u + 7) (_other : y = 0) :
    x - y = 7 - y := by angreal only [shift (y ^ 2)]
example (x y z : ℝ) (rule : ∀ u v : ℝ, u - v = 1) (h : y = z^2) :
    x - z^2 = 1 := by angreal only [rule x y, h]
example (x y : ℚ) (rule : ∀ u : ℚ, u = 2) : x+y^2 = 6 := by
  angreal only [rule x, rule (y^2/2)]

/-- error: angreal: no certificate found -/
#guard_msgs (substring := true) in
example (u : ℤ) (h : u = 7) : u = 8 := by angreal only [h]

-- Ideal membership does not imply a search for a power of the goal.
/-- error: angreal: no certificate found -/
#guard_msgs (substring := true) in
example (u v : ℚ) (h : (u - v)^2 = 0) : u = v := by angreal only [h]

-- Omitting a premise required for the goal cannot silently add it back.
/-- error: angreal: no certificate found -/
#guard_msgs (substring := true) in
example (u v : ℚ) (_useful : u + v = 2) (other : u - v = 2) : u = 2 := by
  angreal only [other]
