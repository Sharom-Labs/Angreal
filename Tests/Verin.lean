module

import Angreal
import Mathlib.Algebra.Field.Rat

set_option angreal.oracle "verin"
set_option angreal.cache false

-- Supply the executable with `lean -Dangreal.oracleCommand=/path/to/verin-oracle`.
example (x y z : ℚ) (h₁ : x * y = 1) (h₂ : y * z = 1) : x = z := by
  angreal only [h₁, h₂]

example (x : ℚ) (h : 2 * x = 0) : x = 0 := by angreal only [h]
