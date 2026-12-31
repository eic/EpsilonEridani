/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Real.Sqrt

/-!
# Square-root bounds for offset lines

For diffuse-edge estimates along an offset line, `EpsilonEridani.sq_sub_sqrt_sq_sub_sq_le`
controls the squared distance to the nonnegative chord endpoint by a weighted radial distance
to the circle, uniformly up to tangency. For offsets outside the circle, the bound is centered
at the point of closest approach.
-/

public section

open Real

namespace EpsilonEridani

/-- For `R ≥ 0` and `z ≥ 0`, the squared distance to `√(R² - b²)` is bounded by the radial
distance times the displayed weight. The center is the nonnegative chord coordinate when
`|b| ≤ R` and is zero otherwise. -/
lemma sq_sub_sqrt_sq_sub_sq_le {R b z : ℝ} (hR : 0 ≤ R) (hz : 0 ≤ z) :
    (z - √(R ^ 2 - b ^ 2)) ^ 2 ≤
      |√(z ^ 2 + b ^ 2) - R| * (2 * R + |√(z ^ 2 + b ^ 2) - R|) := by
  let r := √(z ^ 2 + b ^ 2)
  let c := √(R ^ 2 - b ^ 2)
  have hr : r ^ 2 = z ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  have hsum : r + R ≤ 2 * R + |r - R| := by linarith [le_abs_self (r - R)]
  have hs : |r ^ 2 - R ^ 2| = |r - R| * (r + R) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (sqrt_nonneg _) hR), mul_comm]
  have hchord : (z - c) ^ 2 ≤ |r ^ 2 - R ^ 2| := by
    have h := Real.abs_sqrt_sub_sqrt_le (z ^ 2) (R ^ 2 - b ^ 2)
    have hradicand : z ^ 2 - (R ^ 2 - b ^ 2) = r ^ 2 - R ^ 2 := by rw [hr]; ring
    rw [sqrt_sq hz, hradicand] at h
    simpa only [sq_abs] using (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mp h
  rw [hs] at hchord
  exact hchord.trans (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))

end EpsilonEridani
