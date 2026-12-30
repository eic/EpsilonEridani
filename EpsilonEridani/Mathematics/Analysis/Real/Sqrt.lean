/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Extensions of the real square root

A nonnegative real `x` is recovered from the square root of a product `x y` with a positive `y`
and the ratio of square roots: `√(x y) (√x / √y) = x` (`Real.sqrt_mul_mul_sqrt_div_sqrt`). It is
the step that writes a light-cone component of a four-vector as its transverse mass times the
exponential of its rapidity.

The function `t / √(1 + t²)` tends to `1` at `+∞` (`Real.tendsto_div_sqrt_one_add_sq_atTop`).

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

namespace Real

/-- `√(x y) (√x / √y) = x` for `x ≥ 0` and `y > 0`. -/
theorem sqrt_mul_mul_sqrt_div_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    √(x * y) * (√x / √y) = x := by
  rw [Real.sqrt_mul hx, mul_div_left_comm, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hy).ne',
    Real.mul_self_sqrt hx]

/-- `t / √(1 + t²)` tends to `1` as `t → ∞`. -/
theorem tendsto_div_sqrt_one_add_sq_atTop :
    Filter.Tendsto (fun t : ℝ => t / √(1 + t ^ 2)) .atTop (nhds 1) := by
  have h := (continuous_sin.tendsto _).comp
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop)
  rw [sin_pi_div_two] at h
  exact h.congr sin_arctan

end Real
