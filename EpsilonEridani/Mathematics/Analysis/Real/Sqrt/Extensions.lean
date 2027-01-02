/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Extensions of the real square root

A nonnegative real `x` is recovered from the square root of a product `x y` with a positive `y`
and the ratio of square roots: `√(x y) (√x / √y) = x` (`Real.sqrt_mul_mul_sqrt_div_sqrt`). It is
the step that writes a light-cone component of a four-vector as its transverse mass times the
exponential of its rapidity.

The function `t / √(1 + t²)` is smooth (`EpsilonEridani.contDiff_div_sqrt_one_add_sq`)
and tends to `1` at `+∞` (`Real.tendsto_div_sqrt_one_add_sq_atTop`).
-/

public section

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

namespace EpsilonEridani

/-- The scalar profile `t / √(1 + t²)` is smooth on the real line. -/
theorem contDiff_div_sqrt_one_add_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => t / √(1 + t ^ 2)) := by
  simpa only [div_eq_mul_inv, id_eq] using
    (contDiff_id : ContDiff ℝ n (fun t : ℝ => t)).mul contDiff_id.inv_sqrt_one_add_sq

end EpsilonEridani
