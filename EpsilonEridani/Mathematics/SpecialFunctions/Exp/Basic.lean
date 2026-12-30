/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import EpsilonEridani.Mathematics.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Elementary exponential bounds

An elementary bound on the real exponential, in the form in which exponentially decaying
estimates such as those for the modified Bessel function `K₁`
(`EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic`) are made uniform:

* `one_add_mul_exp_neg_le_one`: `(1 + y) exp (-y) ≤ 1` for every real `y`;
* `add_inv_mul_exp_neg_le_inv`: its rescaling `(a + 1/b) exp (-a b) ≤ 1 / b` for `b > 0`, and
  its square `add_inv_sq_mul_exp_neg_le_one_div_sq` (for `a ≥ 0`):
  `(a + 1/b)² exp (-2 a b) ≤ 1 / b²`.
-/

public section

open Real

namespace EpsilonEridani

/-- `(1 + y) exp (-y) ≤ 1` for every real `y`: `1 + y ≤ exp y`. -/
theorem one_add_mul_exp_neg_le_one (y : ℝ) : (1 + y) * exp (-y) ≤ 1 := by
  calc (1 + y) * exp (-y) ≤ exp y * exp (-y) := by
        gcongr
        linarith [add_one_le_exp y]
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- `(a + 1/b) exp (-a b) ≤ 1 / b` for `b > 0`: the bound `one_add_mul_exp_neg_le_one` at
`y = a b`, divided by `b`. The right-hand side does not depend on `a`. -/
theorem add_inv_mul_exp_neg_le_inv {a b : ℝ} (hb : 0 < b) :
    (a + b⁻¹) * exp (-(a * b)) ≤ b⁻¹ := by
  calc (a + b⁻¹) * exp (-(a * b)) = b⁻¹ * ((1 + a * b) * exp (-(a * b))) := by
        field_simp
        ring
    _ ≤ b⁻¹ := mul_le_of_le_one_right (inv_pos.2 hb).le (one_add_mul_exp_neg_le_one _)

/-- The square of `add_inv_mul_exp_neg_le_inv`: `(a + 1/b)² exp (-2 a b) ≤ 1 / b²` for `a ≥ 0` and
`b > 0`, uniformly in `a`. -/
theorem add_inv_sq_mul_exp_neg_le_one_div_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a + b⁻¹) ^ 2 * exp (-(2 * (a * b))) ≤ 1 / b ^ 2 := by
  calc (a + b⁻¹) ^ 2 * exp (-(2 * (a * b))) = ((a + b⁻¹) * exp (-(a * b))) ^ 2 := by
        rw [mul_pow, sq (exp _), ← exp_add]
        ring_nf
    _ ≤ b⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (add_inv_mul_exp_neg_le_inv hb) 2
    _ = 1 / b ^ 2 := by rw [inv_pow, one_div]

/-- A quadratic radial weight can be absorbed by halving the exponential decay rate. -/
lemma radial_shell_weight_le {R a r : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hr : 0 ≤ r) :
    r ^ 2 * exp (-(|r - R| / a)) ≤
      (R + 4 * a) ^ 2 * exp (-((2 * a)⁻¹ * |r - R|)) := by
  have hx : 0 ≤ (4 * a)⁻¹ * |r - R| := by positivity
  have hr' : r ≤ (R + 4 * a) * exp ((4 * a)⁻¹ * |r - R|) := calc
    r ≤ R + |r - R| := by linarith [le_abs_self (r - R)]
    _ ≤ (R + 4 * a) * (1 + (4 * a)⁻¹ * |r - R|) := by
      have h : (4 * a) * ((4 * a)⁻¹ * |r - R|) = |r - R| := by field_simp
      nlinarith [mul_nonneg hR hx]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [add_comm 1]; exact add_one_le_exp _) (by positivity)
  calc
    _ ≤ ((R + 4 * a) * exp ((4 * a)⁻¹ * |r - R|)) ^ 2 *
        exp (-(|r - R| / a)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' _) (exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← exp_natCast_mul, mul_assoc, ← exp_add]
      congr 2
      field_simp
      ring

/-- Exponential decay in the radial distance from a circle is bounded by a Gaussian
and a two-sided exponential centered at the nonnegative chord endpoint. -/
lemma shell_exp_le_chord_exp {R b z a : ℝ} (hR : 0 < R) (ha : 0 < a) (hz : 0 ≤ z) :
    exp (-(|√(z ^ 2 + b ^ 2) - R| / a)) ≤
      exp (-(4 * R * a)⁻¹ * (z - √(R ^ 2 - b ^ 2)) ^ 2) +
      exp (-((2 * a)⁻¹ * |z - √(R ^ 2 - b ^ 2)|)) := by
  -- Near the surface the radial distance controls a square of the chord distance.
  -- Farther away it controls the chord distance itself.
  let d := |√(z ^ 2 + b ^ 2) - R|
  let t := z - √(R ^ 2 - b ^ 2)
  have ht := chord_distance_sq_le (b := b) hR.le hz
  have hd : 0 ≤ d := abs_nonneg _
  rcases le_or_gt d (2 * R) with h | h
  · have hsq : t ^ 2 ≤ 4 * R * d := ht.trans (by nlinarith [mul_nonneg hd (sub_nonneg.mpr h)])
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
    have hdiv := (div_le_div_iff_of_pos_right (show 0 < 4 * R * a by positivity)).mpr hsq
    calc
      -(d / a) = -(4 * R * d / (4 * R * a)) := by field_simp
      _ ≤ -(t ^ 2 / (4 * R * a)) := neg_le_neg hdiv
      _ = -(4 * R * a)⁻¹ * t ^ 2 := by rw [div_eq_inv_mul, neg_mul]
  · have hsq : t ^ 2 ≤ (2 * d) ^ 2 := ht.trans (by nlinarith [mul_nonneg hd (sub_nonneg.mpr h.le)])
    have habs : |t| ≤ 2 * d := (abs_le_of_sq_le_sq hsq (by positivity))
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
    have hdiv := (div_le_div_iff_of_pos_right (show 0 < 2 * a by positivity)).mpr habs
    calc
      -(d / a) = -(2 * d / (2 * a)) := by field_simp
      _ ≤ -(|t| / (2 * a)) := neg_le_neg hdiv
      _ = _ := by rw [div_eq_inv_mul]

end EpsilonEridani
