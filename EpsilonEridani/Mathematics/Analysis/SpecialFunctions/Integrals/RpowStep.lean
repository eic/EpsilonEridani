/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals of a power against a step function on the unit interval

For `0 < τ` and a step point `z ∈ (0, 1]`, the weight `x ^ (τ - 1)` times a function equal to
`c` on `(0, z]` and to `d` on `(z, 1]` is integrable on `(0, 1]`, with integral
`τ⁻¹ z ^ τ c + τ⁻¹ (1 - z ^ τ) d`. Such step functions arise as pointwise bounds that change form
at `x = z`, for example on the dilated density `x ↦ f (x / z) / z` that vanishes for `z < x`.

## Main statements

* `integrableOn_rpow_mul_ite`: `x ^ (τ - 1) * (if x ≤ z then c else d)` is integrable on
  `(0, 1]`.
* `integral_rpow_mul_ite`: its integral over `(0, 1]` is `τ⁻¹ z ^ τ c + τ⁻¹ (1 - z ^ τ) d`.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

/-- For `0 < τ`, `z ∈ (0, 1]` and constants `c`, `d`, the function `x ^ (τ - 1)` times `c` for
`x ≤ z` and times `d` for `z < x` is integrable over `x ∈ (0, 1]`. -/
theorem integrableOn_rpow_mul_ite {τ z : ℝ} (c d : ℝ) (hτ : 0 < τ)
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun x : ℝ => x ^ (τ - 1) * if x ≤ z then c else d) (Ioc 0 1) := by
  have hr : IntegrableOn (fun x : ℝ => x ^ (τ - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rw [← Ioc_union_Ioc_eq_Ioc hz.1.le hz.2]
  refine IntegrableOn.union ?_ ?_
  · exact IntegrableOn.congr_fun (f := fun x => x ^ (τ - 1) * c)
      ((hr.mono_set (Ioc_subset_Ioc_right hz.2)).mul_const c)
      (fun x hx => by simp only [hx.2, ↓reduceIte]) measurableSet_Ioc
  · exact IntegrableOn.congr_fun (f := fun x => x ^ (τ - 1) * d)
      ((hr.mono_set (Ioc_subset_Ioc_left hz.1.le)).mul_const d)
      (fun x hx => by simp only [not_le.2 hx.1, ↓reduceIte]) measurableSet_Ioc

/-- For `0 < τ`, `z ∈ (0, 1]` and constants `c`, `d`, the integral over `x ∈ (0, 1]` of
`x ^ (τ - 1)` times `c` for `x ≤ z` and times `d` for `z < x` is
`τ⁻¹ z ^ τ c + τ⁻¹ (1 - z ^ τ) d`. -/
theorem integral_rpow_mul_ite {τ z : ℝ} (c d : ℝ) (hτ : 0 < τ)
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    (∫ x in Ioc (0 : ℝ) 1, x ^ (τ - 1) * if x ≤ z then c else d) =
      τ⁻¹ * z ^ τ * c + τ⁻¹ * (1 - z ^ τ) * d := by
  have hi := integrableOn_rpow_mul_ite c d hτ hz
  have h1 : (∫ x in Ioc 0 z, x ^ (τ - 1) * if x ≤ z then c else d) = τ⁻¹ * z ^ τ * c := by
    rw [setIntegral_congr_fun (s := Ioc 0 z) measurableSet_Ioc
      (g := fun x => x ^ (τ - 1) * c) fun x hx => by simp only [hx.2, ↓reduceIte],
      integral_mul_const, ← intervalIntegral.integral_of_le hz.1.le,
      integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel, Real.zero_rpow hτ.ne', sub_zero]
    ring
  have h2 : (∫ x in Ioc z 1, x ^ (τ - 1) * if x ≤ z then c else d) =
      τ⁻¹ * (1 - z ^ τ) * d := by
    rw [setIntegral_congr_fun (s := Ioc z 1) measurableSet_Ioc
      (g := fun x => x ^ (τ - 1) * d) fun x hx => by simp only [not_le.2 hx.1, ↓reduceIte],
      integral_mul_const, ← intervalIntegral.integral_of_le hz.2,
      integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel, Real.one_rpow]
    ring
  rw [← Ioc_union_Ioc_eq_Ioc hz.1.le hz.2,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi.mono_set (Ioc_subset_Ioc_right hz.2)) (hi.mono_set (Ioc_subset_Ioc_left hz.1.le)),
    h1, h2]

end EpsilonEridani
