/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval integrals of reciprocal affine functions

The two-denominator Feynman identity expresses the reciprocal of a product as an integral
of the squared reciprocal along the segment between the two denominators.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set

open scoped Interval

/-- The integral of the squared reciprocal along a real segment that avoids zero. -/
theorem integral_inv_sq_lineMap {a b : ℝ} (h : (0 : ℝ) ∉ [[a, b]]) :
    (∫ t in (0 : ℝ)..1, (AffineMap.lineMap a b t ^ 2)⁻¹) = (a * b)⁻¹ := by
  by_cases hab : a = b
  · subst b
    simp [pow_two]
  have ha : a ≠ 0 := fun ha => h (ha ▸ left_mem_uIcc)
  have hb : b ≠ 0 := fun hb => h (hb ▸ right_mem_uIcc)
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hend : (b - a) * 1 + a = b := by ring
  have hchange := intervalIntegral.mul_integral_comp_mul_add
    (f := fun x : ℝ => (x ^ 2)⁻¹) (a := 0) (b := 1) (b - a) a
  have hline (t : ℝ) : (b - a) * t + a = AffineMap.lineMap a b t := by
    rw [AffineMap.lineMap_apply_ring', mul_comm]
  simp only [mul_zero, zero_add, hend, hline] at hchange
  have hendpoint : (∫ x in a..b, (x ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
    calc
      (∫ x in a..b, (x ^ 2)⁻¹) = ∫ x in a..b, x ^ (-2 : ℤ) := by
        simp only [zpow_neg, zpow_ofNat]
      _ = _ := by
        rw [integral_zpow (Or.inr ⟨by decide, h⟩)]
        norm_num [zpow_neg, div_neg, neg_sub]
  apply mul_left_cancel₀ hsub
  calc
    _ = a⁻¹ - b⁻¹ := by rw [← hendpoint, hchange]
    _ = _ := by field_simp

end EpsilonEridani
