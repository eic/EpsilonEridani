/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval integrals of reciprocal affine functions

The two-denominator Feynman identity expresses the reciprocal of a product as an integral
of the squared reciprocal along the segment between the two denominators. The proof uses
TauCeti's `Real.integral_one_div_add_sq` to evaluate the rescaled integral.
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
  have hend : a + (b - a) = b := by ring
  have hchange := intervalIntegral.mul_integral_comp_mul_left
    (f := fun x : ℝ => 1 / (a + x) ^ 2) (a := 0) (b := 1) (b - a)
  have hline (t : ℝ) : a + (b - a) * t = AffineMap.lineMap a b t := by
    rw [AffineMap.lineMap_apply_ring', add_comm, mul_comm]
  simp only [mul_zero, mul_one, hline, one_div] at hchange
  have hendpoint := Real.integral_one_div_add_sq (a := a) (b := b - a) (by rwa [hend])
  rw [hend] at hendpoint
  apply mul_left_cancel₀ hsub
  calc
    _ = a⁻¹ - b⁻¹ := hchange.trans (by simpa only [one_div] using hendpoint)
    _ = _ := by field_simp

end EpsilonEridani
