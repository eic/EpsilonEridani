/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Interval integrals of reciprocal affine functions

The two-denominator Feynman identity expresses the reciprocal of a product as an integral
of the squared reciprocal along the segment between the two denominators.
-/

public section

namespace EpsilonEridani

open MeasureTheory Set

/-- The integral of the inverse squared affine interpolant of two positive endpoints. -/
theorem integral_inv_sq_lineMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, (AffineMap.lineMap a b t ^ 2)⁻¹) = (a * b)⁻¹ := by
  let d (t : ℝ) := t * (b - a) + a
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < d t := by
    rw [show d t = AffineMap.lineMap a b t from (AffineMap.lineMap_apply_ring' a b t).symm,
      AffineMap.lineMap_apply_ring]
    have hmin : 0 < min a b := lt_min ha hb
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right a b) ht.1
    nlinarith
  simp only [AffineMap.lineMap_apply_ring']
  calc
    (∫ t in (0 : ℝ)..1, (d t ^ 2)⁻¹) =
        1 / (a * d 1) - 0 / (a * d 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t / (a * d t))
      · intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
        have hdt : HasDerivAt d (b - a) t := by
          simpa [d] using ((hid.mul_const (b - a)).add_const a)
        have hden : HasDerivAt (fun x => a * d x) (a * (b - a)) t := hdt.const_mul a
        convert hid.div hden (mul_ne_zero ha.ne' (hd t ht).ne') using 1
        field_simp [ha.ne', (hd t ht).ne']
        dsimp [d]
        ring
      · have hcont : Continuous d := by
          dsimp [d]
          fun_prop
        exact ((hcont.continuousOn.pow 2).inv₀
          (fun t ht => pow_ne_zero _ (hd t ht).ne')).intervalIntegrable_of_Icc zero_le_one
    _ = (a * b)⁻¹ := by simp [d, one_div]

end EpsilonEridani
