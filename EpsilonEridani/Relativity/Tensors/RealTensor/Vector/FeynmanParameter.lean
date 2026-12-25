/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.Reciprocal

/-!
# Feynman parameter for Minkowski denominators

The reciprocal affine-segment integral combines two Minkowski products with a shared
second argument into one squared denominator.
-/

public section

namespace EpsilonEridani

open Set
open scoped Lorentz.Vector Interval

/-- The Feynman-parameter identity for two Minkowski denominators whose affine
interpolation avoids zero. -/
theorem inv_mul_minkowskiProduct_eq_integral {d : ℕ} {p q k : Lorentz.Vector d}
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ⟪AffineMap.lineMap p q t, k⟫ₘ ≠ 0) :
    (⟪p, k⟫ₘ * ⟪q, k⟫ₘ)⁻¹ = ∫ t in (0 : ℝ)..1, (⟪AffineMap.lineMap p q t, k⟫ₘ ^ 2)⁻¹ := by
  have hzero : (0 : ℝ) ∉ [[⟪p, k⟫ₘ, ⟪q, k⟫ₘ]] := by
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    rintro ⟨t, ht, he⟩
    exact hne t ht ((minkowskiProduct_lineMap_left p q k t).trans he)
  simpa only [minkowskiProduct_lineMap_left] using (integral_inv_sq_lineMap hzero).symm

end EpsilonEridani
