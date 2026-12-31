/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Normalising a vector of negative square

A vector `x` with `g x x < 0` for a real bilinear form `g`, such as a spacelike vector in the
signature `(+,-,-,-)`, has a multiple of square `-1`, namely `(√(-g x x))⁻¹ • x`.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-- A vector `x` of negative square, divided by `√(-g x x)`, has square `-1`. -/
theorem apply_inv_sqrt_neg_smul_self {V : Type*} [AddCommGroup V] [Module ℝ V] (g : BilinForm ℝ V)
    {x : V} (hx : g x x < 0) :
    g ((Real.sqrt (-g x x))⁻¹ • x) ((Real.sqrt (-g x x))⁻¹ • x) = -1 := by
  have hs : Real.sqrt (-g x x) ^ 2 = -g x x := Real.sq_sqrt (neg_pos.2 hx).le
  have hs0 : Real.sqrt (-g x x) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hx)).ne'
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  linarith

end LinearMap.BilinForm
