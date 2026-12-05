/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Rescaling a vector to the value of a real bilinear form on another

For a real bilinear form `B` and vectors `u`, `v` with `B v v ≠ 0` and `B u u / B v v ≥ 0`,
rescaling `v` by `√(B u u / B v v)` gives it the value `B u u` of `u`. For two non-null spectator
directions of a Minkowski form whose norms have the same sign, this equalizes their norms.

## Main statements

* `LinearMap.BilinForm.apply_smul_sqrt_div_self`:
  `B (√(B u u / B v v) • v) (√(B u u / B v v) • v) = B u u`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Rescaling `v` by `√(B u u / B v v)` gives it the value of `B` on `u`, when that ratio is
non-negative. -/
lemma apply_smul_sqrt_div_self (B : BilinForm ℝ V) {u v : V} (hv : B v v ≠ 0)
    (h : 0 ≤ B u u / B v v) :
    B (√(B u u / B v v) • v) (√(B u u / B v v) • v) = B u u := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt h, div_mul_cancel₀ _ hv]

end LinearMap.BilinForm
