/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rescaling a vector to a prescribed value of a real bilinear form

For a real bilinear form `B` and vectors `u`, `v` with `B v v ≠ 0` and `B u u / B v v ≥ 0`,
rescaling `v` by `√(B u u / B v v)` gives it the value `B u u` of `u`. For two non-null spectator
directions of a Minkowski form whose norms have the same sign, this equalizes their norms. A
vector of negative square, such as a spacelike vector in the signature `(+,-,-,-)`, is rescaled
by `√(-B x x)⁻¹` to square `-1`.

## Main statements

* `LinearMap.BilinForm.apply_smul_sqrt_div_self`:
  `B (√(B u u / B v v) • v) (√(B u u / B v v) • v) = B u u`.
* `LinearMap.BilinForm.apply_inv_sqrt_neg_smul_self`: a vector `x` with `B x x < 0`, divided by
  `√(-B x x)`, has square `-1`.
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

/-- A vector `x` of negative square, divided by `√(-B x x)`, has square `-1`. -/
theorem apply_inv_sqrt_neg_smul_self (B : BilinForm ℝ V) {x : V} (hx : B x x < 0) :
    B ((√(-B x x))⁻¹ • x) ((√(-B x x))⁻¹ • x) = -1 := by
  have hs : (√(-B x x)) ^ 2 = -B x x := Real.sq_sqrt (neg_pos.2 hx).le
  have hs0 : √(-B x x) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hx)).ne'
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  linarith

end LinearMap.BilinForm
