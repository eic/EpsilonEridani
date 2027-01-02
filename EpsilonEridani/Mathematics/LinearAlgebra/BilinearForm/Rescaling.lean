/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Rescaling a vector to a prescribed value of a real bilinear form

For a real bilinear form `B`, a vector `v` with `B v v ≠ 0` and a number `c` with `c / B v v ≥ 0`,
rescaling `v` by `√(c / B v v)` gives it the value `c`. With `c = B u u` this equalizes the norms of
two non-null spectator directions `u` and `v` of a Minkowski form whose norms have the same sign.
With `c = -1` a vector `x` of negative square, such as a spacelike vector in the signature
`(+,-,-,-)`, is rescaled by `(√(-B x x))⁻¹` to square `-1`.

## Main statements

* `LinearMap.BilinForm.apply_smul_sqrt_div_self`:
  `B (√(c / B v v) • v) (√(c / B v v) • v) = c`.
* `LinearMap.BilinForm.apply_inv_sqrt_neg_smul_self`: a vector `x` with `B x x < 0`, divided by
  `√(-B x x)`, has square `-1`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Rescaling `v` by `√(c / B v v)` gives it the value `c` of `B`, when that ratio is
non-negative. -/
lemma apply_smul_sqrt_div_self (B : BilinForm ℝ V) {v : V} {c : ℝ} (hv : B v v ≠ 0)
    (h : 0 ≤ c / B v v) :
    B (√(c / B v v) • v) (√(c / B v v) • v) = c := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt h, div_mul_cancel₀ _ hv]

/-- A vector `x` of negative square, divided by `√(-B x x)`, has square `-1`. -/
theorem apply_inv_sqrt_neg_smul_self (B : BilinForm ℝ V) {x : V} (hx : B x x < 0) :
    B ((√(-B x x))⁻¹ • x) ((√(-B x x))⁻¹ • x) = -1 := by
  have hc : -1 / B x x = (-B x x)⁻¹ := by rw [inv_neg, neg_div, one_div]
  have h := B.apply_smul_sqrt_div_self (c := -1) hx.ne
    (div_nonneg_of_nonpos (by norm_num) hx.le)
  rwa [hc, Real.sqrt_inv] at h

end LinearMap.BilinForm
