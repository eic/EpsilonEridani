/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ring

/-!
# The value of a bilinear form on shifted vectors

For a bilinear form `B` over a commutative ring, the value `B (x - a u) (y - b u)` on a pair of
vectors each shifted along a common vector `u` is expanded bilinearly. As special cases, the value
`B (u - z v) (u - z v)` of the difference with a rescaled second vector is expanded about the value
`B (u - v) (u - v)` of the plain difference, and likewise for `B (z u - v) (z u - v)`. These three
shifted-vector expansions need no symmetry of `B` and no condition on `B u u` or `B v v`.

For a *symmetric* `B`, the file also contracts the difference `b - a` of two vectors with their
sum `a + b`, giving the difference `B b b - B a a` of the values, and with a combination
`x (a + b) + y (b - a)` of their sum and difference. When `B a a = B b b` the sum is orthogonal
to the difference, so such a combination is orthogonal to `b - a` exactly when `y = 0`, provided
`b - a` is not null and `R` has no zero divisors.

In the kinematics of radiative deep inelastic scattering the special cases give the virtuality
`-(z k - k')²` after collinear emission of the fraction `1 - z` of a lepton momentum, in terms of
the virtuality `-(k - k')²` computed from the lepton momenta before the emission.

## Main statements

* `LinearMap.BilinForm.apply_sub_smul_sub_smul`:
  `B (x - a u) (y - b u) = B x y - b B x u - a B u y + a b B u u`.
* `LinearMap.BilinForm.apply_sub_smul_self`:
  `B (u - z v) (u - z v) = z B (u - v) (u - v) + (1 - z) (B u u - z B v v)`.
* `LinearMap.BilinForm.apply_smul_sub_self`:
  `B (z u - v) (z u - v) = z B (u - v) (u - v) + (1 - z) (B v v - z B u u)`.
* `LinearMap.BilinForm.apply_sub_left_smul_add_add_smul_sub`: for symmetric `B`,
  `B (b - a) (x (a + b) + y (b - a)) = x (B b b - B a a) + y B (b - a) (b - a)`; for momenta `a`,
  `b` of equal mass the sum `a + b` is orthogonal to the difference `b - a`.
* `LinearMap.BilinForm.apply_sub_left_add_right`: for symmetric `B`,
  `B (b - a) (a + b) = B b b - B a a`.
* `LinearMap.BilinForm.apply_sub_left_add_right_eq_zero`: for symmetric `B` and `B a a = B b b`,
  `B (b - a) (a + b) = 0`.
* `LinearMap.BilinForm.eq_zero_of_apply_sub_left_smul_add_add_smul_sub_eq_zero`: for symmetric
  `B`, `B a a = B b b` and `B (b - a) (b - a) ≠ 0`, if `B (b - a) (x (a + b) + y (b - a)) = 0`
  then `y = 0`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Expansion of a bilinear form on a pair of vectors each shifted along `u`. -/
theorem apply_sub_smul_sub_smul (B : BilinForm R M) (u x y : M) (a b : R) :
    B (x - a • u) (y - b • u) = B x y - b * B x u - a * B u y + a * b * B u u := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The expansion of `B (u - z v) (u - z v)` about `B (u - v) (u - v)`. -/
theorem apply_sub_smul_self (B : BilinForm R M) (u v : M) (z : R) :
    B (u - z • v) (u - z • v) = z * B (u - v) (u - v) + (1 - z) * (B u u - z * B v v) := by
  have h := apply_sub_smul_sub_smul B v u u 1 1
  rw [one_smul] at h
  rw [apply_sub_smul_sub_smul, h]
  ring

/-- The expansion of `B (z u - v) (z u - v)` about `B (u - v) (u - v)`. -/
theorem apply_smul_sub_self (B : BilinForm R M) (u v : M) (z : R) :
    B (z • u - v) (z • u - v) = z * B (u - v) (u - v) + (1 - z) * (B v v - z * B u u) := by
  rw [← neg_sub v (z • u), ← neg_sub v u]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  exact apply_sub_smul_self B v u z

/-- Contraction of a combination of the sum and difference of two vectors with their difference,
for a symmetric form: `(b - a) · (x (a + b) + y (b - a)) = x (b² - a²) + y (b - a)²`. -/
theorem apply_sub_left_smul_add_add_smul_sub (B : BilinForm R M) (hSymm : B.IsSymm) (a b : M)
    (x y : R) :
    B (b - a) (x • (a + b) + y • (b - a)) = x * (B b b - B a a) + y * B (b - a) (b - a) := by
  have h : B b a = B a b := hSymm.eq b a
  simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul]
  rw [h]
  ring

/-- For a symmetric form, the difference `b - a` of two vectors contracts with their sum `a + b`
to the difference `B b b - B a a` of the values: `(b - a) · (a + b) = b² - a²`. -/
theorem apply_sub_left_add_right (B : BilinForm R M) (hSymm : B.IsSymm) (a b : M) :
    B (b - a) (a + b) = B b b - B a a := by
  have h := B.apply_sub_left_smul_add_add_smul_sub hSymm a b 1 0
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul] at h
  exact h

/-- For a symmetric form and two vectors of equal value, `B a a = B b b`, the sum `a + b` is
`B`-orthogonal to the difference `b - a`. -/
theorem apply_sub_left_add_right_eq_zero (B : BilinForm R M) (hSymm : B.IsSymm) {a b : M}
    (h : B a a = B b b) : B (b - a) (a + b) = 0 := by
  rw [B.apply_sub_left_add_right hSymm, h, sub_self]

/-- For a symmetric form, two vectors of equal value, `B a a = B b b`, and a non-null difference
`b - a`, a combination `x (a + b) + y (b - a)` that is `B`-orthogonal to `b - a` has no
difference component: `y = 0`. -/
theorem eq_zero_of_apply_sub_left_smul_add_add_smul_sub_eq_zero [NoZeroDivisors R]
    (B : BilinForm R M) (hSymm : B.IsSymm) {a b : M} {x y : R} (h : B a a = B b b)
    (hba : B (b - a) (b - a) ≠ 0) (hxy : B (b - a) (x • (a + b) + y • (b - a)) = 0) : y = 0 := by
  rw [B.apply_sub_left_smul_add_add_smul_sub hSymm, h, sub_self, mul_zero, zero_add] at hxy
  exact (mul_eq_zero.mp hxy).resolve_right hba

end LinearMap.BilinForm
