/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Symmetric bilinear forms: slot exchange and sum-difference contractions

For a symmetric bilinear form `S` and an alternating form `A`, exchanging the two slots of
`S + c • A` reverses only the alternating term. Consequently, when `2` is invertible, the
symmetric part `(X + X.flip) / 2` of `X = S + c • A` is `S` and its antisymmetric part
`(X - X.flip) / 2` is `c • A`. In the hadronic and leptonic tensors of deep inelastic scattering
this is the split into the parity-even and parity-odd structures.

For a symmetric `B`, the file also contracts the difference `b - a` of two vectors with their
sum `a + b`, giving the difference `B b b - B a a` of the values, and with a combination
`x (a + b) + y (b - a)` of their sum and difference. When `B a a = B b b` the sum is orthogonal
to the difference, so such a combination is orthogonal to `b - a` exactly when `y = 0`, provided
`b - a` is not null and `R` has no zero divisors.

## Main statements

* `LinearMap.BilinForm.flip_add_smul_of_isSymm_of_isAlt`: `(S + c • A).flip = S - c • A`.
* `LinearMap.BilinForm.inv_two_smul_add_flip_of_isSymm_of_isAlt`,
  `LinearMap.BilinForm.inv_two_smul_sub_flip_of_isSymm_of_isAlt`: the symmetric and
  antisymmetric parts of `S + c • A` are `S` and `c • A`.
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

variable {M : Type*} [AddCommGroup M]

section CommRing

variable {R : Type*} [CommRing R] [Module R M]

/-- Exchanging the slots of a symmetric form plus a multiple of an alternating form reverses
only the alternating term. -/
lemma flip_add_smul_of_isSymm_of_isAlt {S A : BilinForm R M} (hS : S.IsSymm) (hA : A.IsAlt)
    (c : R) : (S + c • A).flip = S - c • A :=
  LinearMap.ext₂ fun v w => by simp [hS.eq w v, ← hA.neg_eq v w, sub_eq_add_neg]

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

end CommRing

section Field

variable {R : Type*} [Field R] [NeZero (2 : R)] [Module R M]

/-- The symmetric part of a symmetric form plus a multiple of an alternating form is the
symmetric form. -/
lemma inv_two_smul_add_flip_of_isSymm_of_isAlt {S A : BilinForm R M} (hS : S.IsSymm)
    (hA : A.IsAlt) (c : R) : (2 : R)⁻¹ • (S + c • A + (S + c • A).flip) = S := by
  have h : S + c • A + (S - c • A) = (2 : R) • S := by module
  rw [flip_add_smul_of_isSymm_of_isAlt hS hA, h, inv_smul_smul₀ two_ne_zero]

/-- The antisymmetric part of a symmetric form plus a multiple of an alternating form is the
alternating term. -/
lemma inv_two_smul_sub_flip_of_isSymm_of_isAlt {S A : BilinForm R M} (hS : S.IsSymm)
    (hA : A.IsAlt) (c : R) : (2 : R)⁻¹ • (S + c • A - (S + c • A).flip) = c • A := by
  have h : S + c • A - (S - c • A) = (2 : R) • (c • A) := by module
  rw [flip_add_smul_of_isSymm_of_isAlt hS hA, h, inv_smul_smul₀ two_ne_zero]

end Field

end LinearMap.BilinForm
