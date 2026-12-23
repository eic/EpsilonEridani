/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Symmetric bilinear forms: slot exchange, sum-difference contractions, and raising an index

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

Mathlib's `LinearMap.BilinForm.symmCompOfNondegenerate B₁ B₂ hB₂` raises the second index of a
bilinear form `B₁` against a nondegenerate bilinear form `B₂`: the endomorphism `E` with
`B₂ (E u) v = B₁ u v` for all `u` and `v`, which exists and is unique because a nondegenerate
form identifies `V` with its dual. Raising an alternating form gives an antisymmetric
endomorphism. This is the combinator behind `AlternatingMap.bilinMapRaise`.

## Main statements

* `LinearMap.BilinForm.isOrthogonal_of_isometryEquiv`: an isometric equivalence of the
  quadratic form of a symmetric bilinear form preserves the bilinear form when multiplication
  by two is injective.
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
* `LinearMap.BilinForm.eq_symmCompOfNondegenerate_iff`:
  `B₁.symmCompOfNondegenerate B₂ hB₂ u` is the unique vector `w` with `B₂ w v = B₁ u v` for
  every `v`.
* `LinearMap.BilinForm.zero_symmCompOfNondegenerate`,
  `LinearMap.BilinForm.neg_symmCompOfNondegenerate`,
  `LinearMap.BilinForm.smul_symmCompOfNondegenerate`: raising the second index is compatible with
  the zero form, negation and scaling of the raised form.
* `LinearMap.BilinForm.IsAlt.symmCompOfNondegenerate_apply_swap`,
  `LinearMap.BilinForm.IsAlt.isSkewAdjoint_symmCompOfNondegenerate`: raising the second index of
  an alternating form gives an endomorphism `E` with `B₂ (E u) v = -B₂ (E v) u`, skew-adjoint for
  a symmetric `B₂`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {M : Type*} [AddCommGroup M]

section CommRing

variable {R : Type*} [CommRing R] [Module R M]

/-- An isometric equivalence of the quadratic form of a symmetric bilinear form preserves
the bilinear form if multiplication by two is injective. -/
lemma isOrthogonal_of_isometryEquiv {g : BilinForm R M} (h2 : IsLeftRegular (2 : R))
    (hSymm : g.IsSymm) (e : g.toQuadraticMap.IsometryEquiv g.toQuadraticMap) :
    g.IsOrthogonal e.toLinearEquiv.toLinearMap := by
  apply LinearMap.isOrthogonal_of_forall_apply_same _ h2 (isSymm_iff.mp hSymm)
  intro x
  simpa only [LinearEquiv.coe_toLinearMap, QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
    LinearMap.BilinMap.toQuadraticMap_apply] using e.map_app x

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

section Nondegenerate

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The characterisation of `B₁.symmCompOfNondegenerate B₂ hB₂ u`: it is the unique vector `w`
with `B₂ w v = B₁ u v` for every `v`. -/
theorem eq_symmCompOfNondegenerate_iff (B₁ : BilinForm K V) {B₂ : BilinForm K V}
    (hB₂ : B₂.Nondegenerate) {u w : V} :
    w = B₁.symmCompOfNondegenerate B₂ hB₂ u ↔ ∀ v, B₂ w v = B₁ u v := by
  constructor
  · rintro rfl v
    exact symmCompOfNondegenerate_left_apply _ hB₂ v u
  · intro h
    refine (B₂.toDual hB₂).injective (LinearMap.ext fun v => ?_)
    rw [toDual_def, toDual_def, h, symmCompOfNondegenerate_left_apply]

/-- Raising the second index of the zero form gives the zero endomorphism. -/
@[simp]
theorem zero_symmCompOfNondegenerate {B₂ : BilinForm K V} (hB₂ : B₂.Nondegenerate) :
    (0 : BilinForm K V).symmCompOfNondegenerate B₂ hB₂ = 0 :=
  LinearMap.ext fun u => ((eq_symmCompOfNondegenerate_iff _ hB₂).2 fun v => by simp).symm

/-- Raising the second index commutes with negating the form. -/
@[simp]
theorem neg_symmCompOfNondegenerate (B₁ : BilinForm K V) {B₂ : BilinForm K V}
    (hB₂ : B₂.Nondegenerate) :
    (-B₁).symmCompOfNondegenerate B₂ hB₂ = -B₁.symmCompOfNondegenerate B₂ hB₂ :=
  LinearMap.ext fun u => ((eq_symmCompOfNondegenerate_iff _ hB₂).2 fun v => by simp).symm

/-- Raising the second index commutes with scaling the form. -/
@[simp]
theorem smul_symmCompOfNondegenerate (c : K) (B₁ : BilinForm K V) {B₂ : BilinForm K V}
    (hB₂ : B₂.Nondegenerate) :
    (c • B₁).symmCompOfNondegenerate B₂ hB₂ = c • B₁.symmCompOfNondegenerate B₂ hB₂ :=
  LinearMap.ext fun u => ((eq_symmCompOfNondegenerate_iff _ hB₂).2 fun v => by simp).symm

/-- Raising the second index of an alternating form `B₁` against `B₂` gives an endomorphism `E`
with `B₂ (E u) v = -B₂ (E v) u`. -/
theorem IsAlt.symmCompOfNondegenerate_apply_swap {B₁ : BilinForm K V} (hB₁ : B₁.IsAlt)
    {B₂ : BilinForm K V} (hB₂ : B₂.Nondegenerate) (u v : V) :
    B₂ (B₁.symmCompOfNondegenerate B₂ hB₂ u) v = -B₂ (B₁.symmCompOfNondegenerate B₂ hB₂ v) u := by
  rw [symmCompOfNondegenerate_left_apply, symmCompOfNondegenerate_left_apply, hB₁.neg_eq]

/-- Raising the second index of an alternating form `B₁` against a symmetric nondegenerate form
`B₂` gives an endomorphism that is skew-adjoint for `B₂`. -/
theorem IsAlt.isSkewAdjoint_symmCompOfNondegenerate {B₁ : BilinForm K V} (hB₁ : B₁.IsAlt)
    {B₂ : BilinForm K V} (hB₂ : B₂.Nondegenerate) (hB₂' : B₂.IsSymm) :
    B₂.IsSkewAdjoint (B₁.symmCompOfNondegenerate B₂ hB₂) := by
  intro u v
  rw [Pi.neg_apply, map_neg, hB₂'.eq u, ← hB₁.symmCompOfNondegenerate_apply_swap]

end Nondegenerate

end LinearMap.BilinForm
