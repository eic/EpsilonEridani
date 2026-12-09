/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Module

/-!
# Symmetric and antisymmetric parts of bilinear forms, and raising an index

For a symmetric bilinear form `S` and an alternating form `A`, exchanging the two slots of
`S + c • A` reverses only the alternating term. Consequently, when `2` is invertible, the
symmetric part `(X + X.flip) / 2` of `X = S + c • A` is `S` and its antisymmetric part
`(X - X.flip) / 2` is `c • A`. In the hadronic and leptonic tensors of deep inelastic scattering
this is the split into the parity-even and parity-odd structures.

Mathlib's `LinearMap.BilinForm.symmCompOfNondegenerate B₁ B₂ hB₂` raises the second index of a
bilinear form `B₁` against a nondegenerate bilinear form `B₂`: the endomorphism `E` with
`B₂ (E u) v = B₁ u v` for all `u` and `v`, which exists and is unique because a nondegenerate
form identifies `V` with its dual. Raising an alternating form gives an antisymmetric
endomorphism. This is the combinator behind `AlternatingMap.bilinMapRaise`.

## Main statements

* `LinearMap.BilinForm.flip_add_smul_of_isSymm_of_isAlt`: `(S + c • A).flip = S - c • A`.
* `LinearMap.BilinForm.inv_two_smul_add_flip_of_isSymm_of_isAlt`,
  `LinearMap.BilinForm.inv_two_smul_sub_flip_of_isSymm_of_isAlt`: the symmetric and
  antisymmetric parts of `S + c • A` are `S` and `c • A`.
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

/-- Exchanging the slots of a symmetric form plus a multiple of an alternating form reverses
only the alternating term. -/
lemma flip_add_smul_of_isSymm_of_isAlt {S A : BilinForm R M} (hS : S.IsSymm) (hA : A.IsAlt)
    (c : R) : (S + c • A).flip = S - c • A :=
  LinearMap.ext₂ fun v w => by simp [hS.eq w v, ← hA.neg_eq v w, sub_eq_add_neg]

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
