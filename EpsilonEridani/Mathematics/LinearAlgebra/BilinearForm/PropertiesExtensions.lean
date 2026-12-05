/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Module

/-!
# Symmetric and antisymmetric parts of a symmetric plus an alternating form

For a symmetric bilinear form `S` and an alternating form `A`, exchanging the two slots of
`S + c • A` reverses only the alternating term. Consequently, when `2` is invertible, the
symmetric part `(X + X.flip) / 2` of `X = S + c • A` is `S` and its antisymmetric part
`(X - X.flip) / 2` is `c • A`. In the hadronic and leptonic tensors of deep inelastic scattering
this is the split into the parity-even and parity-odd structures.

## Main statements

* `LinearMap.BilinForm.flip_add_smul_of_isSymm_of_isAlt`: `(S + c • A).flip = S - c • A`.
* `LinearMap.BilinForm.inv_two_smul_add_flip_of_isSymm_of_isAlt`,
  `LinearMap.BilinForm.inv_two_smul_sub_flip_of_isSymm_of_isAlt`: the symmetric and
  antisymmetric parts of `S + c • A` are `S` and `c • A`.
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

end LinearMap.BilinForm
