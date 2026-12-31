/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Fermions.Dirac.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Extensions of the Dirac fermions

The space `Fermion.Dirac` of Dirac spinors is finite-dimensional over `ℂ`, as witnessed by
Physlib's chiral basis `Fermion.Dirac.chiralBasis`, and has dimension four (`finrank_eq_four`).
Exposing this as an instance lets the
`finrank` and `trace` API of Mathlib apply to Dirac spinors and their endomorphisms without
re-deriving it. The chiral basis also gives the coordinate formula and two conjugate-linear
equivalences on Dirac endomorphisms: the adjoint and the entrywise complex conjugation. The latter
is the entrywise complex conjugation in the Dirac representation too (`endEquivMatrix_chiralConj`).
-/

public section

namespace Fermion
namespace Dirac

/-- The Dirac spinors form a finite-dimensional complex vector space, with the chiral basis. -/
instance : Module.Finite ℂ Dirac :=
  .of_basis chiralBasis

/-- The Dirac spinors form a four-dimensional complex vector space. -/
@[simp]
theorem finrank_eq_four : Module.finrank ℂ Dirac = 4 := by
  rw [Module.finrank_eq_card_basis chiralBasis, Fintype.card_fin]

end Dirac
end Fermion

namespace EpsilonEridani

open Fermion Fermion.Dirac Matrix

/-- The matrix of a Dirac endomorphism in the Dirac representation has rank equal to the
dimension of its image. -/
theorem rank_endEquivMatrix (f : Module.End ℂ Dirac) :
    (endEquivMatrix f).rank = Module.finrank ℂ (LinearMap.range f) := by
  rw [endEquivMatrix, AlgEquiv.trans_apply, LinearMap.toMatrixAlgEquiv_eq_toMatrix,
    LinearMap.rank_toMatrix]
  rw [LinearEquiv.conjAlgEquiv_apply, ← LinearMap.comp_assoc, ← LinearEquiv.conj_apply,
    LinearEquiv.range_conj, LinearEquiv.finrank_map_eq]

/-- The Weyl decomposition exhibits a nonzero space of Dirac spinors. -/
instance : Nontrivial Dirac :=
  decomposeEquiv.nontrivial

/-- The Weyl decomposition sends a Dirac constructor to the pair of its components. -/
@[simp] theorem decomposeLinEquiv_apply_mk (l : LeftHandedWeyl) (r : DualRightHandedWeyl) :
    decomposeLinEquiv ⟨l, r⟩ = (l, r) := rfl

/-- The inverse Weyl decomposition assembles the two components into a Dirac spinor. -/
@[simp] theorem decomposeLinEquiv_symm_apply (p : LeftHandedWeyl × DualRightHandedWeyl) :
    decomposeLinEquiv.symm p = ⟨p.1, p.2⟩ := rfl

/-- The chiral coordinate of a Dirac endomorphism is the corresponding row of its matrix. -/
theorem _root_.Module.End.chiralBasis_coord_comp (A : Module.End ℂ Dirac) (i : Fin 4) :
    chiralBasis.coord i ∘ₗ A =
      ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j • chiralBasis.coord j := by
  apply chiralBasis.ext
  intro j
  simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply, Finsupp.single_apply]

/-- The conjugate-linear adjoint equivalence on Dirac endomorphisms for the Hermitian
product in which the chiral basis is orthonormal. It is the ordinary conjugate transpose in
that basis, with no `γ⁰` factors. -/
noncomputable def chiralAdjoint : Module.End ℂ Dirac ≃ₗ⋆[ℂ] Module.End ℂ Dirac :=
  ((LinearMap.toMatrix chiralBasis chiralBasis).trans
    (Matrix.conjTransposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ)).trans
    (LinearMap.toMatrix chiralBasis chiralBasis).symm

/-- In the chiral basis the adjoint is represented by the conjugate transpose. -/
@[simp]
theorem _root_.Module.End.toMatrix_chiralAdjoint (A : Module.End ℂ Dirac) :
    LinearMap.toMatrix chiralBasis chiralBasis (chiralAdjoint A) =
      (LinearMap.toMatrix chiralBasis chiralBasis A)ᴴ := by
  simp [chiralAdjoint]

/-- The chiral adjoint is involutive. -/
@[simp]
theorem _root_.Module.End.chiralAdjoint_chiralAdjoint (A : Module.End ℂ Dirac) :
    chiralAdjoint (chiralAdjoint A) = A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp

@[simp]
theorem chiralAdjoint_one : chiralAdjoint (1 : Module.End ℂ Dirac) = 1 := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp [LinearMap.toMatrix_one]

@[simp]
theorem chiralAdjoint_smul (c : ℂ) (A : Module.End ℂ Dirac) :
    chiralAdjoint (c • A) = (star c) • chiralAdjoint A :=
  map_smulₛₗ chiralAdjoint c A

@[simp]
theorem _root_.Module.End.chiralAdjoint_mul (A B : Module.End ℂ Dirac) :
    chiralAdjoint (A * B) = chiralAdjoint B * chiralAdjoint A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp [LinearMap.toMatrix_mul]

/-- The conjugate-linear complex conjugation of Dirac endomorphisms in the chiral basis: the
endomorphism whose chiral matrix is the entrywise complex conjugate. It is the composite of the
chiral adjoint with the chiral transpose, and it is how the spin insertion of a bilinear
transforms under an antiunitary symmetry that conjugates the chiral components of the field. -/
noncomputable def chiralConj : Module.End ℂ Dirac ≃ₗ⋆[ℂ] Module.End ℂ Dirac :=
  (((LinearMap.toMatrix chiralBasis chiralBasis).trans
    (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ)).trans
    (Matrix.conjTransposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ)).trans
    (LinearMap.toMatrix chiralBasis chiralBasis).symm

/-- In the chiral basis the conjugation is represented by the entrywise complex conjugate. -/
@[simp]
theorem _root_.Module.End.toMatrix_chiralConj (A : Module.End ℂ Dirac) :
    LinearMap.toMatrix chiralBasis chiralBasis (chiralConj A) =
      (LinearMap.toMatrix chiralBasis chiralBasis A).map (starRingEnd ℂ) := by
  ext i j
  simp [chiralConj]

/-- The change from the chiral to the Dirac basis is real, so the complex conjugation of
endomorphisms in the chiral basis is the entrywise conjugation in the Dirac representation. -/
theorem endEquivMatrix_chiralConj (A : Module.End ℂ Dirac) :
    endEquivMatrix (chiralConj A) = (endEquivMatrix A).map (starRingEnd ℂ) := by
  rw [endEquivMatrix_apply, endEquivMatrix_apply, Module.End.toMatrix_chiralConj,
    Matrix.map_mul, Matrix.map_mul]
  congr 1
  on_goal 1 => congr 1
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- The chiral conjugation is involutive. -/
@[simp]
theorem _root_.Module.End.chiralConj_chiralConj (A : Module.End ℂ Dirac) :
    chiralConj (chiralConj A) = A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  ext i j
  simp

@[simp]
theorem chiralConj_one : chiralConj (1 : Module.End ℂ Dirac) = 1 := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  ext i j
  simp [LinearMap.toMatrix_one, Matrix.one_apply, apply_ite]

@[simp]
theorem chiralConj_smul (c : ℂ) (A : Module.End ℂ Dirac) :
    chiralConj (c • A) = (star c) • chiralConj A :=
  map_smulₛₗ chiralConj c A

/-- The chiral conjugation is multiplicative. -/
@[simp]
theorem _root_.Module.End.chiralConj_mul (A B : Module.End ℂ Dirac) :
    chiralConj (A * B) = chiralConj A * chiralConj B := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  ext i j
  simp [LinearMap.toMatrix_mul, Matrix.mul_apply]

/-- The chiral conjugation commutes with the chiral adjoint. -/
@[simp]
theorem _root_.Module.End.chiralConj_chiralAdjoint (A : Module.End ℂ Dirac) :
    chiralConj (chiralAdjoint A) = chiralAdjoint (chiralConj A) := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  ext i j
  simp

end EpsilonEridani
