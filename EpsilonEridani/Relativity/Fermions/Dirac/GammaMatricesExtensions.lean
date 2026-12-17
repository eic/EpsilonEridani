/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Fermions.Dirac.GammaMatrices
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Extensions of Clifford multiplication on Dirac spinors

Three consequences of Physlib's Clifford relation `Fermion.Dirac.gammaMatrix_anticomm`,
`/v /w + /w /v = 2 (v · w)`, where `/v` is `Fermion.Dirac.gammaMatrix v`:

* Clifford multiplication by Minkowski-orthogonal vectors anticommutes,
  `v · w = 0 → /v /w = -(/w /v)`
  (`gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero`);
* Clifford multiplication by a null vector squares to zero, `v · v = 0 → /v /v = 0`
  (`gammaMatrix_mul_self_eq_zero_of_minkowskiProduct_self_eq_zero`);
* the Dirac operator factorises the Klein–Gordon operator, `(/v + m)(/v - m) = v · v - m²`
  (`gammaMatrix_add_smul_one_mul_gammaMatrix_sub_smul_one`).

For the vector bilinear, `EpsilonEridani.vectorSpinInsertion` gives the real-linear map
`v ↦ γ⁰ /v`, whose matrix in the chiral basis is Hermitian.
-/

public section

namespace Fermion.Dirac

open scoped Lorentz.Vector

/-- Clifford multiplication by Minkowski-orthogonal vectors anticommutes. -/
theorem gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero
    {v w : Lorentz.Vector} (h : ⟪v, w⟫ₘ = 0) :
    gammaMatrix v * gammaMatrix w = -(gammaMatrix w * gammaMatrix v) :=
  eq_neg_of_add_eq_zero_left (by simp [gammaMatrix_anticomm, h])

/-- Clifford multiplication by a null vector squares to zero. -/
theorem gammaMatrix_mul_self_eq_zero_of_minkowskiProduct_self_eq_zero {v : Lorentz.Vector}
    (h : ⟪v, v⟫ₘ = 0) : gammaMatrix v * gammaMatrix v = 0 := by
  simp [gammaMatrix_mul_self, h]

/-- The Dirac operator factorises the Klein–Gordon operator, `(/v + m)(/v - m) = v · v - m²`. -/
theorem gammaMatrix_add_smul_one_mul_gammaMatrix_sub_smul_one (v : Lorentz.Vector) (m : ℝ) :
    (gammaMatrix v + m • 1) * (gammaMatrix v - m • 1) =
      (⟪v, v⟫ₘ - m ^ 2) • (1 : Module.End ℂ Dirac) := by
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    gammaMatrix_mul_self]
  module

end Fermion.Dirac

namespace EpsilonEridani

open Fermion Fermion.Dirac Matrix

/-- The chiral coordinate of a Dirac endomorphism is the corresponding row of its matrix. -/
theorem chiralBasis_coord_comp (A : Module.End ℂ Dirac) (i : Fin 4) :
    chiralBasis.coord i ∘ₗ A =
      ∑ j, LinearMap.toMatrix chiralBasis chiralBasis A i j • chiralBasis.coord j := by
  apply chiralBasis.ext
  intro j
  simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply, Finsupp.single_apply]

/-- The adjoint of a Dirac endomorphism for the Hermitian product in which the chiral basis
is orthonormal. -/
noncomputable def chiralAdjoint (A : Module.End ℂ Dirac) : Module.End ℂ Dirac :=
  Matrix.toLin chiralBasis chiralBasis (LinearMap.toMatrix chiralBasis chiralBasis A)ᴴ

@[simp]
theorem chiralAdjoint_toMatrix (A : Module.End ℂ Dirac) :
    LinearMap.toMatrix chiralBasis chiralBasis (chiralAdjoint A) =
      (LinearMap.toMatrix chiralBasis chiralBasis A)ᴴ :=
  LinearMap.toMatrix_toLin _ _ _

/-- The chiral adjoint is involutive. -/
@[simp]
theorem chiralAdjoint_chiralAdjoint (A : Module.End ℂ Dirac) :
    chiralAdjoint (chiralAdjoint A) = A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp

@[simp]
theorem chiralAdjoint_zero : chiralAdjoint (0 : Module.End ℂ Dirac) = 0 := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp

@[simp]
theorem chiralAdjoint_one : chiralAdjoint (1 : Module.End ℂ Dirac) = 1 := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp [LinearMap.toMatrix_one]

@[simp]
theorem chiralAdjoint_add (A B : Module.End ℂ Dirac) :
    chiralAdjoint (A + B) = chiralAdjoint A + chiralAdjoint B := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp

@[simp]
theorem chiralAdjoint_smul (c : ℂ) (A : Module.End ℂ Dirac) :
    chiralAdjoint (c • A) = (star c) • chiralAdjoint A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp

@[simp]
theorem chiralAdjoint_mul (A B : Module.End ℂ Dirac) :
    chiralAdjoint (A * B) = chiralAdjoint B * chiralAdjoint A := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  simp [LinearMap.toMatrix_mul]

/-- The spin endomorphism `γ⁰ γ·v` used in the vector bilinear. -/
noncomputable def vectorSpinInsertion : Lorentz.Vector →ₗ[ℝ] Module.End ℂ Dirac :=
  (LinearMap.mulLeft ℝ (gamma (Sum.inl 0))).comp gammaMatrix

theorem vectorSpinInsertion_apply (v : Lorentz.Vector) :
    vectorSpinInsertion v = gamma (Sum.inl 0) * gammaMatrix v := (rfl)

/-- A real rescaling of the vector rescales its spin insertion by the corresponding complex
scalar. -/
theorem vectorSpinInsertion_smul (c : ℝ) (v : Lorentz.Vector) :
    vectorSpinInsertion (c • v) = (c : ℂ) • vectorSpinInsertion v := by
  rw [map_smul, Complex.coe_smul]

/-- The chiral matrix of the time gamma interchanges the left and right Weyl components. -/
theorem gamma_inl_zero_toMatrix :
    LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0)) =
      (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  have ht : gammaMatrix (Lorentz.Vector.basis (Sum.inl 0)) = gamma (Sum.inl 0) := by
    simp [gammaMatrix_basis]
  rw [← ht, gammaMatrix_toMatrix]
  simp [Lorentz.Vector.basis_apply, PauliMatrix.pauliMatrix_inl_zero_eq_one]

/-- The chiral matrix of `γ⁰ γ·v` is Hermitian for every real Lorentz vector `v`. -/
theorem isHermitian_vectorSpinInsertion (v : Lorentz.Vector) :
    (LinearMap.toMatrix chiralBasis chiralBasis (vectorSpinInsertion v)).IsHermitian := by
  rw [vectorSpinInsertion_apply, LinearMap.toMatrix_mul, gamma_inl_zero_toMatrix,
    gammaMatrix_toMatrix, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [zero_mul, one_mul, zero_add, add_zero]
  apply IsHermitian.submatrix
  simp [IsHermitian, fromBlocks_conjTranspose, conjTranspose_sum, conjTranspose_smul,
    PauliMatrix.pauliMatrix_selfAdjoint]

/-- The vector insertion is fixed by the chiral adjoint. -/
@[simp]
theorem chiralAdjoint_vectorSpinInsertion (v : Lorentz.Vector) :
    chiralAdjoint (vectorSpinInsertion v) = vectorSpinInsertion v := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [chiralAdjoint_toMatrix, (isHermitian_vectorSpinInsertion v).eq]

end EpsilonEridani
