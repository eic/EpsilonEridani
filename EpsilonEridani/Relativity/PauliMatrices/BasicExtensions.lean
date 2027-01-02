/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.PauliMatrices.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import EpsilonEridani.Mathematics.Analysis.Matrix.Hermitian
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Physlib.Relativity.PauliMatrices.SelfAdjoint
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew

/-!
# The spatial Pauli matrices: the sum of their squares and the Pauli vector `a · σ`

Each Pauli matrix squares to the identity (`PauliMatrix.pauliMatrix_mul_self`), so the three
spatial Pauli matrices `σ1, σ2, σ3`, which are `pauliMatrix (Sum.inr i)` for `i = 0, 1, 2`,
satisfy `σ1 σ1 + σ2 σ2 + σ3 σ3 = 3`. This is the matrix form of the Casimir of the fundamental
representation of `su(2)`: the spin operators `σᵢ / 2` give `s (s + 1) = 3/4` for `s = 1/2`.

For a real three-vector `a`, the matrix `a · σ = PauliMatrix.vectorMatrix a` is real-linear in
`a` (`vectorMatrix_add`, `vectorMatrix_smul`, `vectorMatrix_zero`, `vectorMatrix_neg`,
`vectorMatrix_sub`), Hermitian and traceless. Acting on `ℂ² = EuclideanSpace ℂ (Fin 2)` through
`Matrix.toEuclideanLin`, it is a self-adjoint operator that squares to `(a · a) 1` and whose
commutators are those of `PauliMatrix.vectorMatrix_commutator`; its tensor lifts `(a · σ) ⊗ 1`,
`1 ⊗ (a · σ)` and `(a · σ) ⊗ (b · σ)` square to scalars as well. Its determinant is `-(a · a)`,
so the tensor square `(a · σ) ⊗ (a · σ)` acts by `-(a · a)` on the antisymmetric part of
`ℂ² ⊗ ℂ²` (`PauliMatrix.tensorProductMap_toEuclideanLin_vectorMatrix_mul_one_sub_comm`, in
`EpsilonEridani.Relativity.PauliMatrices.SelfAdjointExtensions`).

## Main results

* `PauliMatrix.transpose_mul_σ2_mul`: congruence by a complex two-by-two matrix scales `σ2`
  by its determinant.
* `PauliMatrix.sum_pauliMatrix_inr_mul_self`: `σ1 σ1 + σ2 σ2 + σ3 σ3 = 3`.
* `PauliMatrix.vectorMatrix_add`, `PauliMatrix.vectorMatrix_smul`: `a · σ` is real-linear in `a`.
* `PauliMatrix.sum_smul_pauliMatrix_eq`: `∑ μ, w μ σ^μ = w⁰ + 𝐰 · σ` for a real four-tuple `w`.
* `PauliMatrix.vectorMatrix_single`: `eᵢ · σ = σᵢ` for the standard basis vector `eᵢ`.
* `EpsilonEridani.vectorMatrix_mul_vectorMatrix_mul_self`: the product of `b · σ` with
  `a · σ` on both sides is a linear combination of the two Pauli vectors.
* `PauliMatrix.conjTranspose_vectorMatrix`, `PauliMatrix.trace_vectorMatrix`: `a · σ` is
  Hermitian and traceless.
* `PauliMatrix.trace_half_smul_one_add_vectorMatrix`,
  `PauliMatrix.trace_pauliMatrix_mul_half_smul_one_add_vectorMatrix`: the matrix `(1 + a · σ) / 2`
  has trace one, and its trace against `σᵢ` is `aᵢ`.
* `PauliMatrix.det_vectorMatrix`: `det (a · σ) = -(a · a)`.
* `PauliMatrix.det_smul_one_add_vectorMatrix`: `det (c + a · σ) = c² - a · a`.
* `PauliMatrix.charpoly_smul_one_add_vectorMatrix_of_sq_eq`: the characteristic polynomial of
  `c + a · σ` is `(X - (c + r)) (X - (c - r))` for `r² = a · a`.
* `PauliMatrix.isSelfAdjoint_toEuclideanLin_pauliMatrix`: each Pauli matrix acts on `ℂ²` as a
  self-adjoint operator.
* `PauliMatrix.isSelfAdjoint_toEuclideanLin_vectorMatrix`: the operator `a · σ` on `ℂ²` is
  self-adjoint.
* `PauliMatrix.toEuclideanLin_vectorMatrix_mul_self`: `(a · σ)(a · σ) = (a · a) 1` on `ℂ²`.
* `PauliMatrix.toEuclideanLin_vectorMatrix_commutator`:
  `(a · σ)(b · σ) - (b · σ)(a · σ) = 2 i (a × b) · σ` on `ℂ²`.
* `PauliMatrix.rTensor_toEuclideanLin_vectorMatrix_mul_self`,
  `PauliMatrix.lTensor_toEuclideanLin_vectorMatrix_mul_self`,
  `PauliMatrix.tensorProductMap_toEuclideanLin_vectorMatrix_mul_self`: the squares of
  `(a · σ) ⊗ 1`, `1 ⊗ (a · σ)` and `(a · σ) ⊗ (b · σ)` are `(a · a) 1`, `(a · a) 1` and
  `(a · a) (b · b) 1`.
-/

@[expose] public section

namespace PauliMatrix

/-- Entrywise complex conjugation negates the second Pauli matrix. -/
@[simp]
lemma map_starRingEnd_σ2 : (σ2).map (starRingEnd ℂ) = -σ2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

open scoped Matrix in
/-- Congruence of the second Pauli matrix by a complex two-by-two matrix scales it by the
matrix determinant. -/
lemma transpose_mul_σ2_mul (M : Matrix (Fin 2) (Fin 2) ℂ) : Mᵀ * σ2 * M = M.det • σ2 := by
  have hσ2T : σ2ᵀ = -σ2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliMatrix]
  have hσ2d (i : Fin 2) : σ2 i i = 0 := by
    fin_cases i <;> simp [pauliMatrix]
  simpa only [Matrix.transpose_transpose, Matrix.det_transpose] using
    Matrix.mul_mul_transpose_eq_det_smul_of_transpose_eq_neg_of_diag_eq_zero Mᵀ hσ2T hσ2d

/-- The sum of the squares of the three spatial Pauli matrices: `σ1 σ1 + σ2 σ2 + σ3 σ3 = 3`. -/
theorem sum_pauliMatrix_inr_mul_self :
    ∑ i : Fin 3, pauliMatrix (Sum.inr i) * pauliMatrix (Sum.inr i) = (3 : ℂ) • 1 := by
  simp only [pauliMatrix_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-! ### The Pauli vector `a · σ` -/

open Matrix

/-- The Pauli vector of the zero vector is zero. -/
@[simp]
theorem vectorMatrix_zero : vectorMatrix 0 = 0 := by
  simp [vectorMatrix]

/-- The Pauli vector is additive: `(a + b) · σ = a · σ + b · σ`. -/
@[simp]
theorem vectorMatrix_add (a b : Fin 3 → ℝ) :
    vectorMatrix (a + b) = vectorMatrix a + vectorMatrix b := by
  simp only [vectorMatrix, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

/-- The Pauli vector is homogeneous over `ℝ`: `(c a) · σ = c (a · σ)`. -/
@[simp]
theorem vectorMatrix_smul (c : ℝ) (a : Fin 3 → ℝ) :
    vectorMatrix (c • a) = (c : ℂ) • vectorMatrix a := by
  simp only [vectorMatrix, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]

/-- A real combination of the four Pauli matrices is a scalar plus a Pauli vector:
`∑ μ, w μ σ^μ = w⁰ + 𝐰 · σ`. -/
theorem sum_smul_pauliMatrix_eq (w : Fin 1 ⊕ Fin 3 → ℝ) :
    ∑ μ, w μ • pauliMatrix μ =
      (w (Sum.inl 0) : ℂ) • 1 + vectorMatrix fun i => w (Sum.inr i) := by
  simp [Fintype.sum_sum_type, vectorMatrix, pauliMatrix_inl_zero_eq_one]

/-- The Pauli vector of the standard basis vector `eᵢ` is the Pauli matrix `σᵢ`. -/
@[simp]
theorem vectorMatrix_single (i : Fin 3) :
    vectorMatrix (Pi.single i 1) = pauliMatrix (Sum.inr i) := by
  simp [vectorMatrix, Pi.single_apply]

/-- The product of `b · σ` with `a · σ` on both sides is
`2(a · b)(a · σ) - (a · a)(b · σ)`. -/
theorem _root_.EpsilonEridani.vectorMatrix_mul_vectorMatrix_mul_self (a b : Fin 3 → ℝ) :
    vectorMatrix a * vectorMatrix b * vectorMatrix a =
      ((2 * (a ⬝ᵥ b) : ℝ) : ℂ) • vectorMatrix a -
        ((a ⬝ᵥ a : ℝ) : ℂ) • vectorMatrix b := by
  calc
    _ = vectorMatrix a * (vectorMatrix a * vectorMatrix b + vectorMatrix b * vectorMatrix a) -
        (vectorMatrix a * vectorMatrix a) * vectorMatrix b := by
      simp only [mul_add, mul_assoc]
      abel
    _ = _ := by
      rw [vectorMatrix_anticommutator, vectorMatrix_sq, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]
      simp only [dotProduct, pow_two, Complex.coe_smul]

/-- The Pauli vector of `-a` is `-(a · σ)`. -/
@[simp]
theorem vectorMatrix_neg (a : Fin 3 → ℝ) : vectorMatrix (-a) = -vectorMatrix a := by
  rw [← neg_one_smul ℝ a, vectorMatrix_smul, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_smul]

/-- The Pauli vector of `a - b` is `a · σ - b · σ`. -/
@[simp]
theorem vectorMatrix_sub (a b : Fin 3 → ℝ) :
    vectorMatrix (a - b) = vectorMatrix a - vectorMatrix b := by
  rw [sub_eq_add_neg, vectorMatrix_add, vectorMatrix_neg, ← sub_eq_add_neg]

/-- The Pauli vector `a · σ` is Hermitian. -/
@[simp]
theorem conjTranspose_vectorMatrix (a : Fin 3 → ℝ) : (vectorMatrix a)ᴴ = vectorMatrix a := by
  simp [vectorMatrix, Matrix.conjTranspose_sum, pauliMatrix_selfAdjoint]

/-- The Pauli vector `a · σ` is traceless. -/
@[simp]
theorem trace_vectorMatrix (a : Fin 3 → ℝ) : Matrix.trace (vectorMatrix a) = 0 := by
  simp [vectorMatrix, Fin.sum_univ_three]

/-- The matrix `(1 + a · σ) / 2`, the density matrix of a spin-half state of spin vector `a` when
`a · a ≤ 1`, has trace one. -/
theorem trace_half_smul_one_add_vectorMatrix (a : Fin 3 → ℝ) :
    trace ((1 / 2 : ℂ) • (1 + vectorMatrix a)) = 1 := by
  simp

/-- The trace of `σᵢ` against the matrix `(1 + a · σ) / 2` is the component `aᵢ` of the spin
vector. -/
theorem trace_pauliMatrix_mul_half_smul_one_add_vectorMatrix (a : Fin 3 → ℝ) (i : Fin 3) :
    trace (pauliMatrix (Sum.inr i) * ((1 / 2 : ℂ) • (1 + vectorMatrix a))) = (a i : ℂ) := by
  have h0 : trace (pauliMatrix (Sum.inr i)) = 0 := by
    simpa [vectorMatrix_single] using trace_vectorMatrix (Pi.single i 1)
  simp [Matrix.mul_add, vectorMatrix, Matrix.mul_sum, Matrix.trace_sum,
    trace_pauliMatrix_mul_pauliMatrix, h0, KroneckerDelta.kroneckerDelta]
  ring

/-- The determinant of the Pauli vector is `det (a · σ) = -(a · a)`. -/
@[simp]
theorem det_vectorMatrix (a : Fin 3 → ℝ) : (vectorMatrix a).det = -((a ⬝ᵥ a : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [det_fin_two, vectorMatrix, Fin.sum_univ_three, pauliMatrix, dotProduct] <;> ring

/-- The determinant of a scalar plus a Pauli vector is `det (c + a · σ) = c² - a · a`. -/
@[simp]
theorem det_smul_one_add_vectorMatrix (c : ℂ) (a : Fin 3 → ℝ) :
    (c • 1 + vectorMatrix a).det = c ^ 2 - ((a ⬝ᵥ a : ℝ) : ℂ) := by
  have h := TauCeti.Matrix.det_smul_sub_smul_one_fin_two (vectorMatrix a) 1 (-c)
  rw [one_smul, neg_smul, sub_neg_eq_add, add_comm, trace_vectorMatrix, det_vectorMatrix] at h
  rw [h]
  ring

open Polynomial in
/-- The eigenvalues of `c + a · σ` are `c + r` and `c - r`, where `r² = a · a`: its characteristic
polynomial is `(X - (c + r)) (X - (c - r))`. -/
theorem charpoly_smul_one_add_vectorMatrix_of_sq_eq (c : ℂ) {r : ℂ} {a : Fin 3 → ℝ}
    (hr : r ^ 2 = ((a ⬝ᵥ a : ℝ) : ℂ)) :
    (c • 1 + vectorMatrix a).charpoly = (X - C (c + r)) * (X - C (c - r)) := by
  have ht : (c • 1 + vectorMatrix a).trace = 2 * c := by
    simp [mul_comm]
  have hdiscr : (2 * r) ^ 2 = (c • 1 + vectorMatrix a).discr := by
    rw [discr_fin_two, ht, det_smul_one_add_vectorMatrix, ← hr]
    ring
  rw [charpoly_eq_X_sub_C_mul_X_sub_C_of_sq_eq_discr hdiscr, ht, ← mul_add, ← mul_sub,
    mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero]

/-- Each Pauli matrix acts on `ℂ²` as a self-adjoint operator. -/
theorem isSelfAdjoint_toEuclideanLin_pauliMatrix (μ : Fin 1 ⊕ Fin 3) :
    IsSelfAdjoint (toEuclideanLin (pauliMatrix μ)) :=
  isSelfAdjoint_toEuclideanLin_iff.mpr (pauliMatrix_selfAdjoint μ)

/-- The operator `a · σ` on `ℂ²` is self-adjoint. -/
theorem isSelfAdjoint_toEuclideanLin_vectorMatrix (a : Fin 3 → ℝ) :
    IsSelfAdjoint (toEuclideanLin (vectorMatrix a)) :=
  isSelfAdjoint_toEuclideanLin_iff.mpr (conjTranspose_vectorMatrix a)

/-- The square of `a · σ` acting on `ℂ²` is `(a · a) 1`: the operator form of
`PauliMatrix.vectorMatrix_sq`. -/
theorem toEuclideanLin_vectorMatrix_mul_self (a : Fin 3 → ℝ) :
    toEuclideanLin (vectorMatrix a) * toEuclideanLin (vectorMatrix a) =
      ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
  rw [Module.End.mul_eq_comp, ← toLpLin_mul_same, vectorMatrix_sq]
  simp [dotProduct, pow_two, ← Complex.coe_smul, Module.End.one_eq_id]

/-- The commutator of `a · σ` and `b · σ` acting on `ℂ²` is `2 i (a × b) · σ`: the operator form
of `PauliMatrix.vectorMatrix_commutator`. -/
theorem toEuclideanLin_vectorMatrix_commutator (a b : Fin 3 → ℝ) :
    toEuclideanLin (vectorMatrix a) * toEuclideanLin (vectorMatrix b) -
        toEuclideanLin (vectorMatrix b) * toEuclideanLin (vectorMatrix a) =
      (2 * Complex.I) • toEuclideanLin (vectorMatrix (a ⨯₃ b)) := by
  simp only [Module.End.mul_eq_comp, ← toLpLin_mul_same, ← map_sub, vectorMatrix_commutator,
    map_smul]

/-- The tensor lift `(a · σ) ⊗ 1` of `a · σ` to `ℂ² ⊗ M` squares to `(a · a) 1`. -/
theorem rTensor_toEuclideanLin_vectorMatrix_mul_self (M : Type*) [AddCommMonoid M] [Module ℂ M]
    (a : Fin 3 → ℝ) :
    (toEuclideanLin (vectorMatrix a)).rTensor M * (toEuclideanLin (vectorMatrix a)).rTensor M =
      ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
  simp only [← LinearMap.rTensor_mul, toEuclideanLin_vectorMatrix_mul_self, LinearMap.rTensor_smul,
    Module.End.one_eq_id, LinearMap.rTensor_id]

/-- The tensor lift `1 ⊗ (a · σ)` of `a · σ` to `M ⊗ ℂ²` squares to `(a · a) 1`. -/
theorem lTensor_toEuclideanLin_vectorMatrix_mul_self (M : Type*) [AddCommMonoid M] [Module ℂ M]
    (a : Fin 3 → ℝ) :
    (toEuclideanLin (vectorMatrix a)).lTensor M * (toEuclideanLin (vectorMatrix a)).lTensor M =
      ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
  simp only [← LinearMap.lTensor_mul, toEuclideanLin_vectorMatrix_mul_self, LinearMap.lTensor_smul,
    Module.End.one_eq_id, LinearMap.lTensor_id]

/-- The operator `(a · σ) ⊗ (b · σ)` on `ℂ² ⊗ ℂ²` squares to `(a · a) (b · b) 1`. -/
theorem tensorProductMap_toEuclideanLin_vectorMatrix_mul_self (a b : Fin 3 → ℝ) :
    TensorProduct.map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix b)) *
        TensorProduct.map (toEuclideanLin (vectorMatrix a)) (toEuclideanLin (vectorMatrix b)) =
      (((a ⬝ᵥ a : ℝ) : ℂ) * ((b ⬝ᵥ b : ℝ) : ℂ)) • 1 := by
  simp only [← TensorProduct.map_mul, toEuclideanLin_vectorMatrix_mul_self,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_one, smul_smul,
    mul_comm]

end PauliMatrix
