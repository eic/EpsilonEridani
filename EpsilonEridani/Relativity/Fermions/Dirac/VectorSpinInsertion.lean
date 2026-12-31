/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Eigenvalues and positivity of the vector spin insertion

For a real four-vector `v` with spatial part `𝐯`, the spin insertion `γ⁰ γ·v` of the vector
bilinear (`EpsilonEridani.vectorSpinInsertion`) is block diagonal in the chiral basis, with the
Hermitian blocks `v⁰ + 𝐯·σ` and `v⁰ - 𝐯·σ`. Each block has the eigenvalues `v⁰ + |𝐯|` and
`v⁰ - |𝐯|`. The matrix is therefore positive semidefinite exactly for the vectors of the closed
future light cone, and it is indefinite for a space-like vector.

The multiplicities are those of the roots of the characteristic polynomial, so that the statement
also covers `𝐯 = 0`, where the two eigenvalues coincide and have total multiplicity four.

## Main results

* `EpsilonEridani.charpoly_toMatrix_vectorSpinInsertion`: the characteristic polynomial is
  `(X - (v⁰ + |𝐯|))² (X - (v⁰ - |𝐯|))²`.
* `EpsilonEridani.det_toMatrix_vectorSpinInsertion`: the determinant is `(v · v)²`.
* `EpsilonEridani.posSemidef_toMatrix_vectorSpinInsertion_iff`: the matrix is positive semidefinite
  if and only if `0 ≤ v⁰` and `0 ≤ v · v`.
* `EpsilonEridani.exists_hasEigenvalue_vectorSpinInsertion_neg_and_pos`: for `v · v < 0` there are
  a negative and a positive eigenvalue.
* `EpsilonEridani.exists_posSemidef_trace_vectorSpinInsertion_mul_neg_and_pos`: for `v · v < 0` the
  trace with a positive-semidefinite matrix takes both signs.
-/

public section

namespace EpsilonEridani

open Fermion Fermion.Dirac Matrix Polynomial
open scoped Lorentz.Vector ComplexOrder

local notation "mat" => LinearMap.toMatrix chiralBasis chiralBasis

/-- The chiral matrix of `γ⁰ γ·v` is block diagonal, with blocks `v^μ σ^μ` and `v_μ σ^μ`. -/
theorem toMatrix_vectorSpinInsertion (v : Lorentz.Vector) :
    mat (vectorSpinInsertion v) =
      (fromBlocks (∑ μ, v μ • PauliMatrix.pauliMatrix μ) 0 0
        (∑ μ, (minkowskiMatrix μ μ * v μ) • PauliMatrix.pauliMatrix μ)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [vectorSpinInsertion_apply, LinearMap.toMatrix_mul, gamma_inl_zero_toMatrix,
    gammaMatrix_toMatrix, submatrix_mul_equiv, fromBlocks_multiply]
  simp

/-- A `2 × 2` matrix of trace `2 t` and determinant `t² - n²` has the eigenvalues `t ± n`. -/
private theorem charpoly_eq_of_trace_of_det {M : Matrix (Fin 2) (Fin 2) ℂ} {t n : ℂ}
    (ht : M.trace = 2 * t) (hd : M.det = t ^ 2 - n ^ 2) :
    M.charpoly = (X - C (t + n)) * (X - C (t - n)) := by
  rw [charpoly_fin_two, ht, hd]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

private theorem norm_spatialPart_sq (v : Lorentz.Vector) :
    ((‖v.spatialPart‖ : ℝ) : ℂ) ^ 2 =
      (v (Sum.inr 0) : ℂ) ^ 2 + (v (Sum.inr 1) : ℂ) ^ 2 + (v (Sum.inr 2) : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  push_cast
  rfl

/-- **The eigenvalues of `γ⁰ γ·v`** are `v⁰ + |𝐯|` and `v⁰ - |𝐯|`, each with multiplicity two: the
characteristic polynomial of its chiral matrix is `(X - (v⁰ + |𝐯|))² (X - (v⁰ - |𝐯|))²`. -/
theorem charpoly_toMatrix_vectorSpinInsertion (v : Lorentz.Vector) :
    (mat (vectorSpinInsertion v)).charpoly =
      (X - C ((v.timeComponent + ‖v.spatialPart‖ : ℝ) : ℂ)) ^ 2 *
        (X - C ((v.timeComponent - ‖v.spatialPart‖ : ℝ) : ℂ)) ^ 2 := by
  have h (M : Matrix (Fin 2) (Fin 2) ℂ) (ht : M.trace = 2 * (v.timeComponent : ℂ))
      (hd : M.det = (v.timeComponent : ℂ) ^ 2 - ((‖v.spatialPart‖ : ℝ) : ℂ) ^ 2) :=
    charpoly_eq_of_trace_of_det ht hd
  rw [toMatrix_vectorSpinInsertion, ← reindex_apply, charpoly_reindex, charpoly_fromBlocks_zero₁₂,
    h, h]
  · push_cast
    ring
  all_goals
    simp only [norm_spatialPart_sq, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.isValue,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PauliMatrix.pauliMatrix,
      trace_fin_two, det_fin_two, minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i,
      Matrix.add_apply, Matrix.smul_apply, one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, one_apply_ne, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, Complex.real_smul]
    push_cast
    first | ring1 | linear_combination (v (Sum.inr 1) : ℂ) ^ 2 * Complex.I_sq

/-- The determinant of the chiral matrix of `γ⁰ γ·v` is `(v · v)²`. -/
theorem det_toMatrix_vectorSpinInsertion (v : Lorentz.Vector) :
    (mat (vectorSpinInsertion v)).det = ((⟪v, v⟫ₘ ^ 2 : ℝ) : ℂ) := by
  rw [det_eq_sign_charpoly_coeff, charpoly_toMatrix_vectorSpinInsertion, coeff_zero_eq_eval_zero,
    Lorentz.Vector.minkowskiProduct_self_eq_sq_sub]
  simp
  ring

/-- A complex number is an eigenvalue of `γ⁰ γ·v` exactly when it is `v⁰ + |𝐯|` or `v⁰ - |𝐯|`. -/
theorem hasEigenvalue_vectorSpinInsertion_iff (v : Lorentz.Vector) (c : ℂ) :
    (vectorSpinInsertion v).HasEigenvalue c ↔
      c = ((v.timeComponent + ‖v.spatialPart‖ : ℝ) : ℂ) ∨
        c = ((v.timeComponent - ‖v.spatialPart‖ : ℝ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← LinearMap.charpoly_toMatrix _ chiralBasis,
    charpoly_toMatrix_vectorSpinInsertion]
  simp [sub_eq_zero]

private theorem norm_spatialPart_le_timeComponent_iff (v : Lorentz.Vector) :
    ‖v.spatialPart‖ ≤ v.timeComponent ↔ 0 ≤ v.timeComponent ∧ 0 ≤ ⟪v, v⟫ₘ := by
  rw [Lorentz.Vector.minkowskiProduct_self_eq_sq_sub, sub_nonneg]
  exact ⟨fun h => ⟨(norm_nonneg _).trans h, pow_le_pow_left₀ (norm_nonneg _) h 2⟩,
    fun h => le_of_sq_le_sq h.2 h.1⟩

/-- **The matrix of `γ⁰ γ·v` is positive semidefinite exactly on the closed future light cone**:
if and only if `0 ≤ v⁰` and `0 ≤ v · v`. -/
theorem posSemidef_toMatrix_vectorSpinInsertion_iff (v : Lorentz.Vector) :
    (mat (vectorSpinInsertion v)).PosSemidef ↔ 0 ≤ v.timeComponent ∧ 0 ≤ ⟪v, v⟫ₘ := by
  have hA := isHermitian_vectorSpinInsertion v
  have hroots : ∀ c : ℂ, (∃ i, (hA.eigenvalues i : ℂ) = c) ↔
      c = ((v.timeComponent + ‖v.spatialPart‖ : ℝ) : ℂ) ∨
        c = ((v.timeComponent - ‖v.spatialPart‖ : ℝ) : ℂ) := by
    intro c
    rw [← hasEigenvalue_vectorSpinInsertion_iff, Module.End.hasEigenvalue_iff_isRoot_charpoly,
      ← LinearMap.charpoly_toMatrix _ chiralBasis, ← mem_roots (charpoly_monic _).ne_zero,
      hA.roots_charpoly_eq_eigenvalues]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Function.comp_apply,
      Complex.coe_algebraMap]
  rw [hA.posSemidef_iff_eigenvalues_nonneg, ← norm_spatialPart_le_timeComponent_iff]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (hroots _).2 (.inr rfl)
    have := h i
    rw [Complex.ofReal_inj.1 hi] at this
    exact sub_nonneg.1 this
  · intro h i
    have hn := norm_nonneg v.spatialPart
    rcases (hroots _).1 ⟨i, rfl⟩ with hi | hi <;> rw [Pi.zero_apply, Complex.ofReal_inj.1 hi] <;>
      linarith

/-- For a space-like vector `γ⁰ γ·v` has a negative and a positive eigenvalue. -/
theorem exists_hasEigenvalue_vectorSpinInsertion_neg_and_pos {v : Lorentz.Vector}
    (hv : ⟪v, v⟫ₘ < 0) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (vectorSpinInsertion v).HasEigenvalue a ∧
      (vectorSpinInsertion v).HasEigenvalue b := by
  rw [Lorentz.Vector.minkowskiProduct_self_eq_sq_sub, sub_neg] at hv
  obtain ⟨h₁, h₂⟩ := abs_lt_of_sq_lt_sq' hv (norm_nonneg _)
  exact ⟨_, _, sub_neg.2 h₂, by linarith, (hasEigenvalue_vectorSpinInsertion_iff v _).2 (.inr rfl),
    (hasEigenvalue_vectorSpinInsertion_iff v _).2 (.inl rfl)⟩

/-- An eigenvalue of an endomorphism is a positive multiple of the trace of its matrix with a
positive-semidefinite matrix, the projection on an eigenvector. -/
private theorem exists_posSemidef_trace_mul_eq {A : Module.End ℂ Dirac} {a : ℂ}
    (ha : A.HasEigenvalue a) :
    ∃ Φ : Matrix (Fin 4) (Fin 4) ℂ, Φ.PosSemidef ∧ ∃ r : ℂ, 0 < r ∧ (mat A * Φ).trace = a * r := by
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  let x : Fin 4 → ℂ := chiralBasis.repr w
  have hx : x ≠ 0 := by simpa [x] using hw.2
  have hAx : mat A *ᵥ x = a • x := by
    rw [LinearMap.toMatrix_mulVec_repr, hw.apply_eq_smul]
    simp [x]
  refine ⟨vecMulVec x (star x), posSemidef_vecMulVec_self_star x, x ⬝ᵥ star x,
    dotProduct_self_star_pos_iff.2 hx, ?_⟩
  rw [mul_vecMulVec, hAx, trace_vecMulVec, smul_dotProduct, smul_eq_mul]

/-- For a space-like vector the trace of `γ⁰ γ·v` with a positive-semidefinite matrix takes both
signs: positivity of the matrix does not fix the sign of the trace. -/
theorem exists_posSemidef_trace_vectorSpinInsertion_mul_neg_and_pos {v : Lorentz.Vector}
    (hv : ⟪v, v⟫ₘ < 0) :
    ∃ Φ Φ' : Matrix (Fin 4) (Fin 4) ℂ, Φ.PosSemidef ∧ Φ'.PosSemidef ∧
      (mat (vectorSpinInsertion v) * Φ).trace < 0 ∧
        0 < (mat (vectorSpinInsertion v) * Φ').trace := by
  obtain ⟨a, b, ha, hb, hea, heb⟩ := exists_hasEigenvalue_vectorSpinInsertion_neg_and_pos hv
  obtain ⟨Φ, hΦ, r, hr, h⟩ := exists_posSemidef_trace_mul_eq hea
  obtain ⟨Φ', hΦ', r', hr', h'⟩ := exists_posSemidef_trace_mul_eq heb
  refine ⟨Φ, Φ', hΦ, hΦ', ?_, ?_⟩
  · rw [h]
    exact mul_neg_of_neg_of_pos (by exact_mod_cast ha) hr
  · rw [h']
    exact mul_pos (by exact_mod_cast hb) hr'

end EpsilonEridani
