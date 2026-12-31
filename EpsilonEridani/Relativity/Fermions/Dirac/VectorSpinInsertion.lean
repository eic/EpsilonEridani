/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import EpsilonEridani.Mathematics.DataStructures.Matrix.PosSemidef
import EpsilonEridani.Relativity.PauliMatrices.BasicExtensions
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import PhyslibAlpha.Relativity.Causality.LightCone
import TauCeti.LinearAlgebra.Eigenspace.Matrix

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

open Fermion Fermion.Dirac Lorentz.Vector Matrix PauliMatrix Polynomial
open scoped Lorentz.Vector ComplexOrder

local notation "mat" => LinearMap.toMatrix chiralBasis chiralBasis

/-- **The eigenvalues of `γ⁰ γ·v`** are `v⁰ + |𝐯|` and `v⁰ - |𝐯|`, each with multiplicity two: the
characteristic polynomial of its chiral matrix is `(X - (v⁰ + |𝐯|))² (X - (v⁰ - |𝐯|))²`. -/
theorem charpoly_toMatrix_vectorSpinInsertion (v : Lorentz.Vector) :
    (mat (vectorSpinInsertion v)).charpoly =
      (X - C ((v.timeComponent + ‖v.spatialPart‖ : ℝ) : ℂ)) ^ 2 *
        (X - C ((v.timeComponent - ‖v.spatialPart‖ : ℝ) : ℂ)) ^ 2 := by
  have h (a : Fin 3 → ℝ) (ha : a ⬝ᵥ a = ‖v.spatialPart‖ ^ 2) :
      ((v.timeComponent : ℂ) • 1 + vectorMatrix a).charpoly =
        (X - C ((v.timeComponent + ‖v.spatialPart‖ : ℝ) : ℂ)) *
          (X - C ((v.timeComponent - ‖v.spatialPart‖ : ℝ) : ℂ)) := by
    have ht := trace_vectorMatrix a
    have hd := det_vectorMatrix a
    rw [trace_fin_two] at ht
    rw [det_fin_two, ha] at hd
    have hdet : ((v.timeComponent : ℂ) • 1 + vectorMatrix a).det =
        (v.timeComponent : ℂ) ^ 2 - ((‖v.spatialPart‖ ^ 2 : ℝ) : ℂ) := by
      simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, one_apply_eq, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, smul_eq_mul]
      linear_combination hd + (v.timeComponent : ℂ) * ht
    rw [charpoly_fin_two, hdet, trace_add, trace_vectorMatrix, trace_smul, trace_one,
      Fintype.card_fin]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow, map_add, map_sub,
      map_mul, map_pow, map_ofNat, smul_eq_mul, add_zero, Nat.cast_ofNat]
    ring
  have hs : v.spatialPart.ofLp ⬝ᵥ v.spatialPart.ofLp = ‖v.spatialPart‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
    simp only [sq]
  have hupper : ∑ μ, v μ • pauliMatrix μ =
      (v.timeComponent : ℂ) • 1 + vectorMatrix v.spatialPart.ofLp := by
    simp [Fintype.sum_sum_type, vectorMatrix, pauliMatrix_inl_zero_eq_one, timeComponent]
  have hlower : ∑ μ, (minkowskiMatrix μ μ * v μ) • pauliMatrix μ =
      (v.timeComponent : ℂ) • 1 + vectorMatrix (-v.spatialPart.ofLp) := by
    simp [Fintype.sum_sum_type, vectorMatrix, pauliMatrix_inl_zero_eq_one, timeComponent]
  rw [toMatrix_vectorSpinInsertion, hupper, hlower, ← reindex_apply, charpoly_reindex,
    charpoly_fromBlocks_zero₁₂, h _ hs, h _ (by rw [neg_dotProduct_neg, hs])]
  ring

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
  have hcone := (Minkowski.causallyFollows_iff_norm 0 v).symm.trans
    Lorentz.Vector.causallyFollows_zero_iff
  rw [sub_zero] at hcone
  rw [hA.posSemidef_iff_eigenvalues_nonneg, and_comm, ← hcone]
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

/-- For a space-like vector the trace of `γ⁰ γ·v` with a positive-semidefinite matrix takes both
signs: positivity of the matrix does not fix the sign of the trace. -/
theorem exists_posSemidef_trace_vectorSpinInsertion_mul_neg_and_pos {v : Lorentz.Vector}
    (hv : ⟪v, v⟫ₘ < 0) :
    ∃ Φ Φ' : Matrix (Fin 4) (Fin 4) ℂ, Φ.PosSemidef ∧ Φ'.PosSemidef ∧
      (mat (vectorSpinInsertion v) * Φ).trace < 0 ∧
        0 < (mat (vectorSpinInsertion v) * Φ').trace := by
  have hvec {c : ℂ} (hc : (vectorSpinInsertion v).HasEigenvalue c) :
      ∃ x : Fin 4 → ℂ, x ≠ 0 ∧ mat (vectorSpinInsertion v) *ᵥ x = c • x :=
    isRoot_charpoly_iff_exists_mulVec_eq_smul.1 <| by
      rwa [LinearMap.charpoly_toMatrix, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  obtain ⟨a, b, ha, hb, hea, heb⟩ := exists_hasEigenvalue_vectorSpinInsertion_neg_and_pos hv
  obtain ⟨x, hx, hax⟩ := hvec hea
  obtain ⟨y, hy, hby⟩ := hvec heb
  obtain ⟨Φ, hΦ, r, hr, h⟩ := exists_posSemidef_trace_mul_eq hx hax
  obtain ⟨Φ', hΦ', r', hr', h'⟩ := exists_posSemidef_trace_mul_eq hy hby
  refine ⟨Φ, Φ', hΦ, hΦ', ?_, ?_⟩
  · rw [h]
    exact mul_neg_of_neg_of_pos (by exact_mod_cast ha) hr
  · rw [h']
    exact mul_pos (by exact_mod_cast hb) hr'

end EpsilonEridani
