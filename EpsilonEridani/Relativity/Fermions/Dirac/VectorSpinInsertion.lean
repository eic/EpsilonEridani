/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.GammaMatricesExtensions
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import EpsilonEridani.Relativity.PauliMatrices.BasicExtensions
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import PhyslibAlpha.Relativity.Causality.LightCone
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Eigenvalues and positivity of the vector spin insertion

For a real four-vector `v` with spatial part `𝐯`, the spin insertion `γ⁰ γ·v` of the vector
bilinear (`EpsilonEridani.vectorSpinInsertion`) is block diagonal in the chiral basis, with the
Hermitian blocks `v⁰ + 𝐯·σ` and `v⁰ - 𝐯·σ`. Each block has the eigenvalues `v⁰ + |𝐯|` and
`v⁰ - |𝐯|`. The matrix is therefore positive semidefinite exactly for the vectors of the closed
future light cone, and it is indefinite for a space-like vector.

Positivity of this matrix fixes the sign of a trace: for `Φ γ⁰` positive semidefinite,
`Tr(γ·v Φ) = Tr(γ⁰ γ·v Φ γ⁰)` is non-negative for every `v` in the closed future light cone. This is
applied to the forward quark correlator in
`EpsilonEridani.Particles.Parton.GTMD.Correlator.PositiveDefinite`. For a space-like `v`, positive
semidefiniteness of `Φ γ⁰` alone permits either sign.

The multiplicities are those of the roots of the characteristic polynomial, so that the statement
also covers `𝐯 = 0`, where the two eigenvalues coincide and have total multiplicity four.

## Main results

* `EpsilonEridani.charpoly_toMatrix_vectorSpinInsertion`: the characteristic polynomial is
  `(X - (v⁰ + |𝐯|))² (X - (v⁰ - |𝐯|))²`.
* `EpsilonEridani.det_toMatrix_vectorSpinInsertion`: the determinant is `(v · v)²`.
* `EpsilonEridani.hasEigenvalue_vectorSpinInsertion_iff`,
  `EpsilonEridani.isRoot_charpoly_toMatrix_vectorSpinInsertion_iff`: the eigenvalues are exactly
  `v⁰ + |𝐯|` and `v⁰ - |𝐯|`.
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

/-- **The eigenvalues of `γ⁰ γ·v`** are `v⁰ + |𝐯|` and `v⁰ - |𝐯|`: the characteristic polynomial of
its chiral matrix is `(X - (v⁰ + |𝐯|))² (X - (v⁰ - |𝐯|))²`. For `𝐯 ≠ 0` the two eigenvalues are
distinct and each has algebraic multiplicity two; for `𝐯 = 0` the only eigenvalue is `v⁰`, with
multiplicity four. -/
theorem charpoly_toMatrix_vectorSpinInsertion (v : Lorentz.Vector) :
    (mat (vectorSpinInsertion v)).charpoly =
      (X - C ((v.timeComponent + ‖v.spatialPart‖ : ℝ) : ℂ)) ^ 2 *
        (X - C ((v.timeComponent - ‖v.spatialPart‖ : ℝ) : ℂ)) ^ 2 := by
  have h {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = ‖v.spatialPart‖ ^ 2) :=
    charpoly_smul_one_add_vectorMatrix_of_sq_eq (v.timeComponent : ℂ)
      (r := (‖v.spatialPart‖ : ℂ)) (a := a) (by rw [ha, Complex.ofReal_pow])
  have hs := EuclideanSpace.dotProduct_ofLp_self v.spatialPart
  have hv : v.spatialPart.ofLp = fun i => v (Sum.inr i) := by
    rw [spatialPart, WithLp.ofLp_toLp]
  have hupper : ∑ μ, v μ • pauliMatrix μ =
      (v.timeComponent : ℂ) • 1 + vectorMatrix v.spatialPart.ofLp := by
    rw [hv]
    simp [Fintype.sum_sum_type, vectorMatrix, pauliMatrix_inl_zero_eq_one, timeComponent]
  have hlower : ∑ μ, (minkowskiMatrix μ μ * v μ) • pauliMatrix μ =
      (v.timeComponent : ℂ) • 1 + vectorMatrix (-v.spatialPart.ofLp) := by
    rw [hv]
    simp [Fintype.sum_sum_type, vectorMatrix, pauliMatrix_inl_zero_eq_one, timeComponent]
  rw [toMatrix_vectorSpinInsertion, hupper, hlower, ← reindex_apply, charpoly_reindex,
    charpoly_fromBlocks_zero₁₂, h hs, h (by rw [neg_dotProduct_neg, hs]),
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

/-- The determinant of the chiral matrix of `γ⁰ γ·v` is `(v · v)²`. -/
@[simp↓]
theorem det_toMatrix_vectorSpinInsertion (v : Lorentz.Vector) :
    (mat (vectorSpinInsertion v)).det = ((⟪v, v⟫ₘ ^ 2 : ℝ) : ℂ) := by
  rw [det_eq_sign_charpoly_coeff, charpoly_toMatrix_vectorSpinInsertion, coeff_zero_eq_eval_zero,
    Lorentz.Vector.minkowskiProduct_self_eq_sq_sub]
  simp
  ring

/-- The roots of the characteristic polynomial of the chiral matrix of `γ⁰ γ·v` are `v⁰ + |𝐯|` and
`v⁰ - |𝐯|`. -/
@[simp↓]
theorem isRoot_charpoly_toMatrix_vectorSpinInsertion_iff (v : Lorentz.Vector) (c : ℂ) :
    (mat (vectorSpinInsertion v)).charpoly.IsRoot c ↔
      c = ((v.timeComponent + ‖v.spatialPart‖ : ℝ) : ℂ) ∨
        c = ((v.timeComponent - ‖v.spatialPart‖ : ℝ) : ℂ) := by
  rw [charpoly_toMatrix_vectorSpinInsertion]
  simp [sub_eq_zero]

/-- The eigenvalues of a spin insertion are the roots of the characteristic polynomial of its chiral
matrix. -/
private theorem hasEigenvalue_iff_isRoot_charpoly_toMatrix (A : Module.End ℂ Dirac) (c : ℂ) :
    A.HasEigenvalue c ↔ (mat A).charpoly.IsRoot c := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_toMatrix]

/-- A complex number is an eigenvalue of `γ⁰ γ·v` exactly when it is `v⁰ + |𝐯|` or `v⁰ - |𝐯|`. -/
@[simp]
theorem hasEigenvalue_vectorSpinInsertion_iff (v : Lorentz.Vector) (c : ℂ) :
    (vectorSpinInsertion v).HasEigenvalue c ↔
      c = ((v.timeComponent + ‖v.spatialPart‖ : ℝ) : ℂ) ∨
        c = ((v.timeComponent - ‖v.spatialPart‖ : ℝ) : ℂ) := by
  rw [hasEigenvalue_iff_isRoot_charpoly_toMatrix,
    isRoot_charpoly_toMatrix_vectorSpinInsertion_iff]

/-- **The matrix of `γ⁰ γ·v` is positive semidefinite exactly on the closed future light cone**:
if and only if `0 ≤ v⁰` and `0 ≤ v · v`. These two conditions are equivalent to `|𝐯| ≤ v⁰` by
`Minkowski.causallyFollows_iff_norm` and `Lorentz.Vector.causallyFollows_zero_iff`, from Physlib
and PhyslibAlpha. -/
@[simp]
theorem posSemidef_toMatrix_vectorSpinInsertion_iff (v : Lorentz.Vector) :
    (mat (vectorSpinInsertion v)).PosSemidef ↔ 0 ≤ v.timeComponent ∧ 0 ≤ ⟪v, v⟫ₘ := by
  have hcone := (Minkowski.causallyFollows_iff_norm 0 v).symm.trans
    Lorentz.Vector.causallyFollows_zero_iff
  rw [sub_zero] at hcone
  rw [posSemidef_iff_isHermitian_and_spectrum_nonneg,
    and_iff_right (isHermitian_vectorSpinInsertion v), and_comm, ← hcone]
  simp only [Set.subset_def, mem_spectrum_iff_isRoot_charpoly,
    isRoot_charpoly_toMatrix_vectorSpinInsertion_iff, Set.mem_ofPred_eq, forall_eq_or_imp,
    forall_eq, Complex.zero_le_real, sub_nonneg]
  exact ⟨And.right, fun h => ⟨by linarith [norm_nonneg v.spatialPart], h⟩⟩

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
  have hvec {c : ℂ} (hc : (vectorSpinInsertion v).HasEigenvalue c) :=
    isRoot_charpoly_iff_exists_mulVec_eq_smul.1
      ((hasEigenvalue_iff_isRoot_charpoly_toMatrix _ c).1 hc)
  obtain ⟨a, b, ha, hb, hea, heb⟩ := exists_hasEigenvalue_vectorSpinInsertion_neg_and_pos hv
  obtain ⟨x, hx, hax⟩ := hvec hea
  obtain ⟨y, hy, hby⟩ := hvec heb
  refine ⟨_, _, posSemidef_vecMulVec_self_star x, posSemidef_vecMulVec_self_star y, ?_, ?_⟩
  · rw [trace_mul_comm, ← dotProduct_mulVec_eq_trace_vecMulVec_mul, hax, dotProduct_smul,
      smul_eq_mul]
    exact mul_neg_of_neg_of_pos (by exact_mod_cast ha) (dotProduct_star_self_pos_iff.2 hx)
  · rw [trace_mul_comm, ← dotProduct_mulVec_eq_trace_vecMulVec_mul, hby, dotProduct_smul,
      smul_eq_mul]
    exact mul_pos (by exact_mod_cast hb) (dotProduct_star_self_pos_iff.2 hy)

end EpsilonEridani
