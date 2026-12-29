/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.Slash
public import Mathlib.Analysis.CStarAlgebra.Matrix
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions

/-!
# Operator norms of Dirac slashes and bounds of Dirac bilinears

Dirac matrices carry the operator norm of the Hermitian norm on spinors (the scoped instance
`Matrix.Norms.L2Operator`). It depends on the frame, as the time component of a four-vector does.
In this norm `γ⁰` is unitary, so a Dirac bilinear obeys `|\bar{ψ} Γ χ| ≤ ‖Γ‖ ‖ψ‖ ‖χ‖`
(`spaceTime.norm_diracBilinear_le`), and the slash of a four-vector obeys
`‖/a‖ ≤ |a⁰| + ‖a.spatialPart‖` (`norm_diracSlash_le`). These bounds turn an algebraic identity
between amplitudes into an estimate.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace spaceTime

/-- The matrix `γ⁰` is unitary, so it has operator norm one. -/
@[simp]
theorem norm_γ0 : ‖γ0‖ = 1 := by
  have h := l2_opNorm_conjTranspose_mul_self γ0
  rw [isHermitian_γ0.eq, γ0_mul_γ0, norm_one] at h
  nlinarith [norm_nonneg γ0]

/-- A Dirac bilinear is bounded by the operator norm of its matrix and the Hermitian norms of the
two spinors: `|\bar{ψ} Γ χ| ≤ ‖Γ‖ ‖ψ‖ ‖χ‖`. -/
theorem norm_diracBilinear_le (ψ χ : Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖diracBilinear ψ Γ χ‖ ≤ ‖Γ‖ * ‖WithLp.toLp 2 ψ‖ * ‖WithLp.toLp 2 χ‖ := by
  have hstar : ‖WithLp.toLp 2 (star ψ)‖ = ‖WithLp.toLp 2 ψ‖ := by
    simp [EuclideanSpace.norm_eq]
  calc ‖diracBilinear ψ Γ χ‖
      = ‖inner ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ((γ0 * Γ) *ᵥ χ))‖ := by
        rw [diracBilinear_def, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    _ ≤ ‖WithLp.toLp 2 ψ‖ * (‖γ0 * Γ‖ * ‖WithLp.toLp 2 χ‖) :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (l2_opNorm_mulVec _ _) (norm_nonneg _))
    _ ≤ ‖WithLp.toLp 2 ψ‖ * (‖Γ‖ * ‖WithLp.toLp 2 χ‖) := by
        gcongr
        simpa using l2_opNorm_mul γ0 Γ
    _ = _ := by ring

end spaceTime

namespace EpsilonEridani

open spaceTime Lorentz Lorentz.Vector Fermion.Dirac.Slash

/-- The operator norm of a Dirac slash is at most the size of the time component plus the length
of the spatial part. -/
theorem norm_diracSlash_le (a : Vector 3) :
    ‖slash a‖ ≤ |a.timeComponent| + ‖a.spatialPart‖ := by
  have hS : ‖slash (ofTimeAndSpatial 0 a.spatialPart)‖ = ‖a.spatialPart‖ := by
    set S := slash (ofTimeAndSpatial 0 a.spatialPart) with hSdef
    -- `γ⁰` anticommutes with a spatial slash, which is therefore anti-Hermitian
    have hanti : γ0 * S = -(S * γ0) := by
      rw [← diracSlash_basis_inl_zero, ← one_smul ℝ (basis _), ← ofTimeAndSpatial_zero_right]
      exact diracSlash_mul_diracSlash_eq_neg_mul_of_minkowskiProduct_eq_zero (by simp)
    have hbar : Sᴴ = -S := by
      have h := congrArg (γ0 * · * γ0) (diracBar_diracSlash (ofTimeAndSpatial 0 a.spatialPart))
      simp only [diracBar_def, ← hSdef, ← mul_assoc, γ0_mul_γ0, one_mul] at h
      rw [mul_assoc, γ0_mul_γ0, mul_one, hanti, neg_mul, mul_assoc, γ0_mul_γ0, mul_one] at h
      exact h
    have h := l2_opNorm_conjTranspose_mul_self S
    rw [hbar, neg_mul, diracSlash_mul_self, norm_neg, norm_smul, norm_one, mul_one,
      minkowskiProduct_ofTimeAndSpatial_eq, real_inner_self_eq_norm_mul_norm] at h
    simp only [mul_zero, zero_sub, Complex.ofReal_neg, norm_neg, Complex.norm_real, norm_mul,
      norm_norm] at h
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h.symm
  have ha : a = a.timeComponent • basis (Sum.inl 0) + ofTimeAndSpatial 0 a.spatialPart := by
    rw [← ofTimeAndSpatial_zero_right, ← ofTimeAndSpatial_add, add_zero, zero_add,
      ofTimeAndSpatial_timeComponent_spatialPart_eq]
  calc ‖slash a‖ = ‖a.timeComponent • γ0 + slash (ofTimeAndSpatial 0 a.spatialPart)‖ := by
        conv_lhs => rw [ha, slash_add, slash_smul, diracSlash_basis_inl_zero]
    _ ≤ |a.timeComponent| + ‖a.spatialPart‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hS.le)
        rw [norm_smul, norm_γ0, mul_one, Real.norm_eq_abs]

end EpsilonEridani
