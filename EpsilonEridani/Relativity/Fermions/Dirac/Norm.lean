/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Relativity.Fermions.Dirac.Slash
public import Mathlib.Analysis.CStarAlgebra.Matrix
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Operator norms of Dirac slashes and bounds of Dirac bilinears

Dirac matrices carry the operator norm of the Hermitian norm on spinors (the scoped instance
`Matrix.Norms.L2Operator`). It depends on the frame, as the time component of a four-vector does.
In this norm `γ⁰` is unitary, so a Dirac bilinear obeys `|\bar{ψ} Γ χ| ≤ ‖Γ‖ ‖ψ‖ ‖χ‖`
(`spaceTime.norm_diracBilinear_le`). The slash of a purely spatial vector is anti-Hermitian
(`conjTranspose_diracSlash_ofTimeAndSpatial_zero_left`) and its norm is the length of the vector
(`norm_diracSlash_ofTimeAndSpatial_zero_left`), so the slash of a four-vector obeys
`‖/a‖ ≤ |a⁰| + ‖a.spatialPart‖` (`norm_diracSlash_le`), which is at most `2 a⁰` for a future causal
vector (`norm_diracSlash_le_two_mul_timeComponent`). A Dirac bilinear with two slashes on one
side of a matrix, one of them the slash of a future causal vector next to the matrix, is then at
most linear in the time component of that vector
(`norm_diracBilinear_diracSlash_mul_diracSlash_mul_le`,
`norm_diracBilinear_mul_diracSlash_mul_diracSlash_le`). These bounds turn an algebraic identity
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
  calc ‖diracBilinear ψ Γ χ‖
      ≤ ‖WithLp.toLp 2 ψ‖ * ‖γ0 * Γ‖ * ‖WithLp.toLp 2 χ‖ := by
        rw [diracBilinear_def]
        exact norm_star_dotProduct_mulVec_le_l2_opNorm _ _ _
    _ ≤ ‖WithLp.toLp 2 ψ‖ * ‖Γ‖ * ‖WithLp.toLp 2 χ‖ := by
        gcongr
        simpa using l2_opNorm_mul γ0 Γ
    _ = _ := by ring

end spaceTime

namespace EpsilonEridani

open spaceTime Lorentz Lorentz.Vector Fermion.Dirac.Slash

/-- The operator norm of the slash of a purely spatial vector is the length of the vector. -/
@[simp]
theorem norm_diracSlash_ofTimeAndSpatial_zero_left (x : EuclideanSpace ℝ (Fin 3)) :
    ‖slash (ofTimeAndSpatial 0 x)‖ = ‖x‖ := by
  have h := l2_opNorm_conjTranspose_mul_self (slash (ofTimeAndSpatial 0 x))
  rw [conjTranspose_diracSlash_ofTimeAndSpatial_zero_left, neg_mul, diracSlash_mul_self, norm_neg,
    norm_smul, norm_one, mul_one, minkowskiProduct_ofTimeAndSpatial_eq,
    real_inner_self_eq_norm_mul_norm] at h
  simp only [mul_zero, zero_sub, Complex.ofReal_neg, norm_neg, Complex.norm_real, norm_mul,
    norm_norm] at h
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h.symm

/-- The operator norm of a Dirac slash is at most the size of the time component plus the length
of the spatial part. -/
theorem norm_diracSlash_le (a : Vector 3) :
    ‖slash a‖ ≤ |a.timeComponent| + ‖a.spatialPart‖ := by
  have ha : a = a.timeComponent • basis (Sum.inl 0) + ofTimeAndSpatial 0 a.spatialPart := by
    rw [← ofTimeAndSpatial_zero_right, ← ofTimeAndSpatial_add, add_zero, zero_add,
      ofTimeAndSpatial_timeComponent_spatialPart_eq]
  calc ‖slash a‖ = ‖a.timeComponent • γ0 + slash (ofTimeAndSpatial 0 a.spatialPart)‖ := by
        conv_lhs => rw [ha, slash_add, slash_smul, diracSlash_basis_inl_zero]
    _ ≤ |a.timeComponent| + ‖a.spatialPart‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_
          (norm_diracSlash_ofTimeAndSpatial_zero_left _).le)
        rw [norm_smul, norm_γ0, mul_one, Real.norm_eq_abs]

/-- The operator norm of the slash of a future causal vector is at most twice its time component. -/
theorem norm_diracSlash_le_two_mul_timeComponent {a : Vector 3}
    (ha : ‖a.spatialPart‖ ≤ a.timeComponent) : ‖slash a‖ ≤ 2 * a.timeComponent := by
  have h := norm_diracSlash_le a
  rw [abs_of_nonneg ((norm_nonneg _).trans ha)] at h
  linarith

/-- A Dirac bilinear with two slashes to the left of a matrix `Γ`, the slash of a future causal
vector `b` standing next to `Γ`, is at most linear in the time component of `b`. -/
theorem norm_diracBilinear_diracSlash_mul_diracSlash_mul_le {b : Vector 3}
    (hb : ‖b.spatialPart‖ ≤ b.timeComponent) (a : Vector 3) (Γ : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ χ : Fin 4 → ℂ) :
    ‖diracBilinear ψ (slash a * slash b * Γ) χ‖ ≤
      2 * b.timeComponent * (|a.timeComponent| + ‖a.spatialPart‖) *
        (‖Γ‖ * ‖WithLp.toLp 2 ψ‖ * ‖WithLp.toLp 2 χ‖) := by
  have hb0 := (norm_nonneg _).trans hb
  calc _ ≤ ‖slash a‖ * ‖slash b‖ * ‖Γ‖ * ‖WithLp.toLp 2 ψ‖ * ‖WithLp.toLp 2 χ‖ :=
        (norm_diracBilinear_le ψ χ _).trans (by gcongr; exact norm_mul₃_le)
    _ ≤ (|a.timeComponent| + ‖a.spatialPart‖) * (2 * b.timeComponent) * ‖Γ‖ *
          ‖WithLp.toLp 2 ψ‖ * ‖WithLp.toLp 2 χ‖ := by
        gcongr
        exacts [norm_diracSlash_le a, norm_diracSlash_le_two_mul_timeComponent hb]
    _ = _ := by ring

/-- A Dirac bilinear with two slashes to the right of a matrix `Γ`, the slash of a future causal
vector `b` standing next to `Γ`, is at most linear in the time component of `b`. -/
theorem norm_diracBilinear_mul_diracSlash_mul_diracSlash_le {b : Vector 3}
    (hb : ‖b.spatialPart‖ ≤ b.timeComponent) (a : Vector 3) (Γ : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ χ : Fin 4 → ℂ) :
    ‖diracBilinear ψ (Γ * slash b * slash a) χ‖ ≤
      2 * b.timeComponent * (|a.timeComponent| + ‖a.spatialPart‖) *
        (‖Γ‖ * ‖WithLp.toLp 2 ψ‖ * ‖WithLp.toLp 2 χ‖) := by
  have hb0 := (norm_nonneg _).trans hb
  calc _ ≤ ‖Γ‖ * ‖slash b‖ * ‖slash a‖ * ‖WithLp.toLp 2 ψ‖ * ‖WithLp.toLp 2 χ‖ :=
        (norm_diracBilinear_le ψ χ _).trans (by gcongr; exact norm_mul₃_le)
    _ ≤ ‖Γ‖ * (2 * b.timeComponent) * (|a.timeComponent| + ‖a.spatialPart‖) *
          ‖WithLp.toLp 2 ψ‖ * ‖WithLp.toLp 2 χ‖ := by
        gcongr
        exacts [norm_diracSlash_le_two_mul_timeComponent hb, norm_diracSlash_le a]
    _ = _ := by ring

end EpsilonEridani
