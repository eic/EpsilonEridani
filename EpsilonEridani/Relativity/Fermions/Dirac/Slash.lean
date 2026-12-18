/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Relativity.CliffordAlgebraExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.VolumeForm
import PhyslibAlpha.Mathematics.LeviCivita.Basic

/-!
# Chirality and Dirac slash traces

The chirality matrix anticommutes with a slash and commutes with the product of two slashes.
Two slashes between opposite chiral projectors give zero.
The trace of four slashes with a chirality insertion is expressed in terms of the
Minkowski volume form, using the existing four-slash trace identity and PhyslibAlpha's
`sum_leviCivitaSymbol_mul_prod`. With the slash convention of
`spaceTime.γ.Slash.slash` and the volume form normalized by ε₀₁₂₃ = −1,
the coefficient is `4 i`.

These identities are used in massless chiral-current spin traces.

See Peskin and Schroeder, *An Introduction to Quantum Field Theory*, §5.1.
-/

public section

noncomputable section

namespace EpsilonEridani

open spaceTime spaceTime.γ.Slash Lorentz Complex Matrix

/-- The slash coordinates are the Lorentz vector components reindexed by `finSumFinEquiv`
and coerced to `ℂ`. -/
theorem coord_eq_apply_finSumFinEquiv_symm (v : Vector 3) (i : Fin 4) :
    coord v i = (v (finSumFinEquiv.symm i) : ℂ) := by
  obtain ⟨j, rfl⟩ := (@finSumFinEquiv 1 3).surjective i
  rw [Equiv.symm_apply_apply]
  rcases j with j | j
  · rw [finSumFinEquiv_apply_left]
    fin_cases j
    rfl
  · rw [finSumFinEquiv_apply_right]
    fin_cases j <;> rfl

/-- The chirality matrix anticommutes with every slashed Lorentz vector. -/
theorem γ5_mul_slash (a : Vector 3) : γ5 * slash a = -(slash a * γ5) := by
  simp only [slash, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    spaceTime.γ5_mul_γ, smul_neg, Finset.sum_neg_distrib]

/-- The chirality matrix commutes with an even product of two slashes. -/
theorem γ5_mul_slash_mul_slash (a b : Vector 3) :
    γ5 * (slash a * slash b) = (slash a * slash b) * γ5 := by
  rw [← mul_assoc, γ5_mul_slash, neg_mul, mul_assoc, γ5_mul_slash, mul_neg, neg_neg,
    mul_assoc]

/-- Two slashes preserve chirality, so projection onto opposite chiralities gives zero. -/
@[simp]
theorem rightChiralProjector_mul_slash_mul_slash_mul_leftChiralProjector_eq_zero
    (k v : Vector 3) :
    rightChiralProjector * (slash k * slash v * leftChiralProjector) = 0 := by
  have hc : rightChiralProjector * (slash k * slash v) =
      (slash k * slash v) * rightChiralProjector := by
    rw [rightChiralProjector_eq]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
      γ5_mul_slash_mul_slash]
  rw [← mul_assoc, hc, mul_rightChiralProjector_mul_leftChiralProjector]

/-- For a purely left-handed charged-current vertex, the right-handed incoming fermion
trace vanishes. The unit-normalized vertex is `(slash v) P_L`. -/
theorem trace_rightChiralProjector_mul_slash_mul_leftChiralProjector_eq_zero
    (k k' v w : Vector 3) :
    Matrix.trace (rightChiralProjector * (slash k * slash v * leftChiralProjector) *
      (slash k' * slash w * leftChiralProjector)) = 0 := by
  rw [rightChiralProjector_mul_slash_mul_slash_mul_leftChiralProjector_eq_zero, zero_mul,
    Matrix.trace_zero]

/-- The trace of four slashes with a chirality insertion is `4 i ε(a,b,c,d)` for the
Minkowski volume form in the convention ε₀₁₂₃ = −1. -/
theorem gamma5_slash_mul_slash_mul_slash_mul_slash_trace_eq_volumeForm
    (a b c d : Vector 3) :
    Matrix.trace (γ5 * slash a * slash b * slash c * slash d) =
      4 * I * (minkowskiVolumeForm ![a, b, c, d] : ℂ) := by
  rw [spaceTime.γ.Trace.gamma5_slash_mul_slash_mul_slash_mul_slash_trace,
    minkowskiVolumeForm_apply, ofReal_neg]
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => coord (![a, b, c, d] i) j
  have h := sum_leviCivitaSymbol_mul_prod M id
  rw [leviCivitaSymbol_id, Int.cast_one, mul_one] at h
  have hdet : M.det =
      (Matrix.det (Matrix.of fun i j => (![a, b, c, d] j) (finSumFinEquiv.symm i)) : ℝ) := by
    let R : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j => (![a, b, c, d] j) (finSumFinEquiv.symm i)
    have hR : Mᵀ = Complex.ofRealHom.mapMatrix R := by
      ext i j
      simpa only [M, R, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, Complex.ofRealHom_eq_coe] using
        coord_eq_apply_finSumFinEquiv_symm (![a, b, c, d] j) i
    rw [← Matrix.det_transpose M, hR]
    exact (Complex.ofRealHom.map_det R).symm
  rw [hdet] at h
  rw [← h]
  -- Expand the sum over four-tuples by separating out each successive coordinate.
  simp_rw [← (Fin.consEquiv (fun _ : Fin 4 => Fin 4)).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  simp_rw [← (Fin.consEquiv (fun _ : Fin 3 => Fin 4)).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  simp_rw [← (Fin.consEquiv (fun _ : Fin 2 => Fin 4)).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  simp_rw [← (Fin.consEquiv (fun _ : Fin 1 => Fin 4)).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply]
  simp only [Fintype.sum_unique, Fin.prod_univ_four, M, Matrix.of_apply, id_eq, Fin.cons_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  -- The empty tail has no entries.
  rw [mul_neg, ← neg_mul, ← neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [← mul_assoc]
  rfl

end EpsilonEridani
