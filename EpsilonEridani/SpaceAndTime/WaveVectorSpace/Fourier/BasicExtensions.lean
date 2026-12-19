/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.SpaceAndTime.WaveVectorSpace.Fourier.Basic

/-!
# Plancherel's identity on the real line

The ordinary-frequency Fourier transform on `ℝ` preserves the integral of the squared norm
under the continuity and integrability hypotheses of Physlib's Plancherel identity. This
specialization relates the time-domain and frequency-domain integrals of Hilbert-space-valued
signals.
-/

public section

open Real MeasureTheory
open scoped FourierTransform Matrix

namespace EpsilonEridani

/-- Plancherel's identity for continuous functions on `ℝ` valued in a complex Hilbert space,
when the function and its Fourier transform are integrable and square-integrable, in the
ordinary-frequency convention. -/
theorem _root_.Real.integral_norm_sq_fourier_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (f : ℝ → E) (hcont : Continuous f)
    (hf : Integrable f) (ht : Integrable (fun x ↦ ‖f x‖ ^ 2))
    (hF : Integrable (𝓕 f)) (hfreq : Integrable (fun x ↦ ‖𝓕 f x‖ ^ 2)) :
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  -- In one dimension the wave-vector Fourier transform with parameters `a = 0`, `b = -2π`
  -- is the ordinary-frequency Fourier integral under the coordinate isometries to `ℝ`.
  let e : WaveVectorSpace 1 ≃ₗᵢ[ℝ] ℝ :=
    (WaveVectorSpace.basis.repr.trans Space.basis.repr.symm).trans Space.oneEquiv
  let b : ℝˣ := Units.mk0 (-(2 * π)) (neg_ne_zero.mpr (mul_ne_zero two_ne_zero pi_ne_zero))
  let g : Space 1 → E := f ∘ Space.oneEquiv
  have hFourier : WaveVectorSpace.fourierIntegral 0 b g = (𝓕 f) ∘ e := by
    funext k
    rw [WaveVectorSpace.fourierIntegral_eq, Function.comp_apply,
      Real.fourier_real_eq_integral_exp_smul]
    simp only [b, Units.val_mk0, sub_zero, rpow_one, abs_neg, abs_of_pos (mul_pos two_pos pi_pos),
      div_self (mul_ne_zero two_ne_zero pi_ne_zero), one_rpow, one_smul]
    rw [← Space.oneEquiv.measurePreserving.integral_comp
      Space.oneEquiv.toHomeomorph.measurableEmbedding]
    congr 1
    funext x
    simp [g, e, Space.oneEquiv_coe, Space.basis_repr_symm_apply,
      WaveVectorSpace.basis_repr_apply, dotProduct, mul_comm (k 0), mul_assoc]
  have h := WaveVectorSpace.integral_norm_sq_fourierIntegral 0 b
    (hcont.comp Space.oneEquiv.continuous)
    (Space.oneEquiv.measurePreserving.integrable_comp_of_integrable hf)
    (Space.oneEquiv.measurePreserving.integrable_comp_of_integrable ht)
    (by rw [hFourier]; exact e.measurePreserving.integrable_comp_of_integrable hF)
    (by rw [hFourier]; exact e.measurePreserving.integrable_comp_of_integrable hfreq)
  rw [hFourier] at h
  simp only [zero_mul, rpow_zero, one_mul, Function.comp_apply] at h
  rw [e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x ↦ ‖𝓕 f x‖ ^ 2),
    Space.oneEquiv.measurePreserving.integral_comp Space.oneEquiv.toHomeomorph.measurableEmbedding
      (fun x ↦ ‖f x‖ ^ 2)] at h
  exact h

end EpsilonEridani
