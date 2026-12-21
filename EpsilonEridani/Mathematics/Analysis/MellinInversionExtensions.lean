/-
Copyright (c) 2026 The Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Almost-everywhere Mellin inversion

If a function has an absolutely convergent Mellin transform on a vertical line and the
transform is integrable along that line, Mellin inversion recovers the function almost
everywhere on the positive half-line. This extends Mathlib's `mellinInv_mellin_eq`, which
recovers the value at a point of continuity, using TauCeti's `Integrable.fourierInv_fourier_ae_eq`
and the equality of the Lebesgue and multiplicative Haar null sets on the positive ray.
-/

public section

open Complex MeasureTheory Set
open scoped FourierTransform

namespace EpsilonEridani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Mellin inversion along `Re s = σ` recovers the density almost everywhere on `(0, ∞)`
when both the original transform and the inverse integral converge absolutely. -/
theorem mellinInv_mellin_ae_eq {σ : ℝ} {f : ℝ → E} (hf : MellinConvergent f σ)
    (hF : VerticalIntegrable (mellin f) σ) :
    mellinInv σ (mellin f) =ᵐ[volume.restrict (Ioi 0)] f := by
  let g (u : ℝ) := Real.exp (-σ * u) • f (Real.exp (-u))
  have hg : Integrable g := (TauCeti.mellinConvergent_ofReal_iff_integrable_exp_smul f σ).mp hf
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hprofile : (fun y : ℝ => mellin f ((σ : ℂ) + 2 * Real.pi * y * I)) = 𝓕 g := by
    funext y
    rw [mellin_eq_fourier]
    simp [g, mul_div_cancel_left₀ _ h2π]
  have hgF : Integrable (𝓕 g) := by
    rw [← hprofile]
    have h := hF.comp_mul_right' h2π
    simpa only [ofReal_mul, ofReal_ofNat, mul_comm (2 * (Real.pi : ℂ))] using h
  have he : MeasurableEmbedding (fun u : ℝ => Real.exp (-u)) :=
    (Real.continuous_exp.comp continuous_neg).measurableEmbedding
      (Real.exp_injective.comp neg_injective)
  rw [← TauCeti.ae_multHaar_eq_ae_volume_Ioi, ← TauCeti.map_volume_exp_neg]
  apply he.ae_map_iff.mpr
  filter_upwards [hg.fourierInv_fourier_ae_eq hgF] with u hu
  rw [mellinInv_eq_fourierInv σ (mellin f) (Real.exp_pos (-u)), Real.log_exp, neg_neg,
    hprofile, hu, ← ofReal_neg, ← ofReal_cpow (Real.exp_pos (-u)).le, Complex.coe_smul]
  simp only [g, Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp, smul_smul,
    ← Real.exp_add]
  have hcancel : -u * -σ + -σ * u = 0 := by ring
  rw [hcancel, Real.exp_zero, one_smul]

end EpsilonEridani
