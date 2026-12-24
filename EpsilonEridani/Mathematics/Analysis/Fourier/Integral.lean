/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier transforms of parametric integrals

Joint integrability permits taking the Fourier transform under a parameter integral by Fubini.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped FourierTransform

/-- The real Fourier transform commutes with integration over a parameter when the
integrand is jointly integrable. -/
theorem fourier_integral_comm {β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : Measure β} [SFinite ν]
    {F : ℝ → β → E}
    (hF : Integrable (fun p : ℝ × β => F p.1 p.2) (volume.prod ν)) (x : ℝ) :
    𝓕 (fun t => ∫ y, F t y ∂ν) x = ∫ y, 𝓕 (fun t => F t y) x ∂ν := by
  let phase (t : ℝ) := Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I)
  have hphase : Continuous phase := by
    unfold phase
    fun_prop
  have h : Integrable (fun p : ℝ × β => phase p.1 • F p.1 p.2)
      (volume.prod ν) := by
    refine hF.mono
      ((hphase.measurable.comp measurable_fst).aestronglyMeasurable.smul hF.aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by
      simp only [phase, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  simp only [Real.fourier_real_eq_integral_exp_smul, ← integral_smul]
  exact integral_integral_swap h

end EpsilonEridani
