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
open scoped FourierTransform RealInnerProductSpace

/-- On a finite-dimensional real inner product space, the Fourier transform commutes with
integration over a parameter when the integrand is jointly integrable. -/
theorem _root_.MeasureTheory.Integrable.fourier_integral_comm {V β E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : Measure β} [SFinite ν]
    {F : V → β → E}
    (hF : Integrable (fun p : V × β => F p.1 p.2) (volume.prod ν)) (w : V) :
    𝓕 (fun t => ∫ y, F t y ∂ν) w = ∫ y, 𝓕 (fun t => F t y) w ∂ν := by
  let phase (t : V) := Real.fourierChar (-⟪t, w⟫)
  have hphase : Continuous phase :=
    Real.continuous_fourierChar.comp (by fun_prop)
  have h : Integrable (fun p : V × β => phase p.1 • F p.1 p.2)
      (volume.prod ν) := by
    have hphase_prod : StronglyMeasurable (fun p : V × β => phase p.1) :=
      hphase.stronglyMeasurable.comp_measurable measurable_fst
    exact hF.mono (hphase_prod.aestronglyMeasurable.fun_smul hF.aestronglyMeasurable)
      (ae_of_all _ fun p => (Circle.norm_smul (phase p.1) (F p.1 p.2)).le)
  simp only [Real.fourier_eq, Circle.smul_def, ← integral_smul]
  simpa only [phase, Circle.smul_def] using integral_integral_swap h

end EpsilonEridani
