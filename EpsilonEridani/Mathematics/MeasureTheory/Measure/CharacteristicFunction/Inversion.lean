/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The characteristic function inversion density

For a finite measure with integrable characteristic function, TauCeti's
`Measure.eq_withDensity_charFunDensity` represents the measure by its continuous inversion density.
The lemmas `Measure.rnDeriv_ae_eq_ofReal_charFunDensity` and `Measure.tsupport_charFunDensity`
identify the Radon–Nikodym derivative and the support, respectively.
`Measure.support_charFunDensity_subset` gives vanishing outside the measure support.
-/

public section

open MeasureTheory Set
open scoped FourierTransform

namespace MeasureTheory.Measure

/-- The characteristic function inversion density in angular-frequency normalization is the
scaled real part of the Fourier transform of the reflected characteristic function. This follows
from TauCeti's `Measure.charFunDensity_eq_re_fourierInv` by rescaling the frequency. -/
theorem charFunDensity_eq_inv_two_pi_mul_re_fourier_charFun_comp_neg
    (ν : Measure ℝ) (ω : ℝ) :
    ν.charFunDensity ω =
      (2 * Real.pi)⁻¹ * (𝓕 (fun s : ℝ => charFun ν (-s)) (-(ω / (2 * Real.pi)))).re := by
  rw [Measure.charFunDensity_eq_re_fourierInv]
  have hscale : (fun s : ℝ => charFun ν ((-2 * Real.pi) • s)) =
      fun s => charFun ν (-((2 * Real.pi) • s)) := by
    simp only [neg_mul, neg_smul]
  rw [hscale, TauCeti.fourierInv_comp_smul (fun s : ℝ => charFun ν (-s)),
    Real.fourierInv_eq_fourier_neg]
  simp only [Module.finrank_self, pow_one, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    Complex.smul_re, smul_eq_mul, div_eq_inv_mul]

/-- A finite real measure with integrable characteristic function has Radon–Nikodym derivative
given almost everywhere by the characteristic function inversion density. -/
theorem rnDeriv_ae_eq_ofReal_charFunDensity {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hchar : Integrable (charFun ν)) :
    ν.rnDeriv volume =ᵐ[volume] fun ω => ENNReal.ofReal (ν.charFunDensity ω) := by
  conv_lhs => rw [Measure.eq_withDensity_charFunDensity hchar]
  exact Measure.rnDeriv_withDensity volume
    Measure.continuous_charFunDensity.measurable.ennreal_ofReal

/-- The closed support of the inversion density is the support of a finite measure with
integrable characteristic function. -/
theorem tsupport_charFunDensity {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hchar : Integrable (charFun ν)) :
    tsupport ν.charFunDensity = ν.support := by
  rw [← Measure.support_withDensity_ofReal (μ := volume) Measure.continuous_charFunDensity
    Measure.charFunDensity_nonneg, ← Measure.eq_withDensity_charFunDensity hchar]

/-- The function support of the continuous inversion density lies in the measure support. -/
theorem support_charFunDensity_subset {ν : Measure ℝ} :
    Function.support ν.charFunDensity ⊆ ν.support := by
  by_cases hfinite : IsFiniteMeasure ν
  · by_cases h : Integrable (charFun ν)
    · rw [← tsupport_charFunDensity h]
      exact subset_tsupport (f := ν.charFunDensity)
    · simp [Measure.charFunDensity_of_not_integrable h]
  · simp [Measure.charFunDensity_of_not_isFiniteMeasure hfinite]

end MeasureTheory.Measure
