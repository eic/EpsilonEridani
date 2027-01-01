/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.MeasureTheory.Measure.Support
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The characteristic function inversion density

TauCeti's continuous inversion density vanishes outside the support of the measure
(`EpsilonEridani.support_charFunDensity_subset`). For a finite measure with integrable
characteristic function it agrees almost everywhere with the Radon–Nikodym derivative,
after conversion to extended nonnegative reals.
-/

public section

open MeasureTheory Set
open scoped FourierTransform

namespace EpsilonEridani

/-- The inversion density is the real part of the positive-phase transform of the reflected
characteristic function, with the angular-frequency normalization `1 / (2π)`. -/
theorem charFunDensity_eq_integral_charFun_neg (ν : Measure ℝ) (ω : ℝ) :
    ν.charFunDensity ω = (2 * Real.pi)⁻¹ *
      (∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) * charFun ν (-s)).re := by
  rw [Measure.charFunDensity_eq_re_fourierInv]
  have hdilate : (fun v : ℝ => charFun ν ((-2 * Real.pi) • v)) =
      fun v : ℝ => (fun s : ℝ => charFun ν (-s)) ((2 * Real.pi) • v) := by
    funext v
    simp only [smul_eq_mul, neg_mul]
  have hfreq : (2 * Real.pi)⁻¹ • ω = ω / (2 * Real.pi) := by
    simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hdilate, TauCeti.fourierInv_comp_smul (fun s : ℝ => charFun ν (-s)) _ ω,
    Module.finrank_self, pow_one, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    Complex.smul_re, smul_eq_mul, hfreq, Real.fourierInv_div_two_pi]
  simp only [smul_eq_mul, mul_comm _ ω]

/-- A finite real measure with integrable characteristic function has Radon–Nikodym derivative
given almost everywhere by the characteristic function inversion density. -/
theorem rnDeriv_ae_eq_ofReal_charFunDensity {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hchar : Integrable (charFun ν)) :
    ν.rnDeriv volume =ᵐ[volume] fun ω => ENNReal.ofReal (ν.charFunDensity ω) := by
  nth_rw 1 [Measure.eq_withDensity_charFunDensity hchar]
  exact Measure.rnDeriv_withDensity volume
    Measure.continuous_charFunDensity.measurable.ennreal_ofReal

/-- The function support of the continuous inversion density lies in the measure support. -/
theorem support_charFunDensity_subset {ν : Measure ℝ} :
    Function.support ν.charFunDensity ⊆ ν.support := by
  by_cases hfinite : IsFiniteMeasure ν
  · by_cases h : Integrable (charFun ν)
    · have hs : ν.support = tsupport ν.charFunDensity := by
        nth_rw 1 [Measure.eq_withDensity_charFunDensity h]
        exact Measure.support_withDensity_ofReal Measure.continuous_charFunDensity
          Measure.charFunDensity_nonneg
      rw [hs]
      exact subset_tsupport (f := ν.charFunDensity)
    · simp [Measure.charFunDensity_of_not_integrable h]
  · simp [Measure.charFunDensity_of_not_isFiniteMeasure hfinite]

end EpsilonEridani
