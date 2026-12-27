/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Reflected characteristic function inversion and its density

Reflecting the integration variable in TauCeti's inversion formula gives the density in
the opposite Fourier phase convention. TauCeti's inversion theorem also gives absolute
continuity and the Radon–Nikodym derivative of a finite measure with an integrable
characteristic function.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace EpsilonEridani

/-- Reflect the integration variable to use the positive Fourier phase and the characteristic
function at the opposite argument. -/
theorem charFunDensity_eq_integral_neg (ν : Measure ℝ) (ω : ℝ) :
    ν.charFunDensity ω = (2 * Real.pi)⁻¹ *
      (∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) * charFun ν (-s)).re := by
  rw [Measure.charFunDensity_def, ← integral_neg_eq_self
    (fun s : ℝ => Complex.exp (↑(ω * s) * Complex.I) * charFun ν (-s)) volume]
  simp only [neg_neg, Complex.ofReal_mul, Complex.ofReal_neg, mul_neg, neg_mul, mul_comm (ω : ℂ)]

/-- A finite real measure with integrable characteristic function is absolutely continuous
with respect to Lebesgue measure. -/
theorem absolutelyContinuous_of_integrable_charFun {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (charFun ν)) : ν ≪ volume := by
  rw [Measure.eq_withDensity_charFunDensity h]
  exact withDensity_absolutelyContinuous _ _

/-- For a finite real measure with integrable characteristic function, its Radon–Nikodym
derivative has the continuous inversion density as a Lebesgue-a.e. representative. -/
theorem ae_rnDeriv_eq_charFunDensity {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (charFun ν)) :
    ν.rnDeriv volume =ᵐ[volume] fun ω => ENNReal.ofReal (ν.charFunDensity ω) := by
  nth_rw 1 [Measure.eq_withDensity_charFunDensity h]
  exact Measure.rnDeriv_withDensity volume
    Measure.continuous_charFunDensity.measurable.ennreal_ofReal

end EpsilonEridani
