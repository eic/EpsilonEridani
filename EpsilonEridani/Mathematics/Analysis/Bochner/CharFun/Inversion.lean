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
the opposite Fourier phase convention (`EpsilonEridani.charFunDensity_eq_integral_charFun_neg`).
The continuous inversion density vanishes on open sets of measure zero
(`EpsilonEridani.charFunDensity_eqOn_zero_of_measure_zero`). A finite measure with
integrable characteristic function is absolutely continuous, with Radon–Nikodym derivative
given almost everywhere by this density
(`EpsilonEridani.absolutelyContinuous_of_integrable_charFun`,
`EpsilonEridani.rnDeriv_ae_eq_charFunDensity`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace EpsilonEridani

/-- At `ω`, the inversion density is `(2π)⁻¹` times the real part of the integral of
`exp (i ω s) * charFun ν (-s)` over `s`. -/
theorem charFunDensity_eq_integral_charFun_neg (ν : Measure ℝ) (ω : ℝ) :
    ν.charFunDensity ω = (2 * Real.pi)⁻¹ *
      (∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) * charFun ν (-s)).re := by
  rw [Measure.charFunDensity_def, ← integral_neg_eq_self
    (fun s : ℝ => Complex.exp (↑(ω * s) * Complex.I) * charFun ν (-s)) volume]
  simp only [neg_neg, Complex.ofReal_mul, Complex.ofReal_neg, mul_neg, neg_mul, mul_comm (ω : ℂ)]

/-- The continuous inversion density vanishes on every open set of measure zero. -/
theorem charFunDensity_eqOn_zero_of_measure_zero {ν : Measure ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hν : ν s = 0) : Set.EqOn ν.charFunDensity 0 s := by
  by_cases hfinite : IsFiniteMeasure ν
  · by_cases h : Integrable (charFun ν)
    · have hcont : Continuous ν.charFunDensity := Measure.continuous_charFunDensity
      rw [Measure.eq_withDensity_charFunDensity h, withDensity_apply _ hs.measurableSet,
        lintegral_eq_zero_iff hcont.measurable.ennreal_ofReal] at hν
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hs hcont.continuousOn
        continuous_const.continuousOn
      filter_upwards [hν] with ω hω
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (Measure.charFunDensity_nonneg ω)
    · exact fun ω _ => Measure.charFunDensity_of_not_integrable h ω
  · exact fun ω _ => congrFun (Measure.charFunDensity_of_not_isFiniteMeasure hfinite) ω

/-- A finite real measure with integrable characteristic function is absolutely continuous
with respect to Lebesgue measure. -/
theorem absolutelyContinuous_of_integrable_charFun {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (charFun ν)) : ν ≪ volume := by
  rw [Measure.eq_withDensity_charFunDensity h]
  exact withDensity_absolutelyContinuous _ _

/-- For a finite real measure with integrable characteristic function, its Lebesgue
Radon–Nikodym derivative equals the continuous inversion density almost everywhere. -/
theorem rnDeriv_ae_eq_charFunDensity {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (charFun ν)) :
    ν.rnDeriv volume =ᵐ[volume] fun ω => ENNReal.ofReal (ν.charFunDensity ω) := by
  nth_rw 1 [Measure.eq_withDensity_charFunDensity h]
  exact Measure.rnDeriv_withDensity volume
    Measure.continuous_charFunDensity.measurable.ennreal_ofReal

end EpsilonEridani
