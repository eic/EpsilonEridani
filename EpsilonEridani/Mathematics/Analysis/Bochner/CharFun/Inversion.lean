/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Support of the characteristic function inversion density

TauCeti's continuous inversion density vanishes outside the support of the measure
(`EpsilonEridani.support_charFunDensity_subset`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EpsilonEridani

/-- The function support of the continuous inversion density lies in the measure support. -/
theorem support_charFunDensity_subset {ν : Measure ℝ} :
    Function.support ν.charFunDensity ⊆ ν.support := by
  intro ω hω
  by_contra hω'
  have hs : IsOpen ν.supportᶜ := Measure.isOpen_compl_support
  apply hω
  by_cases hfinite : IsFiniteMeasure ν
  · by_cases h : Integrable (charFun ν)
    · have hcont : Continuous ν.charFunDensity := Measure.continuous_charFunDensity
      have hν := Measure.measure_compl_support (μ := ν)
      nth_rw 1 [Measure.eq_withDensity_charFunDensity h] at hν
      rw [withDensity_apply _ hs.measurableSet,
        lintegral_eq_zero_iff hcont.measurable.ennreal_ofReal] at hν
      have heq : ν.charFunDensity =ᵐ[volume.restrict ν.supportᶜ] 0 := by
        filter_upwards [hν] with x hx
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (Measure.charFunDensity_nonneg x)
      exact Measure.eqOn_open_of_ae_eq heq hs hcont.continuousOn
        continuous_const.continuousOn hω'
    · exact Measure.charFunDensity_of_not_integrable h ω
  · exact congrFun (Measure.charFunDensity_of_not_isFiniteMeasure hfinite) ω

end EpsilonEridani
