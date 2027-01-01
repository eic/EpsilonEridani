/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Support of the characteristic function inversion density

TauCeti's continuous inversion density vanishes outside the support of the measure
(`EpsilonEridani.support_charFunDensity_subset`).
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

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
