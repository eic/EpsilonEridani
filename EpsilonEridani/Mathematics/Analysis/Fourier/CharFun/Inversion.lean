/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Radon–Nikodym derivative of the characteristic function inversion density

TauCeti's characteristic function inversion theorem gives the Radon–Nikodym derivative of
a finite measure with an integrable characteristic function.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace EpsilonEridani

/-- For a finite real measure with integrable characteristic function, its Radon–Nikodym
derivative has the continuous inversion density as a Lebesgue-a.e. representative. -/
theorem ae_rnDeriv_eq_charFunDensity {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : Integrable (charFun ν)) :
    ν.rnDeriv volume =ᵐ[volume] fun ω => ENNReal.ofReal (ν.charFunDensity ω) := by
  nth_rw 1 [Measure.eq_withDensity_charFunDensity h]
  exact Measure.rnDeriv_withDensity volume
    Measure.continuous_charFunDensity.measurable.ennreal_ofReal

end EpsilonEridani
