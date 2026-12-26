/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import EpsilonEridani.Mathematics.MeasureTheory.Measure.WithDensityExtensions

/-!
# Final states weighted by a squared amplitude

A sum over hadronic final states is an integral over a measure space `(Ω, μ)`, which allows
phase-space integrals and discrete sums. For an amplitude `a : Ω → E`, with `E` the space of the
spin and colour components, `finalStateMeasure μ a` weights the final states by `‖a‖²`. Its images
under kinematic variables are the spectra of the parton densities
(`EpsilonEridani.Particles.Parton.PDF.FinalStateSum`) and of the fragmentation functions
(`EpsilonEridani.Particles.Fragmentation.Correlator`).
-/

public section

noncomputable section

namespace EpsilonEridani.Particles

open MeasureTheory
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- The final states weighted by the squared amplitude, summed over spin and colour. -/
def finalStateMeasure (μ : Measure Ω) (a : Ω → E) : Measure Ω := μ.withDensity fun ω => ‖a ω‖ₑ ^ 2

theorem finalStateMeasure_def (μ : Measure Ω) (a : Ω → E) :
    finalStateMeasure μ a = μ.withDensity fun ω => ‖a ω‖ₑ ^ 2 := (rfl)

theorem finalStateMeasure_absolutelyContinuous (μ : Measure Ω) (a : Ω → E) :
    finalStateMeasure μ a ≪ μ :=
  withDensity_absolutelyContinuous _ _

/-- Restricting the weighted final states to a set is weighting the restricted final states. -/
theorem restrict_finalStateMeasure {μ : Measure Ω} {S : Set Ω} (hS : NullMeasurableSet S μ)
    (a : Ω → E) : (finalStateMeasure μ a).restrict S = finalStateMeasure (μ.restrict S) a :=
  restrict_withDensity₀ hS _

end EpsilonEridani.Particles
