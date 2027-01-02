/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The absolutely continuous part of the Lebesgue decomposition

`MeasureTheory.Measure.le_withDensity_rnDeriv_of_le_of_absolutelyContinuous` bounds an absolutely
continuous measure dominated by `ν` by the absolutely continuous part of `ν`.
-/

public section

namespace MeasureTheory.Measure

open Set

variable {α : Type*} [MeasurableSpace α] {ν μ : Measure α}

/-- In the Lebesgue decomposition of `ν` with respect to `μ`, the absolutely continuous part
dominates every measure below `ν` that is absolutely continuous with respect to `μ`. -/
theorem le_withDensity_rnDeriv_of_le_of_absolutelyContinuous {ρ : Measure α}
    [ν.HaveLebesgueDecomposition μ] (hle : ρ ≤ ν) (hac : ρ ≪ μ) :
    ρ ≤ μ.withDensity (ν.rnDeriv μ) := by
  have hsing := Measure.mutuallySingular_singularPart ν μ
  have hρ : ρ.restrict hsing.nullSet = ρ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (hac hsing.measure_compl_nullSet))
  have hν : ν.restrict hsing.nullSet = μ.withDensity (ν.rnDeriv μ) := by
    have hdecomp := congrArg (fun m : Measure α => m.restrict hsing.nullSet)
      (Measure.rnDeriv_add_singularPart ν μ)
    simpa only [Measure.restrict_add, restrict_withDensity hsing.measurableSet_nullSet,
      hsing.restrict_nullSet, hsing.restrict_nullSet', add_zero] using hdecomp.symm
  rw [← hρ, ← hν]
  exact Measure.restrict_mono (Subset.rfl) hle

end MeasureTheory.Measure
