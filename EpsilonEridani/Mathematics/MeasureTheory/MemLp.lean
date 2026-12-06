/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# `Lᵖ` functions supported in a set

* `memLp_of_support_subset_of_restrict`: a function supported in a set `s` that is in `Lᵖ` for
  the measure restricted to `s` is in `Lᵖ` for the whole measure. So an amplitude that is `L²`
  on a half-line and vanishes off it is `L²` on all of `ℝ`.
-/

@[expose] public section

namespace EpsilonEridani

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A function supported in `s` that is in `Lᵖ` for `μ` restricted to `s` is in `Lᵖ` for `μ`. -/
theorem memLp_of_support_subset_of_restrict {E : Type*} [NormedAddCommGroup E]
    {p : ENNReal} {s : Set α} {f : α → E} (hs : NullMeasurableSet s μ)
    (hsupp : Function.support f ⊆ s) (hf : MemLp f p (μ.restrict s)) : MemLp f p μ := by
  rw [← indicator_eq_self.2 hsupp]
  exact (memLp_indicator_iff_restrict hs).2 hf

end EpsilonEridani
