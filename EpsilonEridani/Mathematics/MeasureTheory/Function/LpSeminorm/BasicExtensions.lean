/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Extensions to `Mathlib.MeasureTheory.Function.LpSeminorm.Basic`

* `MeasureTheory.MemLp.of_bound_const_sub`: a function that stays a.e. within a bounded distance
  of a constant is in `Lᵖ` for a finite measure, for every `p`. It is the shifted companion of
  `MeasureTheory.MemLp.of_bound`.
-/

public section

namespace MeasureTheory

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ENNReal}
  [NormedAddCommGroup E]

/-- A function whose distance `‖c - f x‖` from a constant `c` is a.e. at most `C` is in `Lᵖ` for a
finite measure, for every `p`. -/
theorem MemLp.of_bound_const_sub [IsFiniteMeasure μ] {f : α → E} (hf : AEStronglyMeasurable f μ)
    (c : E) (C : ℝ) (hfC : ∀ᵐ x ∂μ, ‖c - f x‖ ≤ C) : MemLp f p μ :=
  .of_bound hf (‖c‖ + C) <| hfC.mono fun x hx ↦
    (norm_le_norm_add_norm_sub c (f x)).trans (add_le_add le_rfl hx)

end MeasureTheory
