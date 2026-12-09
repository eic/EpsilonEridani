/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Vanishing integral of a square

* `integral_sq_eq_zero_iff`: a real function whose square is integrable has `∫ f ^ 2 = 0`
  exactly when it vanishes almost everywhere. So a channel weight `∫ u ^ 2` of a wave function,
  or a profile overlap `∫ G ^ 2`, vanishes only for a null function.
-/

@[expose] public section

namespace EpsilonEridani

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A real function with integrable square has vanishing integral of its square exactly when it
vanishes almost everywhere. -/
theorem integral_sq_eq_zero_iff {f : α → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, f x ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h] with x hx <;> simpa using hx

end EpsilonEridani
