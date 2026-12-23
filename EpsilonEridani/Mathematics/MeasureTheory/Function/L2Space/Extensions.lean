/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Extensions to `Mathlib.MeasureTheory.Function.L2Space`

* `MeasureTheory.MemLp.integral_norm_sq_eq_zero_iff`: a square-integrable function has vanishing
  mean squared norm exactly when it vanishes almost everywhere.
* `MeasureTheory.MemLp.integral_norm_sub_sq_eq_zero_iff`: two square-integrable functions have
  vanishing mean squared distance exactly when they agree almost everywhere.
-/

public section

namespace MeasureTheory

variable {α F : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]
  {f g : α → F}

/-- A square-integrable function has `∫ ‖f‖² dμ = 0` if and only if it vanishes almost
everywhere. -/
theorem MemLp.integral_norm_sq_eq_zero_iff (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)]
  exact Filter.eventually_congr (.of_forall fun x ↦ by simp)

/-- Two square-integrable functions have `∫ ‖f - g‖² dμ = 0` if and only if they agree almost
everywhere. -/
theorem MemLp.integral_norm_sub_sq_eq_zero_iff (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x - g x‖ ^ 2 ∂μ = 0 ↔ f =ᵐ[μ] g := by
  rw [← sub_ae_eq_zero]
  exact (hf.sub hg).integral_norm_sq_eq_zero_iff

end MeasureTheory
