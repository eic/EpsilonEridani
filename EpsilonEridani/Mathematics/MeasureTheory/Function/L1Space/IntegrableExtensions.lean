/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrable moments of compactly truncated functions

An integrable function restricted to a compact set has finite moments of every natural order.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

/-- The norm of an integrable function truncated to a compact set has finite weighted
moments of every natural order, with respect to the same measure. -/
theorem integrable_norm_pow_mul_norm_indicator {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] {μ : Measure E}
    {s : Set E} {f : E → F} (hs : IsCompact s) (hf : IntegrableOn f s μ) (k : ℕ) :
    Integrable (fun x => ‖x‖ ^ k * ‖s.indicator f x‖) μ := by
  have hi : IntegrableOn (fun x => ‖x‖ ^ k * ‖f x‖) s μ :=
    IntegrableOn.continuousOn_mul (by fun_prop) hf.norm hs
  convert hi.integrable_indicator hs.measurableSet using 1
  ext x
  rw [norm_indicator_eq_indicator_norm, indicator_mul_right]

end EpsilonEridani
