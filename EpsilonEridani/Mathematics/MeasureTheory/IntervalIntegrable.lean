/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integrability after division by the variable

If `f x / x` is integrable on an interval, so is `f`: off the null set `{0}`, `f x` is that
integrand times the factor `x`, which is bounded on the interval. Kernels with a `1 / x`
singularity are paired with test functions `f` for which `f x / x` is integrable, and this
spares them a separate integrability hypothesis on `f`.

## Main results

* `EpsilonEridani.intervalIntegrable_of_intervalIntegrable_div_id`: `f / id` interval integrable
  implies `f` interval integrable.
-/

public section

namespace EpsilonEridani

open MeasureTheory

/-- If `f x / x` is integrable on an interval, so is `f`: off `x = 0`, `f x` is that integrand
times the factor `x`, which is continuous and hence bounded on the interval. -/
theorem intervalIntegrable_of_intervalIntegrable_div_id {f : ℝ → ℝ} {a b : ℝ}
    (h : IntervalIntegrable (fun x => f x / x) volume a b) :
    IntervalIntegrable f volume a b :=
  (h.continuousOn_mul (g := fun x => x) continuousOn_id).congr_ae <| by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with x hx
    field_simp [hx]

end EpsilonEridani
