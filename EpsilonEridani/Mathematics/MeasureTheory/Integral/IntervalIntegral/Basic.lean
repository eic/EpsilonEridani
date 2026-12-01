/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integrability after division by a function

If `f x / g x` is integrable on an interval for a continuous `g` that vanishes only on a null
set, so is `f`: almost everywhere `f x` is that integrand times the factor `g x`, which is
bounded on the interval. Kernels with a `1 / x` or `1 / (1 - x)` singularity are paired with
test functions `f` for which `f x / x` or `(f x - f 1) / (1 - x)` is integrable, and this spares
them a separate integrability hypothesis on `f`.

## Main results

* `IntervalIntegrable.of_div`: `f / g` interval integrable, with `g` continuous and almost
  everywhere nonzero, implies `f` interval integrable.
* `IntervalIntegrable.of_div_id`: the case `g x = x`, for a measure without atoms at `0`.
-/

public section

open MeasureTheory

namespace IntervalIntegrable

variable {f g : ℝ → ℝ} {a b : ℝ} {μ : Measure ℝ}

/-- If `f x / g x` is integrable on an interval, with `g` continuous there and nonzero almost
everywhere, then so is `f`: almost everywhere `f x` is that integrand times the factor `g x`,
which is bounded on the interval. -/
theorem of_div (h : IntervalIntegrable (fun x => f x / g x) μ a b)
    (hg : ContinuousOn g (Set.uIcc a b)) (hg₀ : ∀ᵐ x ∂μ, g x ≠ 0) :
    IntervalIntegrable f μ a b :=
  (h.continuousOn_mul hg).congr_ae <| by
    filter_upwards [ae_restrict_of_ae hg₀] with x hx
    field_simp

/-- If `f x / x` is integrable on an interval, so is `f`, for a measure that gives `{0}` no
mass: off `x = 0`, `f x` is that integrand times the factor `x`. -/
theorem of_div_id [NullSingletonClass μ] (h : IntervalIntegrable (fun x => f x / x) μ a b) :
    IntervalIntegrable f μ a b :=
  h.of_div (g := fun x => x) (by fun_prop) (Measure.ae_ne μ 0)

end IntervalIntegrable
