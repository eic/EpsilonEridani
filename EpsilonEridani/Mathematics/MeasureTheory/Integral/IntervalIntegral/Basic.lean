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
subset of the interval, so is `f`: almost everywhere there `f x` is that integrand times the
factor `g x`, which is bounded on the interval. Kernels with a `1 / x` or `1 / (1 - x)`
singularity are paired with test functions `f` for which `f x / x` or `(f x - f 1) / (1 - x)` is
integrable, and this spares them a separate integrability hypothesis on `f`.

## Main results

* `IntervalIntegrable.of_div`: for functions valued in a normed division ring, `f / g` interval
  integrable, with `g` continuous on the interval and almost everywhere nonzero there, implies `f`
  interval integrable.
* `IntervalIntegrable.of_div_id`: the case `g x = x`, for a measure without atoms, so that `0`
  carries no mass.
-/

public section

open MeasureTheory

namespace IntervalIntegrable

variable {a b : ℝ} {μ : Measure ℝ}

/-- If `f x / g x` is integrable on an interval, with `g` continuous there and nonzero almost
everywhere on the interval, then so is `f`: almost everywhere there `f x` is that integrand times
the factor `g x`, which is bounded on the interval. -/
theorem of_div {𝕜 : Type*} [NormedDivisionRing 𝕜] {f g : ℝ → 𝕜}
    (h : IntervalIntegrable (fun x => f x / g x) μ a b) (hg : ContinuousOn g (Set.uIcc a b))
    (hg₀ : ∀ᵐ x ∂μ.restrict (Set.uIoc a b), g x ≠ 0) :
    IntervalIntegrable f μ a b :=
  (h.mul_continuousOn hg).congr_ae <| by
    filter_upwards [hg₀] with x hx
    exact div_mul_cancel₀ _ hx

/-- If `f x / x` is integrable on an interval, so is `f`, for a measure that gives every singleton
zero mass: in particular `{0}` is null, and off `x = 0`, `f x` is that integrand times the factor
`x`. -/
theorem of_div_id {f : ℝ → ℝ} [NullSingletonClass μ]
    (h : IntervalIntegrable (fun x => f x / x) μ a b) : IntervalIntegrable f μ a b :=
  h.of_div (g := fun x => x) (by fun_prop) (ae_restrict_of_ae (Measure.ae_ne μ 0))

end IntervalIntegrable
