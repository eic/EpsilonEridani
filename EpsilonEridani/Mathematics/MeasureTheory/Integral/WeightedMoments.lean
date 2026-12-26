/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted moments that determine a function

A real function whose first and second moments against a positive weight are those of a constant `c`
is almost everywhere equal to `c` (`EpsilonEridani.ae_eq_const_of_integral_mul_eq`): the moments
combine to the integral of `w (g - c) ^ 2`, which vanishes.
-/

public section

namespace EpsilonEridani

open MeasureTheory

/-- If the integrals of `w g` and `w g ^ 2` are `c` and `c ^ 2` times the integral of `w`, for a
weight `w` that is almost everywhere positive, then `g` is almost everywhere equal to `c`. -/
theorem ae_eq_const_of_integral_mul_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w g : X → ℝ} {c : ℝ} (hw₀ : ∀ᵐ x ∂μ, 0 < w x) (hw : Integrable w μ)
    (hwg : Integrable (fun x => w x * g x) μ) (hwg₂ : Integrable (fun x => w x * g x ^ 2) μ)
    (h₁ : ∫ x, w x * g x ∂μ = c * ∫ x, w x ∂μ)
    (h₂ : ∫ x, w x * g x ^ 2 ∂μ = c ^ 2 * ∫ x, w x ∂μ) : ∀ᵐ x ∂μ, g x = c := by
  have hexpand : (fun x => w x * (g x - c) ^ 2) = fun x =>
      (w x * g x ^ 2 + c ^ 2 * w x) - 2 * c * (w x * g x) := by
    funext x
    ring
  have hsum : Integrable (fun x => w x * g x ^ 2 + c ^ 2 * w x) μ := hwg₂.add (hw.const_mul _)
  have hint : Integrable (fun x => w x * (g x - c) ^ 2) μ := by
    rw [hexpand]
    exact hsum.sub (hwg.const_mul _)
  have hzero : ∫ x, w x * (g x - c) ^ 2 ∂μ = 0 := by
    rw [hexpand, integral_sub hsum (hwg.const_mul _), integral_add hwg₂ (hw.const_mul _),
      integral_const_mul, integral_const_mul, h₁, h₂]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (hw₀.mono fun x hx => mul_nonneg hx.le (sq_nonneg _)) hint).1 hzero
  filter_upwards [hae, hw₀] with x hx hwx
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hx).resolve_left hwx.ne'))

end EpsilonEridani
