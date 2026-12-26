/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted moments that determine a function

A real function whose zeroth, first and second moments against a positive weight coincide is almost
everywhere equal to one (`EpsilonEridani.ae_eq_one_of_integral_mul_eq`): the three moments combine
to the integral of `w (g - 1) ^ 2`, which vanishes.
-/

public section

namespace EpsilonEridani

open MeasureTheory

/-- If the integrals of `w`, `w g` and `w g ^ 2` coincide, for a weight `w` that is almost
everywhere positive, then `g` is almost everywhere equal to one. -/
theorem ae_eq_one_of_integral_mul_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {w g : X → ℝ}
    (hw₀ : ∀ᵐ x ∂μ, 0 < w x) (hw : Integrable w μ) (hwg : Integrable (fun x => w x * g x) μ)
    (hwg₂ : Integrable (fun x => w x * g x ^ 2) μ) (h₁ : ∫ x, w x * g x ∂μ = ∫ x, w x ∂μ)
    (h₂ : ∫ x, w x * g x ^ 2 ∂μ = ∫ x, w x ∂μ) : ∀ᵐ x ∂μ, g x = 1 := by
  have hexpand : (fun x => w x * (g x - 1) ^ 2) = fun x =>
      (w x * g x ^ 2 + w x) - 2 * (w x * g x) := by
    funext x
    ring
  have hsum : Integrable (fun x => w x * g x ^ 2 + w x) μ := hwg₂.add hw
  have hint : Integrable (fun x => w x * (g x - 1) ^ 2) μ := by
    rw [hexpand]
    exact hsum.sub (hwg.const_mul 2)
  have hzero : ∫ x, w x * (g x - 1) ^ 2 ∂μ = 0 := by
    rw [hexpand, integral_sub hsum (hwg.const_mul 2), integral_add hwg₂ hw, integral_const_mul,
      h₁, h₂]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (hw₀.mono fun x hx => mul_nonneg hx.le (sq_nonneg _)) hint).1 hzero
  filter_upwards [hae, hw₀] with x hx hwx
  linarith [(pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hx).resolve_left hwx.ne')]

end EpsilonEridani
