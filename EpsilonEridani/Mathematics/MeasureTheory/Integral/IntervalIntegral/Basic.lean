/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.DSlope

/-!
# Interval integrability and divergence of interval integrals

If `f x / g x` is integrable on an interval for a continuous `g` that vanishes only on a null
subset of the interval, so is `f`: almost everywhere there `f x` is that integrand times the
factor `g x`, which is bounded on the interval. Kernels with a `1 / x` or `1 / (1 - x)`
singularity are paired with test functions `f` for which `f x / x` or `(f x - f 1) / (1 - x)` is
integrable, and this spares them a separate integrability hypothesis on `f`. A function continuous
on a half-line `Iic b` is likewise interval integrable up to `b`. Finally, for finitely many
functions non-negative below `b`, the integral up to `b` of their sum diverges as the lower limit
falls as soon as that of one of them does, which is how the divergence of one kernel's integral
passes to a sum of kernels. Divergence also passes to a larger integrand and is preserved
by changing the upper limit across an interval on which the integrand is integrable.
For a continuous complex-valued function differentiable at a point, the corresponding
difference quotient is interval integrable, giving the local condition used in Dini inversion.

## Main results

* `IntervalIntegrable.of_div`: for functions valued in a normed division ring, `f / g` interval
  integrable, with `g` continuous on the interval and almost everywhere nonzero there, implies `f`
  interval integrable.
* `IntervalIntegrable.of_div_id`: the case `g x = x`, for a measure without atoms, so that `0`
  carries no mass.
* `ContinuousOn.intervalIntegrable_of_Iic`: a function continuous on the half-line `Iic b` is
  interval integrable between any `a ≤ b` and `b`, the half-line form of
  `ContinuousOn.intervalIntegrable_of_Icc` used for kernels integrated up to a fixed upper limit.
* `EpsilonEridani.intervalIntegrable_sub_div_sub_of_differentiableAt`: interval integrability of
  the difference quotient of a continuous function at a point of differentiability.
* `intervalIntegral.tendsto_integral_finsetSum_atBot_atTop`: for finitely many functions
  non-negative below `b`, the integral up to `b` of their sum, against a measure without atoms,
  diverges as the lower limit falls as soon as that of one of them does.
* `EpsilonEridani.tendsto_integral_atBot_atTop_mono`: divergence passes to a larger integrand.
* `EpsilonEridani.tendsto_integral_atBot_atTop_of_intervalIntegrable`: changing the upper limit
  preserves divergence if the integrand is integrable between the two upper limits.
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

/-- A function continuous on the half-line `Iic b` is interval integrable between any `a ≤ b` and
`b`. -/
theorem ContinuousOn.intervalIntegrable_of_Iic {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] {u : ℝ → E} {a b : ℝ} (h : a ≤ b)
    (hu : ContinuousOn u (Set.Iic b)) : IntervalIntegrable u μ a b :=
  (hu.mono Set.Icc_subset_Iic_self).intervalIntegrable_of_Icc h

/-- For finitely many functions non-negative below `b` and interval integrable up to `b` with
respect to a measure without atoms, the integral up to `b` of their sum diverges as the lower limit
falls as soon as that of one of them does. -/
theorem intervalIntegral.tendsto_integral_finsetSum_atBot_atTop {ι : Type*} {s : Finset ι}
    {f : ι → ℝ → ℝ} {b : ℝ} {i : ι} {μ : Measure ℝ} [NullSingletonClass μ] (hi : i ∈ s)
    (hf : ∀ j ∈ s, ∀ a ≤ b, IntervalIntegrable (f j) μ a b)
    (hf0 : ∀ j ∈ s, ∀ x < b, 0 ≤ f j x)
    (hdiv : Filter.Tendsto (fun a => ∫ x in a..b, f i x ∂μ) Filter.atBot Filter.atTop) :
    Filter.Tendsto (fun a => ∫ x in a..b, ∑ j ∈ s, f j x ∂μ) Filter.atBot Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atBot ?_ hdiv
  filter_upwards [Filter.eventually_le_atBot b] with a ha
  rw [intervalIntegral.integral_finsetSum fun j hj => hf j hj a ha]
  -- Each function is non-negative on `[a, b]` away from the null point `b`.
  refine Finset.single_le_sum (fun j hj => intervalIntegral.integral_nonneg_of_ae_restrict ha ?_) hi
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne μ b)]
    with x hx hxb
  exact hf0 j hj x (lt_of_le_of_ne hx.2 hxb)

namespace EpsilonEridani

open Filter

/-- The difference quotient of a continuous complex-valued function at a point where it is
real differentiable is integrable on every bounded interval. -/
theorem intervalIntegrable_sub_div_sub_of_differentiableAt {f : ℝ → ℂ} {s : ℝ}
    (hf : Continuous f) (hd : DifferentiableAt ℝ f s) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (f t - f s) / ((t - s : ℝ) : ℂ)) volume a b := by
  have hds : Continuous (dslope f s) := by
    rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨hf.continuousOn, hd⟩
  refine (hds.intervalIntegrable a b).congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Measure.ae_ne volume s] with t ht
  rw [dslope_of_ne _ ht, slope_def_module, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Divergence of an integral as the lower limit tends to `-∞` passes to a larger integrand. -/
theorem tendsto_integral_atBot_atTop_mono {f g : ℝ → ℝ} {μ : Measure ℝ} {b : ℝ}
    (hf : ∀ a ≤ b, IntervalIntegrable f μ a b) (hg : ∀ a ≤ b, IntervalIntegrable g μ a b)
    (hfg : ∀ x ≤ b, f x ≤ g x)
    (hdiv : Tendsto (fun a => ∫ x in a..b, f x ∂μ) atBot atTop) :
    Tendsto (fun a => ∫ x in a..b, g x ∂μ) atBot atTop := by
  refine tendsto_atTop_mono' atBot ?_ hdiv
  filter_upwards [eventually_le_atBot b] with a ha
  exact intervalIntegral.integral_mono_on ha (hf a ha) (hg a ha)
    (fun x hx => hfg x hx.2)

/-- Changing the upper limit adds a fixed interval integral and preserves divergence. -/
theorem tendsto_integral_atBot_atTop_of_intervalIntegrable {f : ℝ → ℝ} {μ : Measure ℝ} {b c : ℝ}
    (hf : ∀ a ≤ b, IntervalIntegrable f μ a b) (hbc : IntervalIntegrable f μ b c)
    (hdiv : Tendsto (fun a => ∫ x in a..b, f x ∂μ) atBot atTop) :
    Tendsto (fun a => ∫ x in a..c, f x ∂μ) atBot atTop := by
  refine (tendsto_atTop_add_const_right _ (∫ x in b..c, f x ∂μ) hdiv).congr' ?_
  filter_upwards [eventually_le_atBot b] with a ha
  exact intervalIntegral.integral_add_adjacent_intervals (hf a ha) hbc

end EpsilonEridani
