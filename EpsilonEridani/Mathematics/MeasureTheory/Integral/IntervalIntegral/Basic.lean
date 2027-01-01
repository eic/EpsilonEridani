/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Constructions.UnitInterval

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
passes to a sum of kernels. Divergence also passes to a larger integrand, and it implies that the
integrand is interval integrable up to `b`. A function non-negative on `(a, b)` is almost everywhere
non-negative on `(a, b]`, the form in which non-negativity enters these integrals. The affine map
`v ↦ a + v (b - a)` turns integrals over `[a, b]` into integrals over `[0, 1]`.

## Main results

* `IntervalIntegrable.of_div`: for functions valued in a normed division ring, `f / g` interval
  integrable, with `g` continuous on the interval and almost everywhere nonzero there, implies `f`
  interval integrable.
* `IntervalIntegrable.of_div_id`: the case `g x = x`, for a measure without atoms, so that `0`
  carries no mass.
* `ContinuousOn.intervalIntegrable_of_Iic`: a function continuous on the half-line `Iic b` is
  interval integrable between any `a ≤ b` and `b`, the half-line form of
  `ContinuousOn.intervalIntegrable_of_Icc` used for kernels integrated up to a fixed upper limit.
* `ContinuousOn.intervalIntegrable_div_ofReal_sub`: the Cauchy integrand `f x / (x - w)`
  of a continuous function `f` is interval integrable for `w` off the real line.
* `intervalIntegral.tendsto_integral_finsetSum_atBot_atTop`: for finitely many functions
  non-negative below `b`, the integral up to `b` of their sum, against a measure without atoms,
  diverges as the lower limit falls as soon as that of one of them does.
* `MeasureTheory.setIntegral_Icc_eq_smul_setIntegral_comp_add_mul`: the substitution
  `y = a + v (b - a)` from `[a, b]` to `[0, 1]`.
* `EpsilonEridani.ae_nonneg_restrict_Ioc`: non-negativity on `(a, b)` gives almost everywhere
  non-negativity on `(a, b]`.
* `EpsilonEridani.aestronglyMeasurable_restrict_Iic_of_intervalIntegrable`: a function interval
  integrable between every `a ≤ b` and `b` is almost everywhere strongly measurable on `Iic b`.
* `EpsilonEridani.tendsto_integral_atBot_atTop_mono`: divergence passes to a larger integrand.
* `EpsilonEridani.tendsto_integral_atBot_atTop_of_tendsto`: whether `∫_t^b f` tends to `+∞` as
  `t → -∞` does not depend on the endpoint `b`, provided `f` is interval integrable between the
  two endpoints.
* `EpsilonEridani.intervalIntegrable_of_tendsto_integral_atBot_atTop`: a function whose integral up
  to `b` diverges as the lower limit falls is interval integrable between every `t ≤ b` and `b`.
* `EpsilonEridani.tendsto_integral_const_atBot_atTop`: the integral of a positive constant diverges.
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

/-- For `f` continuous on an interval and `w` off the real line, the Cauchy integrand
`f x / (x - w)` is interval integrable. -/
theorem ContinuousOn.intervalIntegrable_div_ofReal_sub {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {f : ℝ → ℂ} {a b : ℝ} {w : ℂ} (hf : ContinuousOn f (Set.uIcc a b)) (hw : w.im ≠ 0) :
    IntervalIntegrable (fun x : ℝ ↦ f x / (x - w)) μ a b :=
  (hf.div (by fun_prop) fun x _ ↦
    Complex.ofReal_sub_ne_zero_of_im_ne_zero hw x).intervalIntegrable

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

/-- **From a closed interval to the unit interval.** The substitution `y = a + v (b - a)` turns an
integral over `[a, b]` into `b - a` times an integral over `[0, 1]`. This is the one-variable form,
over `ℝ` itself, of `MeasureTheory.setIntegral_Icc_eq_smul_setIntegral_Icc_zero_one` of TauCeti for
boxes in `ι → ℝ`. -/
theorem MeasureTheory.setIntegral_Icc_eq_smul_setIntegral_comp_add_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ y in Set.Icc a b, f y = (b - a) • ∫ v in Set.Icc (0 : ℝ) 1, f (a + v * (b - a)) := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.intervalIntegral_eq_smul_integral_unitInterval f,
    TauCeti.intervalIntegral_eq_integral_unitInterval, smul_eq_mul]

namespace EpsilonEridani

open Filter

/-- An interval integral of an indicator of a null measurable subset of `(a, b]` equals the
set integral over that subset. -/
theorem intervalIntegral_indicator_of_subset_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {μ : Measure ℝ} {s : Set ℝ} {f : ℝ → E}
    (hs : NullMeasurableSet s μ) (hsub : s ⊆ Set.Ioc a b) :
    (∫ x in a..b, s.indicator f x ∂μ) = ∫ x in s, f x ∂μ := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    (Set.support_indicator_subset.trans hsub), integral_indicator₀ hs]

/-- A function non-negative on the open interval `(a, b)` is almost everywhere non-negative on
`(a, b]`, for a measure without atoms: its value at `b` is not constrained. -/
theorem ae_nonneg_restrict_Ioc {E : Type*} [Zero E] [LE E] {f : ℝ → E} {μ : Measure ℝ}
    [NullSingletonClass μ] {a b : ℝ} (hf : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) :
    0 ≤ᵐ[μ.restrict (Set.Ioc a b)] f := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_of_forall_mem measurableSet_Ioo hf

/-- A function interval integrable between every `a ≤ b` and `b` is almost everywhere strongly
measurable on the half-line `Iic b`. -/
theorem aestronglyMeasurable_restrict_Iic_of_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {μ : Measure ℝ} {b : ℝ} (hf : ∀ a ≤ b, IntervalIntegrable f μ a b) :
    AEStronglyMeasurable f (μ.restrict (Set.Iic b)) := by
  refine (aecover_Ioi tendsto_id : AECover (μ.restrict (Set.Iic b)) atBot _).aestronglyMeasurable
    fun a => ?_
  rw [Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Iic]
  rcases le_total a b with ha | ha
  · exact (hf a ha).1.aestronglyMeasurable
  · simp [Set.Ioc_eq_empty_of_le ha]

/-- **A divergent integral is locally integrable.** If the integral of `f` from `t` to `b` tends to
`+∞` as `t` falls, `f` is interval integrable between every `t ≤ b` and `b`. -/
theorem intervalIntegrable_of_tendsto_integral_atBot_atTop {f : ℝ → ℝ} {μ : Measure ℝ} {b t : ℝ}
    (hdiv : Tendsto (fun a => ∫ x in a..b, f x ∂μ) atBot atTop) (ht : t ≤ b) :
    IntervalIntegrable f μ t b := by
  obtain ⟨a, hat, ha⟩ := ((eventually_le_atBot t).and (hdiv.eventually_ne_atTop 0)).exists
  exact (intervalIntegral.intervalIntegrable_of_integral_ne_zero ha).mono_set
    (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hat ht) Set.right_mem_uIcc)

/-- The integral of a positive constant diverges as the lower limit falls. -/
theorem tendsto_integral_const_atBot_atTop {r : ℝ} (hr : 0 < r) (b : ℝ) :
    Tendsto (fun a => ∫ _ in a..b, r) atBot atTop := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  exact (tendsto_atTop_add_const_left _ b tendsto_neg_atBot_atTop).atTop_mul_const hr

/-- Divergence of an integral as the lower limit tends to `-∞` passes to a larger integrand. -/
theorem tendsto_integral_atBot_atTop_mono {f g : ℝ → ℝ} {μ : Measure ℝ} {b : ℝ}
    (hg : ∀ a ≤ b, IntervalIntegrable g μ a b)
    (hfg : ∀ x ≤ b, f x ≤ g x)
    (hdiv : Tendsto (fun a => ∫ x in a..b, f x ∂μ) atBot atTop) :
    Tendsto (fun a => ∫ x in a..b, g x ∂μ) atBot atTop := by
  refine tendsto_atTop_mono' atBot ?_ hdiv
  filter_upwards [eventually_le_atBot b] with a ha
  exact intervalIntegral.integral_mono_on ha
    (intervalIntegrable_of_tendsto_integral_atBot_atTop hdiv ha) (hg a ha)
    (fun x hx => hfg x hx.2)

/-- The integral `∫_t^b f` diverges as `t` falls whatever the endpoint `b`, once it does for one,
provided `f` is interval integrable between the two endpoints: moving the endpoint from `b` to `u`
shifts the integral by `∫_u^b f`. -/
theorem tendsto_integral_atBot_atTop_of_tendsto {f : ℝ → ℝ} {μ : Measure ℝ} {b u : ℝ}
    (hub : IntervalIntegrable f μ u b)
    (hdiv : Tendsto (fun t => ∫ s in t..b, f s ∂μ) atBot atTop) :
    Tendsto (fun t => ∫ s in t..u, f s ∂μ) atBot atTop := by
  refine (tendsto_atTop_add_const_right _ (-∫ s in u..b, f s ∂μ) hdiv).congr' ?_
  filter_upwards [eventually_le_atBot b] with t ht
  have htb := intervalIntegrable_of_tendsto_integral_atBot_atTop hdiv ht
  rw [← intervalIntegral.integral_add_adjacent_intervals (htb.trans hub.symm) hub]
  ring

end EpsilonEridani
