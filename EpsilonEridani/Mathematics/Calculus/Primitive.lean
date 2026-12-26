/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Divergence of an integral through its primitive

For a function `f` non-negative with primitive `F` on `(t, b)`, `F` continuous on `[t, b]`, the
integral `∫_t^b f` is `F b - F t`, with no separate integrability hypothesis: non-negativity of the
derivative supplies it. Hence, for `f` non-negative with primitive `F` below `b`, `F` continuous
from the left at `b`, the integral `∫_t^b f` diverges as `t → -∞` exactly when `F` does, and, when
`F` instead has a limit `L` at `-∞`, `f` is integrable on `(-∞, b]` with integral `F b - L`. As in
Mathlib's `MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto`, nothing is assumed of `F` at `b`
beyond continuity from the left.

## Main results

* `EpsilonEridani.continuousOn_Iic_of_continuousWithinAt`: a function continuous at every point
  below `b` and continuous from the left at `b` is continuous on `(-∞, b]`; this is the continuity
  step shared by the statements below.
* `EpsilonEridani.integral_eq_sub_of_hasDerivAt_of_nonneg`: the integral of a non-negative
  derivative is the increment of its primitive.
* `EpsilonEridani.intervalIntegrable_of_hasDerivAt_of_nonneg`: a non-negative derivative below `b`
  is interval integrable between every `t ≤ b` and `b`.
* `EpsilonEridani.tendsto_integral_atBot_atTop_of_hasDerivAt_of_tendsto`: the integral
  `∫_t^b f` tends to `+∞` as `t → -∞`, for a non-negative `f` whose primitive `F` below `b`
  tends to `-∞`.
* `EpsilonEridani.tendsto_integral_atBot_atTop_of_tendsto`: whether `∫_t^b f` tends to `+∞` as
  `t → -∞` does not depend on the endpoint `b`, provided `f` is interval integrable between the
  two endpoints.
* `EpsilonEridani.integrableOn_Iic_deriv_of_nonneg` and
  `EpsilonEridani.integral_Iic_of_hasDerivAt_of_nonneg`: a non-negative derivative is integrable
  on `(-∞, b]` when its primitive has a limit at `-∞`, and its integral there is the increment of
  the primitive. These are the left-infinite analogues of Mathlib's
  `MeasureTheory.integrableOn_Ioi_deriv_of_nonneg` and
  `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg`.

Nothing in this file is physics-specific.
-/

public section

open MeasureTheory Set Filter Topology

namespace EpsilonEridani

/-- A function continuous at every point below `a` and continuous from the left at `a` is
continuous on `(-∞, a]`. -/
theorem continuousOn_Iic_of_continuousWithinAt {α β : Type*} [TopologicalSpace α] [PartialOrder α]
    [TopologicalSpace β] {g : α → β} {a : α} (ha : ContinuousWithinAt g (Iic a) a)
    (hg : ∀ x ∈ Iio a, ContinuousAt g x) : ContinuousOn g (Iic a) := fun x hx => by
  rcases (mem_Iic.1 hx).eq_or_lt with rfl | hx
  · exact ha
  · exact (hg x hx).continuousWithinAt

variable {f F : ℝ → ℝ} {t b : ℝ}

/-- **The integral of a non-negative derivative.** For `f` non-negative with primitive `F` on
`(t, b)`, `F` continuous on `[t, b]`, the integral `∫_t^b f` is `F b - F t`; the integrability of
`f` is not assumed, since it follows from the sign of the derivative. -/
theorem integral_eq_sub_of_hasDerivAt_of_nonneg (ht : t ≤ b) (hcont : ContinuousOn F (Icc t b))
    (hF : ∀ s ∈ Ioo t b, HasDerivAt F (f s) s) (hf0 : ∀ s ∈ Ioo t b, 0 ≤ f s) :
    ∫ s in t..b, f s = F b - F t :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hF
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont hF hf0))

/-- **A non-negative derivative is interval integrable up to `b`.** For `f` non-negative with
primitive `F` below `b`, `F` continuous from the left at `b`, `f` is interval integrable between
every `t ≤ b` and `b`. -/
theorem intervalIntegrable_of_hasDerivAt_of_nonneg (hcont : ContinuousWithinAt F (Iic b) b)
    (hF : ∀ t ∈ Iio b, HasDerivAt F (f t) t) (hf0 : ∀ t ∈ Iio b, 0 ≤ f t) (ht : t ≤ b) :
    IntervalIntegrable f volume t b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
    (intervalIntegral.integrableOn_deriv_of_nonneg
      ((continuousOn_Iic_of_continuousWithinAt hcont fun t ht => (hF t ht).continuousAt).mono
        Icc_subset_Iic_self) (fun s hs => hF s hs.2) fun s hs => hf0 s hs.2)

/-- **The integral diverges with its primitive.** For a function `f` non-negative with primitive
`F` below `b`, `F` continuous from the left at `b` and tending to `-∞`, the integral `∫_t^b f`
tends to `+∞` as `t` falls. -/
theorem tendsto_integral_atBot_atTop_of_hasDerivAt_of_tendsto
    (hcont : ContinuousWithinAt F (Iic b) b) (hF : ∀ t ∈ Iio b, HasDerivAt F (f t) t)
    (hf0 : ∀ t ∈ Iio b, 0 ≤ f t) (hFbot : Tendsto F atBot atBot) :
    Tendsto (fun t => ∫ s in t..b, f s) atBot atTop := by
  have hc := continuousOn_Iic_of_continuousWithinAt hcont fun t ht => (hF t ht).continuousAt
  exact (tendsto_atTop_add_const_left atBot (F b) (tendsto_neg_atBot_atTop.comp hFbot)).congr'
    ((eventually_le_atBot b).mono fun t ht => by
      simp only [Function.comp_apply, integral_eq_sub_of_hasDerivAt_of_nonneg ht
        (hc.mono Icc_subset_Iic_self) (fun s hs => hF s hs.2) (fun s hs => hf0 s hs.2),
        sub_eq_add_neg])

/-- The integral `∫_t^b f` diverges as `t` falls whatever the endpoint `b`, once it does for one,
provided `f` is interval integrable between the two endpoints: moving the endpoint from `b` to `u`
shifts the integral by `∫_u^b f`. -/
theorem tendsto_integral_atBot_atTop_of_tendsto {u : ℝ} (hub : IntervalIntegrable f volume u b)
    (hdiv : Tendsto (fun t => ∫ s in t..b, f s) atBot atTop) :
    Tendsto (fun t => ∫ s in t..u, f s) atBot atTop := by
  refine (tendsto_atTop_add_const_right _ (-∫ s in u..b, f s) hdiv).congr' ?_
  filter_upwards [hdiv.eventually_ne_atTop 0] with t ht
  have htb : IntervalIntegrable f volume t b := by
    by_contra h
    exact ht (intervalIntegral.integral_undef h)
  rw [← intervalIntegral.integral_add_adjacent_intervals (htb.trans hub.symm) hub]
  ring

/-- **A non-negative derivative is integrable on a left-infinite interval** when its primitive has
a limit at `-∞`. For `f` non-negative with primitive `F` below `b`, `F` continuous within `(-∞, b]`
at `b` and tending to `L` at `-∞`, `f` is integrable on `(-∞, b]`. This is the `Iic` analogue of
`MeasureTheory.integrableOn_Ioi_deriv_of_nonneg`. -/
theorem integrableOn_Iic_deriv_of_nonneg {L : ℝ} (hcont : ContinuousWithinAt F (Iic b) b)
    (hF : ∀ t ∈ Iio b, HasDerivAt F (f t) t) (hf0 : ∀ t ∈ Iio b, 0 ≤ f t)
    (hL : Tendsto F atBot (𝓝 L)) : IntegrableOn f (Iic b) := by
  have hcont := continuousOn_Iic_of_continuousWithinAt hcont fun t ht => (hF t ht).continuousAt
  have hIoc : ∀ y, IntegrableOn f (Ioc y b) := fun y =>
    intervalIntegral.integrableOn_deriv_of_nonneg (hcont.mono Icc_subset_Iic_self)
      (fun s hs => hF s hs.2) fun s hs => hf0 s hs.2
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (F b - L) b hIoc tendsto_id
    ((tendsto_const_nhds.sub hL).congr' ?_)
  filter_upwards [eventually_le_atBot b] with y hy
  have hnorm : ∫ s in y..b, ‖f s‖ = ∫ s in y..b, f s := by
    simp only [intervalIntegral.integral_of_le hy, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => Real.norm_of_nonneg (hf0 s hs.2)
  rw [hnorm, integral_eq_sub_of_hasDerivAt_of_nonneg hy (hcont.mono Icc_subset_Iic_self)
    (fun s hs => hF s hs.2) (fun s hs => hf0 s hs.2)]

/-- **The integral of a non-negative derivative on a left-infinite interval.** For `f`
non-negative with primitive `F` below `b`, `F` continuous within `(-∞, b]` at `b` and tending to
`L` at `-∞`, the integral of `f` over `(-∞, b]` is `F b - L`; the integrability of `f` is not
assumed. This is the `Iic` analogue of `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg`. -/
theorem integral_Iic_of_hasDerivAt_of_nonneg {L : ℝ} (hcont : ContinuousWithinAt F (Iic b) b)
    (hF : ∀ t ∈ Iio b, HasDerivAt F (f t) t) (hf0 : ∀ t ∈ Iio b, 0 ≤ f t)
    (hL : Tendsto F atBot (𝓝 L)) : ∫ t in Iic b, f t = F b - L :=
  integral_Iic_of_hasDerivAt_of_tendsto hcont hF
    (integrableOn_Iic_deriv_of_nonneg hcont hF hf0 hL) hL

end EpsilonEridani
