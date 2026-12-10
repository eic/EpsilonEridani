/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Divergence of an integral through its primitive

For a function `f` non-negative with primitive `F` on `[t, b]`, the integral `∫_t^b f` is
`F b - F t`, with no separate integrability hypothesis: non-negativity of the derivative supplies
it. Hence, for `f` non-negative with primitive `F` on the half-line `(-∞, b]`, the integral
`∫_t^b f` diverges as `t → -∞` exactly when `F` does, and, when `F` instead has a limit `L` at
`-∞`, `f` is integrable on `(-∞, b]` with integral `F b - L`.

## Main results

* `EpsilonEridani.integral_eq_sub_of_hasDerivAt_of_nonneg`: the integral of a non-negative
  derivative is the increment of its primitive.
* `EpsilonEridani.tendsto_integral_atBot_atTop_of_hasDerivAt_of_tendsto`: the integral
  `∫_t^b f` tends to `+∞` as `t → -∞`, for a non-negative `f` whose primitive `F` below `b`
  tends to `-∞`.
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

variable {f F : ℝ → ℝ} {t b : ℝ}

/-- **The integral of a non-negative derivative.** For `f` non-negative with primitive `F` on
`[t, b]`, the integral `∫_t^b f` is `F b - F t`; the integrability of `f` is not assumed, since it
follows from the sign of the derivative. -/
theorem integral_eq_sub_of_hasDerivAt_of_nonneg (hf0 : ∀ s ∈ Icc t b, 0 ≤ f s)
    (hF : ∀ s ∈ Icc t b, HasDerivAt F (f s) s) (ht : t ≤ b) :
    ∫ s in t..b, f s = F b - F t := by
  have hIoo : Ioo (min t b) (max t b) ⊆ Icc t b := by
    rw [min_eq_left ht, max_eq_right ht]
    exact Ioo_subset_Icc_self
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hF s (uIcc_of_le ht ▸ hs))
    (intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (fun s hs => (hF s (uIcc_of_le ht ▸ hs)).continuousAt.continuousWithinAt)
      (fun s hs => hF s (hIoo hs)) (fun s hs => hf0 s (hIoo hs)))

/-- **The integral diverges with its primitive.** For a function `f` non-negative with primitive
`F` below `b`, and `F` tending to `-∞`, the integral `∫_t^b f` tends to `+∞` as `t` falls. -/
theorem tendsto_integral_atBot_atTop_of_hasDerivAt_of_tendsto (hf0 : ∀ t ≤ b, 0 ≤ f t)
    (hF : ∀ t ≤ b, HasDerivAt F (f t) t) (hFbot : Tendsto F atBot atBot) :
    Tendsto (fun t => ∫ s in t..b, f s) atBot atTop :=
  (tendsto_atTop_add_const_left atBot (F b) (tendsto_neg_atBot_atTop.comp hFbot)).congr'
    ((eventually_le_atBot b).mono fun t ht => by
      simp only [Function.comp_apply, integral_eq_sub_of_hasDerivAt_of_nonneg
        (fun s hs => hf0 s hs.2) (fun s hs => hF s hs.2) ht, sub_eq_add_neg])

/-- **A non-negative derivative is integrable on a left-infinite interval** when its primitive has
a limit at `-∞`. For `f` non-negative with primitive `F` below `b`, `F` continuous within `(-∞, b]`
at `b` and tending to `L` at `-∞`, `f` is integrable on `(-∞, b]`. This is the `Iic` analogue of
`MeasureTheory.integrableOn_Ioi_deriv_of_nonneg`. -/
theorem integrableOn_Iic_deriv_of_nonneg {L : ℝ} (hcont : ContinuousWithinAt F (Iic b) b)
    (hF : ∀ t ∈ Iio b, HasDerivAt F (f t) t) (hf0 : ∀ t ∈ Iio b, 0 ≤ f t)
    (hL : Tendsto F atBot (𝓝 L)) : IntegrableOn f (Iic b) := by
  have hcont : ContinuousOn F (Iic b) := fun s hs => by
    rcases (mem_Iic.1 hs).eq_or_lt with rfl | hs
    · exact hcont
    · exact (hF s hs).continuousAt.continuousWithinAt
  have hIoc : ∀ y, IntegrableOn f (Ioc y b) := fun y =>
    intervalIntegral.integrableOn_deriv_of_nonneg (hcont.mono Icc_subset_Iic_self)
      (fun s hs => hF s hs.2) fun s hs => hf0 s hs.2
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (F b - L) b hIoc tendsto_id
    ((tendsto_const_nhds.sub hL).congr' ?_)
  filter_upwards [eventually_le_atBot b] with y hy
  have hnorm : ∫ s in y..b, ‖f s‖ = ∫ s in y..b, f s := by
    simp only [intervalIntegral.integral_of_le hy, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs => Real.norm_of_nonneg (hf0 s hs.2)
  rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
    (hcont.mono Icc_subset_Iic_self) (fun s hs => hF s hs.2)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy).2 (hIoc y))]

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
