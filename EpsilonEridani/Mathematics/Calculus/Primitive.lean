/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Divergence of an integral through its primitive

For a function `f` non-negative with primitive `F` on the half-line `(-∞, b]`, the integral
`∫_t^b f` is `F b - F t`, so it diverges as `t → -∞` exactly when `F` does. This file records the
divergence when `F` takes every value below `F b`, witnessed by a right inverse `g` of `F` there.

## Main results

* `EpsilonEridani.tendsto_integral_atBot_atTop_of_hasDerivAt_of_rightInvOn`: the integral
  `∫_t^b f` tends to `+∞` as `t → -∞`, for a non-negative `f` whose primitive `F` below `b` has a
  right inverse (`Set.RightInvOn`) on `Iio (F b)` with values below `b`.

Nothing in this file is physics-specific.
-/

public section

open MeasureTheory Set Filter

namespace EpsilonEridani

variable {f F g : ℝ → ℝ} {b : ℝ}

/-- **The integral diverges for a primitive taking every value below `F b`.** For a function `f`
non-negative with primitive `F` below `b`, and `g` a right inverse of `F` below `F b` with values
below `b`, the integral `∫_t^b f` tends to `+∞` as `t` falls. -/
theorem tendsto_integral_atBot_atTop_of_hasDerivAt_of_rightInvOn (hf0 : ∀ t ≤ b, 0 ≤ f t)
    (hF : ∀ t ≤ b, HasDerivAt F (f t) t) (hgb : ∀ y < F b, g y ≤ b)
    (hg : RightInvOn g F (Iio (F b))) :
    Tendsto (fun t => ∫ s in t..b, f s) atBot atTop := by
  have hmono : MonotoneOn F (Iic b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic b)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (interior_subset (s := Iic b) ht)).hasDerivWithinAt)
      (fun t ht => hf0 t (interior_subset (s := Iic b) ht))
  have hbot : Tendsto F atBot atBot := tendsto_atBot_atBot.2 fun M => by
    have hy : min M (F b - 1) < F b := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨g (min M (F b - 1)), fun s hs => ?_⟩
    calc F s ≤ F (g (min M (F b - 1))) := hmono (hs.trans (hgb _ hy)) (hgb _ hy) hs
      _ = min M (F b - 1) := hg hy
      _ ≤ M := min_le_left _ _
  refine (tendsto_atTop_add_const_left atBot (F b) (tendsto_neg_atBot_atTop.comp hbot)).congr'
    ((eventually_le_atBot b).mono fun t ht => ?_)
  dsimp only [Function.comp_apply]
  rw [← sub_eq_add_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hF s ((uIcc_of_le ht ▸ hs).2))
    (intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (fun s hs => (hF s ((uIcc_of_le ht ▸ hs).2)).continuousAt.continuousWithinAt)
      (fun s hs => hF s (by rw [max_eq_right ht] at hs; exact hs.2.le))
      (fun s hs => hf0 s (by rw [max_eq_right ht] at hs; exact hs.2.le)))]

end EpsilonEridani
