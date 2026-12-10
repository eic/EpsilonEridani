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

For a function `f` non-negative with primitive `F` on `[t, b]`, the integral `∫_t^b f` is
`F b - F t`, with no separate integrability hypothesis: non-negativity of the derivative supplies
it. Hence, for `f` non-negative with primitive `F` on the half-line `(-∞, b]`, the integral
`∫_t^b f` diverges as `t → -∞` exactly when `F` does.

## Main results

* `EpsilonEridani.integral_eq_sub_of_hasDerivAt_of_nonneg`: the integral of a non-negative
  derivative is the increment of its primitive.
* `EpsilonEridani.tendsto_integral_atBot_atTop_of_hasDerivAt_of_tendsto`: the integral
  `∫_t^b f` tends to `+∞` as `t → -∞`, for a non-negative `f` whose primitive `F` below `b`
  tends to `-∞`.

Nothing in this file is physics-specific.
-/

public section

open MeasureTheory Set Filter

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

end EpsilonEridani
