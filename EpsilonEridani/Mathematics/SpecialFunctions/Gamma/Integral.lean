/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Euler's Gamma integral as a lower integral

Mathlib evaluates `∫₀^∞ t ^ (a - 1) e ^ (- r t) dt = r ^ (-a) Γ(a)` as a Bochner integral
(`Real.integral_rpow_mul_exp_neg_mul_Ioi`). This file records the same value for the lower Lebesgue
integral. In that form it can be used under Tonelli's theorem, without first proving integrability.

## Main statements

* `EpsilonEridani.lintegral_rpow_mul_exp_neg_mul_Ioi`: the integral for `a, r > 0`.
-/

public section

open MeasureTheory Real Set

namespace EpsilonEridani

/-- Euler's integral `∫₀^∞ t ^ (a - 1) e ^ (- r t) dt = Γ(a) r ^ (-a)` for `a, r > 0`, as a lower
integral. -/
theorem lintegral_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * exp (-(r * t))) =
      ENNReal.ofReal (Gamma a * r ^ (-a)) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hpos : 0 < (1 / r) ^ a * Gamma a := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (h ▸ hpos.ne')), h, one_div,
    inv_rpow hr.le, rpow_neg hr.le, mul_comm]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have : 0 < t := ht
  positivity

end EpsilonEridani
