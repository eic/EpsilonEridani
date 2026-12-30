/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Power

/-!
# Reflected logarithmic moment integrals

The substitution `t = 1 - z` gives the moments and integrability of logarithmic weights
in powers of `1 - z` on the unit interval from TauCeti's logarithmic moment integrals.
We also show integrability when the power of `z` and the logarithm have singularities
at opposite endpoints.
-/

public section

open MeasureTheory intervalIntegral Real Set

namespace EpsilonEridani

/-- The reflected logarithmic weight `(1 - z)^j * log(1 - z)^k` is integrable on the
unit interval for all natural powers. -/
theorem intervalIntegrable_one_sub_pow_mul_log_one_sub_pow (j k : ℕ) :
    IntervalIntegrable (fun z : ℝ => (1 - z) ^ j * log (1 - z) ^ k) volume 0 1 := by
  have h := TauCeti.intervalIntegrable_pow_mul_log_pow j k (a := 0) (b := 1)
  simpa using (h.comp_sub_left 1).symm

/-- The reflected logarithm `log (1 - z)` is integrable on the unit interval. -/
theorem intervalIntegrable_log_one_sub :
    IntervalIntegrable (fun z : ℝ => log (1 - z)) volume 0 1 := by
  simpa using intervalIntegrable_one_sub_pow_mul_log_one_sub_pow 0 1

/-- The power `z ^ r` times the logarithm `log (1 - z)` is integrable on the unit
interval for `r > -1`. -/
theorem intervalIntegrable_rpow_mul_log_one_sub {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun z : ℝ => z ^ r * log (1 - z)) volume 0 1 := by
  -- Each half of the interval contains only one of the two singular endpoints.
  have hleft : ContinuousOn (fun z : ℝ => log (1 - z)) (uIcc 0 (1 / 2)) := by
    refine (continuousOn_const.sub continuousOn_id).log fun z hz => ?_
    rw [uIcc_of_le (by norm_num)] at hz
    have hpos : 0 < 1 - z := by linarith [hz.2]
    exact hpos.ne'
  have hright : ContinuousOn (fun z : ℝ => z ^ r) (uIcc (1 / 2) 1) := by
    refine continuousOn_id.rpow_const fun z hz => Or.inl ?_
    rw [uIcc_of_le (by norm_num)] at hz
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hz.1)
  have hlog : IntervalIntegrable (fun z : ℝ => log (1 - z)) volume (1 / 2) 1 :=
    intervalIntegrable_log_one_sub.mono_set (by
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left (by norm_num))
  exact ((intervalIntegrable_rpow' hr).mul_continuousOn hleft).trans (hlog.continuousOn_mul hright)

/-- The moment of the reflected logarithmic weight on the unit interval. -/
theorem integral_one_sub_pow_mul_log_one_sub_pow (j k : ℕ) :
    ∫ z in (0 : ℝ)..1, (1 - z) ^ j * log (1 - z) ^ k =
      (-1 : ℝ) ^ k * k.factorial / (j + 1 : ℝ) ^ (k + 1) := by
  rw [integral_comp_sub_left (fun t : ℝ => t ^ j * log t ^ k) 1]
  simpa only [sub_self, sub_zero] using TauCeti.integral_pow_mul_log_pow j k

/-- The moment of the reflected negative-logarithmic weight on the unit interval. -/
theorem integral_one_sub_pow_mul_neg_log_one_sub_pow (j k : ℕ) :
    ∫ z in (0 : ℝ)..1, (1 - z) ^ j * (-log (1 - z)) ^ k =
      (k.factorial : ℝ) / (j + 1 : ℝ) ^ (k + 1) := by
  rw [integral_comp_sub_left (fun t : ℝ => t ^ j * (-log t) ^ k) 1]
  simpa only [sub_self, sub_zero] using TauCeti.integral_pow_mul_neg_log_pow j k

end EpsilonEridani
