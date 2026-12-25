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
-/

public section

open MeasureTheory intervalIntegral Real

namespace EpsilonEridani

/-- The reflected logarithmic weight `(1 - z)^j * log(1 - z)^k` is integrable on the
unit interval for all natural powers. -/
theorem intervalIntegrable_one_sub_pow_mul_log_one_sub_pow (j k : ℕ) :
    IntervalIntegrable (fun z : ℝ => (1 - z) ^ j * log (1 - z) ^ k) volume 0 1 := by
  have h := TauCeti.intervalIntegrable_pow_mul_log_pow j k (a := 0) (b := 1)
  simpa using (h.comp_sub_left 1).symm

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
