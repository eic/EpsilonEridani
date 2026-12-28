/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.RadialIntegrand

/-!
# An integral representation of the dilogarithm at one

The unit-interval integral of `log z / (1 - z)` is the negative of the dilogarithm
at one. We use `TauCeti.Polylog`'s radial representation and its value at one.
-/

public section

namespace EpsilonEridani

open MeasureTheory Real Set intervalIntegral

private theorem radialIntegrand_two_one (z : ℝ) (hz : z ≤ 1) :
    ((-log z : ℝ) : ℂ) ^ (0 : ℕ) * (-Complex.log (1 - (z : ℂ) * 1)) / (z : ℂ) =
      ((-(log (1 - z) / z) : ℝ) : ℂ) := by
  have hlog : Complex.log (1 - (z : ℂ)) = (log (1 - z) : ℝ) := by
    exact_mod_cast (Complex.ofReal_log (sub_nonneg.mpr hz)).symm
  simp [hlog, neg_div]

/-- The logarithmic quotient is integrable on the unit interval. -/
theorem intervalIntegrable_log_div_one_sub :
    IntervalIntegrable (fun z : ℝ => log z / (1 - z)) volume 0 1 := by
  have h := TauCeti.Polylog.intervalIntegrable_radialIntegrand 0 1
  have h' : IntervalIntegrable (fun z : ℝ => ((-(log (1 - z) / z) : ℝ) : ℂ)) volume 0 1 := by
    refine h.congr fun z hz => ?_
    have hz1 := (mem_Icc_of_Ioc (by simpa only [uIoc_of_le zero_le_one] using hz)).2
    exact radialIntegrand_two_one z hz1
  have hr : IntervalIntegrable (fun z : ℝ => -(log (1 - z) / z)) volume 0 1 :=
    ⟨by simpa using h'.1.re, by simp⟩
  have hs : IntervalIntegrable (fun z : ℝ => log (1 - z) / z) volume 0 1 := by
    exact hr.neg.congr fun z _ => by simp
  simpa [sub_sub_cancel] using (hs.comp_sub_left 1).symm

/-- The unit-interval logarithmic quotient integrates to the negative dilogarithm at one. -/
theorem integral_log_div_one_sub :
    ∫ z in (0 : ℝ)..1, log z / (1 - z) = -(π ^ 2 / 6) := by
  have h : (∫ z in (0 : ℝ)..1, ((-(log (1 - z) / z) : ℝ) : ℂ)) =
      (π : ℂ) ^ 2 / 6 := by
    calc
      _ = TauCeti.Polylog.polylog 2 1 := by
        symm
        have hRadial : TauCeti.Polylog.polylog 2 1 = (Nat.factorial 0 : ℂ)⁻¹ *
            ∫ z in (0 : ℝ)..1,
              ((-log z : ℝ) : ℂ) ^ (0 : ℕ) * (-Complex.log (1 - (z : ℂ) * 1)) / (z : ℂ) :=
          TauCeti.Polylog.polylog_nat_add_two 0 1
        rw [hRadial]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
        refine integral_congr fun z hz => ?_
        have hz' : z ∈ Icc 0 1 := by rwa [uIcc_of_le zero_le_one] at hz
        exact radialIntegrand_two_one z hz'.2
      _ = _ := TauCeti.Polylog.polylog_two_one
  simp only [intervalIntegral.integral_ofReal] at h
  have hr : (∫ z in (0 : ℝ)..1, -(log (1 - z) / z)) = π ^ 2 / 6 := by exact_mod_cast h
  rw [intervalIntegral.integral_neg] at hr
  have hs := integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (fun z => log z / (1 - z)) 1
  simp only [sub_self, sub_zero, sub_sub_cancel] at hs
  linarith

end EpsilonEridani
