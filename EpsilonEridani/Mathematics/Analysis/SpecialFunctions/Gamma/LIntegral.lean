/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Euler's Gamma integral as a lower integral

The lower-integral form of Mathlib's `Real.integral_rpow_mul_exp_neg_mul_Ioi` extends the
Schwinger parametrization to a vanishing exponential rate. In that case the integral
diverges by `TauCeti.lintegral_ofReal_rpow_Ioi`.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani.Real

/-- The Schwinger parameter identity for the lower integral on `(0, ∞)`.
For a vanishing rate `D`, both sides are infinite. -/
theorem lintegral_rpow_mul_exp_neg_mul_Ioi {ν D : ℝ} (hν : 0 < ν) (hD : 0 ≤ D) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (ν - 1) * Real.exp (-(D * t))) =
      ENNReal.ofReal (Real.Gamma ν) * ENNReal.ofReal D ^ (-ν) := by
  obtain rfl | hD := hD.eq_or_lt
  · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hν),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos hν)).ne']
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one]
      using TauCeti.lintegral_ofReal_rpow_Ioi (ν - 1)
  · have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        0 ≤ t ^ (ν - 1) * Real.exp (-(D * t)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hν hD) hn,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hν hD, one_div, ← Real.rpow_neg_eq_inv_rpow,
      ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _), ENNReal.ofReal_rpow_of_pos hD, mul_comm]

end EpsilonEridani.Real
