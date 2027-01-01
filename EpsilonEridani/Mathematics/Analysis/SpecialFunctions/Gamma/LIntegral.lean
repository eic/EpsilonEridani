/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Euler's Gamma integral as a lower integral

The lower-integral form of Mathlib's `Real.integral_rpow_mul_exp_neg_mul_Ioi` extends the
Schwinger parametrization to nonpositive exponential rates. In those cases the integral
diverges by `TauCeti.lintegral_ofReal_rpow_Ioi`. The product of these integrals over a finite
family of parameters is an integral over the positive orthant.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

/-- The Schwinger parameter identity for the lower integral on `(0, ∞)`.
For a nonpositive rate `D`, both sides are infinite. -/
theorem lintegral_rpow_mul_exp_neg_mul_Ioi {ν : ℝ} (hν : 0 < ν) (D : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (ν - 1) * Real.exp (-(D * t))) =
      ENNReal.ofReal (Real.Gamma ν) * ENNReal.ofReal D ^ (-ν) := by
  rcases le_or_gt D 0 with hD | hD
  · rw [ENNReal.ofReal_of_nonpos hD, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hν),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.Gamma_pos_of_pos hν)).ne']
    apply top_le_iff.mp
    rw [← TauCeti.lintegral_ofReal_rpow_Ioi (ν - 1)]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal ?_
    exact le_mul_of_one_le_right (Real.rpow_nonneg ht.le _)
      (Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hD ht.le)))
  · have hn : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
        0 ≤ t ^ (ν - 1) * Real.exp (-(D * t)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hν hD) hn,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hν hD, one_div, ← Real.rpow_neg_eq_inv_rpow,
      ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _), ENNReal.ofReal_rpow_of_pos hD, mul_comm]

/-- **The Schwinger parametrization of a product.** The integral over the positive orthant of
`∏ i, x i ^ (ν i - 1) * exp (-∑ i, x i * D i)` is `∏ i, Γ(ν i) * D i ^ (-ν i)`. If some rate `D i`
is nonpositive, both sides are infinite. -/
theorem lintegral_orthant_prod_rpow_mul_exp_neg_sum {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    (hν : ∀ i, 0 < ν i) (D : ι → ℝ) :
    ∫⁻ x in univ.pi fun _ : ι => Ioi (0 : ℝ),
      (∏ i, ENNReal.ofReal (x i ^ (ν i - 1))) * ENNReal.ofReal (Real.exp (-∑ i, x i * D i)) =
        (∏ i, ENNReal.ofReal (Real.Gamma (ν i))) * ∏ i, ENNReal.ofReal (D i) ^ (-ν i) := by
  rw [← Finset.prod_mul_distrib, volume_pi, Measure.restrict_pi_pi]
  simp only [← lintegral_rpow_mul_exp_neg_mul_Ioi (hν _)]
  rw [← TauCeti.lintegral_fintype_prod_eq_prod _ (fun i => by fun_prop),
    ← Measure.restrict_pi_pi]
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi) fun x hx => ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm (x i), ENNReal.ofReal_mul (Real.rpow_nonneg (hx i (Set.mem_univ i)).le _)]

end EpsilonEridani
