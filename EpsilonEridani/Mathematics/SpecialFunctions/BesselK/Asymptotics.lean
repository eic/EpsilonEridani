/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Schlafli
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.K
import TauCeti.Analysis.Complex.Sector.Bounds
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large-argument asymptotics of the modified Bessel function

The real integral `besselK` agrees on the positive axis with TauCeti's complex modified
Bessel function `Complex.besselK`. Restricting TauCeti's Hankel expansion to that axis
gives the common leading asymptotic `K_ν(x) ∼ √(π/(2x)) exp(-x)` for every fixed real order.
In particular, the first two orders have the same leading coefficient, which determines the
large-energy decay of the equivalent-photon flux.

## References

* NIST Digital Library of Mathematical Functions, equations 10.32.9 and 10.40.2.
* `Complex.besselK_ofReal_eq_positiveAxisBesselK` and `Complex.isBigO_besselK_sub_sum`
  in TauCeti.
-/

public section

noncomputable section

open Real Set Filter Topology Asymptotics MeasureTheory

namespace EpsilonEridani

/-- On the positive real axis, TauCeti's complex `K_ν` at real order equals the real
hyperbolic integral defining `besselK`. -/
theorem ofReal_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (besselK ν x : ℂ) = Complex.besselK ν x := by
  rw [Complex.besselK_ofReal_eq_positiveAxisBesselK _ hx,
    Complex.positiveAxisBesselK_eq_integral_cosh _ hx, besselK_def,
    ← integral_complex_ofReal]
  congr 1
  funext t
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_cosh]

/-- The leading Hankel expansion of the real modified Bessel function, with a remainder one
inverse power of the argument smaller than the leading term. -/
theorem isBigO_besselK_sub_sqrt_mul_exp (ν : ℝ) :
    (fun x ↦ besselK ν x - √(π / (2 * x)) * exp (-x)) =O[atTop]
      fun x ↦ exp (-x) * x ^ (-(3 / 2) : ℝ) := by
  have h := (Complex.isBigO_besselK_sub_sum (ν : ℂ) pi_pos 1).comp_tendsto
    (Complex.tendsto_ofReal_atTop_cobounded_sector (le_refl π))
  apply Complex.isBigO_ofReal_left.mp
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    push_cast [Function.comp_apply, Finset.sum_range_one, TauCeti.hankelCoeff_zero,
      pow_zero, div_one, mul_one, ← ofReal_besselK ν hx, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (show 0 ≤ π / (2 * x) by positivity), Complex.ofReal_exp]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg hx.le]
    norm_num

/-- For every fixed real order, the modified Bessel function has leading asymptotic
`K_ν(x) ∼ √(π/(2x)) exp(-x)` as `x → ∞`. -/
theorem isEquivalent_besselK_atTop (ν : ℝ) :
    besselK ν ~[atTop] fun x ↦ √(π / (2 * x)) * exp (-x) := by
  have hsmall : (fun x : ℝ ↦ x ^ (-(1 : ℝ))) =o[atTop] (fun _ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (tendsto_rpow_neg_atTop one_pos)
  have h := ((isBigO_refl (fun x : ℝ ↦ exp (-x) * x ^ (-(1 / 2) : ℝ)) atTop).mul_isLittleO
    hsmall).const_mul_right (show √(π / 2) ≠ 0 by positivity)
  have hrem : (fun x : ℝ ↦ exp (-x) * x ^ (-(3 / 2) : ℝ)) =o[atTop]
      fun x ↦ √(π / (2 * x)) * exp (-x) := by
    refine h.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [mul_assoc (exp (-x)), ← rpow_add hx]
      norm_num
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [mul_one, show π / (2 * x) = π / 2 * x⁻¹ by ring, sqrt_mul (by positivity),
        sqrt_inv, sqrt_eq_rpow x, ← rpow_neg hx.le]
      ring
  exact ((isBigO_besselK_sub_sqrt_mul_exp ν).trans_isLittleO hrem).isEquivalent

/-- The squared modified Bessel function times its argument has leading asymptotic
`x K_ν(x)² ∼ (π/2) exp(-2x)`, independent of the fixed real order. -/
theorem isEquivalent_mul_besselK_sq_atTop (ν : ℝ) :
    (fun x : ℝ ↦ x * besselK ν x ^ 2) ~[atTop]
      fun x ↦ π / 2 * exp (-(2 * x)) := by
  refine ((IsEquivalent.refl (u := fun x : ℝ ↦ x)).mul
    ((isEquivalent_besselK_atTop ν).pow 2)).congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Pi.mul_apply, Pi.pow_apply, mul_pow, sq_sqrt (by positivity : 0 ≤ π / (2 * x))]
  rw [← exp_natCast_mul 2]
  norm_num only [Nat.cast_ofNat, mul_neg]
  field_simp

end EpsilonEridani
