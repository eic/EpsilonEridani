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

At order one half the leading term is exact: through the same bridge, TauCeti's closed form
gives `K_{1/2}(x) = √(π/(2x)) exp(-x)` for every real `x`, and hence the bound
`K_ν(x) ≤ √(π/(2x)) exp(-x)` for all orders `|ν| ≤ 1/2`, valid at every argument.

## Main statements

* `EpsilonEridani.ofReal_besselK`: the real `besselK` agrees with TauCeti's `Complex.besselK`
  on the positive axis.
* `EpsilonEridani.besselK_one_half`: the closed form `K_{1/2}(x) = √(π / 2x) exp (-x)`
  (DLMF 10.39.2; both sides vanish for `x ≤ 0`), and hence
  `EpsilonEridani.besselK_le_sqrt_mul_exp_neg`: `K_ν(x) ≤ √(π / 2x) exp (-x)` for `|ν| ≤ 1/2`,
  with its square (for `x > 0`) `EpsilonEridani.besselK_sq_le_div_mul_exp_neg`.
* `EpsilonEridani.isBigO_besselK_sub_sqrt_mul_exp`,
  `EpsilonEridani.isEquivalent_besselK_atTop`: `K_ν(x) ∼ √(π/(2x)) exp(-x)` as `x → ∞`, and
  `EpsilonEridani.isEquivalent_mul_besselK_sq_atTop`: `x K_ν(x)² ∼ (π/2) exp(-2x)`.

## References

* NIST Digital Library of Mathematical Functions, equations 10.32.9, 10.39.2 and 10.40.2.
* `Complex.besselK_ofReal_eq_positiveAxisBesselK` and `Complex.isBigO_besselK_sub_sum`
  in TauCeti.
* `Complex.positiveAxisBesselK_one_half` and `Complex.re_positiveAxisBesselK_ofReal_le_sqrt_mul_exp`
  in TauCeti (`TauCeti/Analysis/SpecialFunctions/Bessel/PositiveAxisK.lean`), the closed form
  and bound at order one half that `besselK_one_half` and `besselK_le_sqrt_mul_exp_neg` carry
  over to the real `besselK`.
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

/-! ### The order one half -/

/-- The closed form of the modified Bessel function of order one half,
`K_{1/2}(x) = √(π / 2x) exp (-x)` (DLMF 10.39.2). For `x > 0` this is TauCeti's
`Complex.positiveAxisBesselK_one_half`, carried to the real `besselK` through `ofReal_besselK`.
For `x ≤ 0` both sides are `0`, the left by the convention `besselK_of_nonpos` and the right
since `π / 2x ≤ 0`. -/
theorem besselK_one_half (x : ℝ) : besselK (1 / 2) x = √(π / (2 * x)) * exp (-x) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [besselK_of_nonpos _ hx, sqrt_eq_zero'.2 (div_nonpos_of_nonneg_of_nonpos pi_pos.le
      (by linarith)), zero_mul]
  have h := (ofReal_besselK (1 / 2) hx).trans
    (Complex.besselK_ofReal_eq_positiveAxisBesselK _ hx)
  rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, Complex.positiveAxisBesselK_one_half x] at h
  exact_mod_cast h

/-- For orders `|ν| ≤ 1/2`, `K_ν` is bounded by the closed form of `K_{1/2}`:
`K_ν(x) ≤ √(π / 2x) exp (-x)`. This controls `K₀` at once near the origin and at infinity.
It is the real-`besselK` form of TauCeti's `Complex.re_positiveAxisBesselK_ofReal_le_sqrt_mul_exp`,
with the same argument: monotonicity in the order, then `besselK_one_half`. -/
theorem besselK_le_sqrt_mul_exp_neg {ν : ℝ} (hν : |ν| ≤ 1 / 2) (x : ℝ) :
    besselK ν x ≤ √(π / (2 * x)) * exp (-x) := by
  rw [← besselK_one_half x]
  exact besselK_le_besselK (by rwa [abs_of_pos (one_half_pos (α := ℝ))]) x

/-- The square of `besselK_le_sqrt_mul_exp_neg`: for `|ν| ≤ 1/2` and `x > 0`,
`K_ν(x)² ≤ π / (2x) exp (-2x)`. -/
theorem besselK_sq_le_div_mul_exp_neg {ν : ℝ} (hν : |ν| ≤ 1 / 2) {x : ℝ} (hx : 0 < x) :
    besselK ν x ^ 2 ≤ π / (2 * x) * exp (-(2 * x)) := by
  calc besselK ν x ^ 2 ≤ (√(π / (2 * x)) * exp (-x)) ^ 2 :=
        pow_le_pow_left₀ (besselK_nonneg _ _) (besselK_le_sqrt_mul_exp_neg hν x) 2
    _ = π / (2 * x) * exp (-(2 * x)) := by
        rw [mul_pow, sq_sqrt (by positivity), sq (exp _), ← exp_add]
        ring_nf

/-! ### Large argument -/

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
