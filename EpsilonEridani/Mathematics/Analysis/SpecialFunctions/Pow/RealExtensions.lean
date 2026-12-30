/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Elementary bounds on real powers

## Splitting a `1 / x` singularity between a cutoff and a square root

For `0 < a ≤ x`, TauCeti's `Real.rpow_le_rpow_sub_mul_rpow` at exponents `γ = -1` and
`β = -1/2`, fed the antitonicity of the power `-1/2` (`Real.rpow_le_rpow_of_nonpos`), gives
`x⁻¹ ≤ a ^ (-1/2) x ^ (-1/2)`. Multiplied by a numerator with `|y| ≤ M`, this
splits the `1 / x` singularity of the quotient `y / x` between the cutoff `a` and a square root:
`|y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))`. When `a` is itself a variable of integration, both
factors are integrable near `0`, which is how this bound dominates the endpoint terms of a
plus-prescription integrand.

## Powers near `z = 1`

On `(0, 1]` the distance of `z ^ p` from `1` is controlled linearly by `1 - z`: for `0 ≤ q`,
`1 - z ^ q ≤ (1 + q) (1 - z)` (from `z ≤ z ^ q` for `q ≤ 1` and Bernoulli's inequality for
`1 ≤ q`), and for every real `p`, `|z ^ p - 1| ≤ (1 + |p|) (1 + z ^ p) (1 - z)`. The factor
`1 + z ^ p` absorbs the growth of `z ^ p` at `z = 0` when `p < 0`. For a natural exponent the
constant is the exponent, `|z ^ n - 1| ≤ n (1 - z)`. Such bounds control the
subtracted integrands `K z (z ^ p - 1)` of plus distributions `[K]₊` near `z = 1`.

## Main statements

* `abs_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half`:
  `|y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))` for `0 < a ≤ x` and `|y| ≤ M`.
* `one_sub_rpow_le_mul_one_sub`: `1 - z ^ q ≤ (1 + q) (1 - z)` for `0 ≤ q` and `z ∈ (0, 1]`.
* `abs_rpow_sub_one_le_mul_one_sub`: `|z ^ p - 1| ≤ (1 + |p|) ((1 + z ^ p) (1 - z))` for
  `z ∈ (0, 1]` and every real `p`.
* `abs_pow_sub_one_le_mul_one_sub`, `norm_ofReal_pow_sub_one_le_mul_one_sub`:
  `|z ^ n - 1| ≤ n (1 - z)` for `z ∈ [0, 1]` and natural `n`, in `ℝ` and in `ℂ`.
-/

public section

namespace EpsilonEridani

/-- For `0 < a ≤ x` and `|y| ≤ M`, `|y / x| ≤ M (a ^ (-1/2) x ^ (-1/2))`: the `1 / x` singularity
of the quotient is split between the cutoff `a` and a square root. -/
theorem abs_div_le_mul_rpow_neg_one_half_mul_rpow_neg_one_half {a x y M : ℝ} (ha : 0 < a)
    (hax : a ≤ x) (hy : |y| ≤ M) :
    |y / x| ≤ M * (a ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ)) := by
  have hx : 0 < x := ha.trans_le hax
  have hexp : (-1 : ℝ) - -(1 / 2) = -(1 / 2) := by norm_num
  -- TauCeti's power trade at `γ = -1`, `β = -1/2`, from the antitonicity of `t ↦ t ^ (-1/2)`.
  have hinv : x⁻¹ ≤ a ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ) := by
    have h := Real.rpow_le_rpow_sub_mul_rpow (R₁ := a) (γ := -1) (β := -(1 / 2)) hx
      (by rw [hexp]; exact Real.rpow_le_rpow_of_nonpos ha hax (by norm_num))
    rwa [hexp, Real.rpow_neg_one] at h
  rw [abs_div, abs_of_pos hx, div_eq_mul_inv]
  exact mul_le_mul hy hinv (inv_nonneg.2 hx.le) ((abs_nonneg _).trans hy)

/-- For `0 ≤ q` and `z ∈ (0, 1]`, `1 - z ^ q ≤ (1 + q) (1 - z)`. -/
theorem one_sub_rpow_le_mul_one_sub {q z : ℝ} (hq : 0 ≤ q) (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    1 - z ^ q ≤ (1 + q) * (1 - z) := by
  have h1z : 0 ≤ 1 - z := sub_nonneg.2 hz.2
  rcases le_total q 1 with h | h
  · -- For `q ≤ 1`, `z ≤ z ^ q`.
    have hzq : z ≤ z ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 h
    nlinarith [mul_nonneg hq h1z]
  · -- For `1 ≤ q`, Bernoulli's inequality `1 + q (z - 1) ≤ z ^ q`.
    have hb := one_add_mul_self_le_rpow_one_add (s := z - 1) (by linarith [hz.1]) h
    have he : 1 + (z - 1) = z := by ring
    rw [he] at hb
    nlinarith

/-- For `z ∈ (0, 1]` and any real `p`, `|z ^ p - 1| ≤ (1 + |p|) ((1 + z ^ p) (1 - z))`: the
distance of `z ^ p` from `1` is linear in `1 - z`, up to the factor `1 + z ^ p` that absorbs the
growth of `z ^ p` at `0` when `p < 0`. -/
theorem abs_rpow_sub_one_le_mul_one_sub {p z : ℝ} (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    |z ^ p - 1| ≤ (1 + |p|) * ((1 + z ^ p) * (1 - z)) := by
  have hzp : 0 ≤ z ^ p := Real.rpow_nonneg hz.1.le p
  have h1z : 0 ≤ 1 - z := sub_nonneg.2 hz.2
  rcases le_total 0 p with hp | hp
  · -- For `0 ≤ p`, `z ^ p ≤ 1` and `1 - z ^ p ≤ (1 + p) (1 - z)`.
    have hle : z ^ p ≤ 1 := Real.rpow_le_one hz.1.le hz.2 hp
    rw [abs_of_nonpos (a := z ^ p - 1) (by linarith), abs_of_nonneg hp]
    nlinarith [one_sub_rpow_le_mul_one_sub hp hz,
      mul_nonneg (mul_nonneg hzp h1z) (add_nonneg zero_le_one hp)]
  · -- For `p ≤ 0`, `z ^ p - 1 = z ^ p (1 - z ^ (-p))` and `1 - z ^ (-p) ≤ (1 - p) (1 - z)`.
    have hge : 1 ≤ z ^ p := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz.1 hz.2 hp
    have he : z ^ p - 1 = z ^ p * (1 - z ^ (-p)) := by
      rw [mul_sub, mul_one, ← Real.rpow_add hz.1, add_neg_cancel, Real.rpow_zero]
    rw [abs_of_nonneg (a := z ^ p - 1) (by linarith), abs_of_nonpos hp, he]
    calc z ^ p * (1 - z ^ (-p)) ≤ z ^ p * ((1 + -p) * (1 - z)) :=
          mul_le_mul_of_nonneg_left (one_sub_rpow_le_mul_one_sub (neg_nonneg.2 hp) hz) hzp
      _ ≤ _ := by nlinarith [mul_nonneg h1z (by linarith : (0 : ℝ) ≤ 1 + -p)]

/-- For a natural exponent, `|z ^ n - 1| ≤ n (1 - z)` on `[0, 1]`. -/
theorem abs_pow_sub_one_le_mul_one_sub {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (n : ℕ) :
    |z ^ n - 1| ≤ n * (1 - z) := by
  have h := TauCeti.norm_pow_sub_pow_le (x := z) (y := 1) (M := 1)
    (by rwa [Real.norm_of_nonneg h0]) (by simp) n
  simpa [abs_sub_comm z 1, abs_of_nonneg (sub_nonneg.2 h1)] using h

/-- The bound `abs_pow_sub_one_le_mul_one_sub` for the power taken in `ℂ`. -/
theorem norm_ofReal_pow_sub_one_le_mul_one_sub {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (n : ℕ) :
    ‖(z : ℂ) ^ n - 1‖ ≤ n * (1 - z) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  exact abs_pow_sub_one_le_mul_one_sub h0 h1 n

end EpsilonEridani
