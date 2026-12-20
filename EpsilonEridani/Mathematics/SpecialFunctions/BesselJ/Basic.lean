/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import EpsilonEridani.Mathematics.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The Bessel function `J₀` at a real argument

Mathlib defines the Bessel function of the first kind `Complex.besselJ a x` through the
regularized hypergeometric function, and TauCeti proves Bessel's integral
`J₀(a) = (2π)⁻¹ ∫₀^{2π} e^{i a cos θ} dθ` (`Complex.besselJ_zero_left_eq_integral`). This file
derives from them the real-variable facts about `J₀` that a two-dimensional Fourier transform of
an azimuthally symmetric function uses, where `J₀(Δ b)` is the angular average of the plane wave
`e^{i Δ b cos φ}`:

* `Complex.besselJ_int_ofReal_im`: `J_n(x)` is real for real `x` and integer order `n`, with the
  order-`0` case `Complex.besselJ_zero_left_ofReal_im`;
* `Complex.re_besselJ_zero_left_ofReal_eq_integral`:
  `J₀(x) = (2π)⁻¹ ∫₀^{2π} cos (x cos θ) dθ` for real `x`;
* `Complex.norm_besselJ_zero_left_ofReal_le_one`: `|J₀(x)| ≤ 1` for real `x`;
* `Complex.one_sub_sq_div_four_le_re_besselJ_zero_left_ofReal` and
  `Complex.re_besselJ_zero_left_ofReal_le_one_sub_sq_div_four_add_pow_four_div`: the second-order
  expansion with explicit remainder, `1 - x² / 4 ≤ J₀(x) ≤ 1 - x² / 4 + x⁴ / 64` for every real
  `x`, whence
  `Complex.abs_re_besselJ_zero_left_ofReal_sub_le`: `|J₀(x) - (1 - x² / 4)| ≤ x⁴ / 64`;
* `Complex.re_besselJ_zero_left_ofReal_le_one` and
  `Complex.abs_re_besselJ_zero_left_ofReal_sub_one_le`: `J₀(x) ≤ 1` and
  `|J₀(x) - 1| ≤ x² / 4` for every real `x`;
* `Complex.contDiff_re_besselJ_int_ofReal`: `x ↦ J_n(x)` is smooth on `ℝ` for integer order `n`.

The constants are those of the power series `J₀(x) = 1 - x² / 4 + x⁴ / 64 - ⋯`: the bounds come
from averaging `1 - u² / 2 ≤ cos u ≤ 1 - u² / 2 + u⁴ / 24` at `u = x cos θ`, using
`(2π)⁻¹ ∫₀^{2π} cos² θ dθ = 1 / 2` and `(2π)⁻¹ ∫₀^{2π} cos⁴ θ dθ = 3 / 8`.

## References

* *NIST Digital Library of Mathematical Functions*, 10.2.2 (power series) and 10.9.1 (Bessel's
  integral), <https://dlmf.nist.gov/10>.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §2.2.
-/

public section

open scoped Real

namespace Complex

/-- At a real argument, the Bessel function `J_n` of integer order `n` is real. -/
theorem besselJ_int_ofReal_im (n : ℤ) (x : ℝ) : (besselJ n (x : ℂ)).im = 0 := by
  wlog hn : 0 ≤ n
  · have h := this (-n) x (by omega)
    have hsign : (-1 : ℂ) ^ (-n) = (((-1 : ℝ) ^ (-n) : ℝ) : ℂ) := by push_cast; ring
    rw [show (n : ℂ) = -((-n : ℤ) : ℂ) by push_cast; ring, besselJ_neg_int, hsign]
    simp only [im_ofReal_mul, h, mul_zero]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have h := regularizedHGFun_zero_singleton_ofReal_im (m + 1) (-(x / 2) ^ 2)
  have hpow : ((x : ℂ) / 2) ^ (m : ℂ) = (((x / 2) ^ m : ℝ) : ℂ) := by
    simp
  push_cast at h
  simp only [besselJ_def, Int.cast_natCast, hpow, im_ofReal_mul, h, mul_zero]

/-- At a real argument, the Bessel function `J_n` of integer order `n` is the cast of its real
part. -/
theorem ofReal_besselJ_int_ofReal_re (n : ℤ) (x : ℝ) :
    ((besselJ n (x : ℂ)).re : ℂ) = besselJ n (x : ℂ) :=
  ext (ofReal_re _) (by rw [ofReal_im, besselJ_int_ofReal_im])

/-- At a real argument, `J₀` is real: the order-`0` case of `besselJ_int_ofReal_im`, stated with
the literal order `0` so that `simp` can use it. -/
@[simp]
theorem besselJ_zero_left_ofReal_im (x : ℝ) : (besselJ 0 (x : ℂ)).im = 0 := by
  simpa using besselJ_int_ofReal_im 0 x

/-- At a real argument, `J₀` is the cast of its real part: the order-`0` case of
`ofReal_besselJ_int_ofReal_re`, stated with the literal order `0` so that `simp` can use it. -/
@[simp]
theorem ofReal_besselJ_zero_left_ofReal_re (x : ℝ) :
    ((besselJ 0 (x : ℂ)).re : ℂ) = besselJ 0 (x : ℂ) := by
  simpa using ofReal_besselJ_int_ofReal_re 0 x

/-- **Bessel's integral for `J₀` at a real argument.**
`J₀(x) = (2π)⁻¹ ∫₀^{2π} cos (x cos θ) dθ` for every real `x`. -/
theorem re_besselJ_zero_left_ofReal_eq_integral (x : ℝ) :
    (besselJ 0 (x : ℂ)).re = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.cos (x * Real.cos θ) := by
  have hint : IntervalIntegrable (fun θ : ℝ => exp (x * Real.cos θ * I)) MeasureTheory.volume
      0 (2 * π) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hre : (∫ θ in (0 : ℝ)..2 * π, exp (x * Real.cos θ * I)).re =
      ∫ θ in (0 : ℝ)..2 * π, Real.cos (x * Real.cos θ) := by
    rw [← reCLM_apply, ← reCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [reCLM_apply]
    rw [← ofReal_mul, exp_ofReal_mul_I_re]
  rw [besselJ_zero_left_eq_integral, ← hre,
    show (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) by norm_cast, re_ofReal_mul]

/-- `|J₀(x)| ≤ 1` for every real `x`: `J₀(x)` is an average of the unimodular `e^{i x cos θ}`. -/
theorem norm_besselJ_zero_left_ofReal_le_one (x : ℝ) : ‖besselJ 0 (x : ℂ)‖ ≤ 1 := by
  have h : ‖∫ θ in (0 : ℝ)..2 * π, exp (x * Real.cos θ * I)‖ ≤ 1 * |2 * π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
      rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  rw [one_mul, sub_zero, abs_of_pos Real.two_pi_pos] at h
  have h2π : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by simp [abs_of_pos Real.pi_pos]
  rw [besselJ_zero_left_eq_integral, norm_mul, h2π]
  calc (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * π, exp (x * Real.cos θ * I)‖
      ≤ (2 * π)⁻¹ * (2 * π) := by gcongr
    _ = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'

/-- `|J₀(x)| ≤ 1` for every real `x`, for the real part. -/
theorem abs_re_besselJ_zero_left_ofReal_le_one (x : ℝ) : |(besselJ 0 (x : ℂ)).re| ≤ 1 :=
  (abs_re_le_norm _).trans (norm_besselJ_zero_left_ofReal_le_one x)

/-- The integral of `1 - (x cos θ) ^ 2 / 2 + c (x cos θ) ^ 4` over `[0, 2π]` is
`2π (1 - x ^ 2 / 4 + 3 c x ^ 4 / 8)`; equivalently, its angular average is
`1 - x ^ 2 / 4 + 3 c x ^ 4 / 8`. -/
private theorem integral_one_sub_sq_div_two_add_mul_pow_four (x c : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, (1 - (x * Real.cos θ) ^ 2 / 2 + c * (x * Real.cos θ) ^ 4) =
      2 * π * (1 - x ^ 2 / 4 + 3 * c * x ^ 4 / 8) := by
  have h2 : ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ 2 = π := by
    simp [integral_cos_sq]
  have h4 : ∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ 4 = 3 * π / 4 := by
    rw [integral_cos_pow (n := 2), h2]
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero]
    ring
  have hc (a : ℝ) (n : ℕ) :
      IntervalIntegrable (fun θ => a * Real.cos θ ^ n) MeasureTheory.volume 0 (2 * π) :=
    ((Real.continuous_cos.pow n).const_mul a).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (g := fun θ =>
      1 + (-(x ^ 2 / 2)) * Real.cos θ ^ 2 + (c * x ^ 4) * Real.cos θ ^ 4) fun θ _ => by ring,
    intervalIntegral.integral_add (intervalIntegrable_const.add (hc _ 2)) (hc _ 4),
    intervalIntegral.integral_add intervalIntegrable_const (hc _ 2)]
  simp [h2, h4]
  ring

/-- The lower half of the second-order expansion of `J₀`: `1 - x ^ 2 / 4 ≤ J₀(x)` for every real
`x`. -/
theorem one_sub_sq_div_four_le_re_besselJ_zero_left_ofReal (x : ℝ) :
    1 - x ^ 2 / 4 ≤ (besselJ 0 (x : ℂ)).re := by
  have hle : ∫ θ in (0 : ℝ)..2 * π, (1 - (x * Real.cos θ) ^ 2 / 2 + 0 * (x * Real.cos θ) ^ 4) ≤
      ∫ θ in (0 : ℝ)..2 * π, Real.cos (x * Real.cos θ) := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun θ _ => ?_
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · simpa using Real.one_sub_sq_div_two_le_cos
  rw [integral_one_sub_sq_div_two_add_mul_pow_four] at hle
  rw [re_besselJ_zero_left_ofReal_eq_integral, le_inv_mul_iff₀ Real.two_pi_pos]
  linarith

/-- The upper half of the second-order expansion of `J₀`: `J₀(x) ≤ 1 - x ^ 2 / 4 + x ^ 4 / 64`
for every real `x`. -/
theorem re_besselJ_zero_left_ofReal_le_one_sub_sq_div_four_add_pow_four_div (x : ℝ) :
    (besselJ 0 (x : ℂ)).re ≤ 1 - x ^ 2 / 4 + x ^ 4 / 64 := by
  have hle : ∫ θ in (0 : ℝ)..2 * π, Real.cos (x * Real.cos θ) ≤
      ∫ θ in (0 : ℝ)..2 * π, (1 - (x * Real.cos θ) ^ 2 / 2 + 24⁻¹ * (x * Real.cos θ) ^ 4) := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ ?_ fun θ _ => ?_
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · have := Real.cos_le_one_sub_sq_div_two_add_pow_four_div (x * Real.cos θ)
      linarith
  rw [integral_one_sub_sq_div_two_add_mul_pow_four] at hle
  rw [re_besselJ_zero_left_ofReal_eq_integral, inv_mul_le_iff₀ Real.two_pi_pos]
  linarith

/-- The second-order expansion of `J₀` with an explicit quartic remainder:
`|J₀(x) - (1 - x ^ 2 / 4)| ≤ x ^ 4 / 64` for every real `x`. -/
theorem abs_re_besselJ_zero_left_ofReal_sub_le (x : ℝ) :
    |(besselJ 0 (x : ℂ)).re - (1 - x ^ 2 / 4)| ≤ x ^ 4 / 64 := by
  have h₁ := one_sub_sq_div_four_le_re_besselJ_zero_left_ofReal x
  have h₂ := re_besselJ_zero_left_ofReal_le_one_sub_sq_div_four_add_pow_four_div x
  rw [abs_le]
  constructor <;> nlinarith [pow_two_nonneg (x ^ 2)]

/-- `J₀(x) ≤ 1` for every real `x`: `J₀` is largest at the origin. -/
theorem re_besselJ_zero_left_ofReal_le_one (x : ℝ) : (besselJ 0 (x : ℂ)).re ≤ 1 :=
  (abs_le.mp (abs_re_besselJ_zero_left_ofReal_le_one x)).2

/-- `J₀` departs from its value `1` at the origin by at most the quadratic term:
`|J₀(x) - 1| ≤ x ^ 2 / 4` for every real `x`. -/
theorem abs_re_besselJ_zero_left_ofReal_sub_one_le (x : ℝ) :
    |(besselJ 0 (x : ℂ)).re - 1| ≤ x ^ 2 / 4 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (re_besselJ_zero_left_ofReal_le_one x))]
  linarith [one_sub_sq_div_four_le_re_besselJ_zero_left_ofReal x]

/-- For every integer order `n`, `x ↦ J_n(x)` is smooth on `ℝ` (for its real part, which is the
whole value by `ofReal_besselJ_int_ofReal_re`). -/
theorem contDiff_re_besselJ_int_ofReal (n : ℤ) {k : WithTop ℕ∞} :
    ContDiff ℝ k fun x : ℝ => (besselJ n (x : ℂ)).re :=
  (analyticOnNhd_besselJ_int n).contDiff.real_of_complex

end Complex
