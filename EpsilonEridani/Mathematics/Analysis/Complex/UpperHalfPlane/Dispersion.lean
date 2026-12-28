/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.UpperHalfPlane.BoundaryValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Basic.Complex.OfRealSub
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Dispersion relations on the upper half-plane

Let `F` be holomorphic on the open upper half-plane, with a boundary value `A x` at every real point
`x`. On a box `[-R, R] × [0, R]`, Cauchy's formula expresses `F w` through the imaginary part of `A`
on `[-R, R]` and the integrals `upperBoxIntegral F (-R) R R` over the other three sides, taken at
`w` and at `conj w`. If `F` vanishes at infinity in the half-plane, both of these tend to zero as
`R → ∞`, and only the integral over the real line is left:

  `F w = π⁻¹ ∫ Im A x / (x - w) dx`.

A function that does not vanish at infinity is treated by dividing it by a polynomial first, which
gives a subtracted dispersion relation. The last lemmas below serve this purpose.

## Main results

* `tendsto_upperBoxIntegral_zero`: the integral over the three other sides tends to zero.
* `tendsto_integral_im_div_sub`: the dispersion relation, with the integral over the real line as
  the limit of the integrals over `[-R, R]`.
* `eq_integral_im_div_sub`: the dispersion relation for an integrable integrand.
* `integrable_ofReal_mul_div_sub`: integrability of `x g(x) / (x - w)` for `w` off the real line.
* `tendsto_const_div_pow_cobounded`: `c / z^n` tends to zero at infinity for `n ≠ 0`.
* `hasSum_div_pow_mul_pow`: the kernel `1 / (x (x² - w²))` as a geometric series for `|w| < x`.

## References

* E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, 2nd ed., Oxford University
  Press (1948), ch. V.
* H. M. Nussenzveig, *Causality and Dispersion Relations*, Academic Press (1972), ch. 1.
-/

public section

namespace EpsilonEridani

open Bornology Complex ComplexConjugate Filter MeasureTheory Set Topology
open UpperHalfPlane (upperHalfPlaneSet)

variable {F : ℂ → ℂ} {A : ℝ → ℂ} {w : ℂ}

/-- **The other sides of a large box do not contribute.** If `F` vanishes at infinity in the upper
half-plane, its Cauchy integral over the three sides in the half-plane of the box
`[-R, R] × [0, R]` tends to zero as `R → ∞`. -/
theorem tendsto_upperBoxIntegral_zero
    (hF : Tendsto F (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)) (w : ℂ) :
    Tendsto (fun R : ℝ ↦ upperBoxIntegral F (-R) R R w) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, -, hρ⟩ := ((hasBasis_cobounded_norm.inf_principal _).eventually_iff).mp
    (hF.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 16 by positivity)))
  filter_upwards [eventually_ge_atTop ρ, eventually_ge_atTop (2 * ‖w‖), eventually_gt_atTop 0]
    with R hR hRw hR0
  -- on the three sides `‖z‖ ≥ R`, so the integrand is at most `ε / (8 R)`
  have key : ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ → ‖F z / (z - w)‖ ≤ ε / (8 * R) := fun z hz hRz ↦ by
    have hFz : ‖F z‖ < ε / 16 := by simpa using hρ ⟨hR.trans hRz, hz⟩
    have hzw : R / 2 ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
    calc ‖F z / (z - w)‖ = ‖F z‖ / ‖z - w‖ := norm_div _ _
      _ ≤ ε / 16 / (R / 2) := by gcongr
      _ = ε / (8 * R) := by field_simp; norm_num
  have hside : ∀ c : ℝ, |c| = R →
      ‖∫ y in 0..R, F (c + y * I) / (c + y * I - w)‖ ≤ ε / 8 := fun c hc ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (8 * R))
      fun y hy ↦ key _ ?_ ?_).trans_eq ?_
    · rw [uIoc_of_le hR0.le] at hy
      simpa using hy.1
    · simpa [hc] using abs_re_le_norm (c + y * I : ℂ)
    · rw [sub_zero, abs_of_pos hR0]
      field_simp
  have htop : ‖∫ x in (-R)..R, F (x + R * I) / (x + R * I - w)‖ ≤ ε / 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (8 * R))
      fun x _ ↦ key _ (by simpa using hR0) ?_).trans_eq ?_
    · simpa [abs_of_pos hR0] using abs_im_le_norm (x + R * I : ℂ)
    · rw [sub_neg_eq_add, abs_of_pos (by linarith)]
      field_simp
      norm_num
  have hl := hside (-R) (by rw [abs_neg, abs_of_pos hR0])
  have hr := hside R (abs_of_pos hR0)
  rw [dist_zero_right, upperBoxIntegral_def]
  calc _ ≤ ‖I * ∫ y in 0..R, F ((-R : ℝ) + y * I) / ((-R : ℝ) + y * I - w)‖ +
        ‖∫ x in (-R)..R, F (x + R * I) / (x + R * I - w)‖ +
        ‖I * ∫ y in 0..R, F (R + y * I) / (R + y * I - w)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by
      rw [norm_mul, norm_mul, norm_I, one_mul, one_mul]
      linarith

/-- **Dispersion relation**, as a limit of finite integrals. A function `F`, holomorphic on the
upper half-plane and vanishing at infinity there, with boundary value `A x` at every real point `x`,
is the limit of the Cauchy integrals of `π⁻¹ Im A` over `[-R, R]`. The limit exists without any
integrability assumption on `Im A`. -/
theorem tendsto_integral_im_div_sub (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hA : ∀ x : ℝ, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)))
    (h0 : Tendsto F (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)) (hw : 0 < w.im) :
    Tendsto (fun R : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ x in (-R)..R, ((A x).im : ℂ) / (x - w)) atTop
      (𝓝 (F w)) := by
  have hbox := ((tendsto_upperBoxIntegral_zero h0 w).sub
    ((continuous_conj.tendsto _).comp (tendsto_upperBoxIntegral_zero h0 (conj w)))).const_mul
      (2 * Real.pi * I)⁻¹
  rw [map_zero, sub_zero, mul_zero] at hbox
  have hsum := hbox.const_add (F w)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop |w.re|, eventually_gt_atTop w.im] with R hre him
  have := eq_integral_im_div_sub_sub_upperBoxIntegral (h := R) hF (fun x _ ↦ hA x)
    (abs_lt.mp hre) ⟨hw, him⟩
  simp only [Function.comp_apply]
  linear_combination this

/-- **Unsubtracted dispersion relation.** A function holomorphic on the upper half-plane and
vanishing at infinity there is the Cauchy integral of `π⁻¹` times the imaginary part of its boundary
value, when that integral converges absolutely. -/
theorem eq_integral_im_div_sub (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hA : ∀ x : ℝ, Tendsto F (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 (A x)))
    (h0 : Tendsto F (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)) (hw : 0 < w.im)
    (hint : Integrable fun x : ℝ ↦ ((A x).im : ℂ) / (x - w)) :
    F w = (Real.pi : ℂ)⁻¹ * ∫ x : ℝ, ((A x).im : ℂ) / (x - w) :=
  tendsto_nhds_unique (tendsto_integral_im_div_sub hF hA h0 hw)
    ((intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id).const_mul _)

/-- The Cauchy kernel at a point off the real line gains one power of `x`: if `g` is integrable,
then so is `x g(x) / (x - w)`. -/
theorem integrable_ofReal_mul_div_sub {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ)
    (hw : w.im ≠ 0) : Integrable (fun x : ℝ ↦ x * g x / (x - w)) μ := by
  refine (hg.add ((TauCeti.integrable_div_ofReal_sub hg hw).const_mul w)).congr
    (ae_of_all _ fun x ↦ ?_)
  have hne := ofReal_sub_ne_zero_of_im_ne_zero hw x
  simp only [Pi.add_apply]
  field_simp
  ring

/-- A constant divided by a positive power of `z` tends to zero at infinity. This is the
contribution of a subtraction constant to a subtracted amplitude. -/
theorem tendsto_const_div_pow_cobounded {n : ℕ} (hn : n ≠ 0) (c : ℂ) :
    Tendsto (fun z : ℂ ↦ c / z ^ n) (cobounded ℂ) (𝓝 0) := by
  simpa [div_eq_mul_inv, hn] using ((tendsto_inv₀_cobounded (α := ℂ)).pow n).const_mul c

/-- The denominator `x² - w²` does not vanish for `|w| < x`. -/
theorem sq_sub_sq_ne_zero_of_norm_lt {x : ℝ} (hwx : ‖w‖ < x) : (x ^ 2 - w ^ 2 : ℂ) ≠ 0 := fun h ↦ by
  have hnorm := congrArg norm (sub_eq_zero.mp h)
  rw [norm_pow, norm_pow, norm_real, Real.norm_of_nonneg ((norm_nonneg w).trans hwx.le)] at hnorm
  exact (pow_lt_pow_left₀ hwx (norm_nonneg w) two_ne_zero).ne' hnorm

/-- The geometric series of the dispersion kernel: for `|w| < x`, `1 / (x (x² - w²))` is the sum of
`w^(2k) / x^(2k+3)`. -/
theorem hasSum_div_pow_mul_pow {x : ℝ} (hwx : ‖w‖ < x) (b : ℂ) :
    HasSum (fun k : ℕ ↦ b / x ^ (2 * k + 3) * w ^ (2 * k)) (b / (x * (x ^ 2 - w ^ 2))) := by
  have hx0 : 0 < x := (norm_nonneg w).trans_lt hwx
  have hx : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hne := sq_sub_sq_ne_zero_of_norm_lt hwx
  have hratio : ‖(w / x : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, norm_div, norm_real, Real.norm_of_nonneg hx0.le]
    exact pow_lt_one₀ (by positivity) ((div_lt_one hx0).mpr hwx) two_ne_zero
  have hval : b / x ^ 3 * (1 - (w / x) ^ 2)⁻¹ = b / (x * (x ^ 2 - w ^ 2)) := by
    have hsub : (1 - (w / x) ^ 2 : ℂ) = (x ^ 2 - w ^ 2) / x ^ 2 := by field_simp
    rw [hsub]
    field_simp
  rw [← hval]
  refine ((hasSum_geometric_of_norm_lt_one hratio).mul_left (b / x ^ 3 : ℂ)).congr_fun fun k ↦ ?_
  rw [← pow_mul, div_pow]
  field_simp
  ring

end EpsilonEridani
