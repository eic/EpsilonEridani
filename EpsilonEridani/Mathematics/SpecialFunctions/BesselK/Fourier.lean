/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.SpecialFunctions.BesselK.Integral
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Sobolev.BesselPotential.Kernel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# Fourier transform of an inverse power of a quadratic

The transform of `(a² + t²)^(-3/2)` is expressed in terms of `K₁`. We identify TauCeti's
Bessel-potential kernel of order three on the real line with the order-one modified Bessel
function, and use `TauCeti.fourier_besselKernel` and Fourier inversion. This gives the time
Fourier transform of the transverse electric field of a uniformly moving charge.

## References

* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §15.1.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped FourierTransform

namespace EpsilonEridani

/-- The order-three Bessel-potential kernel on the real line at `x > 0`, expressed using
`K₁(2πx)`. -/
theorem besselKernel_three_eq_mul_besselK_one {x : ℝ} (hx : 0 < x) :
    TauCeti.besselKernel 3 x = 2 * (2 * π * x) * besselK 1 (2 * π * x) := by
  have hΓ : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [TauCeti.besselKernel_apply, hΓ]
  have heq : ∀ u ∈ Ioi (0 : ℝ),
      u ^ ((3 : ℝ) / 2 - 1) * exp (-u) * TauCeti.heatKernel (u / (4 * π ^ 2)) x =
        √π * exp (-u - (2 * π * x) ^ 2 / (4 * u)) := by
    intro u (hu : 0 < u)
    rw [TauCeti.heatKernel_apply, Module.finrank_self]
    have hp : 4 * π * (u / (4 * π ^ 2)) = u / π := by field_simp [Real.pi_ne_zero]
    have he : -‖x‖ ^ 2 / (4 * (u / (4 * π ^ 2))) = -(2 * π * x) ^ 2 / (4 * u) := by
      rw [Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    rw [hp, he]
    norm_num only [Nat.cast_one, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num]
    rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hs : √u * (√(u / π))⁻¹ = √π := by
      rw [← div_eq_mul_inv, Real.sqrt_div hu.le, div_div_eq_mul_div, mul_div_cancel_left₀ _
        (Real.sqrt_pos.2 hu).ne']
    rw [sub_eq_add_neg, exp_add, mul_assoc (√u), mul_left_comm (exp (-u)), ← mul_assoc (√u), hs]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_exp_neg_sub_sq_div_eq_mul_besselK_one (by positivity)]
  field_simp

/-- Fourier transform at angular frequency `k > 0` of `(a² + t²)^(-3/2)`, for `a > 0`.
The angular frequency corresponds to ordinary Fourier frequency `k/(2π)`. -/
theorem fourier_rpow_neg_three_halves {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    𝓕 (fun t : ℝ ↦ (↑((a ^ 2 + t ^ 2) ^ (-(3 / 2) : ℝ)) : ℂ)) (k / (2 * π)) =
      (↑(2 * k / a * besselK 1 (a * k)) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (((1 + t ^ 2) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)
  let G : ℝ → ℂ := fun t ↦ ↑(TauCeti.besselKernel 3 t)
  have hG : 𝓕 G = f := by
    funext t
    simpa [G, f, Real.norm_eq_abs, sq_abs, neg_div] using
      TauCeti.fourier_besselKernel (E := ℝ) (δ := 3) (by norm_num) t
  have hf : Integrable f :=
    (TauCeti.integrable_one_add_sq_rpow (s := 3 / 2) (by norm_num)).ofReal
  have hGi : Integrable G :=
    (TauCeti.integrable_besselKernel (E := ℝ) (δ := 3) (by norm_num)).ofReal
  have hunit {v : ℝ} (hv : 0 < v) : 𝓕 f v = ↑(2 * (2 * π * v) * besselK 1 (2 * π * v)) := by
    have hcont : ContinuousAt G v := by
      have hB := (hasDerivAt_besselK_one (show 0 < 2 * π * v by positivity)).continuousAt
      have h : ContinuousAt (fun t : ℝ ↦ 2 * (2 * π * t) * besselK 1 (2 * π * t)) v :=
        (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)).mul
          (hB.comp (continuousAt_const.mul continuousAt_id))
      refine (Complex.continuous_ofReal.continuousAt.comp h).congr ?_
      filter_upwards [Ioi_mem_nhds hv] with t (ht : 0 < t)
      rw [show G t = ↑(TauCeti.besselKernel 3 t) from rfl, besselKernel_three_eq_mul_besselK_one ht]
      rfl
    have hinv := hGi.fourierInv_fourier_eq (hG ▸ hf) hcont
    rw [hG, Real.fourierInv_eq_fourier_comp_neg] at hinv
    have heven : (fun t ↦ f (-t)) = f := by funext t; simp [f]
    rw [heven] at hinv
    rw [hinv, show G v = ↑(TauCeti.besselKernel 3 v) from rfl,
      besselKernel_three_eq_mul_besselK_one hv]
  have hscale : (fun t : ℝ ↦ (↑((a ^ 2 + t ^ 2) ^ (-(3 / 2) : ℝ)) : ℂ)) =
      (↑(a⁻¹ ^ 3) : ℂ) • (fun t : ℝ ↦ f (a⁻¹ • t)) := by
    funext t
    have hbase : a ^ 2 + t ^ 2 = a ^ 2 * (1 + (a⁻¹ * t) ^ 2) := by field_simp
    have hpow : (a ^ 2) ^ (-(3 / 2) : ℝ) = a⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast_mul ha.le]
      norm_num only [Nat.cast_ofNat, show (2 : ℝ) * -(3 / 2) = -3 by norm_num]
      rw [Real.rpow_neg_eq_inv_rpow]
      norm_num
    simp only [Pi.smul_apply, smul_eq_mul, f]
    rw [hbase, Real.mul_rpow (by positivity) (by positivity), hpow, Complex.ofReal_mul]
  rw [hscale, Real.fourier_const_smul, Pi.smul_apply, TauCeti.fourier_comp_smul]
  simp only [Module.finrank_self, pow_one, abs_of_pos (inv_pos.2 ha), inv_inv, smul_eq_mul]
  rw [hunit (by positivity)]
  have he : 2 * π * (a * (k / (2 * π))) = a * k := by field_simp [Real.pi_ne_zero]
  rw [he]
  simp only [Complex.real_smul]
  push_cast
  field_simp

end EpsilonEridani
