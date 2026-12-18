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

The transform of `(a² + (ct)²)^(-3/2)` is expressed in terms of `K₁`. We identify TauCeti's
Bessel-potential kernel of order three on the real line with the order-one modified Bessel
function, and use `TauCeti.fourier_besselKernel` and Fourier inversion. This transform is used
to compute the transverse electric field spectrum of a uniformly moving charge.

At angular frequency `k`, the convention is `∫ f(t) exp(-ikt) dt`, the unnormalized transform
obtained by evaluating Mathlib's `𝓕` at `k/(2π)`.

## References

* NIST Digital Library of Mathematical Functions, §10.32, equation 10.32.11
  (Basset's integral, `ν = 1`).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V.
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
      rw [Real.sqrt_div hu.le]
      field_simp
    rw [sub_eq_add_neg, exp_add, ← hs]
    ring
  have hIntegral := integral_rpow_mul_exp_neg_sub_sq_div_eq_besselK 1
    (show 0 < 2 * π * x by positivity)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one] at hIntegral
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hIntegral]
  field_simp

/-- The unnormalized Fourier transform of `(1 + t²)^(-3/2)` at positive ordinary frequency `v`,
that is, the integral with phase `exp(-2πivt)`. -/
theorem fourier_one_add_sq_rpow_neg_three_halves {v : ℝ} (hv : 0 < v) :
    𝓕 (fun t : ℝ ↦ (↑((1 + t ^ 2) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)) v =
      (↑(2 * (2 * π * v) * besselK 1 (2 * π * v)) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (↑((1 + t ^ 2) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)
  let G : ℝ → ℂ := fun t ↦ ↑(TauCeti.besselKernel 3 t)
  have hG : 𝓕 G = f := by
    funext t
    simpa [G, f, Real.norm_eq_abs, sq_abs, neg_div] using
      TauCeti.fourier_besselKernel (E := ℝ) (δ := 3) (by norm_num) t
  have hf : Integrable f :=
    (TauCeti.integrable_one_add_sq_rpow (s := 3 / 2) (by norm_num)).ofReal
  have hGi : Integrable G :=
    (TauCeti.integrable_besselKernel (E := ℝ) (δ := 3) (by norm_num)).ofReal
  have hcont : ContinuousAt G v := by
    have hB := continuousAt_besselK_of_ne_zero 1 (show 2 * π * v ≠ 0 by positivity)
    have h : ContinuousAt (fun t : ℝ ↦ 2 * (2 * π * t) * besselK 1 (2 * π * t)) v :=
      (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)).mul
        (hB.comp (by fun_prop))
    refine (Complex.continuous_ofReal.continuousAt.comp h).congr ?_
    filter_upwards [Ioi_mem_nhds hv] with t (ht : 0 < t)
    simp only [G, Function.comp_apply, besselKernel_three_eq_mul_besselK_one ht]
  have hinv := hGi.fourierInv_fourier_eq (hG ▸ hf) hcont
  rw [hG, Real.fourierInv_eq_fourier_comp_neg] at hinv
  have heven : (fun t ↦ f (-t)) = f := by funext t; simp [f]
  rw [heven] at hinv
  change 𝓕 f v = _
  rw [hinv]
  simp only [G, besselKernel_three_eq_mul_besselK_one hv]

/-- The Fourier transform of `(a² + (ct)²)^(-3/2)` for `a, c > 0`, at angular frequency `k > 0`.
The convention is `∫ f(t) exp(-ikt) dt`, the unnormalized Mathlib transform at `k/(2π)`.
The scale `c = 1` recovers Basset's integral over the full real line. -/
theorem fourier_sq_add_sq_rpow_neg_three_halves {a c k : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) :
    𝓕 (fun t : ℝ ↦ (↑((a ^ 2 + (c * t) ^ 2) ^ (-(3 / 2) : ℝ)) : ℂ)) (k / (2 * π)) =
      (↑(2 * k / (c ^ 2 * a) * besselK 1 (a * k / c) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (↑((1 + t ^ 2) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)
  have hscale : (fun t : ℝ ↦ (↑((a ^ 2 + (c * t) ^ 2) ^ (-(3 / 2) : ℝ)) : ℂ)) =
      (↑(a⁻¹ ^ 3) : ℂ) • (fun t : ℝ ↦ f ((c / a) • t)) := by
    funext t
    have hbase : a ^ 2 + (c * t) ^ 2 = a ^ 2 * (1 + (c / a * t) ^ 2) := by
      field_simp
    have hpow : (a ^ 2) ^ (-(3 / 2) : ℝ) = a⁻¹ ^ 3 := by
      rw [← Real.rpow_natCast_mul ha.le]
      norm_num [Real.rpow_neg_eq_inv_rpow]
    simp only [Pi.smul_apply, smul_eq_mul, f]
    rw [hbase, Real.mul_rpow (by positivity) (by positivity), hpow, Complex.ofReal_mul]
  rw [hscale, Real.fourier_const_smul, Pi.smul_apply, TauCeti.fourier_comp_smul]
  simp only [Module.finrank_self, pow_one, abs_of_pos (div_pos hc ha), smul_eq_mul, f]
  rw [fourier_one_add_sq_rpow_neg_three_halves (by positivity)]
  have he : 2 * π * ((c / a)⁻¹ * (k / (2 * π))) = a * k / c := by
    field_simp [Real.pi_ne_zero]
  rw [he]
  simp only [Complex.real_smul]
  push_cast
  field_simp

end EpsilonEridani
