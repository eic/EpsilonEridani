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

The transform of `(a² + (ct)²)^(-s)` for `s > 1/2` is expressed in terms of `K_{s-1/2}`.
We identify TauCeti's Bessel-potential kernel on the real line with the modified Bessel
function, and use `TauCeti.fourier_besselKernel` and Fourier inversion. The case `s = 3/2`
computes the transverse electric field spectrum of a uniformly moving charge.

At angular frequency `k`, the convention is `∫ f(t) exp(-ikt) dt`, the unnormalized transform
obtained by evaluating Mathlib's `𝓕` at `k/(2π)`.

## References

* NIST Digital Library of Mathematical Functions, §10.32, equation 10.32.11
  (Basset's integral).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped FourierTransform

namespace EpsilonEridani

/-- The Bessel-potential kernel of positive order `δ` on the real line at `x ≠ 0`,
expressed using the modified Bessel function of order `(δ - 1)/2`. -/
theorem besselKernel_eq_mul_besselK {δ x : ℝ} (hδ : 0 < δ) (hx : x ≠ 0) :
    TauCeti.besselKernel δ x =
      2 * √π / Gamma (δ / 2) * (π * |x|) ^ ((δ - 1) / 2) *
        besselK ((δ - 1) / 2) (2 * π * |x|) := by
  rw [TauCeti.besselKernel_apply]
  have heq : ∀ u ∈ Ioi (0 : ℝ),
      u ^ (δ / 2 - 1) * exp (-u) * TauCeti.heatKernel (u / (4 * π ^ 2)) x =
        √π * (u ^ ((δ - 1) / 2 - 1) * exp (-u - (2 * π * |x|) ^ 2 / (4 * u))) := by
    intro u (hu : 0 < u)
    rw [TauCeti.heatKernel_apply, Module.finrank_self]
    have hp : 4 * π * (u / (4 * π ^ 2)) = u / π := by field_simp [Real.pi_ne_zero]
    have he : -‖x‖ ^ 2 / (4 * (u / (4 * π ^ 2))) =
        -(2 * π * |x|) ^ 2 / (4 * u) := by
      rw [Real.norm_eq_abs]
      field_simp
      ring
    have hpow : u ^ (δ / 2 - 1) * u ^ (-(1 / 2) : ℝ) = u ^ ((δ - 1) / 2 - 1) := by
      rw [← Real.rpow_add hu]
      congr 1
      ring
    rw [hp, he]
    norm_num only [Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2) by ring]
    rw [Real.div_rpow hu.le pi_pos.le, Real.rpow_neg pi_pos.le, div_inv_eq_mul,
      ← Real.sqrt_eq_rpow, ← hpow,
      show -u - (2 * π * |x|) ^ 2 / (4 * u) =
        -u + -(2 * π * |x|) ^ 2 / (4 * u) by ring, exp_add]
    ring
  have hIntegral := integral_rpow_mul_exp_neg_sub_sq_div_eq_besselK ((δ - 1) / 2)
    (show 0 < 2 * π * |x| by positivity)
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hIntegral,
    show 2 * π * |x| / 2 = π * |x| by ring]
  field_simp [(Gamma_pos_of_pos (half_pos hδ)).ne']

/-- The unnormalized Fourier transform of `(1 + t²)^(-s)` for `s > 1/2` at nonzero ordinary
frequency `v`, that is, the integral with phase `exp(-2πivt)`. -/
theorem fourier_one_add_sq_rpow_neg {s v : ℝ} (hs : 1 / 2 < s) (hv : v ≠ 0) :
    𝓕 (fun t : ℝ ↦ (↑((1 + t ^ 2) ^ (-s) : ℝ) : ℂ)) v =
      (↑(2 * √π / Gamma s * (π * |v|) ^ (s - 1 / 2) *
        besselK (s - 1 / 2) (2 * π * |v|)) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (↑((1 + t ^ 2) ^ (-s) : ℝ) : ℂ)
  let G : ℝ → ℂ := fun t ↦ ↑(TauCeti.besselKernel (2 * s) t)
  have hδ : 0 < 2 * s := by linarith
  have hhalf : 2 * s / 2 = s := by ring
  have horder : (2 * s - 1) / 2 = s - 1 / 2 := by ring
  have hG : 𝓕 G = f := by
    funext t
    simpa [G, f, Real.norm_eq_abs, sq_abs, show -(2 * s) / 2 = -s by ring] using
      TauCeti.fourier_besselKernel (E := ℝ) hδ t
  have hf : Integrable f := (TauCeti.integrable_one_add_sq_rpow hs).ofReal
  have hGi : Integrable G := (TauCeti.integrable_besselKernel (E := ℝ) hδ).ofReal
  have hcont : ContinuousAt G v := by
    have hB := continuousAt_besselK_of_ne_zero (s - 1 / 2)
      (show 2 * π * |v| ≠ 0 by positivity)
    have hpow : ContinuousAt (fun t : ℝ ↦ (π * |t|) ^ (s - 1 / 2)) v :=
      (show ContinuousAt (fun t : ℝ ↦ π * |t|) v by fun_prop).rpow_const
        (Or.inr (sub_nonneg.mpr hs.le))
    have h : ContinuousAt (fun t : ℝ ↦ 2 * √π / Gamma s * (π * |t|) ^ (s - 1 / 2) *
        besselK (s - 1 / 2) (2 * π * |t|)) v :=
      (continuousAt_const.mul hpow).mul
        (hB.comp' (f := fun t : ℝ ↦ 2 * π * |t|) (x := v) (by fun_prop))
    refine (Complex.continuous_ofReal.continuousAt.comp h).congr ?_
    filter_upwards [eventually_ne_nhds hv] with t ht
    simp only [G, Function.comp_apply, besselKernel_eq_mul_besselK hδ ht, hhalf, horder]
  have hinv := hGi.fourierInv_fourier_eq (hG ▸ hf) hcont
  rw [hG, Real.fourierInv_eq_fourier_comp_neg] at hinv
  have heven : (fun t ↦ f (-t)) = f := by funext t; simp [f]
  rw [heven] at hinv
  simpa only [f, G, besselKernel_eq_mul_besselK hδ hv, hhalf, horder] using hinv

/-- The Fourier transform of `(a² + (ct)²)^(-s)` for `a, c > 0` and `s > 1/2`, at nonzero
angular frequency `k`. The convention is `∫ f(t) exp(-ikt) dt`, the unnormalized Mathlib
transform at `k/(2π)`. The scale `c = 1` recovers Basset's integral over the full real line. -/
theorem fourier_sq_add_sq_rpow_neg {a c k s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hs : 1 / 2 < s) (hk : k ≠ 0) :
    𝓕 (fun t : ℝ ↦ (↑((a ^ 2 + (c * t) ^ 2) ^ (-s) : ℝ) : ℂ)) (k / (2 * π)) =
      (↑(a ^ (1 - 2 * s) / c * (2 * √π / Gamma s) * (a * |k| / (2 * c)) ^ (s - 1 / 2) *
        besselK (s - 1 / 2) (a * |k| / c)) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (↑((1 + t ^ 2) ^ (-s) : ℝ) : ℂ)
  have hscale : (fun t : ℝ ↦ (↑((a ^ 2 + (c * t) ^ 2) ^ (-s) : ℝ) : ℂ)) =
      (↑(a ^ (-2 * s)) : ℂ) • (fun t : ℝ ↦ f ((c / a) • t)) := by
    funext t
    have hbase : a ^ 2 + (c * t) ^ 2 = a ^ 2 * (1 + (c / a * t) ^ 2) := by
      field_simp
    have hpow : (a ^ 2) ^ (-s) = a ^ (-2 * s) := by
      rw [← Real.rpow_natCast_mul ha.le]
      norm_num
    simp only [Pi.smul_apply, smul_eq_mul, f]
    rw [hbase, Real.mul_rpow (by positivity) (by positivity), hpow, Complex.ofReal_mul]
  rw [hscale, Real.fourier_const_smul, Pi.smul_apply, TauCeti.fourier_comp_smul]
  simp only [Module.finrank_self, pow_one, abs_of_pos (div_pos hc ha), smul_eq_mul, f]
  rw [fourier_one_add_sq_rpow_neg hs (by positivity)]
  have he : π * |(c / a)⁻¹ * (k / (2 * π))| = a * |k| / (2 * c) := by
    rw [abs_mul, abs_inv, abs_of_pos (div_pos hc ha), abs_div,
      abs_of_pos (show 0 < 2 * π by positivity)]
    field_simp
  have he' : 2 * π * |(c / a)⁻¹ * (k / (2 * π))| = a * |k| / c := by
    rw [mul_assoc, he]
    ring
  rw [he', he]
  have hfactor : a ^ (1 - 2 * s) / c = a ^ (-2 * s) * (c / a)⁻¹ := by
    rw [show 1 - 2 * s = -2 * s + 1 by ring, Real.rpow_add_one ha.ne']
    field_simp
  rw [hfactor]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The Fourier transform of the rescaled negative power of a quadratic is integrable.
For nonzero scales `a` and `c`, at nonzero ordinary frequency it is a dilation and scalar
multiple of the integrable Bessel-potential kernel. -/
theorem integrable_fourier_sq_add_sq_rpow_neg {a c s : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hs : 1 / 2 < s) :
    Integrable (𝓕 (fun t : ℝ ↦ (↑((a ^ 2 + (c * t) ^ 2) ^ (-s) : ℝ) : ℂ))) := by
  suffices h : ∀ a c : ℝ, 0 < a → 0 < c →
      Integrable (𝓕 (fun t : ℝ ↦ (↑((a ^ 2 + (c * t) ^ 2) ^ (-s) : ℝ) : ℂ))) by
    simpa only [mul_pow, sq_abs] using h |a| |c| (abs_pos.mpr ha) (abs_pos.mpr hc)
  intro a c ha hc
  have hδ : 0 < 2 * s := by linarith
  have hg := (TauCeti.integrable_besselKernel (E := ℝ) hδ).comp_mul_left'
    (div_pos ha hc).ne'
  refine ((hg.const_mul (a ^ (1 - 2 * s) / c)).ofReal).congr ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with v hv
  have hF := fourier_sq_add_sq_rpow_neg (k := 2 * π * v) ha hc hs
    (mul_ne_zero (mul_pos two_pos pi_pos).ne' hv)
  rw [mul_div_cancel_left₀ v (mul_pos two_pos pi_pos).ne'] at hF
  rw [hF, besselKernel_eq_mul_besselK hδ (mul_ne_zero (div_pos ha hc).ne' hv)]
  have hhalf : 2 * s / 2 = s := by ring
  have horder : (2 * s - 1) / 2 = s - 1 / 2 := by ring
  have harg : π * |a / c * v| = a * |2 * π * v| / (2 * c) := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos ha hc), abs_of_pos (mul_pos two_pos pi_pos)]
    field_simp
  have harg' : 2 * π * |a / c * v| = a * |2 * π * v| / c := by
    rw [mul_assoc, harg]
    ring
  rw [hhalf, horder, harg', harg]
  congr 1
  -- Expose the real multiplication from `Integrable.const_mul` before reassociating.
  change (_ : ℝ) * ((_ : ℝ) * (_ : ℝ) * (_ : ℝ)) =
    (_ : ℝ) * (_ : ℝ) * (_ : ℝ) * (_ : ℝ)
  ring

/-- The Fourier transform of `(a² + (ct)²)^(-3/2)` for `a, c > 0`, at angular frequency `k > 0`
in the unnormalized convention. -/
theorem fourier_sq_add_sq_rpow_neg_three_halves {a c k : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) :
    𝓕 (fun t : ℝ ↦ (↑((a ^ 2 + (c * t) ^ 2) ^ (-(3 / 2) : ℝ)) : ℂ)) (k / (2 * π)) =
      (↑(2 * k / (c ^ 2 * a) * besselK 1 (a * k / c) : ℝ) : ℂ) := by
  rw [fourier_sq_add_sq_rpow_neg ha hc (by norm_num : (1 / 2 : ℝ) < 3 / 2) hk.ne']
  have hΓ : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  norm_num only [show (1 : ℝ) - 2 * (3 / 2) = -2 by norm_num,
    show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_neg, ha.le, Real.rpow_two,
    Real.rpow_one, abs_of_pos hk, hΓ]
  congr 1
  field_simp [Real.sqrt_ne_zero'.2 pi_pos]

end EpsilonEridani
