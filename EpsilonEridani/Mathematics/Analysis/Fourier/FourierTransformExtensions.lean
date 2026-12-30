/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.FourierTransformDeriv

/-!
# Fourier transforms of parametric integrals and the angular normalisation

Joint integrability permits taking the Fourier transform under a parameter integral by Fubini.

At the frequency `(2π)⁻¹ q` the Fourier transform on a finite-dimensional real inner product space
is the integral with the phase `exp(-i ⟪x, q⟫)` (`Real.fourier_inv_two_pi_smul`).

At the frequency `s / (2π)` the inverse Fourier transform on the real line is the integral with the
phase `exp(i x s)` (`Real.fourierInv_div_two_pi`). In this normalisation differentiation in `s` is
multiplication of the function by `i x` (`Real.hasDerivAt_integral_cexp_mul_I_smul`).
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

/-- On a finite-dimensional real inner product space, the Fourier transform commutes with
integration over a parameter when the integrand is jointly integrable. -/
theorem _root_.MeasureTheory.Integrable.fourier_integral_comm {V β E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : Measure β} [SFinite ν]
    {F : V → β → E}
    (hF : Integrable (fun p : V × β => F p.1 p.2) (volume.prod ν)) (w : V) :
    𝓕 (fun t => ∫ y, F t y ∂ν) w = ∫ y, 𝓕 (fun t => F t y) w ∂ν := by
  let phase (t : V) := Real.fourierChar (-⟪t, w⟫)
  have hphase : Continuous phase :=
    Real.continuous_fourierChar.comp (by fun_prop)
  have h : Integrable (fun p : V × β => phase p.1 • F p.1 p.2)
      (volume.prod ν) := by
    have hphase_prod : StronglyMeasurable (fun p : V × β => phase p.1) :=
      hphase.stronglyMeasurable.comp_measurable measurable_fst
    exact hF.mono (hphase_prod.aestronglyMeasurable.fun_smul hF.aestronglyMeasurable)
      (ae_of_all _ fun p => (Circle.norm_smul (phase p.1) (F p.1 p.2)).le)
  simp only [Real.fourier_eq, Circle.smul_def, ← integral_smul]
  simpa only [phase, Circle.smul_def] using integral_integral_swap h

/-- At the frequency `(2π)⁻¹ q` the Fourier transform has the phase `exp(-i ⟪x, q⟫)`. -/
theorem _root_.Real.fourier_inv_two_pi_smul {V E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : V → E) (q : V) :
    𝓕 f ((2 * Real.pi)⁻¹ • q) = ∫ x, Complex.exp (-(⟪x, q⟫ * Complex.I)) • f x := by
  rw [Real.fourier_eq']
  congr 1 with x
  rw [real_inner_smul_right]
  congr 2
  push_cast
  field_simp

section Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℝ → E}

/-- At the frequency `s / (2π)` the inverse Fourier transform has the phase `exp(i x s)`. -/
theorem _root_.Real.fourierInv_div_two_pi (g : ℝ → E) (s : ℝ) :
    𝓕⁻ g (s / (2 * Real.pi)) = ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) • g x := by
  have hfreq (x : ℝ) : 2 * Real.pi * (x * (s / (2 * Real.pi))) = x * s := by
    field_simp [Real.pi_ne_zero]
  simp only [Real.fourierInv_eq', Real.inner_apply, hfreq]

/-- The derivative of the phase `s ↦ exp(i c s)`. -/
theorem _root_.Real.hasDerivAt_cexp_mul_I (c s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (↑(c * s) * Complex.I))
      (Complex.I * (c * Complex.exp (↑(c * s) * Complex.I))) s := by
  refine (((hasDerivAt_id s).const_mul c).ofReal_comp.mul_const Complex.I).cexp.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- An integrable function stays integrable after multiplication by the phase `exp(i x s)`. -/
theorem _root_.MeasureTheory.Integrable.cexp_mul_I_smul {μ : Measure ℝ} (hg : Integrable g μ)
    (s : ℝ) : Integrable (fun x : ℝ => Complex.exp (↑(x * s) * Complex.I) • g x) μ :=
  hg.bdd_smul 1 (by fun_prop) (.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)

/-- Differentiating the Fourier integral with phase `exp(i x s)` of an integrable function with
integrable first moment multiplies the function by `i x`. -/
theorem _root_.Real.hasDerivAt_integral_cexp_mul_I_smul (hg : Integrable g)
    (hg' : Integrable fun x : ℝ => x • g x) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) • g x)
      (Complex.I • ∫ x : ℝ, Complex.exp (↑(x * s) * Complex.I) • x • g x) s := by
  have hd := (Real.hasDerivAt_fourierInv hg hg' (s / (2 * Real.pi))).scomp s
    ((hasDerivAt_id s).div_const (2 * Real.pi))
  simp only [Function.comp_def, id, Real.fourierInv_div_two_pi] at hd
  refine hd.congr_deriv ?_
  rw [← integral_smul, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [← Complex.coe_smul (E := E), smul_smul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

end Angular

end EpsilonEridani
