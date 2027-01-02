/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors, witeg4, wdconinc
-/
module

public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Basic
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Longitudinal light-front Fourier transform

The longitudinal transform Fourier transforms only the light-cone separation. For integrable
profiles the full light-front transform is its transverse Fourier transform with the usual
light-front momentum scaling.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory
open scoped FourierTransform

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- At fixed transverse separation `b`, TauCeti's `Real.partialFourierFst` at frequency
`-ω/(2π)` gives the longitudinal transform with phase `exp(i ω s)`. -/
def lightFrontLongitudinalFourier {B : Type*} (ω : ℝ) (φ : ℝ × B → F) (b : B) : F :=
  Real.partialFourierFst (φ ∘ WithLp.ofLp)
    (WithLp.toLp 2 (-(ω / (2 * Real.pi)), b))

/-- The longitudinal transform as the real-line Fourier transform of the longitudinal slice. -/
theorem lightFrontLongitudinalFourier_eq_fourier {B : Type*} (ω : ℝ) (φ : ℝ × B → F) (b : B) :
    lightFrontLongitudinalFourier ω φ b =
      𝓕 (fun s : ℝ => φ (s, b)) (-(ω / (2 * Real.pi))) := by
  have hslice (s : ℝ) : (φ ∘ WithLp.ofLp) (WithLp.toLp 2 (s, b)) = φ (s, b) :=
    congrArg φ (WithLp.ofLp_toLp 2 (s, b))
  simp only [lightFrontLongitudinalFourier, Real.partialFourierFst_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, hslice]

/-- Scaling a profile by a constant scales its longitudinal Fourier transform. -/
theorem lightFrontLongitudinalFourier_const_smul {B : Type*} (ω : ℝ) (c : ℂ)
    (φ : ℝ × B → F) (b : B) :
    lightFrontLongitudinalFourier ω (fun z => c • φ z) b =
      c • lightFrontLongitudinalFourier ω φ b := by
  simp only [lightFrontLongitudinalFourier_eq_fourier]
  exact congrFun (Real.fourier_const_smul c (fun s : ℝ => φ (s, b))) _

/-- The longitudinal transform distributes over finite sums of integrable slices at `b`. -/
theorem lightFrontLongitudinalFourier_finsetSum {B ι : Type*} (ω : ℝ) (s : Finset ι)
    (φ : ι → ℝ × B → F) (b : B) (h : ∀ i ∈ s, Integrable fun t : ℝ => φ i (t, b)) :
    lightFrontLongitudinalFourier ω (fun z => ∑ i ∈ s, φ i z) b =
      ∑ i ∈ s, lightFrontLongitudinalFourier ω (φ i) b := by
  have hsum : (fun t : ℝ => ∑ i ∈ s, φ i (t, b)) = ∑ i ∈ s, fun t : ℝ => φ i (t, b) := by
    ext t
    simp only [Finset.sum_apply]
  simpa only [lightFrontLongitudinalFourier_eq_fourier, hsum, Real.fourierInv_eq_fourier_neg,
    Finset.sum_apply] using congrFun (Real.fourierInv_finsetSum s h) (ω / (2 * Real.pi))

/-- Profiles equal almost everywhere for the product measure have almost-everywhere equal
longitudinal transforms. -/
theorem lightFrontLongitudinalFourier_congr_ae_prod {B : Type*} [MeasurableSpace B]
    {μ : Measure B} [SFinite μ] (ω : ℝ) {φ ψ : ℝ × B → F}
    (h : φ =ᵐ[(volume : Measure ℝ).prod μ] ψ) :
    lightFrontLongitudinalFourier ω φ =ᵐ[μ] lightFrontLongitudinalFourier ω ψ := by
  filter_upwards [Measure.ae_ae_snd_of_ae_prod volume μ h] with b hb
  simp only [lightFrontLongitudinalFourier_eq_fourier, Real.fourier_congr_ae hb]

/-- The longitudinal transform as an integral with the positive light-front phase. -/
theorem lightFrontLongitudinalFourier_eq_integral
    {B : Type*} (ω : ℝ) (φ : ℝ × B → F) (b : B) :
    lightFrontLongitudinalFourier ω φ b =
      ∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) • φ (s, b) := by
  simp only [lightFrontLongitudinalFourier_eq_fourier, Real.fourier_neg_div_two_pi]

/-- The longitudinal Fourier transform of an integrable profile is integrable in `b`. -/
theorem integrable_lightFrontLongitudinalFourier {B : Type*} [MeasurableSpace B]
    (μ : Measure B) [SFinite μ] (ω : ℝ) {φ : ℝ × B → F}
    (hφ : Integrable φ ((volume : Measure ℝ).prod μ)) :
    Integrable (lightFrontLongitudinalFourier ω φ) μ := by
  have hphase : Measurable (fun z : ℝ × B => ω * z.1 / (2 * Real.pi)) := by fun_prop
  refine (hφ.fourierChar_smul hphase.aemeasurable).integral_prod_right.congr (.of_forall ?_)
  intro b
  simp only [lightFrontLongitudinalFourier_eq_integral, Circle.smul_def, Real.fourierChar_apply,
    mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

/-- For an integrable profile, the light-front transform is the transverse Fourier transform
of the longitudinal transform, evaluated at transverse frequency `kT / (2π)`. -/
theorem lightFrontFourier_eq_fourier (kPlus : ℝ) (kT : D)
    {φ : ℝ × D → F} (hφ : Integrable φ) :
    lightFrontFourier kPlus kT φ =
      𝓕 (lightFrontLongitudinalFourier kPlus φ) ((2 * Real.pi)⁻¹ • kT) := by
  rw [lightFrontFourier_eq_fourier_withLp]
  simpa only [WithLp.addEquiv_symm_apply, ← lightFrontLongitudinalFourier_eq_fourier] using
    Real.fourier_comp_addEquiv_symm_apply hφ (-(kPlus / (2 * Real.pi))) ((2 * Real.pi)⁻¹ • kT)

/-- Pullback in the transverse coordinate commutes with the longitudinal transform. -/
theorem lightFrontLongitudinalFourier_comp {B B' : Type*} (ω : ℝ) (φ : ℝ × B → F)
    (f : B' → B) :
    lightFrontLongitudinalFourier ω (fun z => φ (z.1, f z.2)) =
      lightFrontLongitudinalFourier ω φ ∘ f := by
  funext b
  simp only [Function.comp_apply, lightFrontLongitudinalFourier_eq_fourier]

end EpsilonEridani
