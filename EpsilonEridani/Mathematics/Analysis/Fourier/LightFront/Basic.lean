/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The light-front Fourier transform

The transform generalizes `EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic` with a
positive longitudinal phase and a negative transverse phase. The longitudinal transform
integrates only the longitudinal coordinate. See `LightFront.Inversion` for transverse inversion.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- The light-front Fourier transform at momenta `kPlus` and `kT`, with phase
`exp(i (k⁺ z⁻ - k_T · z_T))` and Lebesgue measure on the separations. -/
def lightFrontFourier (kPlus : ℝ) (kT : D) (φ : ℝ × D → F) : F :=
  ∫ z : ℝ × D, Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) • φ z

theorem lightFrontFourier_def (kPlus : ℝ) (kT : D) (φ : ℝ × D → F) :
    lightFrontFourier kPlus kT φ =
      ∫ z : ℝ × D, Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) • φ z := (rfl)

/-- The light-front Fourier transform of the zero profile vanishes. -/
@[simp]
theorem lightFrontFourier_zero_profile (kPlus : ℝ) (kT : D) :
    lightFrontFourier kPlus kT (0 : ℝ × D → F) = 0 := by
  simp [lightFrontFourier_def]

/-- At zero momentum the light-front Fourier transform is the integral of the profile. -/
@[simp]
theorem lightFrontFourier_zero_frequency (φ : ℝ × D → F) :
    lightFrontFourier 0 0 φ = ∫ z, φ z := by
  simp [lightFrontFourier_def]

open Filter Topology in
/-- Along a countably generated filter, light-front Fourier transforms converge when the momenta
converge and the profiles converge almost everywhere. The profiles must eventually be almost
everywhere strongly measurable and dominated almost everywhere by a common integrable bound. -/
theorem tendsto_lightFrontFourier {X : Type*} {l : Filter X} [l.IsCountablyGenerated]
    {kPlus : X → ℝ} {kT : X → D} {k₀ : ℝ} {q₀ : D}
    {Φ : X → ℝ × D → F} {Φ₀ : ℝ × D → F} {bound : ℝ × D → ℝ}
    (hkPlus : Tendsto kPlus l (𝓝 k₀)) (hkT : Tendsto kT l (𝓝 q₀))
    (hΦ : ∀ᶠ y in l, AEStronglyMeasurable (Φ y))
    (hBound : ∀ᶠ y in l, ∀ᵐ z, ‖Φ y z‖ ≤ bound z) (hb : Integrable bound)
    (hLim : ∀ᵐ z, Tendsto (Φ · z) l (𝓝 (Φ₀ z))) :
    Tendsto (fun y => lightFrontFourier (kPlus y) (kT y) (Φ y)) l
      (𝓝 (lightFrontFourier k₀ q₀ Φ₀)) := by
  let phase (p z : ℝ × D) : ℂ :=
    Complex.exp (↑(p.1 * z.1 - ⟪p.2, z.2⟫_ℝ) * Complex.I)
  simp only [lightFrontFourier_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun y z => phase (kPlus y, kT y) z • Φ y z)
    (f := fun z => phase (k₀, q₀) z • Φ₀ z) bound ?_ ?_ hb ?_
  · filter_upwards [hΦ] with y hy
    have hc : Continuous (phase (kPlus y, kT y)) := by unfold phase; fun_prop
    exact hc.aestronglyMeasurable.smul hy
  · filter_upwards [hBound] with y hy
    filter_upwards [hy] with z hz
    simpa only [phase, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul] using hz
  · filter_upwards [hLim] with z hz
    have hc : Continuous (phase · z) := by unfold phase; fun_prop
    exact (hc.continuousAt.tendsto.comp (hkPlus.prodMk_nhds hkT)).smul hz

/-- The light-front transform is the Euclidean product Fourier transform with longitudinal
frequency `-kPlus / (2π)` and transverse frequency `kT / (2π)`. -/
theorem lightFrontFourier_eq_fourier_withLp (kPlus : ℝ) (kT : D)
    (φ : ℝ × D → F) :
    lightFrontFourier kPlus kT φ =
      𝓕 (φ ∘ WithLp.addEquiv 2 (ℝ × D))
        (WithLp.toLp 2 (-(kPlus / (2 * Real.pi)), (2 * Real.pi)⁻¹ • kT)) := by
  rw [lightFrontFourier_def, Real.fourier_eq',
    ← (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ D).symm.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, Function.comp_apply,
    WithLp.addEquiv_apply, WithLp.prod_inner_apply,
    Real.inner_apply, real_inner_smul_right]
  have hphase : -2 * Real.pi *
      (z.1 * -(kPlus / (2 * Real.pi)) + (2 * Real.pi)⁻¹ * ⟪z.2, kT⟫_ℝ) =
      kPlus * z.1 - ⟪kT, z.2⟫_ℝ := by
    rw [real_inner_comm z.2 kT]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hphase]

/-- The transform depends only on the almost-everywhere values of the profile. -/
theorem lightFrontFourier_congr_ae (kPlus : ℝ) (kT : D) {φ ψ : ℝ × D → F}
    (h : φ =ᵐ[volume] ψ) : lightFrontFourier kPlus kT φ = lightFrontFourier kPlus kT ψ := by
  simp only [lightFrontFourier_def]
  exact integral_congr_ae (h.mono fun z hz => by simp only [hz])

/-- Scaling a profile by a constant scales its light-front Fourier transform. -/
theorem lightFrontFourier_const_smul (kPlus : ℝ) (kT : D)
    (c : ℂ) (φ : ℝ × D → F) :
    lightFrontFourier kPlus kT (fun z => c • φ z) = c • lightFrontFourier kPlus kT φ := by
  simp only [lightFrontFourier_eq_fourier_withLp]
  exact congrFun (Real.fourier_const_smul c (φ ∘ WithLp.addEquiv 2 (ℝ × D))) _

/-- The light-front Fourier transform distributes over finite sums of integrable profiles. -/
theorem lightFrontFourier_finsetSum {ι : Type*} (kPlus : ℝ) (kT : D)
    (s : Finset ι) (φ : ι → ℝ × D → F) (h : ∀ i ∈ s, Integrable (φ i)) :
    lightFrontFourier kPlus kT (fun z => ∑ i ∈ s, φ i z) =
      ∑ i ∈ s, lightFrontFourier kPlus kT (φ i) := by
  have hsum : (fun z => ∑ i ∈ s, φ i z) ∘ WithLp.addEquiv 2 (ℝ × D) =
      ∑ i ∈ s, φ i ∘ WithLp.addEquiv 2 (ℝ × D) := by
    ext z
    simp only [Function.comp_apply, Finset.sum_apply]
  simp only [lightFrontFourier_eq_fourier_withLp, hsum]
  simpa only [Real.fourierInv_eq_fourier_neg, Finset.sum_apply, neg_neg] using congrFun
    (Real.fourierInv_finsetSum s (g := fun i => φ i ∘ WithLp.addEquiv 2 (ℝ × D))
      (fun i hi => (h i hi).comp_withLp_addEquiv))
    (-(WithLp.toLp 2 (-(kPlus / (2 * Real.pi)), (2 * Real.pi)⁻¹ • kT)))

/-- The light-front Fourier phase and separation measure are invariant under a simultaneous
transverse isometry of momentum and separation. -/
theorem lightFrontFourier_comp_linearIsometry {D' : Type*}
    [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
    [MeasurableSpace D'] [BorelSpace D'] (R : D ≃ₗᵢ[ℝ] D')
    (kPlus : ℝ) (kT : D) (φ : ℝ × D' → F) :
    lightFrontFourier kPlus (R kT) φ =
      lightFrontFourier kPlus kT (fun z => φ (z.1, R z.2)) := by
  simp only [lightFrontFourier_eq_fourier_withLp]
  simpa [Function.comp_def, WithLp.addEquiv_apply, LinearIsometryEquiv.withLpProdCongr_apply,
    map_smul] using (Real.fourier_comp_linearIsometry
      ((LinearIsometryEquiv.refl ℝ ℝ).withLpProdCongr 2 R)
      (φ ∘ WithLp.addEquiv 2 (ℝ × D'))
      (WithLp.toLp 2 (-(kPlus / (2 * Real.pi)), (2 * Real.pi)⁻¹ • kT))).symm

/-- A profile equal almost everywhere to the reflected conjugate has the conjugate transform. -/
theorem lightFrontFourier_eq_conj_of_eq_conj_neg {φ ψ : ℝ × D → ℂ}
    (h : ψ =ᵐ[volume] fun z => conj (φ (-z))) (kPlus : ℝ) (kT : D) :
    lightFrontFourier kPlus kT ψ = conj (lightFrontFourier kPlus kT φ) := by
  rw [lightFrontFourier_congr_ae kPlus kT h]
  simp only [lightFrontFourier_eq_fourier_withLp, Real.conj_fourier_apply, Function.comp_def,
    map_neg]

/-- The light-front transform vanishes for a nonintegrable profile. -/
theorem lightFrontFourier_eq_zero_of_not_integrable {φ : ℝ × D → F}
    (hφ : ¬ Integrable φ) (kPlus : ℝ) (kT : D) :
    lightFrontFourier kPlus kT φ = 0 := by
  have h : ¬ Integrable (φ ∘ WithLp.addEquiv 2 (ℝ × D)) := by
    have hcomp := MeasureTheory.integrable_comp_toLp_prod_iff
      (f := φ ∘ WithLp.addEquiv 2 (ℝ × D))
    rw [Measure.volume_eq_prod] at hφ
    simpa only [Function.comp_apply, WithLp.addEquiv_apply, WithLp.ofLp_toLp] using
      mt hcomp.mpr hφ
  rw [lightFrontFourier_eq_fourier_withLp, Real.fourier_eq_zero_of_not_integrable h, Pi.zero_apply]

/-- The longitudinal transform at fixed transverse separation `b` with phase `exp(i ω s)`. -/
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

/-- The longitudinal transform depends only on the almost-everywhere values of the slice. -/
theorem lightFrontLongitudinalFourier_congr_ae {B : Type*} (ω : ℝ) {φ ψ : ℝ × B → F} (b : B)
    (h : (fun s : ℝ => φ (s, b)) =ᵐ[volume] fun s => ψ (s, b)) :
    lightFrontLongitudinalFourier ω φ b = lightFrontLongitudinalFourier ω ψ b := by
  simp only [lightFrontLongitudinalFourier_eq_fourier, Real.fourier_congr_ae h]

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
  exact (Measure.ae_ae_snd_of_ae_prod volume μ h).mono fun b hb =>
    lightFrontLongitudinalFourier_congr_ae ω b hb

/-- The longitudinal transform as an integral with the positive light-front phase. -/
theorem lightFrontLongitudinalFourier_eq_integral
    {B : Type*} (ω : ℝ) (φ : ℝ × B → F) (b : B) :
    lightFrontLongitudinalFourier ω φ b =
      ∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) • φ (s, b) := by
  simp only [lightFrontLongitudinalFourier_eq_fourier, Real.fourier_neg_div_two_pi]

/-- The longitudinal Fourier transform of the zero profile vanishes. -/
@[simp]
theorem lightFrontLongitudinalFourier_zero_profile {B : Type*} (ω : ℝ) (b : B) :
    lightFrontLongitudinalFourier ω (0 : ℝ × B → F) b = 0 := by
  simp [lightFrontLongitudinalFourier_eq_integral]

/-- At zero longitudinal frequency the transform is the integral of the longitudinal slice. -/
@[simp]
theorem lightFrontLongitudinalFourier_zero_frequency {B : Type*} (φ : ℝ × B → F) (b : B) :
    lightFrontLongitudinalFourier 0 φ b = ∫ s : ℝ, φ (s, b) := by
  simp [lightFrontLongitudinalFourier_eq_integral]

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

/-- The light-front Fourier transform of any fixed profile is continuous jointly in both
momentum coordinates. A nonintegrable profile gives the constant zero transform. -/
@[fun_prop]
theorem continuous_lightFrontFourier (φ : ℝ × D → F) :
    Continuous fun p : ℝ × D => lightFrontFourier p.1 p.2 φ := by
  by_cases hφ : Integrable φ
  · simp_rw [lightFrontFourier_eq_fourier_withLp]
    exact hφ.comp_withLp_addEquiv.continuous_fourier.comp
      ((WithLp.prod_continuous_toLp 2 ℝ D).comp (by fun_prop))
  · simpa only [lightFrontFourier_eq_zero_of_not_integrable hφ] using continuous_const

end EpsilonEridani
