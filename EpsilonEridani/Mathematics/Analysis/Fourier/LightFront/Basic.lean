/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors, witeg4, wdconinc
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod
import TauCeti.Analysis.Fourier.ZeroAtInfty
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The light-front Fourier transform

The GTMD and fragmentation correlators use `lightFrontFourier` on `ℝ × D` with phase
`exp(i (k⁺ z⁻ - k_T · z_T))`. See `LightFront.Longitudinal` for the transform of `z⁻`
alone and `LightFront.Inversion` for transverse inversion.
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
frequency `-kPlus / (2π)` and transverse frequency `kT / (2π)`, using TauCeti's
`integral_exp_smul_eq_fourier` for the conversion from angular frequency. -/
theorem lightFrontFourier_eq_fourier_withLp (kPlus : ℝ) (kT : D)
    (φ : ℝ × D → F) :
    lightFrontFourier kPlus kT φ =
      𝓕 (φ ∘ WithLp.addEquiv 2 (ℝ × D))
        (WithLp.toLp 2 (-(kPlus / (2 * Real.pi)), (2 * Real.pi)⁻¹ • kT)) := by
  have hscale : (2 * Real.pi)⁻¹ • WithLp.toLp 2 (-kPlus, kT) =
      WithLp.toLp 2 (-(kPlus / (2 * Real.pi)), (2 * Real.pi)⁻¹ • kT) := by
    simp [← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul, div_eq_inv_mul]
  rw [lightFrontFourier_def, ← hscale, ← TauCeti.integral_exp_smul_eq_fourier,
    ← (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ D).symm.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hphase : -(z.1 * -kPlus + ⟪z.2, kT⟫_ℝ) = kPlus * z.1 - ⟪kT, z.2⟫_ℝ := by
    rw [real_inner_comm z.2 kT]
    ring
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, Function.comp_apply,
    WithLp.addEquiv_apply, WithLp.prod_inner_apply, Real.inner_apply, ← neg_mul,
    ← Complex.ofReal_neg, hphase]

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
    lightFrontFourier kPlus kT (fun z => φ (z.1, R z.2)) =
      lightFrontFourier kPlus (R kT) φ := by
  simp only [lightFrontFourier_eq_fourier_withLp]
  simpa [Function.comp_def, WithLp.addEquiv_apply, LinearIsometryEquiv.withLpProdCongr_apply,
    map_smul] using Real.fourier_comp_linearIsometry
      ((LinearIsometryEquiv.refl ℝ ℝ).withLpProdCongr 2 R)
      (φ ∘ WithLp.addEquiv 2 (ℝ × D'))
      (WithLp.toLp 2 (-(kPlus / (2 * Real.pi)), (2 * Real.pi)⁻¹ • kT))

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

/-- The light-front Fourier transform of any fixed profile is continuous jointly in both
momentum coordinates. A nonintegrable profile gives the constant zero transform. -/
@[fun_prop]
theorem continuous_lightFrontFourier (φ : ℝ × D → F) :
    Continuous fun p : ℝ × D => lightFrontFourier p.1 p.2 φ := by
  simp_rw [lightFrontFourier_eq_fourier_withLp]
  exact (Real.uniformContinuous_fourier _).continuous.comp
    ((WithLp.prod_continuous_toLp 2 ℝ D).comp (by fun_prop))

end EpsilonEridani
