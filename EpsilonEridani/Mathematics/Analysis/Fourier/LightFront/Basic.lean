/-
Copyright (c) 2026 witeg4, wdconinc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, wdconinc
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.InnerProductSpaceExtensions
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod

/-!
# The light-front Fourier transform

The light-front Fourier transform uses a positive longitudinal phase and a negative transverse
phase. The longitudinal transform integrates only the longitudinal coordinate. Transverse
integration and inversion are treated in `LightFront.Inversion`.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- Product volume on light-front separations is Haar measure. This instance provides the
product directly for concrete transverse spaces with large instance terms. -/
instance instIsAddHaarMeasureVolumeProdTransverse :
    (volume : Measure (ℝ × D)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Product volume on light-front separations is invariant under simultaneous negation. -/
instance instIsNegInvariantVolumeProdTransverse :
    (volume : Measure (ℝ × D)).IsNegInvariant := by
  constructor
  change Measure.map (Prod.map Neg.neg Neg.neg) volume = (volume : Measure (ℝ × D))
  rw [Measure.volume_eq_prod]
  exact ((LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving.prod
    (LinearIsometryEquiv.neg ℝ (E := D)).measurePreserving).map_eq

/-- The light-front Fourier transform of a profile at parton plus momentum `kPlus` and
transverse momentum `kT`, with phase `exp(i (k⁺ z⁻ - k_T · z_T))` and Lebesgue measure
on the separations `(z⁻, z_T)`. -/
def lightFrontFourier (kPlus : ℝ) (kT : D) (φ : ℝ × D → ℂ) : ℂ :=
  ∫ z : ℝ × D, Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) * φ z

theorem lightFrontFourier_def (kPlus : ℝ) (kT : D) (φ : ℝ × D → ℂ) :
    lightFrontFourier kPlus kT φ =
      ∫ z : ℝ × D, Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) * φ z :=
  (rfl)

open Filter Topology in
/-- Light-front Fourier transforms converge when the momenta converge, the profiles converge
almost everywhere, and the profiles are eventually measurable and integrably dominated. -/
theorem tendsto_lightFrontFourier {X : Type*} {l : Filter X} [l.IsCountablyGenerated]
    {kPlus : X → ℝ} {kT : X → D} {k₀ : ℝ} {q₀ : D}
    {Φ : X → ℝ × D → ℂ} {Φ₀ : ℝ × D → ℂ}
    {bound : ℝ × D → ℝ}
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
    (F := fun y z => phase (kPlus y, kT y) z * Φ y z)
    (f := fun z => phase (k₀, q₀) z * Φ₀ z) bound ?_ ?_ hb ?_
  · filter_upwards [hΦ] with y hy
    have hc : Continuous (phase (kPlus y, kT y)) := by
      dsimp [phase]
      fun_prop
    exact hc.aestronglyMeasurable.mul hy
  · filter_upwards [hBound] with y hy
    filter_upwards [hy] with z hz
    simpa only [phase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using hz
  · filter_upwards [hLim] with z hz
    have hc : Continuous (phase · z) := by
      dsimp [phase]
      fun_prop
    exact (hc.continuousAt.tendsto.comp (hkPlus.prodMk_nhds hkT)).mul hz

/-- Multiplying a profile by a constant multiplies its light-front Fourier transform. -/
theorem lightFrontFourier_const_mul (kPlus : ℝ) (kT : D)
    (c : ℂ) (φ : ℝ × D → ℂ) :
    lightFrontFourier kPlus kT (fun z => c * φ z) = c * lightFrontFourier kPlus kT φ := by
  simp only [lightFrontFourier_def, mul_left_comm _ c, integral_const_mul]

/-- The light-front Fourier transform distributes over finite sums of integrable profiles. -/
theorem lightFrontFourier_finsetSum {ι : Type*} (kPlus : ℝ) (kT : D)
    (s : Finset ι) (φ : ι → ℝ × D → ℂ) (h : ∀ i ∈ s, Integrable (φ i)) :
    lightFrontFourier kPlus kT (fun z => ∑ i ∈ s, φ i z) =
      ∑ i ∈ s, lightFrontFourier kPlus kT (φ i) := by
  let phase : ℝ × D → ℂ := fun z =>
    Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I)
  have hc : Continuous phase := by fun_prop
  have hi (i : ι) (his : i ∈ s) : Integrable (fun z => phase z * φ i z) :=
    (h i his).bdd_mul (c := 1) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simp only [phase, Complex.norm_exp_ofReal_mul_I, le_refl])
  simp only [lightFrontFourier_def, ← integral_finsetSum s hi, Finset.mul_sum, phase]

/-- The light-front Fourier phase and separation measure are invariant under a simultaneous
transverse isometry of momentum and separation. -/
theorem lightFrontFourier_comp_linearIsometry (R : D ≃ₗᵢ[ℝ] D)
    (kPlus : ℝ) (kT : D) (φ : ℝ × D → ℂ) :
    lightFrontFourier kPlus (R kT) φ =
      lightFrontFourier kPlus kT (fun z => φ (z.1, R z.2)) := by
  rw [lightFrontFourier_def, lightFrontFourier_def, Measure.volume_eq_prod,
    ← R.integral_comp_prodMap_id (volume : Measure ℝ)]
  apply integral_congr_ae
  filter_upwards [] with z
  rcases z with ⟨a, b⟩
  simp [LinearIsometryEquiv.inner_map_map]

/-- Conjugating and reflecting a profile conjugates its light-front Fourier transform. -/
theorem lightFrontFourier_eq_conj_of_eq_conj_neg {φ ψ : ℝ × D → ℂ}
    (h : ∀ z, ψ z = conj (φ (-z))) (kPlus : ℝ) (kT : D) :
    lightFrontFourier kPlus kT ψ = conj (lightFrontFourier kPlus kT φ) := by
  simp only [lightFrontFourier_def, h]
  refine integral_mul_conj_neg fun z => ?_
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, Prod.fst_neg,
    Prod.snd_neg, inner_neg_right]
  congr 1
  push_cast
  ring

/-- The light-front transform is the Euclidean product Fourier transform with longitudinal
frequency `-kPlus / (2π)` and transverse frequency `kT / (2π)`. -/
theorem lightFrontFourier_eq_fourier_withLp (kPlus : ℝ) (kT : D)
    (φ : ℝ × D → ℂ) :
    lightFrontFourier kPlus kT φ =
      𝓕 (φ ∘ WithLp.addEquiv 2 (ℝ × D))
        (WithLp.toLp 2 (-(kPlus / (2 * Real.pi)), (2 * Real.pi)⁻¹ • kT)) := by
  rw [lightFrontFourier_def, Real.fourier_eq',
    ← (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ D).symm.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, Function.comp_apply,
    WithLp.addEquiv_apply, WithLp.prod_inner_apply, smul_eq_mul,
    Real.inner_apply, real_inner_smul_right, real_inner_comm z.2 kT]
  congr 3
  norm_cast
  field_simp [Real.pi_ne_zero]
  norm_num
  ring

/-- The light-front transform vanishes for a nonintegrable profile. -/
theorem lightFrontFourier_eq_zero_of_not_integrable {φ : ℝ × D → ℂ}
    (hφ : ¬ Integrable φ) (kPlus : ℝ) (kT : D) :
    lightFrontFourier kPlus kT φ = 0 := by
  have h : ¬ Integrable (φ ∘ WithLp.addEquiv 2 (ℝ × D)) := by
    intro hint
    apply hφ
    simpa only [Measure.volume_eq_prod, Function.comp_apply, WithLp.addEquiv_apply,
      WithLp.ofLp_toLp] using hint.comp_toLp_prod
  rw [lightFrontFourier_eq_fourier_withLp, Real.fourier_eq_zero_of_not_integrable h, Pi.zero_apply]

/-- The longitudinal transform of a light-front profile at frequency `ω`, leaving the
transverse separation `b` fixed. The phase is `exp(i ω s)` for longitudinal separation `s`. -/
def lightFrontLongitudinalFourier {B : Type*} (ω : ℝ) (φ : ℝ × B → ℂ) (b : B) : ℂ :=
  𝓕 (fun s : ℝ => φ (s, b)) (-(ω / (2 * Real.pi)))

/-- The longitudinal transform as the real-line Fourier transform of the longitudinal slice. -/
theorem lightFrontLongitudinalFourier_def {B : Type*} (ω : ℝ) (φ : ℝ × B → ℂ) (b : B) :
    lightFrontLongitudinalFourier ω φ b =
      𝓕 (fun s : ℝ => φ (s, b)) (-(ω / (2 * Real.pi))) := (rfl)

/-- The longitudinal transform as an integral with the positive light-front phase. -/
theorem lightFrontLongitudinalFourier_eq_integral
    {B : Type*} (ω : ℝ) (φ : ℝ × B → ℂ) (b : B) :
    lightFrontLongitudinalFourier ω φ b =
      ∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) * φ (s, b) := by
  simp only [lightFrontLongitudinalFourier_def, Real.fourier_neg_div_two_pi, smul_eq_mul]

/-- Pulling a profile back in the transverse coordinate commutes with its longitudinal
Fourier transform. -/
theorem lightFrontLongitudinalFourier_comp {B B' : Type*} (ω : ℝ) (φ : ℝ × B → ℂ)
    (f : B' → B) :
    lightFrontLongitudinalFourier ω (fun z => φ (z.1, f z.2)) =
      lightFrontLongitudinalFourier ω φ ∘ f := (rfl)

/-- The light-front Fourier transform of any fixed profile is continuous jointly in both
momentum coordinates. A nonintegrable profile gives the constant zero transform. -/
@[fun_prop]
theorem continuous_lightFrontFourier (φ : ℝ × D → ℂ) :
    Continuous fun p : ℝ × D => lightFrontFourier p.1 p.2 φ := by
  by_cases hφ : Integrable φ
  · simp_rw [lightFrontFourier_eq_fourier_withLp]
    exact hφ.comp_withLp_addEquiv.continuous_fourier.comp
      ((WithLp.prod_continuous_toLp 2 ℝ D).comp (by fun_prop))
  · simpa only [lightFrontFourier_eq_zero_of_not_integrable hφ] using continuous_const

end EpsilonEridani
