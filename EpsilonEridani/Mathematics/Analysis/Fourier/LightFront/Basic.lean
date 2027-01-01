/-
Copyright (c) 2026 witeg4, wdconinc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, wdconinc
-/
module

public import Mathlib.Analysis.Fourier.Inversion
import EpsilonEridani.Mathematics.MeasureTheory.Group.MeasureExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Haar.InnerProductSpaceExtensions
import EpsilonEridani.Mathematics.Analysis.Fourier.FourierTransformExtensions
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Prod

/-!
# The light-front Fourier transform

For an integrable profile, the light-front Fourier transform factors into a longitudinal
transform and a transverse Fourier transform by Tau Ceti's
`Real.fourier_comp_addEquiv_symm_apply`. The transverse momentum integral evaluates the
longitudinal transform at zero transverse separation when the transverse Fourier slice is
integrable and the longitudinal transform is continuous at zero.
-/

public section

noncomputable section

namespace EpsilonEridani

open MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace

local notation "Transverse" => EuclideanSpace ℝ (Fin 2)

/-- Lebesgue measure on the light-front separations `(z⁻, z_T)` is invariant under `z ↦ -z`, as the
product of negation-invariant measures (`MeasureTheory.Measure.prod.instIsNegInvariantVolume`).
The instance is spelled out for this product because the term instance search builds for it
exceeds the synthesis size limit, so the general instance is not found automatically. -/
instance instIsNegInvariantVolumeProdTransverse :
    (volume : Measure (ℝ × Transverse)).IsNegInvariant :=
  Measure.prod.instIsNegInvariantVolume

/-- Lebesgue measure on the light-front separations `(z⁻, z_T)` is a Haar measure, as the product of
Haar measures (`MeasureTheory.Measure.prod.instIsAddHaarMeasure`). The instance is spelled out for
the same reason as `instIsNegInvariantVolumeProdTransverse`. -/
instance instIsAddHaarMeasureVolumeProdTransverse :
    (volume : Measure (ℝ × Transverse)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The light-front Fourier transform of a profile at parton plus momentum `kPlus` and
transverse momentum `kT`, with phase `exp(i (k⁺ z⁻ - k_T · z_T))` and Lebesgue measure
on the separations `(z⁻, z_T)`. -/
def lightFrontFourier (kPlus : ℝ) (kT : Transverse) (φ : ℝ × Transverse → ℂ) : ℂ :=
  ∫ z : ℝ × Transverse, Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) * φ z

theorem lightFrontFourier_def (kPlus : ℝ) (kT : Transverse) (φ : ℝ × Transverse → ℂ) :
    lightFrontFourier kPlus kT φ =
      ∫ z : ℝ × Transverse, Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) * φ z := (rfl)

open Filter Topology in
/-- Light-front Fourier transforms converge when the momenta converge, the profiles converge
almost everywhere, and the profiles are eventually measurable and integrably dominated. -/
theorem tendsto_lightFrontFourier {X : Type*} {l : Filter X} [l.IsCountablyGenerated]
    {kPlus : X → ℝ} {kT : X → Transverse} {k₀ : ℝ} {q₀ : Transverse}
    {Φ : X → ℝ × Transverse → ℂ} {Φ₀ : ℝ × Transverse → ℂ}
    {bound : ℝ × Transverse → ℝ}
    (hkPlus : Tendsto kPlus l (𝓝 k₀)) (hkT : Tendsto kT l (𝓝 q₀))
    (hΦ : ∀ᶠ y in l, AEStronglyMeasurable (Φ y))
    (hBound : ∀ᶠ y in l, ∀ᵐ z, ‖Φ y z‖ ≤ bound z) (hb : Integrable bound)
    (hLim : ∀ᵐ z, Tendsto (Φ · z) l (𝓝 (Φ₀ z))) :
    Tendsto (fun y => lightFrontFourier (kPlus y) (kT y) (Φ y)) l
      (𝓝 (lightFrontFourier k₀ q₀ Φ₀)) := by
  let phase (p z : ℝ × Transverse) : ℂ :=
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
theorem lightFrontFourier_const_mul (kPlus : ℝ) (kT : Transverse)
    (c : ℂ) (φ : ℝ × Transverse → ℂ) :
    lightFrontFourier kPlus kT (fun z => c * φ z) = c * lightFrontFourier kPlus kT φ := by
  simp only [lightFrontFourier_def, mul_left_comm _ c, integral_const_mul]

/-- The light-front Fourier transform distributes over finite sums of integrable profiles. -/
theorem lightFrontFourier_finsetSum {ι : Type*} (kPlus : ℝ) (kT : Transverse)
    (s : Finset ι) (φ : ι → ℝ × Transverse → ℂ) (h : ∀ i ∈ s, Integrable (φ i)) :
    lightFrontFourier kPlus kT (fun z => ∑ i ∈ s, φ i z) =
      ∑ i ∈ s, lightFrontFourier kPlus kT (φ i) := by
  let phase : ℝ × Transverse → ℂ := fun z =>
    Complex.exp (↑(kPlus * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I)
  have hc : Continuous phase := by fun_prop
  have hi (i : ι) (his : i ∈ s) : Integrable (fun z => phase z * φ i z) :=
    (h i his).bdd_mul (c := 1) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simp only [phase, Complex.norm_exp_ofReal_mul_I, le_refl])
  simp only [lightFrontFourier_def, ← integral_finsetSum s hi, Finset.mul_sum, phase]

/-- The light-front Fourier phase and separation measure are invariant under a simultaneous
transverse isometry of momentum and separation. -/
theorem lightFrontFourier_comp_linearIsometry (R : Transverse ≃ₗᵢ[ℝ] Transverse)
    (kPlus : ℝ) (kT : Transverse) (φ : ℝ × Transverse → ℂ) :
    lightFrontFourier kPlus (R kT) φ =
      lightFrontFourier kPlus kT (fun z => φ (z.1, R z.2)) := by
  rw [lightFrontFourier_def, lightFrontFourier_def, Measure.volume_eq_prod,
    ← R.integral_comp_prodMap_id (volume : Measure ℝ)]
  apply integral_congr_ae
  filter_upwards [] with z
  rcases z with ⟨a, b⟩
  simp [LinearIsometryEquiv.inner_map_map]

/-- Conjugating and reflecting a profile conjugates its light-front Fourier transform. -/
theorem lightFrontFourier_eq_conj_of_eq_conj_neg {φ ψ : ℝ × Transverse → ℂ}
    (h : ∀ z, ψ z = conj (φ (-z))) (kPlus : ℝ) (kT : Transverse) :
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
theorem lightFrontFourier_eq_fourier_withLp (kPlus : ℝ) (kT : Transverse)
    (φ : ℝ × Transverse → ℂ) :
    lightFrontFourier kPlus kT φ =
      𝓕 (φ ∘ WithLp.addEquiv 2 (ℝ × Transverse))
        (WithLp.toLp 2 (-(kPlus / (2 * Real.pi)), (2 * Real.pi)⁻¹ • kT)) := by
  rw [lightFrontFourier_def, Real.fourier_eq',
    ← (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ Transverse).symm.integral_comp']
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
theorem lightFrontFourier_eq_zero_of_not_integrable {φ : ℝ × Transverse → ℂ}
    (hφ : ¬ Integrable φ) (kPlus : ℝ) (kT : Transverse) :
    lightFrontFourier kPlus kT φ = 0 := by
  have h : ¬ Integrable (φ ∘ WithLp.addEquiv 2 (ℝ × Transverse)) := by
    intro hint
    apply hφ
    simpa only [Measure.volume_eq_prod, Function.comp_apply, WithLp.addEquiv_apply,
      WithLp.ofLp_toLp] using hint.comp_toLp_prod
  rw [lightFrontFourier_eq_fourier_withLp, Real.fourier_eq_zero_of_not_integrable h, Pi.zero_apply]

/-- The longitudinal transform of a light-front profile at frequency `ω`, leaving the
transverse separation `b` fixed. The phase is `exp(i ω s)` for longitudinal separation `s`. -/
def lightFrontLongitudinalFourier (ω : ℝ) (φ : ℝ × Transverse → ℂ) (b : Transverse) : ℂ :=
  𝓕 (fun s : ℝ => φ (s, b)) (-(ω / (2 * Real.pi)))

/-- The longitudinal transform as an integral with the positive light-front phase. -/
theorem lightFrontLongitudinalFourier_eq_integral
    (ω : ℝ) (φ : ℝ × Transverse → ℂ) (b : Transverse) :
    lightFrontLongitudinalFourier ω φ b =
      ∫ s : ℝ, Complex.exp (↑(ω * s) * Complex.I) * φ (s, b) := by
  simp only [lightFrontLongitudinalFourier, Real.fourier_neg_div_two_pi, smul_eq_mul]

/-- The light-front Fourier transform of any fixed profile is continuous jointly in both
momentum coordinates. A nonintegrable profile gives the constant zero transform. -/
@[fun_prop]
theorem continuous_lightFrontFourier (φ : ℝ × Transverse → ℂ) :
    Continuous fun p : ℝ × Transverse => lightFrontFourier p.1 p.2 φ := by
  by_cases hφ : Integrable φ
  · simp_rw [lightFrontFourier_eq_fourier_withLp]
    exact hφ.comp_withLp_addEquiv.continuous_fourier.comp
      ((WithLp.prod_continuous_toLp 2 ℝ Transverse).comp (by fun_prop))
  · simpa only [lightFrontFourier_eq_zero_of_not_integrable hφ] using continuous_const

/-- For an integrable profile, the light-front transform is the transverse Fourier transform
of the longitudinal transform, evaluated at transverse frequency `kT / (2π)`. -/
theorem lightFrontFourier_eq_fourier (kPlus : ℝ) (kT : Transverse)
    {φ : ℝ × Transverse → ℂ} (hφ : Integrable φ) :
    lightFrontFourier kPlus kT φ =
      𝓕 (lightFrontLongitudinalFourier kPlus φ) ((2 * Real.pi)⁻¹ • kT) := by
  rw [lightFrontFourier_eq_fourier_withLp]
  unfold lightFrontLongitudinalFourier
  simpa only [WithLp.addEquiv_symm_apply] using
    Real.fourier_comp_addEquiv_symm_apply hφ (-(kPlus / (2 * Real.pi))) ((2 * Real.pi)⁻¹ • kT)

/-- Integrating over transverse parton momentum evaluates the longitudinal transform at zero
transverse separation. The profile and transverse Fourier slice must be integrable, and the
longitudinal transform must be continuous at zero. The factor `(2π)²` converts the transverse
Fourier frequency to momentum. -/
theorem integral_lightFrontFourier (kPlus : ℝ) {φ : ℝ × Transverse → ℂ} (hφ : Integrable φ)
    (hFourier : Integrable (fun kT => lightFrontFourier kPlus kT φ))
    (hc : ContinuousAt (lightFrontLongitudinalFourier kPlus φ) (0 : Transverse)) :
    (∫ kT, lightFrontFourier kPlus kT φ) =
      ((2 * Real.pi : ℝ) ^ 2 : ℂ) * lightFrontLongitudinalFourier kPlus φ 0 := by
  have hLong : Integrable (lightFrontLongitudinalFourier kPlus φ) :=
    Real.integrable_fourier_fst hφ (-(kPlus / (2 * Real.pi)))
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  simp_rw [lightFrontFourier_eq_fourier kPlus _ hφ] at hFourier ⊢
  have hFreq : Integrable (𝓕 (lightFrontLongitudinalFourier kPlus φ)) :=
    (integrable_comp_smul_iff volume _ (inv_ne_zero h2π)).mp hFourier
  have h0 := hLong.fourierInv_fourier_eq hFreq hc
  rw [Real.fourierInv_apply_zero] at h0
  rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_nonneg (sq_nonneg _), Complex.real_smul, h0, Complex.ofReal_pow]

end EpsilonEridani
