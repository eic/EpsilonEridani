/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import EpsilonEridani.Mathematics.MeasureTheory.Measure.Prod.BasicExtensions
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Lebesgue.BasicExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Prod.WithDensity
import EpsilonEridani.Mathematics.Probability.Kernel.ProductDensity
import EpsilonEridani.Mathematics.Probability.ImportanceSampling
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.ConditionalProbability

/-!
# Conditional parton density in diffractive scattering

For a fixed parton amplitude and target selection, `snd_restrict_diffractiveSpectrum`
identifies the target-survival marginal of the σ-finite, absolutely continuous physical-region
spectrum. Its extended density is obtained by integrating the joint diffractive density in β
and may be infinite even for a σ-finite joint spectrum. `targetSurvivalDensity` is the
corresponding real integral.

`conditionalBetaDensity` divides the joint density by this real marginal density.
It uses `ImportanceSampling.optimalProposal` to normalize the nonnegative slice.
`ae_isProbabilityMeasure_conditionalBetaKernel_iff` characterizes when the resulting
`conditionalBetaKernel` is a probability law for marginal-almost every (ξ, t): β-slice
mass must be finite for Lebesgue-almost every (ξ, t). In that case the marginal is σ-finite
and `compProd_conditionalBetaKernel_eq_map_swap` reconstructs the joint spectrum with the
conditioning coordinates first.

Reduction to a σ-finite inclusive spectrum and positivity permit divergent β-slices. Take
the joint density `1 / β` on `0 < β ≤ 1`, `1/2 ≤ ξ ≤ 1`, `-1 ≤ t ≤ 0`, and zero elsewhere.
At `x = ξ β > 0` the change of variables gives density `1 / x` integrated over the part of
the conditioning rectangle with `ξ ≥ x`. The resulting inclusive density is bounded by
`1 / (2 * x)` and has finite mass on each `1 / k ≤ x ≤ 1` for positive integers `k`.
Each β-slice on the rectangle has infinite mass, so the real Bochner integral and the
quotient kernel vanish there while the extended marginal gives the rectangle infinite mass.

For an absolutely continuous physical-region spectrum with σ-finite marginal, the quotient
is the Lebesgue density of Tau Ceti's `Measure.sigmaFiniteCondKernel` of the swapped spectrum,
almost everywhere for the target-survival marginal. `Prod.swap` puts (ξ, t) first. The real
quotient of the bundled physical-scheme `ofFinalStates` density is almost everywhere
nonnegative and integrates to one for marginal-almost every conditioning pair. In the finite,
absolutely continuous case the β-slices are integrable Lebesgue-almost everywhere, and the same
density formula holds for Mathlib's `Measure.condKernel` of the swapped spectrum.
Global probability normalization requires an absolutely continuous restricted spectrum of
finite nonzero mass. The joint and marginal densities then share a normalization factor,
which cancels in the conditional quotient.

These are squared-matrix-element densities at a fixed flavour and scale in the physical scheme.
Their conditional-probability interpretation uses positivity in that scheme. Tau Ceti's
`Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod` gives the finite
case of the product-density formula. The kernel comparisons use Tau Ceti's
`Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd` and
`Measure.sigmaFiniteCondKernel_ae_eq_condKernel`, based on Mathlib's finite uniqueness theorem
`ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`.

## References

* A. Berera and D. E. Soper, *Behavior of diffractive parton distribution functions*,
  Phys. Rev. D **53** (1996) 6162.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.Diffractive

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  {P : Lorentz.Vector} {maxSqMass : ℝ} {μ : Measure Ω} {p : Ω → Lorentz.Vector}
  (n : Lorentz.Vector) (a : Ω → E) (T : TargetSelection P maxSqMass μ p)

/-- The real-valued target-survival density at `q = (ξ, t)`, obtained by integrating the
joint diffractive density in β. On integrable slices it agrees with the extended slice integral.
It represents the full marginal when the restricted spectrum is σ-finite and absolutely
continuous and almost every slice is integrable. The Bochner integral is zero on
nonintegrable slices. -/
def targetSurvivalDensity (q : ℝ × ℝ) : ℝ :=
  ∫ β : ℝ, diffractiveDensity n a T (β, q)

theorem targetSurvivalDensity_apply (q : ℝ × ℝ) :
    targetSurvivalDensity n a T q = ∫ β : ℝ, diffractiveDensity n a T (β, q) := by rfl

/-- The target-survival density is non-negative. -/
theorem targetSurvivalDensity_nonneg (q : ℝ × ℝ) : 0 ≤ targetSurvivalDensity n a T q :=
  integral_nonneg fun _ => diffractiveDensity_nonneg n a T _

/-- Integrating out the parton fraction gives a measurable function of the conditioning pair. -/
@[fun_prop]
theorem measurable_targetSurvivalDensity : Measurable (targetSurvivalDensity n a T) :=
  (measurable_diffractiveDensity n a T).stronglyMeasurable.integral_prod_left'.measurable

/-- The quotient of the diffractive and target-survival densities in the physical scheme.
For an absolutely continuous restricted spectrum with σ-finite marginal, it gives the
conditional β density marginal-almost everywhere. The quotient is zero when the
target-survival density vanishes. -/
def conditionalBetaDensity (q : ℝ × ℝ) (β : ℝ) : ℝ :=
  (ImportanceSampling.optimalProposal (fun b => diffractiveDensity n a T (b, q)) volume β).toReal

theorem conditionalBetaDensity_apply (q : ℝ × ℝ) (β : ℝ) :
    conditionalBetaDensity n a T q β =
      diffractiveDensity n a T (β, q) / targetSurvivalDensity n a T q := by
  rw [conditionalBetaDensity, ImportanceSampling.toReal_optimalProposal,
    targetSurvivalDensity_apply]
  simp only [abs_of_nonneg (diffractiveDensity_nonneg n a T _)]

/-- The density of the conditional parton fraction is non-negative. -/
theorem conditionalBetaDensity_nonneg (q : ℝ × ℝ) (β : ℝ) :
    0 ≤ conditionalBetaDensity n a T q β :=
  ENNReal.toReal_nonneg

/-- A zero target-survival density gives a zero conditional density. -/
@[simp]
theorem conditionalBetaDensity_of_targetSurvivalDensity_eq_zero {q : ℝ × ℝ}
    (hq : targetSurvivalDensity n a T q = 0) (β : ℝ) :
    conditionalBetaDensity n a T q β = 0 := by
  rw [conditionalBetaDensity_apply, hq, div_zero]

/-- The conditional density vanishes outside the physical diffractive region. -/
@[simp]
theorem conditionalBetaDensity_of_notMem {q : ℝ × ℝ} {β : ℝ}
    (h : (β, q) ∉ diffractiveRegion) : conditionalBetaDensity n a T q β = 0 := by
  rw [conditionalBetaDensity_apply, diffractiveDensity_of_notMem n a T h, zero_div]

/-- The conditional density is jointly measurable in the conditioning pair and parton fraction. -/
@[fun_prop]
theorem measurable_uncurry_conditionalBetaDensity :
    Measurable (Function.uncurry (conditionalBetaDensity n a T)) := by
  simp only [Function.uncurry_def, conditionalBetaDensity_apply]
  fun_prop

/-- The conditional density is measurable in the parton fraction for fixed `(ξ, t)`. -/
@[fun_prop]
theorem measurable_conditionalBetaDensity (q : ℝ × ℝ) :
    Measurable (conditionalBetaDensity n a T q) :=
  (measurable_uncurry_conditionalBetaDensity n a T).comp measurable_prodMk_left

/-- A Lebesgue-almost-everywhere version of the joint density gives the same quotient
β-almost everywhere for almost every conditioning pair. -/
theorem conditionalBetaDensity_ae_ae_eq_div_integral {g : ℝ × ℝ × ℝ → ℝ}
    (hg : diffractiveDensity n a T =ᵐ[volume] g) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), conditionalBetaDensity n a T q =ᵐ[volume]
      fun β : ℝ => g (β, q) / ∫ b : ℝ, g (b, q) := by
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hg
  filter_upwards [Measure.ae_ae_snd_of_ae_prod volume volume hg] with q hq
  filter_upwards [hq] with β hβ
  rw [conditionalBetaDensity_apply, targetSurvivalDensity_apply, integral_congr_ae hq, hβ]

local notation "W" => fun r : (ℝ × ℝ) × ℝ => Real.toNNReal (diffractiveDensity n a T r.swap)
local notation "D" => fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diffractiveDensity n a T r.swap)
local notation "Z" => fun q : ℝ × ℝ =>
  ∫⁻ β : ℝ, ENNReal.ofReal (diffractiveDensity n a T (β, q))

private theorem measurable_swapped_weight : Measurable W :=
  ((measurable_diffractiveDensity n a T).comp measurable_swap).real_toNNReal

private theorem lintegral_swapped_weight_eq (q : ℝ × ℝ) :
    (∫⁻ β : ℝ, (W (q, β) : ℝ≥0∞)) = Z q := by
  simp only [Prod.swap_prod_mk, ENNReal.ofNNReal_toNNReal]

/-- The extended β-slice mass vanishes outside the physical region for `(ξ, t)`. -/
@[simp]
theorem lintegral_ofReal_diffractiveDensity_slice_eq_zero_of_notMem {q : ℝ × ℝ}
    (hq : q ∉ Ioc 0 1 ×ˢ Iic 0) : Z q = 0 := by
  have hβ (β : ℝ) : (β, q) ∉ diffractiveRegion := by
    intro hr
    exact hq (by simpa using (mem_diffractiveRegion_iff.mp hr).2)
  simp [diffractiveDensity_of_notMem n a T (hβ _)]

/-- The real target-survival density is the `toReal` value of the extended β-slice mass, with
infinite mass sent to zero. -/
theorem targetSurvivalDensity_eq_toReal (q : ℝ × ℝ) :
    targetSurvivalDensity n a T q = (Z q).toReal :=
  integral_eq_lintegral_of_nonneg_ae (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))
    (measurable_diffractiveDensity_slice n a T q).aestronglyMeasurable

/-- The target-survival density vanishes outside the physical region for `(ξ, t)`. -/
@[simp]
theorem targetSurvivalDensity_of_notMem {q : ℝ × ℝ} (hq : q ∉ Ioc 0 1 ×ˢ Iic 0) :
    targetSurvivalDensity n a T q = 0 := by
  rw [targetSurvivalDensity_eq_toReal,
    lintegral_ofReal_diffractiveDensity_slice_eq_zero_of_notMem n a T hq, ENNReal.toReal_zero]

/-- The extended β-slice mass is finite exactly when the diffractive density is integrable
on that slice. -/
theorem lintegral_ofReal_diffractiveDensity_slice_ne_top_iff_integrable (q : ℝ × ℝ) :
    Z q ≠ ∞ ↔ Integrable (fun β => diffractiveDensity n a T (β, q)) :=
  lintegral_ofReal_ne_top_iff_integrable
    (measurable_diffractiveDensity_slice n a T q).aestronglyMeasurable
    (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))

/-- On an integrable β-slice, multiplying the real conditional density by the
target-survival density recovers the joint density β-almost everywhere. -/
theorem ae_targetSurvivalDensity_mul_conditionalBetaDensity_eq (q : ℝ × ℝ)
    (hSlice : Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (fun β => targetSurvivalDensity n a T q * conditionalBetaDensity n a T q β) =ᵐ[volume]
      (fun β => diffractiveDensity n a T (β, q)) := by
  have hm := (lintegral_ofReal_diffractiveDensity_slice_ne_top_iff_integrable n a T q).2 hSlice
  filter_upwards [ae_mul_div_lintegral_of_ne_top
    (measurable_diffractiveDensity_slice n a T q).ennreal_ofReal.aemeasurable hm] with β hβ
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal
    (diffractiveDensity_nonneg n a T (β, q)), ← targetSurvivalDensity_eq_toReal n a T q,
    conditionalBetaDensity_apply] using congrArg ENNReal.toReal hβ

/-- The kernel with the conditional β density. It is the zero measure on slices with
zero or infinite mass. -/
def conditionalBetaKernel : Kernel (ℝ × ℝ) ℝ :=
  normalizedSliceKernel W volume (measurable_swapped_weight n a T)

/-- The conditional kernel vanishes exactly when the real target-survival density is zero,
which occurs on slices of zero or infinite mass. -/
@[simp]
theorem conditionalBetaKernel_apply_eq_zero_iff (q : ℝ × ℝ) :
    conditionalBetaKernel n a T q = 0 ↔ targetSurvivalDensity n a T q = 0 := by
  rw [conditionalBetaKernel, normalizedSliceKernel_apply, Measure.weighted_eq_zero_iff,
    lintegral_swapped_weight_eq, targetSurvivalDensity_eq_toReal, ENNReal.toReal_eq_zero_iff]

/-- The conditional kernel has the real quotient density against Lebesgue measure. -/
theorem conditionalBetaKernel_apply (q : ℝ × ℝ) :
    conditionalBetaKernel n a T q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  simpa only [conditionalBetaKernel, Function.comp_apply, Prod.swap_prod_mk,
    conditionalBetaDensity_apply, targetSurvivalDensity_apply] using
    normalizedSliceKernel_apply_toNNReal (ν := volume)
      ((measurable_diffractiveDensity n a T).comp measurable_swap)
      q (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))

/-- The kernel measure at each pair is concentrated on the corresponding physical slice. -/
theorem ae_mem_diffractiveRegion_conditionalBetaKernel (q : ℝ × ℝ) :
    ∀ᵐ β ∂conditionalBetaKernel n a T q, (β, q) ∈ diffractiveRegion := by
  rw [conditionalBetaKernel_apply,
    ae_withDensity_iff (measurable_conditionalBetaDensity n a T q).ennreal_ofReal]
  exact .of_forall fun β h => by
    by_contra hβ
    exact h (by rw [conditionalBetaDensity_of_notMem n a T hβ, ENNReal.ofReal_zero])

/-- A slice of the kernel is a probability law exactly when its real marginal density
is positive. -/
@[simp]
theorem isProbabilityMeasure_conditionalBetaKernel_iff (q : ℝ × ℝ) :
    IsProbabilityMeasure (conditionalBetaKernel n a T q) ↔ 0 < targetSurvivalDensity n a T q := by
  rw [conditionalBetaKernel, normalizedSliceKernel_apply, Measure.isProbabilityMeasure_weighted_iff,
    lintegral_swapped_weight_eq, targetSurvivalDensity_eq_toReal, ENNReal.toReal_pos_iff,
    lt_top_iff_ne_top]

/-- The real conditional density integrates to one exactly at positive target-survival density. -/
@[simp]
theorem integral_conditionalBetaDensity_eq_one_iff (q : ℝ × ℝ) :
    (∫ β, conditionalBetaDensity n a T q β) = 1 ↔ 0 < targetSurvivalDensity n a T q := by
  rw [← isProbabilityMeasure_withDensity_ofReal_iff
    (.of_forall (conditionalBetaDensity_nonneg n a T q))
    (measurable_conditionalBetaDensity n a T q).aemeasurable, ← conditionalBetaKernel_apply]
  exact isProbabilityMeasure_conditionalBetaKernel_iff n a T q

/-- The conditional β kernel has uniformly bounded slice mass. -/
instance : IsFiniteKernel (conditionalBetaKernel n a T) := by
  unfold conditionalBetaKernel
  infer_instance

/-- The conditional density is integrable on every β-slice. -/
theorem integrable_conditionalBetaDensity (q : ℝ × ℝ) :
    Integrable (conditionalBetaDensity n a T q) := by
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (conditionalBetaKernel_apply n a T q) (measurable_conditionalBetaDensity n a T q).aemeasurable
    (.of_forall (conditionalBetaDensity_nonneg n a T q))

section Spectrum

local notation "ρ" => Measure.restrict (diffractiveSpectrum n a T) diffractiveRegion

private theorem map_swap_restrict_diffractiveSpectrum [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (ρ).map Prod.swap = ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)).withDensity D := by
  rw [← withDensity_diffractiveDensity n a T hac, Measure.volume_eq_prod ℝ (ℝ × ℝ),
    Measure.map_swap_withDensity_prod]

/-- The (ξ, t) marginal of the σ-finite, absolutely continuous physical-region spectrum has
density given by the extended nonnegative integral in β, including on slices of infinite mass. -/
theorem snd_restrict_diffractiveSpectrum [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (ρ).snd = volume.withDensity fun q =>
      ∫⁻ β : ℝ, ENNReal.ofReal (diffractiveDensity n a T (β, q)) := by
  rw [← withDensity_diffractiveDensity n a T hac, Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  exact Measure.snd_withDensity_prod
    (measurable_diffractiveDensity n a T).ennreal_ofReal.aemeasurable

/-- For a σ-finite, absolutely continuous physical-region spectrum with almost every β-slice
integrable, the real target-survival density represents the marginal. -/
theorem snd_restrict_diffractiveSpectrum_of_ae_integrable [SigmaFinite ρ]
    (hac : ρ ≪ volume) (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (ρ).snd = volume.withDensity fun q => ENNReal.ofReal (targetSurvivalDensity n a T q) := by
  rw [← withDensity_diffractiveDensity n a T hac, Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  simp_rw [targetSurvivalDensity_apply]
  exact Measure.snd_withDensity_prod_ofReal (measurable_diffractiveDensity n a T).aemeasurable
    (.of_forall (diffractiveDensity_nonneg n a T)) hSlice

/-- A σ-finite target-survival marginal gives Lebesgue-almost-everywhere integrable β-slices
of the density, including when the restricted spectrum has a singular part. -/
theorem ae_integrable_diffractiveDensity_slice [SigmaFinite (ρ).snd] :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  have hle :
      (volume.withDensity fun r => ENNReal.ofReal (diffractiveDensity n a T r)) ≤ ρ := by
    simp only [diffractiveDensity_def]
    exact (diffractiveSpectrum n a T).withDensity_ofReal_realDensityOn_le volume diffractiveRegion
  have : SigmaFinite ((volume : Measure (ℝ × ℝ)).withDensity Z) :=
    Measure.sigmaFinite_of_le (ρ).snd (by
      have hsnd := Measure.snd_mono hle
      rwa [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.snd_withDensity_prod
        (measurable_diffractiveDensity n a T).ennreal_ofReal.aemeasurable] at hsnd)
  exact (ae_ne_top_of_sigmaFinite_withDensity
    (measurable_diffractiveDensity n a T).ennreal_ofReal.lintegral_prod_left'.aemeasurable).mono
    fun q => (lintegral_ofReal_diffractiveDensity_slice_ne_top_iff_integrable n a T q).1

/-- The target-survival marginal of a σ-finite, absolutely continuous restricted spectrum is
σ-finite exactly when the β-slices are integrable Lebesgue-almost everywhere. -/
theorem sigmaFinite_snd_restrict_diffractiveSpectrum_iff [SigmaFinite ρ] (hac : ρ ≪ volume) :
    SigmaFinite (ρ).snd ↔ ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  refine ⟨fun h => ae_integrable_diffractiveDensity_slice n a T, fun hSlice => ?_⟩
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  exact SigmaFinite.withDensity_of_ne_top
    (hSlice.mono fun q =>
      (lintegral_ofReal_diffractiveDensity_slice_ne_top_iff_integrable n a T q).2)

/-- Composition of the target-survival marginal with the quotient kernel reconstructs the
σ-finite, absolutely continuous restricted spectrum, with (ξ, t) first. The slice integrability
hypothesis ensures that the marginal is σ-finite. -/
theorem compProd_conditionalBetaKernel_eq_map_swap [SigmaFinite ρ] (hac : ρ ≪ volume)
    (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (ρ).snd ⊗ₘ conditionalBetaKernel n a T = (ρ).map Prod.swap := by
  have hfin : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), (∫⁻ β : ℝ, (W (q, β) : ℝ≥0∞)) ≠ ∞ := by
    simpa only [lintegral_swapped_weight_eq] using
      hSlice.mono fun q =>
        (lintegral_ofReal_diffractiveDensity_slice_ne_top_iff_integrable n a T q).2
  have : SigmaFinite ((volume : Measure (ℝ × ℝ)).withDensity
      (fun q => ∫⁻ β : ℝ, (W (q, β) : ℝ≥0∞))) :=
    SigmaFinite.withDensity_of_ne_top hfin
  rw [snd_restrict_diffractiveSpectrum n a T hac, map_swap_restrict_diffractiveSpectrum n a T hac]
  have hrec :=
    compProd_normalizedSliceKernel_eq_withDensity_prod (measurable_swapped_weight n a T) hfin
  simp only [lintegral_swapped_weight_eq] at hrec
  simpa only [conditionalBetaKernel, ENNReal.ofNNReal_toNNReal] using hrec

/-- For a σ-finite, absolutely continuous restricted spectrum with Lebesgue-almost-everywhere
integrable β-slices, the quotient kernel disintegrates the swapped spectrum. -/
theorem isCondKernel_conditionalBetaKernel [SigmaFinite ρ] (hac : ρ ≪ volume)
    (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    ((ρ).map Prod.swap).IsCondKernel (conditionalBetaKernel n a T) :=
  ⟨by rw [Measure.fst_map_swap, compProd_conditionalBetaKernel_eq_map_swap n a T hac hSlice]⟩

/-- For a σ-finite, absolutely continuous restricted spectrum, the quotient kernel is a
probability law marginal-almost everywhere exactly when the β-slices are integrable
Lebesgue-almost everywhere. -/
theorem ae_isProbabilityMeasure_conditionalBetaKernel_iff [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (∀ᵐ q ∂(ρ).snd, IsProbabilityMeasure (conditionalBetaKernel n a T q)) ↔
      ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  unfold conditionalBetaKernel
  simpa only [lintegral_swapped_weight_eq] using
    (ae_isProbabilityMeasure_normalizedSliceKernel_iff (m := volume)
      (ν := volume) (measurable_swapped_weight n a T)).trans
      (Filter.eventually_congr (.of_forall
        (lintegral_ofReal_diffractiveDensity_slice_ne_top_iff_integrable n a T)))

/-- For an absolutely continuous restricted spectrum with σ-finite target-survival marginal,
the disintegration has the conditional β density marginal-almost everywhere. The swap puts
the conditioning coordinates first. -/
theorem sigmaFiniteCondKernel_ae_eq_withDensity_conditionalBetaDensity
    [SigmaFinite (ρ).snd] (hac : ρ ≪ volume) :
    ∀ᵐ q ∂(ρ).snd, ((ρ).map Prod.swap).sigmaFiniteCondKernel q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  have : SigmaFinite ρ :=
    SigmaFinite.of_map ρ measurable_snd.aemeasurable
      (by simpa only [Measure.snd] using (inferInstance : SigmaFinite (ρ).snd))
  have heq : conditionalBetaKernel n a T =ᵐ[((ρ).map Prod.swap).fst]
      ((ρ).map Prod.swap).sigmaFiniteCondKernel := by
    have : SigmaFinite (((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)).withDensity
        (fun p => (W p : ℝ≥0∞))).fst := by
      simp only [ENNReal.ofNNReal_toNNReal, ← map_swap_restrict_diffractiveSpectrum n a T hac,
        Measure.fst_map_swap]
      infer_instance
    simpa only [conditionalBetaKernel, ENNReal.ofNNReal_toNNReal,
      ← map_swap_restrict_diffractiveSpectrum n a T hac] using
      (normalizedSliceKernel_ae_eq_sigmaFiniteCondKernel (m := volume) (ν := volume)
        (measurable_swapped_weight n a T))
  rw [Measure.fst_map_swap] at heq
  filter_upwards [heq] with q hq using hq.symm.trans (conditionalBetaKernel_apply n a T q)

namespace DiffractivePartonDistributions

variable {Flavor : Type} [Fintype Flavor] [DecidableEq Flavor]
  {n T} {A : Flavor → ℝ → Ω → E} (V : DiffractiveDensityVersion n T A) (f : Flavor) (μ2 : ℝ)

local notation "ρᶠ" =>
  Measure.restrict (diffractiveSpectrum n (A f μ2) T) diffractiveRegion

/-- The canonical conditional β density agrees almost everywhere with the real quotient of
the chosen physical-scheme distribution for almost every conditioning pair under the marginal,
provided the marginal is absolutely continuous with respect to Lebesgue measure. -/
theorem conditionalBetaDensity_ae_ae_eq_div_integral_ofFinalStates_physical
    (hmarginal : (ρᶠ).snd ≪ volume) :
    let distributions := ofFinalStates V (.physical Flavor) V.slice_mem_domain_physical
    ∀ᵐ q ∂(ρᶠ).snd, conditionalBetaDensity n (A f μ2) T q =ᵐ[volume]
      fun β => distributions.val f β μ2 q.1 q.2 / ∫ b, distributions.val f b μ2 q.1 q.2 := by
  dsimp only
  simp only [val_ofFinalStates_physical]
  exact hmarginal.ae_le
    (conditionalBetaDensity_ae_ae_eq_div_integral n (A f μ2) T (V.ae_eq f μ2).symm)

private theorem snd_restrict_diffractiveSpectrum_absolutelyContinuous
    (hac : ρ ≪ volume) : (ρ).snd ≪ volume :=
  Measure.AbsolutelyContinuous.snd_of_prod
    (by simpa only [Measure.volume_eq_prod ℝ (ℝ × ℝ)] using hac)

/-- In the physical scheme, the real quotient of the chosen `ofFinalStates` slice by its
β-integral is almost everywhere nonnegative and integrates to one, for almost every
conditioning pair under the σ-finite marginal of the absolutely continuous restricted
spectrum. -/
theorem ae_nonneg_and_integral_div_integral_eq_one_ofFinalStates_physical
    [SigmaFinite (ρᶠ).snd] (hac : ρᶠ ≪ volume) :
    let distributions := ofFinalStates V (.physical Flavor) V.slice_mem_domain_physical
    ∀ᵐ q ∂(ρᶠ).snd,
      let quotient := fun β => distributions.val f β μ2 q.1 q.2 /
        ∫ b, distributions.val f b μ2 q.1 q.2
      (0 ≤ᵐ[volume] quotient) ∧ (∫ β, quotient β) = 1 := by
  have : SigmaFinite ρᶠ :=
    SigmaFinite.of_map ρᶠ measurable_snd.aemeasurable
      (by simpa only [Measure.snd] using (inferInstance : SigmaFinite (ρᶠ).snd))
  have hprob := (ae_isProbabilityMeasure_conditionalBetaKernel_iff n (A f μ2) T hac).2
    (ae_integrable_diffractiveDensity_slice n (A f μ2) T)
  dsimp only
  filter_upwards [conditionalBetaDensity_ae_ae_eq_div_integral_ofFinalStates_physical V f μ2
      (snd_restrict_diffractiveSpectrum_absolutelyContinuous (A f μ2) hac),
    hprob] with q heq hq
  refine ⟨heq.mono fun β hβ => hβ ▸ conditionalBetaDensity_nonneg n (A f μ2) T q β, ?_⟩
  rw [← integral_congr_ae heq]
  exact (integral_conditionalBetaDensity_eq_one_iff n (A f μ2) T q).2
    ((isProbabilityMeasure_conditionalBetaKernel_iff n (A f μ2) T q).1 hq)

/-- In the physical scheme, the conditional β law has density given by the chosen
`ofFinalStates` slice divided by its β-integral, almost everywhere for the σ-finite
target-survival marginal of the absolutely continuous restricted spectrum. -/
theorem sigmaFiniteCondKernel_ae_eq_withDensity_div_integral_ofFinalStates_physical
    [SigmaFinite (ρᶠ).snd] (hac : ρᶠ ≪ volume) :
    let distributions := ofFinalStates V (.physical Flavor) V.slice_mem_domain_physical
    ∀ᵐ q ∂(ρᶠ).snd, ((ρᶠ).map Prod.swap).sigmaFiniteCondKernel q =
      volume.withDensity fun β => ENNReal.ofReal
        (distributions.val f β μ2 q.1 q.2 / ∫ b, distributions.val f b μ2 q.1 q.2) := by
  dsimp only
  filter_upwards [sigmaFiniteCondKernel_ae_eq_withDensity_conditionalBetaDensity n (A f μ2) T hac,
    conditionalBetaDensity_ae_ae_eq_div_integral_ofFinalStates_physical V f μ2
      (snd_restrict_diffractiveSpectrum_absolutelyContinuous (A f μ2) hac)]
    with q hq heq
  exact hq.trans (withDensity_congr_ae (heq.fun_comp ENNReal.ofReal))

end DiffractivePartonDistributions

/-- In the finite, absolutely continuous case, Mathlib's conditional law of β has the
conditional β density almost everywhere for the target-survival marginal. -/
theorem condKernel_ae_eq_withDensity_conditionalBetaDensity [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) :
    ∀ᵐ q ∂(ρ).snd, ((ρ).map Prod.swap).condKernel q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  have heq := Measure.sigmaFiniteCondKernel_ae_eq_condKernel ((ρ).map Prod.swap)
  have hae : ae (ρ).snd ≤ ae ((ρ).map Prod.swap).fst := by rw [Measure.fst_map_swap]
  have hd := sigmaFiniteCondKernel_ae_eq_withDensity_conditionalBetaDensity n a T hac
  filter_upwards [heq.filter_mono hae, hd] with q hq hqd using hq.symm.trans hqd

section Normalization

local notation "ρcond" => ProbabilityTheory.cond (diffractiveSpectrum n a T) diffractiveRegion

/-- The same conditional β kernel disintegrates the joint law conditioned on the
physical diffractive region whenever the restricted spectrum is finite and absolutely
continuous. -/
theorem isCondKernel_conditionalBetaKernel_cond_diffractiveRegion [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) : ((ρcond).map Prod.swap).IsCondKernel (conditionalBetaKernel n a T) := by
  have hkernel := isCondKernel_conditionalBetaKernel n a T hac
    (ae_integrable_diffractiveDensity_slice n a T)
  rw [ProbabilityTheory.cond, Measure.map_smul _ measurable_swap.aemeasurable]
  refine ⟨?_⟩
  rw [Measure.fst_smul, Measure.compProd_smul_left, hkernel.disintegrate]

/-- The physical-region joint density divided by the mass of the selected spectrum restricted
to `diffractiveRegion`. It is a joint probability density when the restricted spectrum is
absolutely continuous and has finite, nonzero mass. -/
def diffractiveDensityDivRestrictedMass (r : ℝ × ℝ × ℝ) : ℝ :=
  diffractiveDensity n a T r / (ρ univ).toReal

/-- The target-survival density divided by the mass of the selected spectrum restricted
to `diffractiveRegion`. It is a marginal probability density when the restricted spectrum is
absolutely continuous and has finite, nonzero mass. -/
def targetSurvivalDensityDivRestrictedMass (q : ℝ × ℝ) : ℝ :=
  targetSurvivalDensity n a T q / (ρ univ).toReal

theorem diffractiveDensityDivRestrictedMass_apply (r : ℝ × ℝ × ℝ) :
    diffractiveDensityDivRestrictedMass n a T r =
      diffractiveDensity n a T r / (ρ univ).toReal := (rfl)

theorem targetSurvivalDensityDivRestrictedMass_apply (q : ℝ × ℝ) :
    targetSurvivalDensityDivRestrictedMass n a T q =
      targetSurvivalDensity n a T q / (ρ univ).toReal := by rfl

/-- The normalized joint density vanishes outside the physical diffractive region. -/
@[simp]
theorem diffractiveDensityDivRestrictedMass_of_notMem {r : ℝ × ℝ × ℝ} (hr : r ∉ diffractiveRegion) :
    diffractiveDensityDivRestrictedMass n a T r = 0 := by
  rw [diffractiveDensityDivRestrictedMass_apply, diffractiveDensity_of_notMem n a T hr, zero_div]

/-- The normalized marginal density vanishes outside the physical region for `(ξ, t)`. -/
@[simp]
theorem targetSurvivalDensityDivRestrictedMass_of_notMem {q : ℝ × ℝ}
    (hq : q ∉ Ioc 0 1 ×ˢ Iic 0) : targetSurvivalDensityDivRestrictedMass n a T q = 0 := by
  rw [targetSurvivalDensityDivRestrictedMass_apply, targetSurvivalDensity_of_notMem n a T hq,
    zero_div]

/-- The normalized diffractive density is nonnegative. -/
theorem diffractiveDensityDivRestrictedMass_nonneg (r : ℝ × ℝ × ℝ) :
    0 ≤ diffractiveDensityDivRestrictedMass n a T r :=
  div_nonneg (diffractiveDensity_nonneg n a T r) ENNReal.toReal_nonneg

/-- The normalized diffractive density is measurable. -/
@[fun_prop]
theorem measurable_diffractiveDensityDivRestrictedMass :
    Measurable (diffractiveDensityDivRestrictedMass n a T) :=
  (measurable_diffractiveDensity n a T).div_const _

/-- The normalized target-survival density is nonnegative. -/
theorem targetSurvivalDensityDivRestrictedMass_nonneg (q : ℝ × ℝ) :
    0 ≤ targetSurvivalDensityDivRestrictedMass n a T q :=
  div_nonneg (targetSurvivalDensity_nonneg n a T q) ENNReal.toReal_nonneg

/-- The normalized target-survival density is measurable. -/
@[fun_prop]
theorem measurable_targetSurvivalDensityDivRestrictedMass :
    Measurable (targetSurvivalDensityDivRestrictedMass n a T) :=
  (measurable_targetSurvivalDensity n a T).div_const _

/-- The normalized marginal density integrates the normalized joint density over β. -/
theorem targetSurvivalDensityDivRestrictedMass_eq_integral (q : ℝ × ℝ) :
    targetSurvivalDensityDivRestrictedMass n a T q =
      ∫ β : ℝ, diffractiveDensityDivRestrictedMass n a T (β, q) := by
  simp_rw [targetSurvivalDensityDivRestrictedMass_apply, diffractiveDensityDivRestrictedMass_apply,
    integral_div, targetSurvivalDensity_apply]

/-- If the spectrum conditioned on the physical region is absolutely continuous, it is
represented by the normalized joint density. Both sides are zero for zero or infinite mass. -/
theorem withDensity_diffractiveDensityDivRestrictedMass (hac : ρcond ≪ volume) :
    (volume.withDensity fun r => ENNReal.ofReal (diffractiveDensityDivRestrictedMass n a T r)) =
      ρcond := by
  rw [ProbabilityTheory.cond, ← Measure.restrict_apply_univ] at hac ⊢
  rcases eq_or_ne (ρ univ) 0 with h0 | h0
  · have hz := Measure.measure_univ_eq_zero.mp h0
    simp [diffractiveDensityDivRestrictedMass_apply, hz]
  simp_rw [diffractiveDensityDivRestrictedMass_apply]
  rw [withDensity_ofReal_div_eq_inv_smul h0]
  rcases eq_or_ne (ρ univ) ∞ with ht | ht
  · simp [ht]
  have : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.mpr ht⟩
  rw [withDensity_diffractiveDensity n a T
    ((Measure.absolutelyContinuous_smul (by simpa using ht)).trans hac)]

/-- The normalized joint density is integrable, even if the restricted spectrum has
a singular component. -/
theorem integrable_diffractiveDensityDivRestrictedMass :
    Integrable (diffractiveDensityDivRestrictedMass n a T) := by
  unfold diffractiveDensityDivRestrictedMass
  rcases eq_or_ne (ρ univ) ∞ with ht | ht
  · simp [ht]
  exact (integrable_diffractiveDensity n a T ht).div_const _

/-- If the spectrum conditioned on the physical region is absolutely continuous, the normalized
target-survival density represents its marginal. -/
theorem withDensity_targetSurvivalDensityDivRestrictedMass (hac : ρcond ≪ volume) :
    (volume.withDensity fun q => ENNReal.ofReal (targetSurvivalDensityDivRestrictedMass n a T q)) =
      (ρcond).snd := by
  rw [← withDensity_diffractiveDensityDivRestrictedMass n a T hac, Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  simp_rw [targetSurvivalDensityDivRestrictedMass_eq_integral]
  have hInt := integrable_diffractiveDensityDivRestrictedMass n a T
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hInt
  exact (Measure.snd_withDensity_prod_ofReal
    (measurable_diffractiveDensityDivRestrictedMass n a T).aemeasurable
    (.of_forall (diffractiveDensityDivRestrictedMass_nonneg n a T)) hInt.prod_left_ae).symm

/-- The normalized target-survival density is integrable, even if the restricted spectrum
has a singular component. -/
theorem integrable_targetSurvivalDensityDivRestrictedMass :
    Integrable (targetSurvivalDensityDivRestrictedMass n a T) := by
  have hInt := integrable_diffractiveDensityDivRestrictedMass n a T
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hInt
  rw [funext (targetSurvivalDensityDivRestrictedMass_eq_integral n a T)]
  exact hInt.integral_prod_right

private theorem cond_diffractiveRegion_isProbabilityMeasure [IsFiniteMeasure ρ]
    (h0 : ρ univ ≠ 0) : IsProbabilityMeasure ρcond := by
  rw [Measure.restrict_apply_univ] at h0
  exact cond_isProbabilityMeasure_of_finite h0
    (by simpa only [Measure.restrict_apply_univ] using measure_ne_top ρ univ)

private theorem cond_diffractiveRegion_absolutelyContinuous (hac : ρ ≪ volume) :
    ρcond ≪ volume := by
  rw [← cond_univ_restrict]
  exact cond_absolutelyContinuous.trans hac

/-- Joint probability normalization for an absolutely continuous restricted spectrum of
finite, nonzero mass. -/
theorem isProbabilityMeasure_withDensity_diffractiveDensityDivRestrictedMass [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    IsProbabilityMeasure
      (volume.withDensity fun r =>
        ENNReal.ofReal (diffractiveDensityDivRestrictedMass n a T r)) := by
  have hcond := cond_diffractiveRegion_absolutelyContinuous n a T hac
  rw [withDensity_diffractiveDensityDivRestrictedMass n a T hcond]
  exact cond_diffractiveRegion_isProbabilityMeasure n a T h0

/-- Marginal probability normalization for an absolutely continuous restricted spectrum of
finite, nonzero mass. -/
theorem isProbabilityMeasure_withDensity_targetSurvivalDensityDivRestrictedMass [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    IsProbabilityMeasure
      (volume.withDensity fun q =>
        ENNReal.ofReal (targetSurvivalDensityDivRestrictedMass n a T q)) := by
  have hcond := cond_diffractiveRegion_absolutelyContinuous n a T hac
  rw [withDensity_targetSurvivalDensityDivRestrictedMass n a T hcond]
  have := cond_diffractiveRegion_isProbabilityMeasure n a T h0
  infer_instance

/-- The normalized joint density integrates to one for an absolutely continuous
restricted spectrum of finite, nonzero mass. -/
theorem integral_diffractiveDensityDivRestrictedMass_eq_one [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    ∫ r, diffractiveDensityDivRestrictedMass n a T r = 1 := by
  exact (isProbabilityMeasure_withDensity_ofReal_iff
    (.of_forall (diffractiveDensityDivRestrictedMass_nonneg n a T))
    (measurable_diffractiveDensityDivRestrictedMass n a T).aemeasurable).mp
    (isProbabilityMeasure_withDensity_diffractiveDensityDivRestrictedMass n a T hac h0)

/-- The normalized marginal density integrates to one for an absolutely continuous
restricted spectrum of finite, nonzero mass. -/
theorem integral_targetSurvivalDensityDivRestrictedMass_eq_one [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    ∫ q, targetSurvivalDensityDivRestrictedMass n a T q = 1 := by
  exact (isProbabilityMeasure_withDensity_ofReal_iff
    (.of_forall (targetSurvivalDensityDivRestrictedMass_nonneg n a T))
    (measurable_targetSurvivalDensityDivRestrictedMass n a T).aemeasurable).mp
    (isProbabilityMeasure_withDensity_targetSurvivalDensityDivRestrictedMass n a T hac h0)

/-- For finite, nonzero restricted mass, the common normalization factor cancels in the
quotient and recovers the conditional β density. The normalized functions represent probability
densities when the restricted spectrum is also absolutely continuous. -/
theorem diffractiveDensityDivRestrictedMass_div_eq_conditionalBetaDensity
    [IsFiniteMeasure ρ]
    (h0 : ρ univ ≠ 0) (q : ℝ × ℝ) (β : ℝ) :
    diffractiveDensityDivRestrictedMass n a T (β, q) /
      targetSurvivalDensityDivRestrictedMass n a T q = conditionalBetaDensity n a T q β := by
  rw [diffractiveDensityDivRestrictedMass_apply, targetSurvivalDensityDivRestrictedMass_apply,
    conditionalBetaDensity_apply]
  exact div_div_div_cancel_right₀ (ENNReal.toReal_pos h0 (measure_ne_top ρ univ)).ne' _ _

end Normalization

end Spectrum

end EpsilonEridani.Particles.Parton.Diffractive
