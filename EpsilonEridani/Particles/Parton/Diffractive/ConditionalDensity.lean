/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import EpsilonEridani.Mathematics.Probability.Kernel.ProductDensity
import TauCeti.MeasureTheory.Measure.Weighted
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Conditional parton density in diffractive scattering

For a fixed parton amplitude and target selection, the extended nonnegative integral of the
joint diffractive density in β gives the target-survival marginal density in (ξ, t). The
physical-region spectrum must be σ-finite and absolutely continuous, as in the reduction
theorem. The marginal density may be infinite even for a σ-finite joint spectrum.

For a σ-finite, absolutely continuous physical-region spectrum, the quotient kernel is a
probability law for marginal-almost every (ξ, t) exactly when β-slice mass is finite for
Lebesgue-almost every (ξ, t). In that case the marginal is σ-finite and composition with the
quotient kernel reconstructs the joint spectrum.

Reduction to a σ-finite inclusive spectrum and positivity permit divergent β-slices. Take
the joint density `1 / β` on `0 < β ≤ 1`, `1/2 ≤ ξ ≤ 1`, `-1 ≤ t ≤ 0`, and zero elsewhere.
At `x = ξ β > 0` the change of variables gives density `1 / x` integrated over the part of
the conditioning rectangle with `ξ ≥ x`. The resulting inclusive density is bounded by
`1 / (2 * x)` and has finite mass on each `1 / k ≤ x ≤ 1` for positive integers `k`.
Each β-slice on the rectangle has infinite mass, so the real Bochner integral and the
quotient kernel vanish there while the extended marginal gives the rectangle infinite mass.

For an absolutely continuous physical-region spectrum with σ-finite marginal, the quotient
agrees marginal-almost everywhere with Tau Ceti's `Measure.sigmaFiniteCondKernel`. When the
physical-region spectrum is finite and absolutely continuous, the β-slices are integrable
Lebesgue-almost everywhere and the quotient agrees marginal-almost everywhere with Mathlib's
`Measure.condKernel`.
Global probability normalization requires an absolutely continuous restricted spectrum of
finite nonzero mass. The joint and marginal densities then share a normalization factor,
which cancels in the conditional quotient.

These are squared-matrix-element densities at a fixed flavour and scale in the physical scheme.
Their conditional-probability interpretation uses positivity in that scheme. The marginal
formula uses Tau Ceti's `Measure.fst_withDensity_prod`. Tau Ceti previously formalized the finite
product-density formula in `Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`.
The kernel is constructed using Tau Ceti's `Measure.weighted` and
`Measure.measurable_weighted_const`.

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
joint diffractive density in β. This agrees with the extended marginal density on integrable
slices. The Bochner integral is zero on nonintegrable slices. -/
def targetSurvivalDensity (q : ℝ × ℝ) : ℝ :=
  ∫ β : ℝ, diffractiveDensity n a T (β, q)

theorem targetSurvivalDensity_def (q : ℝ × ℝ) :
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
  diffractiveDensity n a T (β, q) / targetSurvivalDensity n a T q

theorem conditionalBetaDensity_def (q : ℝ × ℝ) (β : ℝ) :
    conditionalBetaDensity n a T q β =
      diffractiveDensity n a T (β, q) / targetSurvivalDensity n a T q := by rfl

/-- The density of the conditional parton fraction is non-negative. -/
theorem conditionalBetaDensity_nonneg (q : ℝ × ℝ) (β : ℝ) :
    0 ≤ conditionalBetaDensity n a T q β :=
  div_nonneg (diffractiveDensity_nonneg n a T _) (targetSurvivalDensity_nonneg n a T q)

/-- A zero target-survival density gives a zero conditional density. -/
@[simp]
theorem conditionalBetaDensity_of_targetSurvivalDensity_eq_zero {q : ℝ × ℝ}
    (hq : targetSurvivalDensity n a T q = 0) (β : ℝ) :
    conditionalBetaDensity n a T q β = 0 := by
  rw [conditionalBetaDensity_def, hq, div_zero]

/-- The conditional density vanishes outside the physical diffractive region. -/
@[simp]
theorem conditionalBetaDensity_of_notMem {q : ℝ × ℝ} {β : ℝ}
    (h : (β, q) ∉ diffractiveRegion) : conditionalBetaDensity n a T q β = 0 := by
  rw [conditionalBetaDensity_def, diffractiveDensity_of_notMem n a T h, zero_div]

/-- The conditional density is jointly measurable in the conditioning pair and parton fraction. -/
@[fun_prop]
theorem measurable_uncurry_conditionalBetaDensity :
    Measurable (Function.uncurry (conditionalBetaDensity n a T)) :=
  ((measurable_diffractiveDensity n a T).comp measurable_swap).div
    ((measurable_targetSurvivalDensity n a T).comp measurable_fst)

/-- At positive target-survival density, the conditional density integrates to one. -/
theorem integral_conditionalBetaDensity_eq_one {q : ℝ × ℝ}
    (hq : 0 < targetSurvivalDensity n a T q) :
    ∫ β, conditionalBetaDensity n a T q β = 1 := by
  simp_rw [conditionalBetaDensity_def]
  rw [integral_div, ← targetSurvivalDensity_def, div_self hq.ne']

private theorem ae_ae_eq_diffractiveDensity_slice {g : ℝ × ℝ × ℝ → ℝ}
    (hg : diffractiveDensity n a T =ᵐ[volume] g) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ᵐ β ∂(volume : Measure ℝ),
      diffractiveDensity n a T (β, q) = g (β, q) := by
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hg
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg)

/-- A Lebesgue-almost-everywhere version of the joint density gives the same target-survival
integral for almost every conditioning pair. -/
theorem targetSurvivalDensity_ae_eq_integral {g : ℝ × ℝ × ℝ → ℝ}
    (hg : diffractiveDensity n a T =ᵐ[volume] g) :
    targetSurvivalDensity n a T =ᵐ[volume] fun q => ∫ β : ℝ, g (β, q) :=
  (ae_ae_eq_diffractiveDensity_slice n a T hg).mono fun _ hq => integral_congr_ae hq

/-- A Lebesgue-almost-everywhere version of the joint density gives the same quotient
β-almost everywhere for almost every conditioning pair. -/
theorem conditionalBetaDensity_ae_ae_eq_div_integral {g : ℝ × ℝ × ℝ → ℝ}
    (hg : diffractiveDensity n a T =ᵐ[volume] g) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), conditionalBetaDensity n a T q =ᵐ[volume]
      fun β : ℝ => g (β, q) / ∫ b : ℝ, g (b, q) := by
  filter_upwards [ae_ae_eq_diffractiveDensity_slice n a T hg,
    targetSurvivalDensity_ae_eq_integral n a T hg] with q hq hInt
  filter_upwards [hq] with β hβ
  rw [conditionalBetaDensity_def, hInt, hβ]

local notation "D" => fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diffractiveDensity n a T r.swap)
local notation "Z" => fun q : ℝ × ℝ =>
  ∫⁻ β : ℝ, ENNReal.ofReal (diffractiveDensity n a T (β, q))

private theorem measurable_swapped_density : Measurable D := by fun_prop

/-- The extended β-slice mass is measurable in the conditioning pair. -/
@[fun_prop]
theorem measurable_lintegral_diffractiveDensity_slice : Measurable Z :=
  (measurable_swapped_density n a T).lintegral_prod_right'

/-- The real target-survival density is the `toReal` value of the extended β-slice mass, with
infinite mass sent to zero. -/
theorem targetSurvivalDensity_eq_toReal (q : ℝ × ℝ) :
    targetSurvivalDensity n a T q = (Z q).toReal :=
  integral_eq_lintegral_of_nonneg_ae (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))
    (measurable_diffractiveDensity n a T |>.comp measurable_prodMk_right).aestronglyMeasurable

/-- The extended β-slice mass is finite exactly when the diffractive density is integrable
on that slice. -/
theorem lintegral_diffractiveDensity_slice_ne_top_iff (q : ℝ × ℝ) :
    Z q ≠ ∞ ↔ Integrable (fun β => diffractiveDensity n a T (β, q)) :=
  lintegral_ofReal_ne_top_iff_integrable
    ((measurable_diffractiveDensity n a T).comp measurable_prodMk_right).aestronglyMeasurable
    (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))

/-- The kernel with the conditional β density. It is the zero measure on slices with
zero or infinite mass. -/
def conditionalBetaKernel : Kernel (ℝ × ℝ) ℝ where
  toFun q := volume.weighted (fun β => (diffractiveDensity n a T (β, q)).toNNReal)
  measurable' := Measure.measurable_weighted_const volume (by fun_prop)

private theorem conditionalBetaKernel_eq_weighted (q : ℝ × ℝ) :
    conditionalBetaKernel n a T q =
      volume.weighted (fun β => (diffractiveDensity n a T (β, q)).toNNReal) := by
  rw [conditionalBetaKernel, Kernel.coe_mk]

/-- The conditional kernel has density given by dividing the joint density by the extended
β-slice mass. -/
theorem conditionalBetaKernel_eq_withDensity_div (q : ℝ × ℝ) :
    conditionalBetaKernel n a T q = volume.withDensity fun β => D (q, β) / Z q := by
  rw [conditionalBetaKernel_eq_weighted,
    Measure.weighted_eq_withDensity volume (Measurable.aemeasurable (by fun_prop))]
  simp only [ENNReal.ofNNReal_toNNReal, ENNReal.div_eq_inv_mul, Prod.swap]

/-- The conditional kernel has the real quotient density against Lebesgue measure. -/
theorem conditionalBetaKernel_apply (q : ℝ × ℝ) :
    conditionalBetaKernel n a T q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  by_cases hz : Z q = 0
  · have hq : targetSurvivalDensity n a T q = 0 := by
      rw [targetSurvivalDensity_eq_toReal, hz, ENNReal.toReal_zero]
    rw [conditionalBetaKernel_eq_weighted, Measure.weighted_eq_zero_of_lintegral_eq_zero
      (by simpa only [ENNReal.ofNNReal_toNNReal, Prod.swap] using hz)]
    simp [hq]
  rw [conditionalBetaKernel_eq_withDensity_div]
  congr 1
  funext β
  have hfin : D (q, β) / Z q ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hz
  rw [← ENNReal.ofReal_toReal hfin, ENNReal.toReal_div, conditionalBetaDensity_def,
    targetSurvivalDensity_eq_toReal, ENNReal.toReal_ofReal (diffractiveDensity_nonneg n a T _)]
  simp only [Prod.swap]

/-- The conditional kernel vanishes when the real target-survival density is zero. -/
@[simp]
theorem conditionalBetaKernel_of_targetSurvivalDensity_eq_zero {q : ℝ × ℝ}
    (hq : targetSurvivalDensity n a T q = 0) : conditionalBetaKernel n a T q = 0 := by
  simp [conditionalBetaKernel_apply, hq]

/-- A slice of the kernel is a probability law exactly when its real marginal density
is positive. -/
@[simp]
theorem isProbabilityMeasure_conditionalBetaKernel_iff (q : ℝ × ℝ) :
    IsProbabilityMeasure (conditionalBetaKernel n a T q) ↔ 0 < targetSurvivalDensity n a T q := by
  rw [conditionalBetaKernel_eq_weighted, Measure.isProbabilityMeasure_weighted_iff,
    targetSurvivalDensity_eq_toReal, ENNReal.toReal_pos_iff, lt_top_iff_ne_top]
  simp only [ENNReal.ofNNReal_toNNReal]

/-- At positive target-survival density, the conditional parton fraction has a probability law. -/
theorem isProbabilityMeasure_withDensity_conditionalBetaDensity {q : ℝ × ℝ}
    (hq : 0 < targetSurvivalDensity n a T q) :
    IsProbabilityMeasure (volume.withDensity fun β => ENNReal.ofReal
      (conditionalBetaDensity n a T q β)) := by
  rw [← conditionalBetaKernel_apply, isProbabilityMeasure_conditionalBetaKernel_iff]
  exact hq

/-- Each conditional β measure has mass at most one, including the zero measures on slices
of zero or infinite mass. -/
instance : IsFiniteKernel (conditionalBetaKernel n a T) :=
  ⟨1, ENNReal.one_lt_top, fun q => by
    rw [conditionalBetaKernel_eq_weighted]
    exact prob_le_one⟩

/-- The conditional density is integrable on every β-slice. -/
theorem integrable_conditionalBetaDensity (q : ℝ × ℝ) :
    Integrable (conditionalBetaDensity n a T q) := by
  have hmeas : Measurable (conditionalBetaDensity n a T q) :=
    (measurable_uncurry_conditionalBetaDensity n a T).comp measurable_prodMk_left
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (.of_forall (conditionalBetaDensity_nonneg n a T q))).1 ?_
  apply isFiniteMeasure_withDensity_iff.mp
  rw [← conditionalBetaKernel_apply]
  infer_instance

section Spectrum

local notation "ρ" => Measure.restrict (diffractiveSpectrum n a T) diffractiveRegion

private theorem map_swap_eq_withDensity_diffractiveDensity :
    ((volume : Measure (ℝ × ℝ × ℝ)).withDensity
      (fun r => ENNReal.ofReal (diffractiveDensity n a T r))).map Prod.swap =
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)).withDensity D := by
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  simpa only [← MeasurableEquiv.coe_toEquiv_symm, MeasurableEquiv.prodComm,
    MeasurableEquiv.coe_mk, Equiv.prodComm_symm, Equiv.coe_prodComm, Measure.prod_swap] using
    MeasurableEquiv.prodComm.map_withDensity ((volume : Measure ℝ).prod volume)
      (fun r => ENNReal.ofReal (diffractiveDensity n a T r))

private theorem snd_withDensity_diffractiveDensity :
    (volume.withDensity fun r => ENNReal.ofReal (diffractiveDensity n a T r)).snd =
      volume.withDensity Z := by
  rw [← Measure.fst_map_swap, map_swap_eq_withDensity_diffractiveDensity n a T]
  exact Measure.fst_withDensity_prod (measurable_swapped_density n a T).aemeasurable

/-- The (ξ, t) marginal of the σ-finite, absolutely continuous physical-region spectrum has
density given by the extended nonnegative integral in β, including on slices of infinite mass. -/
theorem snd_restrict_diffractiveSpectrum [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (ρ).snd = volume.withDensity fun q =>
      ∫⁻ β : ℝ, ENNReal.ofReal (diffractiveDensity n a T (β, q)) := by
  rw [← withDensity_diffractiveDensity n a T hac]
  exact snd_withDensity_diffractiveDensity n a T

/-- For a σ-finite, absolutely continuous physical-region spectrum with almost every β-slice
integrable, the real target-survival density represents the marginal. -/
theorem snd_restrict_diffractiveSpectrum_of_ae_integrable [SigmaFinite ρ]
    (hac : ρ ≪ volume) (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (ρ).snd = volume.withDensity fun q => ENNReal.ofReal (targetSurvivalDensity n a T q) := by
  rw [← Measure.fst_map_swap, ← withDensity_diffractiveDensity n a T hac,
    map_swap_eq_withDensity_diffractiveDensity n a T]
  exact fst_withDensity_prod_ofReal
    ((measurable_diffractiveDensity n a T).comp measurable_swap).aemeasurable
    (.of_forall fun r => diffractiveDensity_nonneg n a T r.swap) hSlice

/-- The target-survival marginal of a σ-finite, absolutely continuous restricted spectrum is
σ-finite exactly when the β-slices are integrable Lebesgue-almost everywhere. -/
theorem sigmaFinite_snd_restrict_diffractiveSpectrum_iff [SigmaFinite ρ] (hac : ρ ≪ volume) :
    SigmaFinite (ρ).snd ↔ ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  simp_rw [← lintegral_diffractiveDensity_slice_ne_top_iff n a T]
  refine ⟨fun h => ?_, SigmaFinite.withDensity_of_ne_top⟩
  have : SigmaFinite ((volume : Measure (ℝ × ℝ)).withDensity Z) := h
  exact ae_ne_top_of_sigmaFinite_withDensity
    (measurable_lintegral_diffractiveDensity_slice n a T).aemeasurable

/-- A σ-finite target-survival marginal gives Lebesgue-almost-everywhere integrable β-slices
of the density, including when the restricted spectrum has a singular part. -/
theorem ae_integrable_diffractiveDensity_slice [SigmaFinite (ρ).snd] :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  have hle : (volume.withDensity fun r => ENNReal.ofReal (diffractiveDensity n a T r)) ≤ ρ := by
    refine (withDensity_mono (Filter.Eventually.of_forall fun r => ?_)).trans
      (Measure.withDensity_rnDeriv_le ρ volume)
    rw [diffractiveDensity_def, Measure.realDensityOn_def]
    by_cases hr : r ∈ diffractiveRegion
    · simpa only [indicator_of_mem hr] using ENNReal.ofReal_toReal_le
    · simp [indicator_of_notMem hr]
  have : SigmaFinite ((volume : Measure (ℝ × ℝ)).withDensity Z) :=
    Measure.sigmaFinite_of_le (ρ).snd
      ((snd_withDensity_diffractiveDensity n a T) ▸ Measure.snd_mono hle)
  exact (ae_ne_top_of_sigmaFinite_withDensity
    (measurable_lintegral_diffractiveDensity_slice n a T).aemeasurable).mono
    fun q => (lintegral_diffractiveDensity_slice_ne_top_iff n a T q).1

/-- Composition of the target-survival marginal with the quotient kernel reconstructs the
σ-finite, absolutely continuous restricted spectrum, with (ξ, t) first. The slice integrability
hypothesis ensures that the marginal is σ-finite. -/
theorem compProd_conditionalBetaKernel_eq_map_swap [SigmaFinite ρ] (hac : ρ ≪ volume)
    (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (ρ).snd ⊗ₘ conditionalBetaKernel n a T = (ρ).map Prod.swap := by
  have hfin : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Z q ≠ ∞ :=
    hSlice.mono fun q => (lintegral_diffractiveDensity_slice_ne_top_iff n a T q).2
  have : SigmaFinite ((volume : Measure (ℝ × ℝ)).withDensity Z) :=
    SigmaFinite.withDensity_of_ne_top hfin
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  calc
    _ = ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)).withDensity D :=
      compProd_eq_withDensity_prod (measurable_swapped_density n a T).aemeasurable
        (.of_forall (conditionalBetaKernel_eq_withDensity_div n a T)) hfin
    _ = _ := by
      rw [← map_swap_eq_withDensity_diffractiveDensity n a T,
        withDensity_diffractiveDensity n a T hac]

/-- For a σ-finite, absolutely continuous restricted spectrum, the quotient kernel is a
probability law marginal-almost everywhere exactly when the β-slices are integrable
Lebesgue-almost everywhere. -/
theorem ae_isProbabilityMeasure_conditionalBetaKernel_iff [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (∀ᵐ q ∂(ρ).snd, IsProbabilityMeasure (conditionalBetaKernel n a T q)) ↔
      ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  have hprob (q : ℝ × ℝ) :
      IsProbabilityMeasure (conditionalBetaKernel n a T q) ↔ 0 < (Z q).toReal := by
    rw [isProbabilityMeasure_conditionalBetaKernel_iff, targetSurvivalDensity_eq_toReal]
  exact (ae_isProbabilityMeasure_iff_ae_ne_top (m := volume)
    (measurable_lintegral_diffractiveDensity_slice n a T).aemeasurable
    (.of_forall hprob)).trans
    (Filter.eventually_congr (.of_forall (lintegral_diffractiveDensity_slice_ne_top_iff n a T)))

/-- For an absolutely continuous restricted spectrum with σ-finite target-survival marginal,
the disintegration has the conditional β density marginal-almost everywhere. The swap puts
the conditioning coordinates first. -/
theorem sigmaFiniteCondKernel_ae_eq_withDensity_conditionalBetaDensity
    [SigmaFinite (ρ).snd] (hac : ρ ≪ volume) :
    letI : SigmaFinite ((ρ).map Prod.swap).fst := by rw [Measure.fst_map_swap]; infer_instance
    ∀ᵐ q ∂(ρ).snd, ((ρ).map Prod.swap).sigmaFiniteCondKernel q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  have : SigmaFinite ((ρ).map Prod.swap).fst := by
    rw [Measure.fst_map_swap]
    infer_instance
  have : SigmaFinite ρ := SigmaFinite.of_map ρ measurable_snd.aemeasurable
    (inferInstanceAs (SigmaFinite (ρ).snd))
  have hP : (ρ).map Prod.swap =
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)).withDensity D := by
    rw [← map_swap_eq_withDensity_diffractiveDensity n a T,
      withDensity_diffractiveDensity n a T hac]
  have heq := sigmaFiniteCondKernel_ae_eq_withDensity_of_eq_withDensity_prod hP
    (measurable_swapped_density n a T).aemeasurable
  have hae : ae (ρ).snd ≤ ae ((ρ).map Prod.swap).fst := by rw [Measure.fst_map_swap]
  filter_upwards [heq.filter_mono hae] with q hq
  rw [hq]
  exact (conditionalBetaKernel_eq_withDensity_div n a T q).symm.trans
    (conditionalBetaKernel_apply n a T q)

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

/-- The physical-region joint density divided by the mass of the selected spectrum restricted
to `diffractiveRegion`. It is a joint probability density when the restricted spectrum is
absolutely continuous and has finite, nonzero mass. -/
def diffractiveProbabilityDensity (r : ℝ × ℝ × ℝ) : ℝ :=
  diffractiveDensity n a T r / (ρ univ).toReal

/-- The target-survival density divided by the mass of the selected spectrum restricted
to `diffractiveRegion`. It is a marginal probability density when the restricted spectrum is
absolutely continuous and has finite, nonzero mass. -/
def targetSurvivalProbabilityDensity (q : ℝ × ℝ) : ℝ :=
  targetSurvivalDensity n a T q / (ρ univ).toReal

theorem diffractiveProbabilityDensity_def (r : ℝ × ℝ × ℝ) :
    diffractiveProbabilityDensity n a T r = diffractiveDensity n a T r / (ρ univ).toReal := by rfl

theorem targetSurvivalProbabilityDensity_def (q : ℝ × ℝ) :
    targetSurvivalProbabilityDensity n a T q =
      targetSurvivalDensity n a T q / (ρ univ).toReal := by rfl

/-- The normalized diffractive density is nonnegative. -/
theorem diffractiveProbabilityDensity_nonneg (r : ℝ × ℝ × ℝ) :
    0 ≤ diffractiveProbabilityDensity n a T r :=
  div_nonneg (diffractiveDensity_nonneg n a T r) ENNReal.toReal_nonneg

/-- The normalized diffractive density is measurable. -/
@[fun_prop]
theorem measurable_diffractiveProbabilityDensity :
    Measurable (diffractiveProbabilityDensity n a T) :=
  (measurable_diffractiveDensity n a T).div_const _

/-- The normalized target-survival density is nonnegative. -/
theorem targetSurvivalProbabilityDensity_nonneg (q : ℝ × ℝ) :
    0 ≤ targetSurvivalProbabilityDensity n a T q :=
  div_nonneg (targetSurvivalDensity_nonneg n a T q) ENNReal.toReal_nonneg

/-- The normalized target-survival density is measurable. -/
@[fun_prop]
theorem measurable_targetSurvivalProbabilityDensity :
    Measurable (targetSurvivalProbabilityDensity n a T) :=
  (measurable_targetSurvivalDensity n a T).div_const _

/-- The normalized marginal density integrates the normalized joint density over β. -/
theorem targetSurvivalProbabilityDensity_eq_integral (q : ℝ × ℝ) :
    targetSurvivalProbabilityDensity n a T q =
      ∫ β : ℝ, diffractiveProbabilityDensity n a T (β, q) := by
  simp_rw [targetSurvivalProbabilityDensity_def, diffractiveProbabilityDensity_def,
    integral_div, targetSurvivalDensity_def]

/-- For an absolutely continuous restricted spectrum, the normalized joint density represents
the spectrum scaled by its inverse mass. Finite mass provides the σ-finiteness needed for
the density formula. Both sides are zero for zero or infinite mass. -/
theorem withDensity_diffractiveProbabilityDensity (hac : ρ ≪ volume) :
    (volume.withDensity fun r => ENNReal.ofReal (diffractiveProbabilityDensity n a T r)) =
      (ρ univ)⁻¹ • ρ := by
  rcases eq_or_ne (ρ univ) 0 with h0 | h0
  · have hz := Measure.measure_univ_eq_zero.mp h0
    simp [diffractiveProbabilityDensity_def, hz]
  rcases eq_or_ne (ρ univ) ∞ with ht | ht
  · simp [diffractiveProbabilityDensity_def, ht]
  have : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.mpr ht⟩
  simp_rw [diffractiveProbabilityDensity_def, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 ht),
    ENNReal.ofReal_toReal ht, ENNReal.div_eq_inv_mul]
  calc
    _ = (ρ univ)⁻¹ • (volume.withDensity fun r => ENNReal.ofReal (diffractiveDensity n a T r)) := by
      simpa only [Pi.smul_def, smul_eq_mul] using
        withDensity_smul (μ := volume) (ρ univ)⁻¹
          (measurable_diffractiveDensity n a T).ennreal_ofReal
    _ = _ := by rw [withDensity_diffractiveDensity n a T hac]

/-- The normalized joint density is integrable for an absolutely continuous
restricted spectrum. -/
theorem integrable_diffractiveProbabilityDensity (hac : ρ ≪ volume) :
    Integrable (diffractiveProbabilityDensity n a T) := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_diffractiveProbabilityDensity n a T).aestronglyMeasurable
    (.of_forall (diffractiveProbabilityDensity_nonneg n a T))).1 ?_
  apply isFiniteMeasure_withDensity_iff.mp
  rw [withDensity_diffractiveProbabilityDensity n a T hac]
  infer_instance

/-- For an absolutely continuous restricted spectrum, the normalized target-survival density
represents the marginal of the scaled spectrum. -/
theorem withDensity_targetSurvivalProbabilityDensity (hac : ρ ≪ volume) :
    (volume.withDensity fun q => ENNReal.ofReal (targetSurvivalProbabilityDensity n a T q)) =
      ((ρ univ)⁻¹ • ρ).snd := by
  have hInt := integrable_diffractiveProbabilityDensity n a T hac
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hInt
  rw [← withDensity_diffractiveProbabilityDensity n a T hac, ← Measure.fst_map_swap,
    Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  have hmap := MeasurableEquiv.prodComm.map_withDensity ((volume : Measure ℝ).prod volume)
    (fun r => ENNReal.ofReal (diffractiveProbabilityDensity n a T r))
  simp only [← MeasurableEquiv.coe_toEquiv_symm, MeasurableEquiv.prodComm,
    MeasurableEquiv.coe_mk, Equiv.prodComm_symm, Equiv.coe_prodComm, Measure.prod_swap] at hmap
  rw [hmap]
  have hfst := fst_withDensity_prod_ofReal
    ((measurable_diffractiveProbabilityDensity n a T).comp measurable_swap).aemeasurable
    (.of_forall fun r => diffractiveProbabilityDensity_nonneg n a T r.swap) hInt.prod_left_ae
  simpa only [Function.comp_apply, Prod.swap_prod_mk, targetSurvivalProbabilityDensity_eq_integral]
    using hfst.symm

/-- The normalized target-survival density is integrable for an absolutely continuous
restricted spectrum. -/
theorem integrable_targetSurvivalProbabilityDensity (hac : ρ ≪ volume) :
    Integrable (targetSurvivalProbabilityDensity n a T) := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_targetSurvivalProbabilityDensity n a T).aestronglyMeasurable
    (.of_forall (targetSurvivalProbabilityDensity_nonneg n a T))).1 ?_
  apply isFiniteMeasure_withDensity_iff.mp
  rw [withDensity_targetSurvivalProbabilityDensity n a T hac]
  infer_instance

/-- Joint probability normalization for an absolutely continuous restricted spectrum of
finite, nonzero mass. -/
theorem isProbabilityMeasure_withDensity_diffractiveProbabilityDensity [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    IsProbabilityMeasure
      (volume.withDensity fun r => ENNReal.ofReal (diffractiveProbabilityDensity n a T r)) := by
  rw [withDensity_diffractiveProbabilityDensity n a T hac]
  have : NeZero ρ := ⟨fun h => h0 (Measure.measure_univ_eq_zero.mpr h)⟩
  infer_instance

/-- Marginal probability normalization for an absolutely continuous restricted spectrum of
finite, nonzero mass. -/
theorem isProbabilityMeasure_withDensity_targetSurvivalProbabilityDensity [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    IsProbabilityMeasure
      (volume.withDensity fun q => ENNReal.ofReal (targetSurvivalProbabilityDensity n a T q)) := by
  rw [withDensity_targetSurvivalProbabilityDensity n a T hac,
    ← withDensity_diffractiveProbabilityDensity n a T hac]
  have := isProbabilityMeasure_withDensity_diffractiveProbabilityDensity n a T hac h0
  infer_instance

/-- For finite, nonzero restricted mass, the common normalization factor cancels in the
quotient and recovers the conditional β density. The normalized functions represent probability
densities when the restricted spectrum is also absolutely continuous. -/
theorem diffractiveProbabilityDensity_div_targetSurvivalProbabilityDensity_eq_conditionalBetaDensity
    [IsFiniteMeasure ρ]
    (h0 : ρ univ ≠ 0) (q : ℝ × ℝ) (β : ℝ) :
    diffractiveProbabilityDensity n a T (β, q) / targetSurvivalProbabilityDensity n a T q =
      conditionalBetaDensity n a T q β := by
  exact div_div_div_cancel_right₀ (ENNReal.toReal_pos h0 (measure_ne_top ρ univ)).ne' _ _

end Normalization

end Spectrum

end EpsilonEridani.Particles.Parton.Diffractive
