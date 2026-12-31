/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
import EpsilonEridani.Mathematics.Probability.Kernel.ProductDensity
import TauCeti.MeasureTheory.Measure.Weighted
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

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

local notation "D" => fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (diffractiveDensity n a T r.swap)
local notation "Z" => fun q : ℝ × ℝ => ∫⁻ β : ℝ, D (q, β)

private theorem measurable_swapped_density : Measurable D := by fun_prop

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
  simp only [ENNReal.ofNNReal_toNNReal, Prod.swap]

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

section Spectrum

local notation "ρ" => Measure.restrict (diffractiveSpectrum n a T) diffractiveRegion

private theorem map_swap_eq_withDensity_diffractiveDensity
    [SigmaFinite ((diffractiveSpectrum n a T).restrict diffractiveRegion)]
    (hac : (diffractiveSpectrum n a T).restrict diffractiveRegion ≪ volume) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).map Prod.swap =
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)).withDensity
        (fun r => ENNReal.ofReal (diffractiveDensity n a T r.swap)) := by
  rw [← withDensity_diffractiveDensity n a T hac, Measure.volume_eq_prod ℝ (ℝ × ℝ),
    map_swap_withDensity_prod]

/-- The (ξ, t) marginal of the σ-finite, absolutely continuous physical-region spectrum has
density given by the extended nonnegative integral in β, including on slices of infinite mass. -/
theorem snd_restrict_diffractiveSpectrum [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (ρ).snd = volume.withDensity fun q =>
      ∫⁻ β : ℝ, ENNReal.ofReal (diffractiveDensity n a T (β, q)) := by
  rw [← Measure.fst_map_swap, map_swap_eq_withDensity_diffractiveDensity n a T hac,
    Measure.fst_withDensity_prod (by fun_prop)]
  rfl

/-- For a σ-finite, absolutely continuous physical-region spectrum with almost every β-slice
integrable, the real target-survival density represents the marginal. -/
theorem snd_restrict_diffractiveSpectrum_of_ae_integrable [SigmaFinite ρ]
    (hac : ρ ≪ volume) (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (ρ).snd = volume.withDensity fun q => ENNReal.ofReal (targetSurvivalDensity n a T q) := by
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  apply withDensity_congr_ae
  filter_upwards [hSlice] with q hq
  rw [targetSurvivalDensity_eq_toReal, ENNReal.ofReal_toReal
    ((lintegral_diffractiveDensity_slice_ne_top_iff n a T q).2 hq)]
  rfl

/-- The target-survival marginal of a σ-finite, absolutely continuous restricted spectrum is
σ-finite exactly when the β-slices are integrable Lebesgue-almost everywhere. -/
theorem sigmaFinite_snd_restrict_diffractiveSpectrum_iff [SigmaFinite ρ] (hac : ρ ≪ volume) :
    SigmaFinite (ρ).snd ↔ ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  simp_rw [← lintegral_diffractiveDensity_slice_ne_top_iff n a T]
  refine ⟨fun h => ?_, SigmaFinite.withDensity_of_ne_top⟩
  have : SigmaFinite ((volume : Measure (ℝ × ℝ)).withDensity Z) := h
  have hmeas : Measurable Z := (measurable_swapped_density n a T).lintegral_prod_right'
  have hZ := Measure.rnDeriv_withDensity (volume : Measure (ℝ × ℝ)) hmeas
  filter_upwards [hZ, Measure.rnDeriv_lt_top (volume.withDensity Z) volume] with q hq hlt
  exact hq ▸ hlt.ne

/-- If the restricted spectrum is finite and absolutely continuous, the β-slices of its
density are integrable Lebesgue-almost everywhere. -/
theorem ae_integrable_diffractiveDensity_slice [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Integrable (fun β => diffractiveDensity n a T (β, q)) :=
  (sigmaFinite_snd_restrict_diffractiveSpectrum_iff n a T hac).1 inferInstance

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
  rw [snd_restrict_diffractiveSpectrum n a T hac,
    map_swap_eq_withDensity_diffractiveDensity n a T hac]
  exact compProd_eq_withDensity_prod (measurable_swapped_density n a T).aemeasurable
    (.of_forall (conditionalBetaKernel_eq_withDensity_div n a T)) hfin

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
    (measurable_swapped_density n a T).lintegral_prod_right'.aemeasurable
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
  have h := compProd_conditionalBetaKernel_eq_map_swap n a T hac
    ((sigmaFinite_snd_restrict_diffractiveSpectrum_iff n a T hac).1 inferInstance)
  rw [← Measure.fst_map_swap] at h
  have heq := Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd _ _ h
  have hae : ae (ρ).snd ≤ ae ((ρ).map Prod.swap).fst := by rw [Measure.fst_map_swap]
  filter_upwards [heq.filter_mono hae] with q hq using
    hq.symm.trans (conditionalBetaKernel_apply n a T q)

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

/-- The physical-region joint density divided by the total selected weight. It is a joint
probability density when the restricted spectrum is absolutely continuous with finite,
nonzero mass. -/
def diffractiveProbabilityDensity (r : ℝ × ℝ × ℝ) : ℝ :=
  diffractiveDensity n a T r / (ρ univ).toReal

/-- The target-survival density divided by the total selected weight. It is a marginal
probability density when the restricted spectrum is absolutely continuous with finite,
nonzero mass. -/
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
  rw [← withDensity_diffractiveDensity n a T hac]
  exact withDensity_smul _ (measurable_diffractiveDensity n a T).ennreal_ofReal

/-- For an absolutely continuous restricted spectrum, the normalized target-survival density
represents the marginal of the scaled spectrum. Finite mass gives σ-finiteness of the original
spectrum, and the scaled spectrum vanishes for zero or infinite mass. -/
theorem withDensity_targetSurvivalProbabilityDensity (hac : ρ ≪ volume) :
    (volume.withDensity fun q => ENNReal.ofReal (targetSurvivalProbabilityDensity n a T q)) =
      ((ρ univ)⁻¹ • ρ).snd := by
  rcases eq_or_ne (ρ univ) 0 with h0 | h0
  · have hz := Measure.measure_univ_eq_zero.mp h0
    simp [targetSurvivalProbabilityDensity_def, hz]
  rcases eq_or_ne (ρ univ) ∞ with ht | ht
  · simp [targetSurvivalProbabilityDensity_def, ht]
  have : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.mpr ht⟩
  simp_rw [targetSurvivalProbabilityDensity_def,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht,
    ENNReal.div_eq_inv_mul]
  change volume.withDensity ((ρ univ)⁻¹ • (fun q => ENNReal.ofReal
    (targetSurvivalDensity n a T q))) = _
  rw [withDensity_smul _ (measurable_targetSurvivalDensity n a T).ennreal_ofReal,
    ← snd_restrict_diffractiveSpectrum_of_ae_integrable n a T hac
      (ae_integrable_diffractiveDensity_slice n a T hac)]
  exact (Measure.map_smul (ρ univ)⁻¹ (μ := ρ) measurable_snd.aemeasurable).symm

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
