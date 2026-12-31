/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Conditional parton density in diffractive scattering

For a fixed parton amplitude and target selection, the extended nonnegative integral of the
joint diffractive density in β gives the target-survival marginal density in (ξ, t). The
physical-region spectrum must be σ-finite and absolutely continuous, as in the reduction
theorem. The marginal density may be infinite even for a σ-finite joint spectrum.

The conditional-density statement of Diffraction §2.2 needs a slice-finiteness condition.
By `ae_isProbabilityMeasure_conditionalBetaKernel_iff`, the quotient kernel is a probability
law for marginal-almost every (ξ, t) exactly when β-slice mass is finite for Lebesgue-almost
every (ξ, t). In that case the marginal is σ-finite and composition with the quotient kernel
reconstructs the joint spectrum.

Reduction to a σ-finite inclusive spectrum and positivity permit divergent β-slices. Take
the joint density `1 / β` on `0 < β ≤ 1`, `1/2 ≤ ξ ≤ 1`, `-1 ≤ t ≤ 0`, and zero elsewhere.
At `x = ξ β > 0` the change of variables gives density `1 / x` integrated over the part of
the conditioning rectangle with `ξ ≥ x`. The resulting inclusive density is bounded by
`1 / (2 * x)` and has finite mass on each `1 / k ≤ x ≤ 1` for positive integers `k`.
Each β-slice on the rectangle has infinite mass, so the real Bochner integral and the
quotient kernel vanish there while the extended marginal gives the rectangle infinite mass.

Finite joint mass implies finite slice mass almost everywhere and permits comparison with
`Measure.condKernel`. Global probability normalization separately requires finite nonzero
selected mass. The joint and marginal densities then have the same normalization factor,
which cancels in the conditional quotient.

These are squared-matrix-element densities at a fixed flavour and scale in the physical scheme.
Their conditional-probability interpretation uses positivity in that scheme. The marginal
formula uses Tau Ceti's `Measure.fst_withDensity_prod`. Mathlib's
`ProbabilityTheory.eq_condKernel_of_measure_eq_compProd` identifies the finite disintegration.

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
    targetSurvivalDensity n a T q = ∫ β : ℝ, diffractiveDensity n a T (β, q) := (rfl)

/-- The target-survival density is non-negative. -/
theorem targetSurvivalDensity_nonneg (q : ℝ × ℝ) : 0 ≤ targetSurvivalDensity n a T q :=
  integral_nonneg fun _ => diffractiveDensity_nonneg n a T _

@[fun_prop]
theorem measurable_targetSurvivalDensity : Measurable (targetSurvivalDensity n a T) := by
  have h : StronglyMeasurable (fun r : (ℝ × ℝ) × ℝ => diffractiveDensity n a T r.swap) :=
    ((measurable_diffractiveDensity n a T).comp measurable_swap).stronglyMeasurable
  exact h.integral_prod_right'.measurable

/-- The conditional density of the parton fraction `β` given `q = (ξ, t)` in the physical
scheme. The formula gives zero when the target-survival density vanishes. -/
def conditionalBetaDensity (q : ℝ × ℝ) (β : ℝ) : ℝ :=
  diffractiveDensity n a T (β, q) / targetSurvivalDensity n a T q

theorem conditionalBetaDensity_def (q : ℝ × ℝ) (β : ℝ) :
    conditionalBetaDensity n a T q β =
      diffractiveDensity n a T (β, q) / targetSurvivalDensity n a T q := (rfl)

/-- The density of the conditional parton fraction is non-negative. -/
theorem conditionalBetaDensity_nonneg (q : ℝ × ℝ) (β : ℝ) :
    0 ≤ conditionalBetaDensity n a T q β :=
  div_nonneg (diffractiveDensity_nonneg n a T _) (targetSurvivalDensity_nonneg n a T q)

/-- The conditional density vanishes outside the physical diffractive region. -/
@[simp]
theorem conditionalBetaDensity_of_notMem {q : ℝ × ℝ} {β : ℝ}
    (h : (β, q) ∉ diffractiveRegion) : conditionalBetaDensity n a T q β = 0 := by
  rw [conditionalBetaDensity_def, diffractiveDensity_of_notMem n a T h, zero_div]

@[fun_prop]
theorem measurable_conditionalBetaDensity :
    Measurable (Function.uncurry (conditionalBetaDensity n a T)) :=
  ((measurable_diffractiveDensity n a T).comp measurable_swap).div
    ((measurable_targetSurvivalDensity n a T).comp measurable_fst)

/-- At positive target-survival density, the conditional density integrates to one. -/
theorem integral_conditionalBetaDensity {q : ℝ × ℝ}
    (hq : 0 < targetSurvivalDensity n a T q) :
    ∫ β, conditionalBetaDensity n a T q β = 1 := by
  simp_rw [conditionalBetaDensity_def]
  rw [integral_div, ← targetSurvivalDensity_def, div_self hq.ne']

/-- At positive target-survival density, the conditional parton fraction has a probability law. -/
theorem isProbabilityMeasure_withDensity_conditionalBetaDensity {q : ℝ × ℝ}
    (hq : 0 < targetSurvivalDensity n a T q) :
    IsProbabilityMeasure (volume.withDensity fun β => ENNReal.ofReal
      (conditionalBetaDensity n a T q β)) := by
  have hInt : Integrable (fun β => diffractiveDensity n a T (β, q)) := by
    by_contra h
    exact hq.ne' ((targetSurvivalDensity_def n a T q).trans (integral_undef h))
  have hCond : Integrable (conditionalBetaDensity n a T q) := by
    exact hInt.div_const _
  constructor
  rw [withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hCond
      (.of_forall (conditionalBetaDensity_nonneg n a T q)),
    integral_conditionalBetaDensity n a T hq, ENNReal.ofReal_one]

/-- The kernel with the conditional β density. It is the zero measure where the
target-survival density vanishes. -/
def conditionalBetaKernel : Kernel (ℝ × ℝ) ℝ :=
  (Kernel.const (ℝ × ℝ) volume).withDensity
    (fun q β => ENNReal.ofReal (conditionalBetaDensity n a T q β))

/-- The conditional kernel has the quotient density against Lebesgue measure. -/
theorem conditionalBetaKernel_apply (q : ℝ × ℝ) :
    conditionalBetaKernel n a T q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  rw [conditionalBetaKernel, Kernel.withDensity_apply _ (by fun_prop), Kernel.const_apply]

instance : IsFiniteKernel (conditionalBetaKernel n a T) := by
  refine ⟨1, ENNReal.one_lt_top, fun q => ?_⟩
  rw [conditionalBetaKernel_apply]
  by_cases hq : 0 < targetSurvivalDensity n a T q
  · have := isProbabilityMeasure_withDensity_conditionalBetaDensity n a T hq
    exact (measure_univ (μ := volume.withDensity
      fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β))).le
  · have hz := le_antisymm (le_of_not_gt hq) (targetSurvivalDensity_nonneg n a T q)
    simp [conditionalBetaDensity_def, hz]

section Spectrum

local notation "ρ" => Measure.restrict (diffractiveSpectrum n a T) diffractiveRegion

private theorem map_swap_eq_withDensity_diffractiveDensity
    [SigmaFinite ((diffractiveSpectrum n a T).restrict diffractiveRegion)]
    (hac : (diffractiveSpectrum n a T).restrict diffractiveRegion ≪ volume) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).map Prod.swap =
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)).withDensity
        (fun r => ENNReal.ofReal (diffractiveDensity n a T r.swap)) := by
  rw [← withDensity_diffractiveDensity n a T hac]
  calc
    _ = ((volume : Measure (ℝ × ℝ × ℝ)).map Prod.swap).withDensity
        (fun r => ENNReal.ofReal (diffractiveDensity n a T r.swap)) :=
      MeasurableEquiv.prodComm.measurableEmbedding.map_withDensity_comp _
    _ = _ := by
      rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_swap]

private theorem ofReal_targetSurvivalDensity_ae_eq
    (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (fun q => ENNReal.ofReal (targetSurvivalDensity n a T q)) =ᵐ[volume]
      (fun q => ∫⁻ β : ℝ, ENNReal.ofReal (diffractiveDensity n a T (β, q))) := by
  filter_upwards [hSlice] with q hq
  exact ofReal_integral_eq_lintegral_ofReal hq
    (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))

private theorem ae_integrable_diffractiveDensity_slice [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  have hInt : Integrable (diffractiveDensity n a T) := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (measurable_diffractiveDensity n a T).aestronglyMeasurable
      (.of_forall (diffractiveDensity_nonneg n a T))).mp ?_
    rw [← isFiniteMeasure_withDensity_iff, withDensity_diffractiveDensity n a T hac]
    infer_instance
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hInt
  exact hInt.prod_left_ae

/-- The (ξ, t) marginal of the σ-finite, absolutely continuous physical-region spectrum has
density given by the extended nonnegative integral in β, including on slices of infinite mass. -/
theorem snd_restrict_diffractiveSpectrum [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (ρ).snd = volume.withDensity fun q =>
      ∫⁻ β : ℝ, ENNReal.ofReal (diffractiveDensity n a T (β, q)) := by
  rw [← Measure.fst_map_swap, map_swap_eq_withDensity_diffractiveDensity n a T hac,
    Measure.fst_withDensity_prod (by fun_prop)]
  rfl

private theorem snd_restrict_diffractiveSpectrum_of_ae_integrable [SigmaFinite ρ]
    (hac : ρ ≪ volume) (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (ρ).snd = volume.withDensity fun q => ENNReal.ofReal (targetSurvivalDensity n a T q) := by
  rw [snd_restrict_diffractiveSpectrum n a T hac]
  exact withDensity_congr_ae (ofReal_targetSurvivalDensity_ae_eq n a T hSlice).symm

/-- The quotient kernel reconstructs the physical-region spectrum from its σ-finite
target-survival marginal. Swapping the coordinates puts the conditioning pair (ξ, t) first.
The integrability assumption rules out divergent β-slices up to a Lebesgue-null set. -/
theorem compProd_conditionalBetaKernel [SigmaFinite ρ] (hac : ρ ≪ volume)
    (hSlice : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      Integrable (fun β => diffractiveDensity n a T (β, q))) :
    (ρ).snd ⊗ₘ conditionalBetaKernel n a T = (ρ).map Prod.swap := by
  rw [snd_restrict_diffractiveSpectrum_of_ae_integrable n a T hac hSlice,
    map_swap_eq_withDensity_diffractiveDensity n a T hac]
  have hK : IsSFiniteKernel ((Kernel.const (ℝ × ℝ) volume).withDensity
      (fun q β => ENNReal.ofReal (conditionalBetaDensity n a T q β))) :=
    inferInstanceAs (IsSFiniteKernel (conditionalBetaKernel n a T))
  rw [conditionalBetaKernel, Measure.withDensity_compProd_withDensity (by fun_prop) (by fun_prop),
    Measure.compProd_const]
  apply withDensity_congr_ae
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 ?_
  filter_upwards [ofReal_targetSurvivalDensity_ae_eq n a T hSlice] with q hq
  by_cases hpos : 0 < targetSurvivalDensity n a T q
  · exact .of_forall fun β => by
      rw [conditionalBetaDensity_def, ENNReal.ofReal_div_of_pos hpos,
        ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
      rfl
  · have hz := le_antisymm (le_of_not_gt hpos) (targetSurvivalDensity_nonneg n a T q)
    have hzero : (fun β => ENNReal.ofReal (diffractiveDensity n a T (β, q))) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff (by fun_prop)).1 (by simpa [hz] using hq.symm)
    filter_upwards [hzero] with β hβ
    simp [hz, hβ]

/-- The quotient kernel is a probability law for marginal-almost every conditioning pair exactly
when the joint density is integrable in β for Lebesgue-almost every conditioning pair. -/
theorem ae_isProbabilityMeasure_conditionalBetaKernel_iff [SigmaFinite ρ] (hac : ρ ≪ volume) :
    (∀ᵐ q ∂(ρ).snd, IsProbabilityMeasure (conditionalBetaKernel n a T q)) ↔
      ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), Integrable (fun β => diffractiveDensity n a T (β, q)) := by
  constructor
  · intro h
    rw [snd_restrict_diffractiveSpectrum n a T hac, ae_withDensity_iff (by fun_prop)] at h
    filter_upwards [h] with q hq
    have hFinite := lintegral_ofReal_ne_top_iff_integrable (μ := volume)
      (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))
    refine hFinite.mp fun htop => ?_
    have hzero : targetSurvivalDensity n a T q = 0 :=
      integral_undef fun hInt => hFinite.mpr hInt htop
    have hprob := hq (htop ▸ ENNReal.top_ne_zero)
    simpa [conditionalBetaKernel_apply, conditionalBetaDensity_def, hzero] using hprob.measure_univ
  · intro hSlice
    rw [snd_restrict_diffractiveSpectrum_of_ae_integrable n a T hac hSlice,
      ae_withDensity_iff (measurable_targetSurvivalDensity n a T).ennreal_ofReal]
    exact .of_forall fun q hq => by
      rw [conditionalBetaKernel_apply]
      exact isProbabilityMeasure_withDensity_conditionalBetaDensity n a T
        (ENNReal.ofReal_pos.mp (bot_lt_iff_ne_bot.mpr hq))

/-- For marginal-almost every (ξ, t), the conditional law of β in the finite, absolutely
continuous physical-region spectrum has density D(β, ξ, t) / ∫ D(b, ξ, t) db. The joint
spectrum is swapped so the conditioning coordinates come first, as required by condKernel. -/
theorem condKernel_ae_eq_withDensity_conditionalBetaDensity [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) :
    ∀ᵐ q ∂(ρ).snd, ((ρ).map Prod.swap).condKernel q =
      volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  have h := compProd_conditionalBetaKernel n a T hac
    (ae_integrable_diffractiveDensity_slice n a T hac)
  rw [← Measure.fst_map_swap] at h
  have hcond := eq_condKernel_of_measure_eq_compProd (conditionalBetaKernel n a T) h.symm
  rw [Measure.fst_map_swap] at hcond
  filter_upwards [hcond] with q hq using hq.symm.trans (conditionalBetaKernel_apply n a T q)

section Normalization

/-- The physical-region joint density divided by the total selected weight. It is a joint
probability density when the spectrum has this density and the total weight is finite and
nonzero. -/
def diffractiveProbabilityDensity (r : ℝ × ℝ × ℝ) : ℝ :=
  diffractiveDensity n a T r / (ρ univ).toReal

/-- The target-survival marginal density divided by the same selected weight as the joint
probability density. The probability interpretation requires finite nonzero total weight. -/
def targetSurvivalProbabilityDensity (q : ℝ × ℝ) : ℝ :=
  targetSurvivalDensity n a T q / (ρ univ).toReal

/-- The jointly normalized density represents the selected spectrum scaled to unit mass. -/
theorem withDensity_diffractiveProbabilityDensity [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    (volume.withDensity fun r => ENNReal.ofReal (diffractiveProbabilityDensity n a T r)) =
      (ρ univ)⁻¹ • ρ := by
  have htop := measure_ne_top ρ univ
  have hpos := ENNReal.toReal_pos h0 htop
  simp_rw [diffractiveProbabilityDensity, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_toReal htop, div_eq_mul_inv, mul_comm _ (ρ univ)⁻¹]
  rw [← withDensity_diffractiveDensity n a T hac]
  exact withDensity_smul _ (by fun_prop)

/-- The target-survival probability density represents the (ξ, t) marginal of the
normalized selected spectrum. -/
theorem withDensity_targetSurvivalProbabilityDensity [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    (volume.withDensity fun q => ENNReal.ofReal (targetSurvivalProbabilityDensity n a T q)) =
      ((ρ univ)⁻¹ • ρ).snd := by
  have htop := measure_ne_top ρ univ
  have hpos := ENNReal.toReal_pos h0 htop
  simp_rw [targetSurvivalProbabilityDensity, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_toReal htop, div_eq_mul_inv, mul_comm _ (ρ univ)⁻¹]
  change _ = ((ρ univ)⁻¹ • ρ).map Prod.snd
  rw [Measure.map_smul _ measurable_snd.aemeasurable]
  change _ = (ρ univ)⁻¹ • (ρ).snd
  rw [snd_restrict_diffractiveSpectrum_of_ae_integrable n a T hac
    (ae_integrable_diffractiveDensity_slice n a T hac)]
  exact withDensity_smul _ (by fun_prop)

/-- The normalized target-survival marginal has total mass one. -/
theorem isProbabilityMeasure_withDensity_targetSurvivalProbabilityDensity [IsFiniteMeasure ρ]
    (hac : ρ ≪ volume) (h0 : ρ univ ≠ 0) :
    IsProbabilityMeasure
      (volume.withDensity fun q => ENNReal.ofReal (targetSurvivalProbabilityDensity n a T q)) := by
  constructor
  rw [withDensity_targetSurvivalProbabilityDensity n a T hac h0, Measure.snd_univ,
    smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top ρ univ)]

/-- Dividing the probability densities cancels their common normalization and recovers
the conditional β density. -/
theorem diffractiveProbabilityDensity_div_targetSurvivalProbabilityDensity [IsFiniteMeasure ρ]
    (h0 : ρ univ ≠ 0) (q : ℝ × ℝ) (β : ℝ) :
    diffractiveProbabilityDensity n a T (β, q) / targetSurvivalProbabilityDensity n a T q =
      conditionalBetaDensity n a T q β := by
  exact div_div_div_cancel_right₀ (ENNReal.toReal_pos h0 (measure_ne_top ρ univ)).ne' _ _

end Normalization

end Spectrum

end EpsilonEridani.Particles.Parton.Diffractive
