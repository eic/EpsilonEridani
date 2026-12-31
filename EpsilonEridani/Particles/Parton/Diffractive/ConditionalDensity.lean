/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.Diffractive.Correlator
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.Probability.Kernel.Disintegration.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Conditional parton density in diffractive scattering

For a fixed parton amplitude and target selection, integrating the joint diffractive density
in `β` gives the target-survival marginal in `(ξ, t)`. At a positive marginal density, dividing
by it gives a probability density in `β`. For a finite, absolutely continuous spectrum on
the physical region, this quotient gives the conditional law for marginal-almost every
`(ξ, t)`. It uses Tau Ceti's
`MeasureTheory.Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod`.

These densities come from squared matrix elements in the physical scheme, at a fixed flavour
and scale. The marginal uses the same parton weight as the joint density and can be unnormalised.
The conditional law is unchanged by a common positive normalisation of that weight.

## References

* A. Berera and D. E. Soper, *Behavior of diffractive parton distribution functions*,
  Phys. Rev. D **53** (1996) 6162.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.Diffractive

open MeasureTheory Set
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  {P : Lorentz.Vector} {maxSqMass : ℝ} {μ : Measure Ω} {p : Ω → Lorentz.Vector}
  (n : Lorentz.Vector) (a : Ω → E) (T : TargetSelection P maxSqMass μ p)

/-- The target-survival density at `q = (ξ, t)`, with the same squared matrix element as the
joint diffractive density and with the parton fraction `β` integrated out. -/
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

section Spectrum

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
    [IsFiniteMeasure ((diffractiveSpectrum n a T).restrict diffractiveRegion)]
    (hac : (diffractiveSpectrum n a T).restrict diffractiveRegion ≪ volume) :
    (fun q => ENNReal.ofReal (targetSurvivalDensity n a T q)) =ᵐ[volume]
      (fun q => ∫⁻ β : ℝ, ENNReal.ofReal (diffractiveDensity n a T (β, q))) := by
  have hInt : Integrable (diffractiveDensity n a T) := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (measurable_diffractiveDensity n a T).aestronglyMeasurable
      (.of_forall (diffractiveDensity_nonneg n a T))).mp ?_
    rw [← isFiniteMeasure_withDensity_iff, withDensity_diffractiveDensity n a T hac]
    infer_instance
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)] at hInt
  filter_upwards [hInt.prod_left_ae] with q hq
  rw [targetSurvivalDensity_def]
  exact ofReal_integral_eq_lintegral_ofReal hq
    (.of_forall fun β => diffractiveDensity_nonneg n a T (β, q))

/-- The marginal of the finite physical-region spectrum in `(ξ, t)` has the target-survival
density whenever the physical-region spectrum is absolutely continuous. -/
theorem snd_restrict_diffractiveSpectrum
    [IsFiniteMeasure ((diffractiveSpectrum n a T).restrict diffractiveRegion)]
    (hac : (diffractiveSpectrum n a T).restrict diffractiveRegion ≪ volume) :
    ((diffractiveSpectrum n a T).restrict diffractiveRegion).snd =
      volume.withDensity fun q => ENNReal.ofReal (targetSurvivalDensity n a T q) := by
  have h : Measurable (fun r : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (diffractiveDensity n a T r.swap)) :=
    ((measurable_diffractiveDensity n a T).comp measurable_swap).ennreal_ofReal
  rw [← Measure.fst_map_swap, map_swap_eq_withDensity_diffractiveDensity n a T hac,
    Measure.fst_withDensity_prod h.aemeasurable]
  exact withDensity_congr_ae (ofReal_targetSurvivalDensity_ae_eq n a T hac).symm

/-- For marginal-almost every `(ξ, t)`, the conditional law of `β` in the finite, absolutely
continuous physical-region spectrum has density `D(β, ξ, t) / ∫ D(b, ξ, t) db`. The joint
spectrum is swapped so the conditioning coordinates come first, as required by `condKernel`. -/
theorem condKernel_ae_eq_withDensity_conditionalBetaDensity
    [IsFiniteMeasure ((diffractiveSpectrum n a T).restrict diffractiveRegion)]
    (hac : (diffractiveSpectrum n a T).restrict diffractiveRegion ≪ volume) :
    ∀ᵐ q ∂((diffractiveSpectrum n a T).restrict diffractiveRegion).snd,
      (((diffractiveSpectrum n a T).restrict diffractiveRegion).map Prod.swap).condKernel q =
        volume.withDensity fun β => ENNReal.ofReal (conditionalBetaDensity n a T q β) := by
  have hcond := Measure.condKernel_ae_eq_withDensity_of_eq_withDensity_prod
    (map_swap_eq_withDensity_diffractiveDensity n a T hac)
    (((measurable_diffractiveDensity n a T).comp measurable_swap).ennreal_ofReal.aemeasurable)
  rw [Measure.fst_map_swap] at hcond
  have hmarg := snd_restrict_diffractiveSpectrum n a T hac
  have habs : ((diffractiveSpectrum n a T).restrict diffractiveRegion).snd ≪ volume :=
    hmarg.symm ▸ withDensity_absolutelyContinuous _ _
  have hpos : ∀ᵐ q ∂((diffractiveSpectrum n a T).restrict diffractiveRegion).snd,
      0 < targetSurvivalDensity n a T q := by
    rw [hmarg, ae_withDensity_iff (measurable_targetSurvivalDensity n a T).ennreal_ofReal]
    exact .of_forall fun _ h => ENNReal.ofReal_pos.mp (bot_lt_iff_ne_bot.mpr h)
  filter_upwards [hcond, habs.ae_le (ofReal_targetSurvivalDensity_ae_eq n a T hac), hpos]
    with q hq hmass hq_pos
  rw [hq]
  congr 1
  funext β
  rw [conditionalBetaDensity_def, ENNReal.ofReal_div_of_pos hq_pos, hmass]
  rfl

end Spectrum

end EpsilonEridani.Particles.Parton.Diffractive
