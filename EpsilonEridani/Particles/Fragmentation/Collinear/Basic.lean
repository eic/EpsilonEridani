/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Basic
public import EpsilonEridani.Particles.Fragmentation.Correlator.Basic
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.Reciprocal
import EpsilonEridani.Mathematics.MeasureTheory.Measure.MapExtensions

/-!
# Collinear densities from fragmentation spectra

The extraction takes an amplitude `A` and uses its squared norm at the origin as the spectral
weight. For a collinear quark application, supply gauge-dressed quark matrix elements projected
at zero transverse separation, with the constant spin, colour and light-cone rescaling factors
absorbed into the amplitudes. The transverse momentum change of variables from parton to hadron
gives the Jacobian `z²` of equation (41), which combines with the trace factor `1 / z` of (11).
With the constants absorbed, the collinear quark prefactor is therefore `z`, as in equation (16),
when applied to the frequency density at `ω = 1 / z`.

The pushforward to `z` already includes the Jacobian `1 / z²`. Thus the collinear density is
`z ^ 3` times the Radon–Nikodym derivative of the fraction spectrum on `(0, 1]` converted with
`ENNReal.toReal`, which sends infinity to zero. For a frequency spectrum with a Lebesgue
decomposition, the result is the quark weight `z` times the spectral derivative at `1 / z` converted
in the same way, Lebesgue-almost everywhere on `(0, 1]`, including when the spectrum has a
singular component. The bilocal Fourier formula
`FragCorrelator.lightConeProfile_eq_integral_rnDeriv_smul_of_translation` uses the same frequency
density that enters `FragCorrelator.collinearDensity_ae_eq_mul`. It is an identity of totalized
integrals for a σ-finite, absolutely continuous frequency spectrum. Finite spectral mass gives
absolute convergence.
For a finite spectrum with integrable characteristic function, `Collinear.Fourier` expresses
the density by Fourier inversion.
With almost-everywhere measurable frequency, almost-everywhere future-causal recoil and a
square-integrable origin amplitude, any integrable density on `(0, 1]` of the `z ^ 3`-weighted
final-state sums equals the collinear density almost everywhere
(`FragCorrelator.ae_eq_collinearDensity_of_setIntegral_eq`).
The bare transverse reduction is proved in `TransverseReduction` by
`FragCorrelator.transverseIntegratedDensity_ae_eq_collinearDensity`. The two densities agree
almost everywhere on `(0, 1]` under the transverse Fourier inversion and light-cone translation
hypotheses, almost-everywhere measurability of the spectral frequency, integrability of the
squared origin amplitude, and integrability of the profile along
the line of zero transverse separation. To interpret the profile as a convergent final-state sum,
the state pairing must be integrable at almost every separation.
Renormalization and matching to a subtracted TMD remain inputs to the quark application.

The number density `numberMeasure` of the observed hadron is the fraction spectrum with the weight
`z ^ 3`, whether or not it is absolutely continuous. If the fraction spectrum is σ-finite and
absolutely continuous on `(0, 1]`, the collinear density is the Lebesgue density of `numberMeasure`.
The measure `stateNumberMeasure` is the same number density before the final states are grouped by
fraction.

See Metz and Vossen, *Parton fragmentation functions*, Prog. Part. Nucl. Phys. 91 (2016)
136–202, arXiv:1607.02521, equations (8), (11), (13), (16) and (41).
-/

public section

noncomputable section

open MeasureTheory Lorentz.Vector Set
open scoped ENNReal

namespace EpsilonEridani.Particles.Fragmentation
namespace FragCorrelator

variable {Hadron Flavor X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (K : FragCorrelator Hadron Flavor) (μ : Measure X) (r : X → Lorentz.Vector)
    (A : FragCorrelator Hadron Flavor → ℝ → X → E)

/-- If the frequency spectrum has a Lebesgue decomposition, is absolutely continuous, and is
concentrated on `[1, ∞)`, the fraction spectrum has a density relative to Lebesgue measure on
`(0, 1]`. The formula includes the Jacobian for the reciprocal of the light-cone frequency. -/
theorem fractionMeasure_eq_withDensity
    (hω : ∀ᵐ ω ∂K.spectralMeasure μ r A, 1 ≤ ω)
    [(K.spectralMeasure μ r A).HaveLebesgueDecomposition volume]
    (hac : K.spectralMeasure μ r A ≪ volume) :
    K.fractionMeasure μ r A = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * (K.spectralMeasure μ r A).rnDeriv volume z⁻¹) := by
  rw [K.fractionMeasure_def]
  exact map_inv_eq_withDensity_of_ae_one_le hac hω

/-- An absolutely continuous frequency spectrum supported on `[1, ∞)` yields an absolutely
continuous fraction spectrum on the physical interval. -/
theorem fractionMeasure_absolutelyContinuous
    (hω : ∀ᵐ ω ∂K.spectralMeasure μ r A, 1 ≤ ω)
    (hac : K.spectralMeasure μ r A ≪ volume) :
    K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [K.fractionMeasure_def]
  have h := ((hac.map measurable_inv).trans
    quasiMeasurePreserving_inv_volume.absolutelyContinuous).restrict (Ioc (0 : ℝ) 1)
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioc_map_inv_of_ae_one_le hω)] at h

/-- For a square-integrable amplitude with almost-everywhere measurable frequency and
almost-everywhere future-causal recoil, the fraction spectrum is absolutely continuous on
`(0, 1]` if the `z ^ 3`-weighted final-state sums vanish on every Lebesgue-null set of fractions.
Future causality ensures positive fractions, so the weighted test detects every state of
nonzero weight. -/
theorem fractionMeasure_absolutelyContinuous_of_setIntegral_eq_zero
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ) (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x))
    (hA : MemLp (A K 0) 2 μ)
    (hnull : ∀ t, MeasurableSet t → volume (t ∩ Ioc (0 : ℝ) 1) = 0 →
      ∫ x in (fun x => K.fraction (r x)) ⁻¹' t, ‖A K 0 x‖ ^ 2 * K.fraction (r x) ^ 3 ∂μ = 0) :
    K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1) := by
  refine Measure.AbsolutelyContinuous.mk fun t ht hvol => ?_
  rw [Measure.restrict_apply ht] at hvol
  have hint : Integrable (fun x => ‖A K 0 x‖ ^ 2 * K.fraction (r x) ^ 3) μ := by
    simpa only [smul_eq_mul, mul_comm] using
      K.integrable_fraction_pow_smul μ r hr hX hA.norm.integrable_sq 3
  have hpos : ∀ᵐ x ∂μ.restrict ((fun x => K.fraction (r x)) ⁻¹' t), 0 < K.fraction (r x) :=
    ae_restrict_of_ae (hX.mono fun x hx => (K.fraction_mem_Ioc hx).1)
  have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae
    (hpos.mono fun x hx => by positivity) hint.integrableOn).1 (hnull t ht hvol)
  -- The weight `z ^ 3` is positive, so the amplitude itself vanishes on these final states.
  rw [K.fractionMeasure_apply μ r A hr ht]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hzero, hpos] with x hx hz
  have hA0 : A K 0 x = 0 := by simpa [hz.ne'] using hx
  simp [stateWeight_def, hA0]

/-- The fraction spectrum's Radon–Nikodym derivative converted with `ENNReal.toReal`, weighted
by `z ^ 3` on `(0, 1]` and extended by zero. The quark interpretation uses projected and
normalized collinear input. -/
def collinearDensity (z : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator
    (fun y => y ^ 3 *
      ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) y).toReal) z

/-- The collinear density as an indicator on the physical interval. -/
theorem collinearDensity_def :
    K.collinearDensity μ r A = (Ioc (0 : ℝ) 1).indicator (fun z => z ^ 3 *
      ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal) := (rfl)

/-- The collinear density depends on the amplitude only through the weights of almost all final
states. The two amplitudes may take values in different spaces. -/
theorem collinearDensity_congr_stateWeight {E' : Type*} [NormedAddCommGroup E']
    {A : FragCorrelator Hadron Flavor → ℝ → X → E} {A' : FragCorrelator Hadron Flavor → ℝ → X → E'}
    (h : K.stateWeight A =ᵐ[μ] K.stateWeight A') :
    K.collinearDensity μ r A = K.collinearDensity μ r A' := by
  simp only [collinearDensity_def, K.fractionMeasure_congr_stateWeight μ r h]

/-- On the physical interval the fraction spectrum's Radon–Nikodym derivative is converted
with `ENNReal.toReal` before weighting by `z ^ 3`. -/
@[simp]
theorem collinearDensity_of_mem {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    K.collinearDensity μ r A z =
      z ^ 3 * ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal := by
  rw [K.collinearDensity_def, indicator_of_mem hz]

/-- The density vanishes outside the physical interval. -/
@[simp]
theorem collinearDensity_of_notMem {z : ℝ} (hz : z ∉ Ioc (0 : ℝ) 1) :
    K.collinearDensity μ r A z = 0 := by
  rw [K.collinearDensity_def, indicator_of_notMem hz]

/-- The collinear representative is measurable in the observed fraction. -/
@[fun_prop]
theorem measurable_collinearDensity : Measurable (K.collinearDensity μ r A) := by
  rw [K.collinearDensity_def]
  exact ((measurable_id.pow_const 3).mul (Measure.measurable_rnDeriv _ _).ennreal_toReal).indicator
    measurableSet_Ioc

/-- The positive spectral measure gives a pointwise nonnegative representative. -/
theorem collinearDensity_nonneg (z : ℝ) : 0 ≤ K.collinearDensity μ r A z := by
  by_cases hz : z ∈ Ioc (0 : ℝ) 1
  · rw [K.collinearDensity_of_mem μ r A hz]
    exact mul_nonneg (pow_nonneg hz.1.le _) ENNReal.toReal_nonneg
  · simp [hz]

/-- Correlators indexed by observed species, parton flavour and scale give a family satisfying
the support and nonnegativity conditions of the collinear fragmentation interface. -/
theorem assumptions_collinearDensity {H F : Type}
    (C : H → F → ℝ → FragCorrelator H F) (m : H → F → ℝ → Measure X)
    (p : H → F → ℝ → X → Lorentz.Vector) (B : FragCorrelator H F → ℝ → X → E) :
    Assumptions (fun h i z Q => (C h i Q).collinearDensity (m h i Q) (p h i Q) B z) where
  support h i z Q hz := (C h i Q).collinearDensity_of_notMem _ _ _ (by grind)
  nonneg h i z Q _ _ := (C h i Q).collinearDensity_nonneg _ _ _ z

/-- If the frequency spectrum has a Lebesgue decomposition relative to Lebesgue measure,
then almost everywhere on `(0, 1]` the collinear density is the spectral
Radon–Nikodym derivative at `1 / z` converted with `ENNReal.toReal` and multiplied by the
collinear quark prefactor `z`. The conversion sends infinity to zero. -/
theorem collinearDensity_ae_eq_mul
    [(K.spectralMeasure μ r A).HaveLebesgueDecomposition volume] :
    K.collinearDensity μ r A =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun z => z * ((K.spectralMeasure μ r A).rnDeriv volume z⁻¹).toReal := by
  have h := rnDeriv_map_inv_restrict (ν := K.spectralMeasure μ r A)
    (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
  rw [← K.fractionMeasure_def] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with z hz hmem
  rw [K.collinearDensity_of_mem μ r A hmem, hz, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [hmem.1.ne']

/-- The number density of the observed hadron as a measure in its momentum fraction: the fraction
spectrum with the collinear quark weight `z ^ 3`. If the fraction spectrum is σ-finite and
absolutely continuous on `(0, 1]`, its Lebesgue density there is `collinearDensity`
(`numberMeasure_eq_withDensity_collinearDensity`). -/
def numberMeasure : Measure ℝ :=
  (K.fractionMeasure μ r A).withDensity fun z => ENNReal.ofReal (z ^ 3)

theorem numberMeasure_def : K.numberMeasure μ r A =
    (K.fractionMeasure μ r A).withDensity fun z => ENNReal.ofReal (z ^ 3) := (rfl)

/-- The number density is concentrated on positive fractions, because its weight `z ^ 3` removes the
others. -/
theorem ae_pos_numberMeasure : ∀ᵐ z ∂K.numberMeasure μ r A, 0 < z := by
  rw [numberMeasure_def, ae_withDensity_iff (by fun_prop)]
  refine ae_of_all _ fun z hz => ?_
  rwa [ne_eq, ENNReal.ofReal_eq_zero, not_le, Odd.pow_pos_iff (by decide)] at hz

/-- The number density of the observed hadron as a measure on the final states: each state counts
with its weight times the collinear quark weight `z ^ 3` at its fraction. With almost-everywhere
measurable frequency and state weights, its pushforward under the fraction map is
`numberMeasure` (`numberMeasure_eq_map`). -/
def stateNumberMeasure : Measure X :=
  μ.withDensity fun x => (K.stateWeight A x : ℝ≥0∞) * ENNReal.ofReal (K.fraction (r x) ^ 3)

theorem stateNumberMeasure_def : K.stateNumberMeasure μ r A =
    μ.withDensity fun x =>
      (K.stateWeight A x : ℝ≥0∞) * ENNReal.ofReal (K.fraction (r x) ^ 3) := (rfl)

/-- The number density on the final states depends on the amplitude only through the weights of
almost all final states. The two amplitudes may take values in different spaces. -/
theorem stateNumberMeasure_congr_stateWeight {E' : Type*} [NormedAddCommGroup E']
    {A : FragCorrelator Hadron Flavor → ℝ → X → E} {A' : FragCorrelator Hadron Flavor → ℝ → X → E'}
    (h : K.stateWeight A =ᵐ[μ] K.stateWeight A') :
    K.stateNumberMeasure μ r A = K.stateNumberMeasure μ r A' := by
  rw [stateNumberMeasure_def, stateNumberMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- The weighted number measure on final states is absolutely continuous with respect to the
underlying state measure. -/
theorem stateNumberMeasure_absolutelyContinuous : K.stateNumberMeasure μ r A ≪ μ := by
  rw [stateNumberMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- The number of observed hadrons in a null-measurable set of final states is the weighted sum
over the final states in that set. -/
theorem stateNumberMeasure_apply {t : Set X} (ht : NullMeasurableSet t μ) :
    K.stateNumberMeasure μ r A t =
      ∫⁻ x in t, (K.stateWeight A x : ℝ≥0∞) * ENNReal.ofReal (K.fraction (r x) ^ 3) ∂μ := by
  rw [stateNumberMeasure_def, withDensity_apply₀ _ ht]

private theorem aemeasurable_stateWeight_mul (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) :
    AEMeasurable (fun x =>
      (K.stateWeight A x : ℝ≥0∞) * ENNReal.ofReal (K.fraction (r x) ^ 3)) μ := by
  exact hA.coe_nnreal_ennreal.mul
    ((K.aemeasurable_fraction_comp hr).pow_const 3).ennreal_ofReal

/-- Lower integration against the number density on the final states is the weighted lower
integral over them when the frequency and state weights are almost everywhere measurable. -/
theorem lintegral_stateNumberMeasure (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) {f : X → ℝ≥0∞} :
    ∫⁻ x, f x ∂K.stateNumberMeasure μ r A =
      ∫⁻ x, (K.stateWeight A x : ℝ≥0∞) * ENNReal.ofReal (K.fraction (r x) ^ 3) * f x ∂μ := by
  rw [stateNumberMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ
    (K.aemeasurable_stateWeight_mul μ r A hr hA)
    (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) f]
  simp only [Pi.mul_apply]

/-- The number density in the fraction is the pushforward of the number density on the final
states when the frequency and state weights are almost everywhere measurable. -/
theorem numberMeasure_eq_map (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) :
    K.numberMeasure μ r A =
      (K.stateNumberMeasure μ r A).map fun x => K.fraction (r x) := by
  have hf := K.aemeasurable_fraction_comp hr
  rw [numberMeasure_def, K.fractionMeasure_eq_map μ r A hr,
    ← Measure.map_withDensity_comp (hf.mono_ac (withDensity_absolutelyContinuous _ _))
      (by fun_prop), Function.comp_def,
    ← withDensity_mul₀ hA.coe_nnreal_ennreal (hf.pow_const 3).ennreal_ofReal,
    stateNumberMeasure_def, Pi.mul_def]

/-- Lower integration of an almost everywhere measurable test function against the number density
is a lower integral over the final states when frequency and state weights are almost everywhere
measurable. -/
theorem lintegral_numberMeasure (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (K.numberMeasure μ r A)) :
    ∫⁻ z, f z ∂K.numberMeasure μ r A =
      ∫⁻ x, (K.stateWeight A x : ℝ≥0∞) * ENNReal.ofReal (K.fraction (r x) ^ 3) *
        f (K.fraction (r x)) ∂μ := by
  have hz := K.aemeasurable_fraction_comp hr
  rw [K.numberMeasure_eq_map μ r A hr hA] at hf ⊢
  rw [lintegral_map' hf
    (hz.mono_ac (K.stateNumberMeasure_absolutelyContinuous μ r A)),
    K.lintegral_stateNumberMeasure μ r A hr hA]

/-- The number of observed hadrons with momentum fraction in a measurable set is the weighted sum
over the final states whose fraction lies in that set, assuming almost-everywhere measurable
frequency and state weights. -/
theorem numberMeasure_apply (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) {t : Set ℝ} (ht : MeasurableSet t) :
    K.numberMeasure μ r A t =
      ∫⁻ x in (fun x => K.fraction (r x)) ⁻¹' t,
        (K.stateWeight A x : ℝ≥0∞) * ENNReal.ofReal (K.fraction (r x) ^ 3) ∂μ := by
  have hf := K.aemeasurable_fraction_comp hr
  rw [K.numberMeasure_eq_map μ r A hr hA, Measure.map_apply_of_aemeasurable
      (hf.mono_ac (K.stateNumberMeasure_absolutelyContinuous μ r A)) ht,
    K.stateNumberMeasure_apply μ r A (hf.nullMeasurableSet_preimage ht)]

/-- For an absolutely continuous, σ-finite fraction spectrum, the collinear density is the Lebesgue
density of the number density of the observed hadron on `(0, 1]`. -/
theorem numberMeasure_eq_withDensity_collinearDensity
    [SigmaFinite (K.fractionMeasure μ r A)]
    (hac : K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1)) :
    K.numberMeasure μ r A = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      fun z => ENNReal.ofReal (K.collinearDensity μ r A z) := by
  rw [numberMeasure_def]
  nth_rw 1 [← Measure.withDensity_rnDeriv_eq _ _ hac]
  rw [← withDensity_mul _ (Measure.measurable_rnDeriv _ _) (by fun_prop)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    Measure.rnDeriv_lt_top (K.fractionMeasure μ r A) (volume.restrict (Ioc (0 : ℝ) 1))]
    with z hz htop
  rw [Pi.mul_apply, K.collinearDensity_of_mem μ r A hz, ENNReal.ofReal_mul (pow_nonneg hz.1.le 3),
    ENNReal.ofReal_toReal htop.ne, mul_comm]

/-- For an absolutely continuous, σ-finite fraction spectrum, lower integration against the
collinear density on `(0, 1]` is lower integration against the number density of the observed
hadron. -/
theorem setLIntegral_collinearDensity_mul
    [SigmaFinite (K.fractionMeasure μ r A)]
    (hac : K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1))
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioc (0 : ℝ) 1))) :
    ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (K.collinearDensity μ r A z) * f z =
      ∫⁻ z, f z ∂K.numberMeasure μ r A := by
  rw [K.numberMeasure_eq_withDensity_collinearDensity μ r A hac,
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hf]
  simp only [Pi.mul_apply]

private theorem collinearDensity_smul_eq {F : Type*} [MulAction ℝ F]
    {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (c : F) :
    K.collinearDensity μ r A z • c =
      ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal •
        (z ^ 3 • c) := by
  rw [K.collinearDensity_of_mem μ r A hz, ← mul_smul, mul_comm]

section Integration

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ)
    [SigmaFinite (K.fractionMeasure μ r A)]
    (hac : K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1))
    {f : ℝ → F} (hf : AEStronglyMeasurable f (K.fractionMeasure μ r A))

include hr hA hac hf in
/-- Integrability against the collinear density is equivalent to integrability over final
states with the test function weighted by the cube of the observed fraction. This requires
almost-everywhere measurable frequency and state weights, a σ-finite fraction spectrum
absolutely continuous with respect to Lebesgue measure on `(0, 1]`, and a test function that is
almost everywhere strongly measurable for that spectrum. -/
theorem integrableOn_collinearDensity_smul_iff :
    IntegrableOn (fun z => K.collinearDensity μ r A z • f z) (Ioc (0 : ℝ) 1) ↔
      Integrable
        (fun x => ‖A K 0 x‖ ^ 2 • (K.fraction (r x) ^ 3 • f (K.fraction (r x)))) μ := by
  calc
    _ ↔ IntegrableOn (fun z =>
        ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal •
          (z ^ 3 • f z)) (Ioc (0 : ℝ) 1) volume :=
      integrableOn_congr_fun (fun z hz => K.collinearDensity_smul_eq μ r A hz (f z))
        measurableSet_Ioc
    _ ↔ Integrable (fun z => z ^ 3 • f z) (K.fractionMeasure μ r A) :=
      integrable_rnDeriv_smul_iff hac
    _ ↔ _ := K.integrable_fractionMeasure_iff μ r A hr hA
      ((measurable_id.pow_const 3).aestronglyMeasurable.smul hf)

include hr hA hac hf in
/-- Integration against the collinear density is a final-state sum with the test function
weighted by the cube of the observed fraction. This requires almost-everywhere measurable
frequency and state weights, a σ-finite fraction spectrum absolutely continuous with respect to
Lebesgue measure on `(0, 1]`, and a test function that is almost everywhere strongly measurable
for that spectrum. -/
theorem setIntegral_collinearDensity_smul :
    ∫ z in Ioc (0 : ℝ) 1, K.collinearDensity μ r A z • f z =
      ∫ x, ‖A K 0 x‖ ^ 2 • (K.fraction (r x) ^ 3 • f (K.fraction (r x))) ∂μ := by
  calc
    _ = ∫ z in Ioc (0 : ℝ) 1,
        ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal •
          (z ^ 3 • f z) :=
      setIntegral_congr_fun measurableSet_Ioc
        (fun z hz => K.collinearDensity_smul_eq μ r A hz (f z))
    _ = ∫ z, z ^ 3 • f z ∂K.fractionMeasure μ r A :=
      integral_rnDeriv_smul hac
    _ = _ := K.integral_fractionMeasure μ r A hr hA
      ((measurable_id.pow_const 3).aestronglyMeasurable.smul hf)

include hr hA hac in
/-- The collinear density integrated over the fractions in a measurable set `t` is the final-state
sum over the states with fraction in `t`, weighted by the cube of the observed fraction. This
requires almost-everywhere measurable frequency and state weights and a σ-finite fraction
spectrum absolutely continuous with respect to Lebesgue measure on `(0, 1]`. -/
theorem setIntegral_inter_collinearDensity {t : Set ℝ} (ht : MeasurableSet t) :
    ∫ z in t ∩ Ioc (0 : ℝ) 1, K.collinearDensity μ r A z =
      ∫ x in (fun x => K.fraction (r x)) ⁻¹' t, ‖A K 0 x‖ ^ 2 * K.fraction (r x) ^ 3 ∂μ := by
  calc ∫ z in t ∩ Ioc 0 1, K.collinearDensity μ r A z
      = ∫ z in Ioc 0 1, K.collinearDensity μ r A z • t.indicator (fun _ => (1 : ℝ)) z := by
        rw [inter_comm, ← setIntegral_indicator ht]
        congr with z
        by_cases hz : z ∈ t <;> simp [hz]
    _ = ∫ x, ‖A K 0 x‖ ^ 2 • K.fraction (r x) ^ 3 •
          t.indicator (fun _ => (1 : ℝ)) (K.fraction (r x)) ∂μ :=
        K.setIntegral_collinearDensity_smul μ r A hr hA hac
          (measurable_const.indicator ht).aestronglyMeasurable
    _ = _ := by
        rw [← integral_indicator₀ ((K.aemeasurable_fraction_comp hr).nullMeasurableSet_preimage ht)]
        congr with x
        by_cases hx : K.fraction (r x) ∈ t <;> simp [hx]

end Integration

/-- **A density of the final-state sums is the collinear density.** Assume almost-everywhere
measurable frequency, almost-everywhere future-causal recoil and a square-integrable origin
amplitude.
An integrable function `f` on `(0, 1]` whose integral over `t ∩ (0, 1]` is the `z ^ 3`-weighted
final-state sum over the states with fraction in `t`, for every measurable `t`, agrees almost
everywhere on `(0, 1]` with `collinearDensity`. The function may be real or complex. -/
theorem ae_eq_collinearDensity_of_setIntegral_eq {𝕜 : Type*} [RCLike 𝕜]
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ) (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x))
    (hA : MemLp (A K 0) 2 μ) {f : ℝ → 𝕜} (hf : IntegrableOn f (Ioc 0 1))
    (hdens : ∀ t, MeasurableSet t → ∫ z in t ∩ Ioc (0 : ℝ) 1, f z =
      ((∫ x in (fun x => K.fraction (r x)) ⁻¹' t,
        ‖A K 0 x‖ ^ 2 * K.fraction (r x) ^ 3 ∂μ : ℝ) : 𝕜)) :
    f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun z => (K.collinearDensity μ r A z : 𝕜) := by
  have hw := K.aemeasurable_stateWeight μ A hA.aestronglyMeasurable
  have := K.isFiniteMeasure_fractionMeasure_of_memLp μ r A hr hA
  have hac : K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1) :=
    K.fractionMeasure_absolutelyContinuous_of_setIntegral_eq_zero μ r A hr hX hA
      fun t ht hvol => by
        rw [← RCLike.ofReal_eq_zero (K := 𝕜), ← hdens t ht, setIntegral_measure_zero _ hvol]
  have hD : IntegrableOn (K.collinearDensity μ r A) (Ioc 0 1) := by
    simpa using (K.integrableOn_collinearDensity_smul_iff μ r A hr hw hac
      (f := fun _ => (1 : ℝ)) aestronglyMeasurable_const).2
      (by simpa [mul_comm] using
        K.integrable_fraction_pow_smul μ r hr hX hA.norm.integrable_sq 3)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf hD.ofReal fun t ht _ => ?_
  rw [Measure.restrict_restrict ht, hdens t ht, integral_ofReal,
    K.setIntegral_inter_collinearDensity μ r A hr hw hac ht]

/-- The `n`-th moment of a collinear fragmentation family is the final-state sum weighted
by the `(n + 3)`-rd power of the observed fraction. This requires almost-everywhere measurable
frequency and state weights and a σ-finite fraction spectrum absolutely continuous with respect
to Lebesgue measure on `(0, 1]`. -/
theorem zMoment_collinearDensity {H F : Type}
    (C : H → F → ℝ → FragCorrelator H F) (m : H → F → ℝ → Measure X)
    (p : H → F → ℝ → X → Lorentz.Vector) (B : FragCorrelator H F → ℝ → X → E)
    (n : ℕ) (h : H) (i : F) (Q : ℝ)
    (hr : AEMeasurable (fun x => (C h i Q).frequency (p h i Q x)) (m h i Q))
    (hB : AEMeasurable ((C h i Q).stateWeight B) (m h i Q))
    [SigmaFinite ((C h i Q).fractionMeasure (m h i Q) (p h i Q) B)]
    (hac : (C h i Q).fractionMeasure (m h i Q) (p h i Q) B ≪
      volume.restrict (Ioc (0 : ℝ) 1)) :
    zMoment (fun h i z Q => (C h i Q).collinearDensity (m h i Q) (p h i Q) B z) n h i Q =
      ∫ x, ‖B (C h i Q) 0 x‖ ^ 2 * (C h i Q).fraction (p h i Q x) ^ (n + 3) ∂m h i Q := by
  simpa only [zMoment, integral_Icc_eq_integral_Ioc, smul_eq_mul, ← pow_add, Nat.add_comm 3 n,
    mul_comm] using (C h i Q).setIntegral_collinearDensity_smul (m h i Q) (p h i Q) B hr hB hac
      (f := fun z => z ^ n) (by fun_prop)

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
