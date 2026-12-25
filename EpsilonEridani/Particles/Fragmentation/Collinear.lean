/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Basic
public import EpsilonEridani.Particles.Fragmentation.Correlator
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Collinear densities from fragmentation spectra

The collinear quark projection uses zero transverse field separation, as appropriate after
transverse momentum integration. We start with the projected amplitudes of
`FragCorrelator.lightConeProfile` at that separation. The normalization of the amplitudes
includes the constant spin and colour factors and the constant from rescaling the light-cone
separation. With these factors absorbed, the quark projection has the prefactor `1 / z` when
applied to the frequency density at `ω = 1 / z`.

The pushforward to `z` already includes the Jacobian `1 / z²`. Thus the collinear density is
`z` times the Radon–Nikodym derivative of the fraction spectrum on `(0, 1]`. Absolute continuity
and σ-finiteness of the frequency spectrum are analytic hypotheses for this extraction.
Applying the result in a renormalization scheme requires a positive spectral representation
in that scheme.

See Metz and Vossen, *Parton fragmentation functions*, Prog. Part. Nucl. Phys. 91 (2016)
136–202, arXiv:1607.02521, equations (8), (11), (13) and (41).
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

/-- The density of the fraction spectrum relative to Lebesgue measure on `(0, 1]`, including
the Jacobian for the reciprocal of the light-cone frequency. -/
theorem fractionMeasure_eq_withDensity
    (hr : Measurable fun x => K.frequency (r x))
    (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x))
    [SigmaFinite (K.spectralMeasure μ r A)]
    (hac : K.spectralMeasure μ r A ≪ volume) :
    K.fractionMeasure μ r A = (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      (fun z => ENNReal.ofReal (z ^ 2)⁻¹ * (K.spectralMeasure μ r A).rnDeriv volume z⁻¹) := by
  let ν := K.spectralMeasure μ r A
  have himage : (fun z : ℝ => z⁻¹) '' Ioc 0 1 = Ici 1 := by
    ext ω
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact one_le_inv_iff₀.mpr hz
    · intro hω
      exact ⟨ω⁻¹, one_le_inv_iff₀.mp (by simpa using hω : 1 ≤ (ω⁻¹)⁻¹), inv_inv ω⟩
  have hν : (volume.restrict (Ici (1 : ℝ))).withDensity (ν.rnDeriv volume) = ν := by
    rw [← restrict_withDensity measurableSet_Ici, Measure.withDensity_rnDeriv_eq _ _ hac]
    exact Measure.restrict_eq_self_of_ae_mem (K.ae_one_le_spectralMeasure μ r A hr hX)
  -- Push the proposed density back to frequency space, then use involutivity of inversion.
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := ν.rnDeriv volume) measurableSet_Ioc
    (fun z (hz : z ∈ Ioc (0 : ℝ) 1) => (hasDerivAt_inv hz.1.ne').hasDerivWithinAt)
    (fun _ _ _ _ h => inv_injective h)
  rw [himage, hν] at hmap
  simp only [abs_neg, abs_inv, abs_sq] at hmap
  have hinv : (fun z : ℝ => z⁻¹) ∘ (fun z : ℝ => z⁻¹) = id := funext inv_inv
  calc
    K.fractionMeasure μ r A = ν.map (fun ω : ℝ => ω⁻¹) := K.fractionMeasure_def μ r A
    _ = _ := by
      conv_lhs => rw [← hmap, Measure.map_map measurable_inv measurable_inv, hinv, Measure.map_id]

/-- The collinear quark density obtained from the positive fraction spectrum, with the
light-cone projection normalization and a pointwise zero extension. -/
def collinearDensity (z : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator
    (fun y => y * ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) y).toReal)
    z

/-- On the physical interval the normalization is multiplication by one power of `z`. -/
@[simp]
theorem collinearDensity_of_mem {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    K.collinearDensity μ r A z =
      z * ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal :=
  indicator_of_mem hz _

/-- The density vanishes outside the physical interval. -/
@[simp]
theorem collinearDensity_of_notMem {z : ℝ} (hz : z ∉ Ioc (0 : ℝ) 1) :
    K.collinearDensity μ r A z = 0 :=
  indicator_of_notMem hz _

/-- The collinear representative is measurable in the observed fraction. -/
@[fun_prop]
theorem measurable_collinearDensity : Measurable (K.collinearDensity μ r A) := by
  unfold collinearDensity
  exact (measurable_id.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal).indicator
    measurableSet_Ioc

/-- The positive spectral measure gives a pointwise nonnegative representative. -/
theorem collinearDensity_nonneg (z : ℝ) : 0 ≤ K.collinearDensity μ r A z := by
  by_cases hz : z ∈ Ioc (0 : ℝ) 1
  · rw [K.collinearDensity_of_mem μ r A hz]
    exact mul_nonneg hz.1.le ENNReal.toReal_nonneg
  · simp [hz]

/-- Correlators indexed by observed species, parton flavour and scale give a family satisfying
the support and nonnegativity conditions of the collinear fragmentation interface. -/
theorem assumptions_collinearDensity {H F : Type}
    (C : H → F → ℝ → FragCorrelator H F) (m : H → F → ℝ → Measure X)
    (p : H → F → ℝ → X → Lorentz.Vector) (B : FragCorrelator H F → ℝ → X → E) :
    Assumptions (fun h i z Q => (C h i Q).collinearDensity (m h i Q) (p h i Q) B z) where
  support h i z Q hz := (C h i Q).collinearDensity_of_notMem _ _ _ (by grind)
  nonneg h i z Q _ _ := (C h i Q).collinearDensity_nonneg _ _ _ z

/-- In frequency coordinates the collinear density is the projected spectral density at
`1 / z` multiplied by the quark prefactor `1 / z`. -/
theorem collinearDensity_ae_eq_inv_mul
    (hr : Measurable fun x => K.frequency (r x))
    (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x))
    [SigmaFinite (K.spectralMeasure μ r A)]
    (hac : K.spectralMeasure μ r A ≪ volume) :
    K.collinearDensity μ r A =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun z => z⁻¹ * ((K.spectralMeasure μ r A).rnDeriv volume z⁻¹).toReal := by
  have h := Measure.rnDeriv_withDensity (volume.restrict (Ioc (0 : ℝ) 1))
    (f := fun z => ENNReal.ofReal (z ^ 2)⁻¹ * (K.spectralMeasure μ r A).rnDeriv volume z⁻¹)
    (by fun_prop)
  rw [← K.fractionMeasure_eq_withDensity μ r A hr hX hac] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with z hz hmem
  rw [K.collinearDensity_of_mem μ r A hmem, hz, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have hz0 : z ≠ 0 := hmem.1.ne'
  rw [← mul_assoc, pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]

private theorem mul_collinearDensity_eq {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (c : ℝ) :
    c * K.collinearDensity μ r A z =
      ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal *
        (z * c) := by
  rw [K.collinearDensity_of_mem μ r A hz]
  ring

section Integration

variable (hr : Measurable fun x => K.frequency (r x))
    (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x))
    (hA : AEMeasurable (K.stateWeight A) μ)
    [SigmaFinite (K.spectralMeasure μ r A)]
    (hac : K.spectralMeasure μ r A ≪ volume) {f : ℝ → ℝ} (hf : Measurable f)

private theorem sigmaFinite_fractionMeasure : SigmaFinite (K.fractionMeasure μ r A) := by
  rw [K.fractionMeasure_def μ r A]
  exact (MeasurableEquiv.inv ℝ).sigmaFinite_map

include hr hX hac in
/-- An absolutely continuous frequency spectrum yields an absolutely continuous fraction
spectrum on the physical interval. -/
theorem fractionMeasure_absolutelyContinuous :
    K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [K.fractionMeasure_eq_withDensity μ r A hr hX hac]
  exact withDensity_absolutelyContinuous _ _

include hr hX hA hac hf in
/-- Integrability against the collinear density is equivalent to integrability of the
corresponding fraction-weighted test function over final states. -/
theorem integrableOn_mul_collinearDensity_iff :
    IntegrableOn (fun z => f z * K.collinearDensity μ r A z) (Ioc (0 : ℝ) 1) ↔
      Integrable (fun x => ‖A K 0 x‖ ^ 2 * (K.fraction (r x) * f (K.fraction (r x)))) μ := by
  have := K.sigmaFinite_fractionMeasure μ r A
  calc
    _ ↔ IntegrableOn (fun z =>
        ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal *
          (z * f z)) (Ioc (0 : ℝ) 1) volume :=
      integrableOn_congr_fun (fun z hz => K.mul_collinearDensity_eq μ r A hz (f z))
        measurableSet_Ioc
    _ ↔ Integrable (fun z => z * f z) (K.fractionMeasure μ r A) :=
      integrable_toReal_rnDeriv_mul_iff (K.fractionMeasure_absolutelyContinuous μ r A hr hX hac)
    _ ↔ _ := K.integrable_fractionMeasure_iff μ r A hr hA (by fun_prop)

include hr hX hA hac hf in
/-- Integration against the collinear density is a final-state sum with one factor of the
observed fraction from the quark projection. -/
theorem integral_mul_collinearDensity :
    ∫ z in Ioc (0 : ℝ) 1, f z * K.collinearDensity μ r A z =
      ∫ x, ‖A K 0 x‖ ^ 2 * (K.fraction (r x) * f (K.fraction (r x))) ∂μ := by
  have := K.sigmaFinite_fractionMeasure μ r A
  calc
    _ = ∫ z in Ioc (0 : ℝ) 1,
        ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal *
          (z * f z) :=
      setIntegral_congr_fun measurableSet_Ioc (fun z hz => K.mul_collinearDensity_eq μ r A hz (f z))
    _ = ∫ z, z * f z ∂K.fractionMeasure μ r A :=
      integral_toReal_rnDeriv_mul (K.fractionMeasure_absolutelyContinuous μ r A hr hX hac)
    _ = _ := K.integral_fractionMeasure μ r A hr hA (by fun_prop)

end Integration

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
