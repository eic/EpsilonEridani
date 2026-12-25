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

The extraction takes an amplitude `A` and uses its squared norm at the origin as the spectral
weight. For a collinear quark application, supply gauge-dressed quark matrix elements projected
at zero transverse separation, with the constant spin, colour and light-cone rescaling factors
absorbed into the amplitudes. The transverse momentum change of variables from parton to hadron
gives the Jacobian `z²` of equation (41), which combines with the trace factor `1 / z` of (11).
With the constants absorbed, the collinear quark prefactor is therefore `z`, as in equation (16),
when applied to the frequency density at `ω = 1 / z`.

The pushforward to `z` already includes the Jacobian `1 / z²`. Thus the collinear density is
`z ^ 3` times the Radon–Nikodym derivative of the fraction spectrum on `(0, 1]`.
Absolute continuity and σ-finiteness of the frequency spectrum are analytic hypotheses.
For a finite spectrum, `FragCorrelator.exists_frequencyDensity_of_translation` relates the
input field's light-cone bilocal and the extracted density through the same frequency density.
The operator-level transverse reduction and renormalization are inputs to the quark application.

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

/-- The density of the fraction spectrum relative to Lebesgue measure on `(0, 1]`, including
the Jacobian for the reciprocal of the light-cone frequency. -/
theorem fractionMeasure_eq_withDensity
    (hω : ∀ᵐ ω ∂K.spectralMeasure μ r A, 1 ≤ ω)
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
    exact Measure.restrict_eq_self_of_ae_mem hω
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

/-- The fraction spectrum's Radon–Nikodym derivative weighted by `z ^ 3` on `(0, 1]` and
extended by zero. The quark interpretation uses projected and normalized collinear input. -/
def collinearDensity (z : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator
    (fun y => y ^ 3 *
      ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) y).toReal) z

/-- The collinear density as an indicator on the physical interval. -/
theorem collinearDensity_def :
    K.collinearDensity μ r A = (Ioc (0 : ℝ) 1).indicator (fun z => z ^ 3 *
      ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal) := (rfl)

/-- On the physical interval the fraction spectrum's density is weighted by `z ^ 3`. -/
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

/-- In frequency coordinates the collinear density is the spectral density at
`1 / z` multiplied by the collinear quark prefactor `z`. -/
theorem collinearDensity_ae_eq_mul
    (hω : ∀ᵐ ω ∂K.spectralMeasure μ r A, 1 ≤ ω)
    [SigmaFinite (K.spectralMeasure μ r A)]
    (hac : K.spectralMeasure μ r A ≪ volume) :
    K.collinearDensity μ r A =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun z => z * ((K.spectralMeasure μ r A).rnDeriv volume z⁻¹).toReal := by
  have h := Measure.rnDeriv_withDensity (volume.restrict (Ioc (0 : ℝ) 1))
    (f := fun z => ENNReal.ofReal (z ^ 2)⁻¹ * (K.spectralMeasure μ r A).rnDeriv volume z⁻¹)
    (by fun_prop)
  rw [← K.fractionMeasure_eq_withDensity μ r A hω hac] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with z hz hmem
  rw [K.collinearDensity_of_mem μ r A hmem, hz, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rw [← mul_assoc, pow_succ' z 2, mul_inv_cancel_right₀ (pow_ne_zero 2 hmem.1.ne')]

/-- For a translation-covariant field with a finite, absolutely continuous spectrum, the
light-cone bilocal is the Fourier integral of a measurable frequency density and the
collinear extraction is its reciprocal-frequency evaluation times `z`. The field input
is taken at zero transverse separation with the constant quark projection factors absorbed. -/
theorem exists_frequencyDensity_of_translation {H : Type*} [AddCommGroup H] [Module ℂ H]
    [InnerProductSpace ℂ E] {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
    (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E)
    (v : (x : X) → MomentumEigenstate T (K.momentum + r x))
    (hr : Measurable fun x => K.frequency (r x))
    (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x)) :
    let B := quarkAmplitudeOfField ψ fun x => (v x).val
    ∀ [IsFiniteMeasure (K.spectralMeasure μ r B)],
      K.spectralMeasure μ r B ≪ volume →
      AEMeasurable (K.stateWeight B) μ →
      (∀ s : ℝ, ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection)
        (T (Multiplicative.ofAdd (s • K.lightConeDirection)) (v x).val) = ψ K 0 (v x).val) →
      ∃ g : ℝ → ℝ, Measurable g ∧
        (∀ s : ℝ, K.lightConeProfile μ B s =
          ∫ ω, g ω • Complex.exp ((-s : ℝ) * (ω : ℂ) * Complex.I)) ∧
        K.collinearDensity μ r B =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
          fun z => z * g z⁻¹ := by
  intro B _ hac hB htranslate
  refine ⟨fun ω => ((K.spectralMeasure μ r B).rnDeriv volume ω).toReal,
    (Measure.measurable_rnDeriv _ _).ennreal_toReal, ?_,
    K.collinearDensity_ae_eq_mul μ r B (K.ae_one_le_spectralMeasure μ r B hr hX) hac⟩
  intro s
  rw [K.lightConeProfile_eq_charFun_of_translation μ r ψ v hr hB s (htranslate s),
    charFun_apply_real]
  exact (integral_rnDeriv_smul
    (f := fun ω : ℝ => Complex.exp ((-s : ℝ) * (ω : ℂ) * Complex.I)) hac).symm

private theorem collinearDensity_smul_eq {F : Type*} [MulAction ℝ F]
    {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (c : F) :
    K.collinearDensity μ r A z • c =
      ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal •
        (z ^ 3 • c) := by
  rw [K.collinearDensity_of_mem μ r A hz, ← mul_smul, mul_comm]

/-- An absolutely continuous frequency spectrum supported on `[1, ∞)` yields an absolutely
continuous fraction spectrum on the physical interval. -/
theorem fractionMeasure_absolutelyContinuous
    (hω : ∀ᵐ ω ∂K.spectralMeasure μ r A, 1 ≤ ω)
    [SigmaFinite (K.spectralMeasure μ r A)] (hac : K.spectralMeasure μ r A ≪ volume) :
    K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [K.fractionMeasure_eq_withDensity μ r A hω hac]
  exact withDensity_absolutelyContinuous _ _

section Integration

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : Measurable fun x => K.frequency (r x))
    (hA : AEMeasurable (K.stateWeight A) μ)
    [SigmaFinite (K.fractionMeasure μ r A)]
    (hac : K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1))
    {f : ℝ → F} (hf : AEStronglyMeasurable f (K.fractionMeasure μ r A))

include hr hA hac hf in
/-- Integrability against the collinear density is equivalent to integrability over final
states with the test function weighted by the cube of the observed fraction. -/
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
weighted by the cube of the observed fraction. -/
theorem integral_collinearDensity_smul :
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

end Integration

end FragCorrelator
end EpsilonEridani.Particles.Fragmentation
