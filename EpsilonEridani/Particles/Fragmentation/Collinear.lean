/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Fragmentation.Basic
public import EpsilonEridani.Particles.Fragmentation.Correlator
import EpsilonEridani.Mathematics.MeasureTheory.WithDensity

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
The Fourier formula `FragCorrelator.lightConeProfile_eq_integral_rnDeriv_smul_of_translation`
uses the same frequency density that enters `FragCorrelator.collinearDensity_ae_eq_mul`.
Any density on `(0, 1]` of the `z ^ 3`-weighted final-state sums is almost everywhere the collinear
density (`FragCorrelator.ae_eq_collinearDensity_of_setIntegral_eq`).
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
  rw [K.fractionMeasure_def]
  exact map_inv_eq_withDensity_of_ae_one_le hac hω

/-- An absolutely continuous frequency spectrum supported on `[1, ∞)` yields an absolutely
continuous fraction spectrum on the physical interval. -/
theorem fractionMeasure_absolutelyContinuous
    (hω : ∀ᵐ ω ∂K.spectralMeasure μ r A, 1 ≤ ω)
    [SigmaFinite (K.spectralMeasure μ r A)] (hac : K.spectralMeasure μ r A ≪ volume) :
    K.fractionMeasure μ r A ≪ volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [K.fractionMeasure_def]
  exact map_inv_absolutelyContinuous_of_ae_one_le hac hω

/-- The fraction spectrum of a square-integrable amplitude is absolutely continuous on `(0, 1]` as
soon as the `z ^ 3`-weighted final-state sums vanish on every Lebesgue-null set of fractions. In
particular this holds when these sums have a density on `(0, 1]`. -/
theorem fractionMeasure_absolutelyContinuous_of_setIntegral_eq_zero
    (hr : Measurable fun x => K.frequency (r x)) (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x))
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
  field_simp [hmem.1.ne']

private theorem collinearDensity_smul_eq {F : Type*} [MulAction ℝ F]
    {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (c : F) :
    K.collinearDensity μ r A z • c =
      ((K.fractionMeasure μ r A).rnDeriv (volume.restrict (Ioc (0 : ℝ) 1)) z).toReal •
        (z ^ 3 • c) := by
  rw [K.collinearDensity_of_mem μ r A hz, ← mul_smul, mul_comm]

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
sum over the states with fraction in `t`, weighted by the cube of the observed fraction. -/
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
        rw [← integral_indicator (K.measurable_fraction_comp hr ht)]
        congr with x
        by_cases hx : K.fraction (r x) ∈ t <;> simp [hx]

end Integration

/-- **A density of the final-state sums is the collinear density.** For a square-integrable
amplitude, a function `f` on `(0, 1]` whose integral over `t ∩ (0, 1]` is the `z ^ 3`-weighted
final-state sum over the states with fraction in `t`, for every measurable `t`, agrees almost
everywhere on `(0, 1]` with `collinearDensity`. The function may be real or complex. -/
theorem ae_eq_collinearDensity_of_setIntegral_eq {𝕜 : Type*} [RCLike 𝕜]
    (hr : Measurable fun x => K.frequency (r x)) (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x))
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
by the `(n + 3)`-rd power of the observed fraction. -/
theorem zMoment_collinearDensity {H F : Type}
    (C : H → F → ℝ → FragCorrelator H F) (m : H → F → ℝ → Measure X)
    (p : H → F → ℝ → X → Lorentz.Vector) (B : FragCorrelator H F → ℝ → X → E)
    (n : ℕ) (h : H) (i : F) (Q : ℝ)
    (hr : Measurable fun x => (C h i Q).frequency (p h i Q x))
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
