/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.MomentumEigenstate
public import EpsilonEridani.Particles.Parton.TMD.LinkPath
public import Physlib.Relativity.Causality.CausallyFollows
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import EpsilonEridani.Mathematics.MeasureTheory.Measure.MapExtensions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The final-state spectral representation of a fragmentation correlator

A vacuum-to-final-state quark matrix element in the fragmentation channel has total momentum
`P_h + P_X`, where `P_X` is the momentum of the unobserved system. With a future null direction
`n` normalized by `P_h · n = 1`, the Fourier variable conjugate to the separation `s n` is
`ω = (P_h + P_X) · n = 1/z`. The spectrum condition on `P_X` gives `ω ≥ 1`, hence `0 < z ≤ 1`.
The time orientation of the spectrum condition matters in addition to the invariant mass square.

We use matrix elements of the gauge-dressed, good-component quark field as input. For a gluon the
transverse components of the field strength take the place of the quark field. The matrix elements
are indexed by the hadron, flavour, scale and link path in `FragCorrelator`. The link path is an
unconstrained label here. The future-pointing staple is the TMD fragmentation choice, while
the collinear link is the straight light-like line, since all three paths agree for separations
along the light-cone direction
(`Parton.TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton`).
The spin and colour pairing in the unpolarised channel is the Hilbert-space inner product of the
projected amplitudes. The unobserved state sum is represented by a measure on the final-state
labels, allowing both continuous phase space and counting measures. Translation covariance along
the light cone is an explicit hypothesis on the dressed field. The phase follows from the
translation law of `MomentumEigenstate`.

The Fourier spectrum is the pushforward of the state measure weighted by the squared amplitude
at the origin. Its pushforward under `ω ↦ ω⁻¹` is the corresponding spectral measure in `z`.
In particular its positivity and support follow from the final-state representation. This
construction concerns the projected spectral weight, before the kinematic normalization of
an actual fragmentation density. Existence of the gauge-dressed field at light-cone infinity,
renormalisation and extraction of a Lebesgue density are separate issues.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 12.
* A. Metz and A. Vossen, *Parton fragmentation functions*, Prog. Part. Nucl. Phys. 91 (2016)
  136–202, arXiv:1607.02521, §2.
-/

public section

noncomputable section

open MeasureTheory Lorentz.Vector
open scoped InnerProductSpace ENNReal NNReal

namespace EpsilonEridani.Particles.Fragmentation

/-- Kinematics and labels of a single-hadron light-cone fragmentation correlator. The direction
is normalized with respect to the observed hadron momentum, and the gauge-link path is explicit. -/
@[ext]
structure FragCorrelator (Hadron Flavor : Type*) where
  /-- Observed hadron species. -/
  hadron : Hadron
  /-- Label of the fragmenting parton: a quark flavour, or a species that may be the gluon. -/
  flavor : Flavor
  /-- Renormalisation scale squared. -/
  scaleSq : ℝ
  /-- Momentum of the observed hadron. -/
  momentum : Lorentz.Vector
  /-- Null direction conjugate to the large component of the hadron momentum. -/
  lightConeDirection : Lorentz.Vector
  /-- The unconstrained label for the direction and topology of the gauge link. -/
  linkPath : Parton.TMD.LinkPath
  /-- The observed momentum is in the causal future of the origin. -/
  momentum_future : causallyFollows 0 momentum
  /-- The light-cone direction is future-directed. -/
  lightConeDirection_future : causallyFollows 0 lightConeDirection
  /-- The separation is light-like. -/
  lightConeDirection_null : ⟪lightConeDirection, lightConeDirection⟫ₘ = 0
  /-- Normalize the separation so the Fourier frequency is the reciprocal of `z`. -/
  lightConeDirection_normalized : ⟪momentum, lightConeDirection⟫ₘ = 1

variable {Hadron Flavor : Type*}

/-- Matrix elements of a projected, gauge-dressed parton field, evaluated on the final states at the
separated field point. The field is a linear map on the state space with values in the space of
projected spin and colour amplitudes. It consists of the good components of the quark field for a
quark and of the transverse components of the field strength for a gluon. -/
def amplitudeOfField {H X E : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup E] [Module ℂ E]
    (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E) (u : X → H)
    (K : FragCorrelator Hadron Flavor) (s : ℝ) (x : X) : E :=
  ψ K (s • K.lightConeDirection) (u x)

@[simp]
theorem amplitudeOfField_apply {H X E : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup E] [Module ℂ E]
    (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E) (u : X → H)
    (K : FragCorrelator Hadron Flavor) (s : ℝ) (x : X) :
    amplitudeOfField ψ u K s x = ψ K (s • K.lightConeDirection) (u x) := (rfl)

namespace FragCorrelator

variable (K : FragCorrelator Hadron Flavor)

/-- The light-cone Fourier frequency of the final state with unobserved momentum `r`. -/
def frequency (r : Lorentz.Vector) : ℝ := ⟪K.momentum + r, K.lightConeDirection⟫ₘ

theorem frequency_def (r : Lorentz.Vector) :
    K.frequency r = ⟪K.momentum + r, K.lightConeDirection⟫ₘ := (rfl)

/-- The Fourier frequency is continuous in the unobserved momentum. -/
@[fun_prop]
theorem continuous_frequency : Continuous K.frequency := by
  unfold frequency
  fun_prop

/-- The Fourier frequency is measurable for the Borel σ-algebra on Lorentz vectors. -/
@[fun_prop]
theorem measurable_frequency :
    @Measurable Lorentz.Vector ℝ (borel Lorentz.Vector) inferInstance K.frequency :=
  K.continuous_frequency.borel_measurable

/-- The observed hadron contributes one unit to the normalized frequency. -/
theorem frequency_eq_one_add (r : Lorentz.Vector) :
    K.frequency r = 1 + ⟪r, K.lightConeDirection⟫ₘ := by
  simp [frequency_def, map_add, K.lightConeDirection_normalized]

/-- The physical spectrum condition on the unobserved system bounds the reciprocal fraction. -/
theorem one_le_frequency {r : Lorentz.Vector} (hr : causallyFollows 0 r) :
    1 ≤ K.frequency r := by
  have h := sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hr K.lightConeDirection_future
  rw [K.lightConeDirection_null, Real.sqrt_zero, mul_zero] at h
  rw [frequency_eq_one_add]
  linarith

/-- The momentum fraction of the observed hadron in the final state. -/
def fraction (r : Lorentz.Vector) : ℝ := (K.frequency r)⁻¹

theorem fraction_def (r : Lorentz.Vector) : K.fraction r = (K.frequency r)⁻¹ := (rfl)

/-- Measurability of the frequency on a state space implies measurability of its fraction. -/
theorem measurable_fraction_comp {X : Type*} [MeasurableSpace X] {r : X → Lorentz.Vector}
    (hr : Measurable fun x => K.frequency (r x)) : Measurable fun x => K.fraction (r x) := by
  simpa only [fraction_def] using hr.fun_inv

/-- Almost-everywhere measurability of the frequency gives the same property for the fraction. -/
theorem aemeasurable_fraction_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : X → Lorentz.Vector} (hr : AEMeasurable (fun x => K.frequency (r x)) μ) :
    AEMeasurable (fun x => K.fraction (r x)) μ := by
  simpa only [fraction_def] using hr.fun_inv

/-- The reciprocal frequency is measurable for the Borel σ-algebra on Lorentz vectors. -/
@[fun_prop]
theorem measurable_fraction :
    @Measurable Lorentz.Vector ℝ (borel Lorentz.Vector) inferInstance K.fraction := by
  let _ : MeasurableSpace Lorentz.Vector := borel _
  exact K.measurable_fraction_comp (r := id) K.measurable_frequency

/-- For any future-causal remainder the fraction is strictly positive and at most one. -/
theorem fraction_mem_Ioc {r : Lorentz.Vector} (hr : causallyFollows 0 r) :
    K.fraction r ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [fraction_def]
  have h := K.one_le_frequency hr
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ h⟩

/-- The momentum fraction does not depend on the frame or on the normalization of the light-cone
direction. If a Lorentz transformation `Λ` takes the momenta `p` of a hadron and `k` of the full
final state to the observed momentum `P_h` and the total momentum `P_h + r`, and `n` to a nonzero
multiple of the light-cone direction of the correlator, then the fraction is `(p · n) / (k · n)`. -/
theorem fraction_eq_div_of_lorentz {p k n r : Lorentz.Vector} (Λ : LorentzGroup 3) {c : ℝ}
    (hc : c ≠ 0) (hp : Λ • p = K.momentum) (hk : Λ • k = K.momentum + r)
    (hn : Λ • n = c • K.lightConeDirection) :
    K.fraction r = ⟪p, n⟫ₘ / ⟪k, n⟫ₘ := by
  rw [fraction_def, frequency_def, ← minkowskiProduct_invariant p n Λ,
    ← minkowskiProduct_invariant k n Λ, hp, hk, hn]
  simp only [map_smul, smul_eq_mul, K.lightConeDirection_normalized]
  field_simp

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  (μ : Measure X) (r : X → Lorentz.Vector)
  (A : FragCorrelator Hadron Flavor → ℝ → X → E)

/-- Weighting an integrable function on the final states by a power of the momentum fraction
preserves integrability. The frequency must be almost everywhere measurable and the recoil
almost everywhere future causal, which bounds the fraction by one. -/
theorem integrable_fraction_pow_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ) (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x))
    {g : X → F} (hg : Integrable g μ) (n : ℕ) :
    Integrable (fun x => K.fraction (r x) ^ n • g x) μ := by
  refine hg.bdd_smul 1 ((K.aemeasurable_fraction_comp hr).pow_const n).aestronglyMeasurable ?_
  filter_upwards [hX] with x hx
  have hz := K.fraction_mem_Ioc hx
  rw [norm_pow, Real.norm_of_nonneg hz.1.le]
  exact pow_le_one₀ hz.1.le hz.2

/-- The nonnegative spin- and colour-summed weight of a final state. -/
def stateWeight (x : X) : ℝ≥0 := ‖A K 0 x‖₊ ^ 2

omit [MeasurableSpace X] in
theorem stateWeight_def (x : X) : K.stateWeight A x = ‖A K 0 x‖₊ ^ 2 := (rfl)

omit [MeasurableSpace X] in
@[simp]
theorem coe_stateWeight (x : X) : (K.stateWeight A x : ℝ) = ‖A K 0 x‖ ^ 2 := by
  rw [stateWeight_def, NNReal.coe_pow, coe_nnNorm]

/-- A measurable origin amplitude gives measurable final-state weights. -/
@[fun_prop]
theorem measurable_stateWeight [MeasurableSpace E] [OpensMeasurableSpace E]
    (hA : Measurable (A K 0)) : Measurable (K.stateWeight A) := by
  rw [funext (K.stateWeight_def A)]
  exact hA.nnNorm.pow_const 2

/-- An almost everywhere strongly measurable origin amplitude gives almost everywhere measurable
final-state weights. -/
@[fun_prop]
theorem aemeasurable_stateWeight (hA : AEStronglyMeasurable (A K 0) μ) :
    AEMeasurable (K.stateWeight A) μ := by
  rw [funext (K.stateWeight_def A)]
  exact hA.nnNorm.aemeasurable.pow_const 2

/-- The spectral weight grouped by light-cone Fourier frequency. -/
def spectralMeasure : Measure ℝ :=
  (μ.withDensity fun x => (K.stateWeight A x : ℝ≥0∞)).map (fun x => K.frequency (r x))

theorem spectralMeasure_def : K.spectralMeasure μ r A =
    (μ.withDensity fun x => (K.stateWeight A x : ℝ≥0∞)).map (fun x => K.frequency (r x)) := (rfl)

/-- The spectrum depends on the amplitude only through the weights of almost all final states. The
two amplitudes may take values in different spaces. -/
theorem spectralMeasure_congr_stateWeight {E' : Type*} [NormedAddCommGroup E']
    {A : FragCorrelator Hadron Flavor → ℝ → X → E} {A' : FragCorrelator Hadron Flavor → ℝ → X → E'}
    (h : K.stateWeight A =ᵐ[μ] K.stateWeight A') :
    K.spectralMeasure μ r A = K.spectralMeasure μ r A' := by
  rw [spectralMeasure_def, spectralMeasure_def]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private theorem aemeasurable_frequency_withDensity
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ) :
    AEMeasurable (fun x => K.frequency (r x))
      (μ.withDensity fun x => (K.stateWeight A x : ℝ≥0∞)) :=
  hr.mono_ac (withDensity_absolutelyContinuous _ _)

/-- For almost-everywhere measurable frequency, the weight of a measurable frequency set is
the final-state sum restricted to that set. -/
theorem spectralMeasure_apply (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    {t : Set ℝ} (ht : MeasurableSet t) :
    K.spectralMeasure μ r A t =
      ∫⁻ x in (fun x => K.frequency (r x)) ⁻¹' t, (K.stateWeight A x : ℝ≥0∞) ∂μ := by
  rw [spectralMeasure_def,
    Measure.map_apply_of_aemeasurable (K.aemeasurable_frequency_withDensity μ r A hr) ht,
    withDensity_apply₀ _ (hr.nullMeasurableSet_preimage ht)]

/-- For almost-everywhere measurable frequency, the spectrum is finite precisely when the lower
integral of the squared matrix element is finite. -/
theorem isFiniteMeasure_spectralMeasure_iff (hr : AEMeasurable (fun x => K.frequency (r x)) μ) :
    IsFiniteMeasure (K.spectralMeasure μ r A) ↔
      (∫⁻ x, (K.stateWeight A x : ℝ≥0∞) ∂μ) < ∞ :=
  (Measure.isFiniteMeasure_map_iff (K.aemeasurable_frequency_withDensity μ r A hr)).trans
    (isFiniteMeasure_withDensity_iff.trans lt_top_iff_ne_top.symm)

/-- For almost-everywhere measurable frequency and state weights, lower integration of a test
function that is almost everywhere measurable for the spectrum is the weighted lower integral
over final states. -/
theorem lintegral_spectralMeasure (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (K.spectralMeasure μ r A)) :
    ∫⁻ ω, f ω ∂K.spectralMeasure μ r A =
      ∫⁻ x, (K.stateWeight A x : ℝ≥0∞) * f (K.frequency (r x)) ∂μ := by
  rw [spectralMeasure_def] at hf ⊢
  rw [lintegral_map' hf (K.aemeasurable_frequency_withDensity μ r A hr)]
  simpa only [Pi.mul_apply] using
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hA.coe_nnreal_ennreal
      (ae_of_all _ fun _ => ENNReal.coe_lt_top) (fun x => f (K.frequency (r x)))

/-- For almost-everywhere measurable frequency and state weights, an almost everywhere
strongly measurable test function is integrable against the spectrum exactly when its weighted
pullback to the final states is integrable. -/
theorem integrable_spectralMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) {f : ℝ → F}
    (hf : AEStronglyMeasurable f (K.spectralMeasure μ r A)) :
    Integrable f (K.spectralMeasure μ r A) ↔
      Integrable (fun x => ‖A K 0 x‖ ^ 2 • f (K.frequency (r x))) μ := by
  rw [spectralMeasure_def] at hf ⊢
  rw [integrable_map_measure hf (K.aemeasurable_frequency_withDensity μ r A hr),
    integrable_withDensity_iff_integrable_coe_smul₀ hA]
  simp only [Function.comp_def, coe_stateWeight]

/-- For almost-everywhere measurable frequency and state weights, integrating an almost
everywhere strongly measurable test function against the spectrum amounts to summing its values
on the final states, weighted by the squared matrix elements. -/
theorem integral_spectralMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) {f : ℝ → F}
    (hf : AEStronglyMeasurable f (K.spectralMeasure μ r A)) :
    ∫ ω, f ω ∂K.spectralMeasure μ r A = ∫ x, ‖A K 0 x‖ ^ 2 • f (K.frequency (r x)) ∂μ := by
  rw [spectralMeasure_def] at hf ⊢
  rw [integral_map (K.aemeasurable_frequency_withDensity μ r A hr) hf,
    integral_withDensity_eq_integral_smul₀ hA]
  simp [NNReal.smul_def]

section Profile

variable [InnerProductSpace ℂ E]

/-- The final-state bilocal at light-cone separation `s`. `A K s x` is the projected,
link-dressed vacuum-to-state matrix element with the field at `s • K.lightConeDirection`. -/
def lightConeProfile (s : ℝ) : ℂ := ∫ x, ⟪A K 0 x, A K s x⟫_ℂ ∂μ

theorem lightConeProfile_def (s : ℝ) :
    K.lightConeProfile μ A s = ∫ x, ⟪A K 0 x, A K s x⟫_ℂ ∂μ := (rfl)

private theorem inner_ae_eq_of_phase (s : ℝ) (hphase : ∀ᵐ x ∂μ, A K s x =
    Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • A K 0 x) :
    (fun x => ⟪A K 0 x, A K s x⟫_ℂ) =ᵐ[μ]
      fun x => ‖A K 0 x‖ ^ 2 • Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) := by
  filter_upwards [hphase] with x hx
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Algebra.smul_def, mul_comm]

/-- The state sum in the bilocal converges absolutely under the light-cone phase relation and
integrability of the squared origin amplitude, with almost-everywhere measurable frequency. -/
theorem integrable_lightConeProfile_integrand
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hweight : Integrable (fun x => ‖A K 0 x‖ ^ 2) μ)
    (s : ℝ) (hphase : ∀ᵐ x ∂μ, A K s x =
      Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • A K 0 x) :
    Integrable (fun x => ⟪A K 0 x, A K s x⟫_ℂ) μ := by
  have hExp : Measurable (fun ω : ℝ => Complex.exp (↑(-s * ω) * Complex.I)) := by fun_prop
  have he : AEStronglyMeasurable
      (fun x => Complex.exp (↑(-s * K.frequency (r x)) * Complex.I)) μ := by
    simpa only [Function.comp_def] using (hExp.comp_aemeasurable hr).aestronglyMeasurable
  refine (hweight.mono' (hweight.aestronglyMeasurable.smul he) ?_).congr
    (K.inner_ae_eq_of_phase μ r A s hphase).symm
  filter_upwards with x
  simp only [Pi.smul_apply', norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (sq_nonneg _), le_refl]

/-- Given the light-cone phase relation `hphase`, the totalized bilocal integral equals the
characteristic function of the positive spectral measure at `-s` when frequency and origin
weights are almost everywhere measurable. Finite spectral mass gives absolute convergence by
`isFiniteMeasure_spectralMeasure_iff` and `integrable_lightConeProfile_integrand`. -/
theorem lightConeProfile_eq_charFun
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ) (hA : AEMeasurable (K.stateWeight A) μ)
    (s : ℝ) (hphase : ∀ᵐ x ∂μ, A K s x =
      Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • A K 0 x) :
    K.lightConeProfile μ A s = charFun (K.spectralMeasure μ r A) (-s) := by
  rw [lightConeProfile_def, charFun_apply_real,
    K.integral_spectralMeasure μ r A hr hA (by fun_prop)]
  apply integral_congr_ae
  simpa only [Complex.ofReal_mul] using K.inner_ae_eq_of_phase μ r A s hphase

/-- The Fourier phase is a consequence of translation covariance for the matrix element of the
field on momentum eigenstates of the full observed-plus-unobserved system. -/
theorem lightConePhase_of_translation {H V : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V]
    {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
    (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] V)
    (v : (x : X) → MomentumEigenstate T (K.momentum + r x))
    (s : ℝ)
    (htranslate : ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection)
      (T (Multiplicative.ofAdd (s • K.lightConeDirection)) (v x).val) = ψ K 0 (v x).val) :
    ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection) (v x).val =
      Complex.exp (↑(-s * K.frequency (r x)) * Complex.I) • ψ K 0 (v x).val := by
  filter_upwards [htranslate] with x hx
  rw [(v x).property, map_smul] at hx
  have he : ⟪K.momentum + r x, s • K.lightConeDirection⟫ₘ = s * K.frequency (r x) := by
    simp [frequency_def]
  rw [he] at hx
  simpa only [neg_mul, Complex.ofReal_neg,
    Complex.exp_neg] using (eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 hx

/-- For a translation-covariant field on momentum eigenstates, the light-cone bilocal is the
characteristic function of the positive spectrum at `-s` when the spectral frequency and
origin state weights are almost everywhere measurable. This is an identity of totalized
integrals, with absolute convergence for a finite spectral measure. -/
theorem lightConeProfile_eq_charFun_of_translation {H : Type*} [AddCommGroup H] [Module ℂ H]
    {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
    (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E)
    (v : (x : X) → MomentumEigenstate T (K.momentum + r x))
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight (amplitudeOfField ψ fun x => (v x).val)) μ)
    (s : ℝ)
    (htranslate : ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection)
      (T (Multiplicative.ofAdd (s • K.lightConeDirection)) (v x).val) = ψ K 0 (v x).val) :
    K.lightConeProfile μ (amplitudeOfField ψ fun x => (v x).val) s =
      charFun (K.spectralMeasure μ r (amplitudeOfField ψ fun x => (v x).val)) (-s) := by
  apply K.lightConeProfile_eq_charFun μ r _ hr hA s
  simpa only [amplitudeOfField_apply, zero_smul] using
    K.lightConePhase_of_translation μ r ψ v s htranslate

/-- For a translation-covariant field with a σ-finite, absolutely continuous spectrum, the
light-cone bilocal equals the totalized Fourier integral of the spectral Radon–Nikodym density
when frequency and origin state weights are almost everywhere measurable. Finite spectral mass
gives absolute convergence. -/
theorem lightConeProfile_eq_integral_rnDeriv_smul_of_translation
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
    (ψ : FragCorrelator Hadron Flavor → Lorentz.Vector → H →ₗ[ℂ] E)
    (v : (x : X) → MomentumEigenstate T (K.momentum + r x))
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    [SigmaFinite (K.spectralMeasure μ r (amplitudeOfField ψ fun x => (v x).val))]
    (hac : K.spectralMeasure μ r (amplitudeOfField ψ fun x => (v x).val) ≪ volume)
    (hB : AEMeasurable (K.stateWeight (amplitudeOfField ψ fun x => (v x).val)) μ)
    (s : ℝ)
    (htranslate : ∀ᵐ x ∂μ, ψ K (s • K.lightConeDirection)
      (T (Multiplicative.ofAdd (s • K.lightConeDirection)) (v x).val) = ψ K 0 (v x).val) :
    K.lightConeProfile μ (amplitudeOfField ψ fun x => (v x).val) s =
      ∫ ω, ((K.spectralMeasure μ r (amplitudeOfField ψ fun x => (v x).val)).rnDeriv
        volume ω).toReal • Complex.exp ((-s : ℝ) * (ω : ℂ) * Complex.I) := by
  rw [K.lightConeProfile_eq_charFun_of_translation μ r ψ v hr hB s htranslate,
    charFun_apply_real]
  exact (integral_rnDeriv_smul
    (f := fun ω : ℝ => Complex.exp ((-s : ℝ) * (ω : ℂ) * Complex.I)) hac).symm

end Profile

/-- For almost-everywhere measurable frequency and almost-everywhere future-causal recoil, the
spectrum is concentrated on frequencies at least one. -/
theorem ae_one_le_spectralMeasure
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x)) :
    ∀ᵐ ω ∂K.spectralMeasure μ r A, 1 ≤ ω := by
  rw [spectralMeasure_def,
    ae_map_iff (K.aemeasurable_frequency_withDensity μ r A hr) measurableSet_Ici]
  exact (withDensity_absolutelyContinuous _ _).ae_le <|
    hX.mono fun x hx => K.one_le_frequency hx

/-- The spectral measure in the physical momentum fraction, obtained by changing variables
from the Fourier frequency. The measure pushforward includes the change of integration variable. -/
def fractionMeasure : Measure ℝ := (K.spectralMeasure μ r A).map (fun ω : ℝ => ω⁻¹)

theorem fractionMeasure_def : K.fractionMeasure μ r A =
    (K.spectralMeasure μ r A).map (fun ω : ℝ => ω⁻¹) := (rfl)

/-- The fraction spectrum depends on the amplitude only through the weights of almost all final
states. The two amplitudes may take values in different spaces. -/
theorem fractionMeasure_congr_stateWeight {E' : Type*} [NormedAddCommGroup E']
    {A : FragCorrelator Hadron Flavor → ℝ → X → E} {A' : FragCorrelator Hadron Flavor → ℝ → X → E'}
    (h : K.stateWeight A =ᵐ[μ] K.stateWeight A') :
    K.fractionMeasure μ r A = K.fractionMeasure μ r A' := by
  rw [fractionMeasure_def, fractionMeasure_def, K.spectralMeasure_congr_stateWeight μ r h]

/-- For almost-everywhere measurable frequency, the direct pushforward to the fraction
agrees with the successive pushforwards via the Fourier frequency and its reciprocal. -/
theorem fractionMeasure_eq_map (hr : AEMeasurable (fun x => K.frequency (r x)) μ) :
    K.fractionMeasure μ r A =
      (μ.withDensity fun x => (K.stateWeight A x : ℝ≥0∞)).map (fun x => K.fraction (r x)) := by
  simp only [fractionMeasure_def, spectralMeasure_def,
    AEMeasurable.map_map_of_aemeasurable measurable_inv.aemeasurable
      (K.aemeasurable_frequency_withDensity μ r A hr),
    Function.comp_def, fraction_def]

/-- For almost-everywhere measurable frequency, the weight of a measurable fraction set is
the sum over final states with fraction in that set. -/
theorem fractionMeasure_apply (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    {t : Set ℝ} (ht : MeasurableSet t) :
    K.fractionMeasure μ r A t =
      ∫⁻ x in (fun x => K.fraction (r x)) ⁻¹' t, (K.stateWeight A x : ℝ≥0∞) ∂μ := by
  have hf := K.aemeasurable_fraction_comp hr
  rw [K.fractionMeasure_eq_map μ r A hr,
    Measure.map_apply_of_aemeasurable (hf.mono_ac (withDensity_absolutelyContinuous _ _)) ht,
    withDensity_apply₀ _ (hf.nullMeasurableSet_preimage ht)]

/-- The fraction spectrum is finite precisely when the frequency spectrum is finite. -/
theorem isFiniteMeasure_fractionMeasure_iff :
    IsFiniteMeasure (K.fractionMeasure μ r A) ↔ IsFiniteMeasure (K.spectralMeasure μ r A) := by
  rw [fractionMeasure_def, Measure.isFiniteMeasure_map_iff measurable_inv.aemeasurable]

/-- A square-integrable origin amplitude with almost-everywhere measurable frequency has a
finite fraction spectrum. -/
theorem isFiniteMeasure_fractionMeasure_of_memLp (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : MemLp (A K 0) 2 μ) : IsFiniteMeasure (K.fractionMeasure μ r A) := by
  rw [isFiniteMeasure_fractionMeasure_iff, K.isFiniteMeasure_spectralMeasure_iff μ r A hr]
  simpa only [← coe_stateWeight, ENNReal.ofReal_coe_nnreal] using
    hA.norm.integrable_sq.lintegral_lt_top

/-- The fraction spectrum inherits σ-finiteness from the frequency spectrum. -/
instance instSigmaFiniteFractionMeasure [SigmaFinite (K.spectralMeasure μ r A)] :
    SigmaFinite (K.fractionMeasure μ r A) := by
  rw [fractionMeasure_def]
  exact (MeasurableEquiv.inv ℝ).sigmaFinite_map

/-- For almost-everywhere measurable frequency and state weights, lower integration against the
fraction spectrum is the weighted lower integral of the test function evaluated at each state's
momentum fraction. The test function must be almost everywhere measurable for the fraction
spectrum. -/
theorem lintegral_fractionMeasure (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (K.fractionMeasure μ r A)) :
    ∫⁻ z, f z ∂K.fractionMeasure μ r A =
      ∫⁻ x, (K.stateWeight A x : ℝ≥0∞) * f (K.fraction (r x)) ∂μ := by
  rw [fractionMeasure_def] at hf ⊢
  rw [lintegral_map' hf measurable_inv.aemeasurable]
  simpa only [fraction_def, Function.comp_def] using
    K.lintegral_spectralMeasure μ r A hr hA (hf.comp_measurable measurable_inv)

/-- For almost-everywhere measurable frequency and state weights, an almost everywhere
strongly measurable test function is integrable against the fraction spectrum exactly when its
weighted pullback to the final states is integrable. -/
theorem integrable_fractionMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) {f : ℝ → F}
    (hf : AEStronglyMeasurable f (K.fractionMeasure μ r A)) :
    Integrable f (K.fractionMeasure μ r A) ↔
      Integrable (fun x => ‖A K 0 x‖ ^ 2 • f (K.fraction (r x))) μ := by
  rw [fractionMeasure_def] at hf ⊢
  rw [integrable_map_measure hf measurable_inv.aemeasurable]
  simpa only [fraction_def, Function.comp_def] using
    K.integrable_spectralMeasure_iff μ r A hr hA (hf.comp_measurable measurable_inv)

/-- For almost-everywhere measurable frequency and state weights, integrating an almost everywhere
strongly measurable test function against the fraction spectrum gives the weighted final-state
sum of the test function evaluated at each state's momentum fraction. -/
theorem integral_fractionMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hA : AEMeasurable (K.stateWeight A) μ) {f : ℝ → F}
    (hf : AEStronglyMeasurable f (K.fractionMeasure μ r A)) :
    ∫ z, f z ∂K.fractionMeasure μ r A = ∫ x, ‖A K 0 x‖ ^ 2 • f (K.fraction (r x)) ∂μ := by
  rw [fractionMeasure_def] at hf ⊢
  rw [integral_map measurable_inv.aemeasurable hf]
  simpa only [fraction_def, Function.comp_def] using
    K.integral_spectralMeasure μ r A hr hA (hf.comp_measurable measurable_inv)

/-- For almost-everywhere measurable frequency and almost-everywhere future-causal recoil, the
spectral weight in the `z` variable is concentrated on the physical interval `(0, 1]`. -/
theorem ae_mem_Ioc_fractionMeasure
    (hr : AEMeasurable (fun x => K.frequency (r x)) μ)
    (hX : ∀ᵐ x ∂μ, causallyFollows 0 (r x)) :
    ∀ᵐ z ∂K.fractionMeasure μ r A, z ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [K.fractionMeasure_def]
  exact ae_mem_Ioc_map_inv_of_ae_one_le (K.ae_one_le_spectralMeasure μ r A hr hX)

end FragCorrelator

end EpsilonEridani.Particles.Fragmentation
