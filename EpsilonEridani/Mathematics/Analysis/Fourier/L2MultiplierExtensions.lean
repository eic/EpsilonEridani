/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation
import EpsilonEridani.Mathematics.Analysis.Distribution.TemperedDistributionExtensions
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Convolution with a finite measure and Fourier multipliers on L²

For a finite measure `μ` on a Euclidean space `E` and `f ∈ Lᵖ(E; F)` with `1 ≤ p < ∞`, the
convolution of `f` with `μ` is the average `∫ y, f (· - y) ∂μ` of the translates of `f`, a Bochner
integral in `Lᵖ`. It is represented by the pointwise integrals `x ↦ ∫ y, f (x - y) ∂μ`
(`MeasureTheory.Lp.coeFn_integral_translateLp`). On `L²` the Fourier transform turns it into
multiplication by the characteristic function of `μ`, evaluated at `-2π ξ` in the normalisation of
Mathlib's Fourier transform (`MeasureTheory.Lp.coeFn_fourier_integral_translateLp`).

The measure may have atoms or be singular, so this is not a statement about convolution with an
integrable kernel. TauCeti's `MeasureTheory.ComplexMeasure.convolutionLp` is the analogous operator
for a complex measure, written with vector-measure integrals.

A Fourier multiplier with a symbol of temperate growth, such as the Laplacian, acts on tempered
distributions. Between elements of `L²` it is multiplication of the Fourier transform by the symbol
(`MeasureTheory.Lp.fourierMultiplierCLM_toTemperedDistribution_eq_iff`).
-/

public section

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace MeasureTheory.Lp

/-- The average of the translates `f (· - y)` of `f ∈ Lᵖ` over a finite measure `μ` is represented
by the pointwise integrals `x ↦ ∫ y, f (x - y) ∂μ`: it is the convolution of `f` with `μ`. -/
theorem coeFn_integral_translateLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {ν : Measure E} [ν.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (μ : Measure E) [IsFiniteMeasure μ] (f : Lp F p ν) :
    ⇑(∫ y, ν.translateLp p (-y) f ∂μ) =ᵐ[ν] fun x ↦ ∫ y, f (x - y) ∂μ := by
  have hint : Integrable (fun y ↦ ν.translateLp p (-y) f) μ := by
    simpa only [one_smul] using
      TauCeti.integrable_smul_translateLp hp (integrable_const (μ := μ) (1 : ℝ)) f
  refine hint.coeFn_integral_Lp (X := fun y x ↦ f (x - y)) ?_ (.of_forall fun y ↦ ?_)
  · exact (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      ((quasiMeasurePreserving_sub ν μ).comp Measure.measurePreserving_swap.quasiMeasurePreserving)
  · simpa only [Function.comp_def, sub_eq_add_neg] using Measure.coeFn_translateLp (-y) f

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- Two elements of `L²` whose Fourier transforms agree almost everywhere are equal. -/
theorem eq_of_coeFn_fourier_ae_eq {f g : Lp F 2 (volume : Measure E)}
    (h : ⇑(𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      ⇑(𝓕 g : Lp F 2 (volume : Measure E))) : f = g :=
  (fourierTransformₗᵢ E F).injective (Lp.ext h)

/-- On Schwartz functions the Fourier transform turns translation into modulation. This is the dense
case of `coeFn_fourier_translateLp`. -/
private theorem coeFn_fourier_translateLp_toLp (h : E) (φ : 𝓢(E, F)) :
    ⇑(𝓕 (volume.translateLp 2 h (φ.toLp 2)) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (𝐞 (inner ℝ h ξ) : ℂ) • (𝓕 (φ.toLp 2) : Lp F 2 (volume : Measure E)) ξ := by
  have htrans : volume.translateLp 2 h (φ.toLp 2) = (φ.compSubConstCLM ℂ (-h)).toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure E)) h (φ.toLp 2),
      (φ.compSubConstCLM ℂ (-h)).coeFn_toLp two_ne_zero,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
        (φ.coeFn_toLp two_ne_zero volume)] with x h₁ h₂ h₃
    rw [h₁, h₂, Function.comp_apply, h₃, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  rw [htrans, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (φ.compSubConstCLM ℂ (-h))).coeFn_toLp two_ne_zero volume,
    (𝓕 φ).coeFn_toLp two_ne_zero volume] with ξ h₁ h₂
  rw [h₁, h₂, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    funext (SchwartzMap.compSubConstCLM_apply φ (-h)), TauCeti.fourier_comp_sub_const,
    inner_neg_left, neg_neg, Circle.smul_def]

-- TauCeti proves this in `TauCeti.Analysis.Fourier.L2Multiplier.Basic`. Importing that module would
-- also import `TauCeti.Analysis.Distribution.TemperateGrowth`, whose
-- `Function.HasTemperateGrowth.prod` clashes with Physlib's once every module is imported together.
/-- On `L²` the Fourier transform turns translation by `h` into multiplication by
`exp (2πi ⟪h, ξ⟫)`. -/
private theorem coeFn_fourier_translateLp (h : E) (f : Lp F 2 (volume : Measure E)) :
    ⇑(𝓕 (volume.translateLp 2 h f) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ (𝐞 (inner ℝ h ξ) : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  have hm : MemLp (fun ξ : E ↦ (𝐞 (inner ℝ h ξ) : ℂ)) ∞ volume :=
    memLp_top_of_bound (by fun_prop) 1 (.of_forall fun ξ ↦ by simp)
  have hmul (g : Lp F 2 (volume : Measure E)) :
      multiplicationOperator (hm.toLp _) g =ᵐ[volume] fun ξ ↦ (𝐞 (inner ℝ h ξ) : ℂ) • g ξ := by
    filter_upwards [multiplicationOperator_ae (hm.toLp _) g, hm.coeFn_toLp] with ξ h₁ h₂
    rw [h₁, h₂]
  suffices 𝓕 (volume.translateLp 2 h f) = multiplicationOperator (hm.toLp _) (𝓕 f) by
    rw [this]
    exact hmul _
  -- Both sides are continuous in `f`, so it is enough to compare them on Schwartz functions.
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ fun φ ↦ ?_
  · have hF := (FourierTransform.fourierCLM ℂ (Lp F 2 (volume : Measure E))).continuous
    exact isClosed_eq (hF.comp (volume.translateLp 2 h).continuous)
      ((multiplicationOperator (hm.toLp _)).continuous.comp hF)
  · exact Lp.ext ((coeFn_fourier_translateLp_toLp h φ).trans (hmul _).symm)

/-- **The Fourier transform turns convolution with a finite measure into multiplication by its
characteristic function.** For `f ∈ L²`, the `L²` Fourier transform of the average of the
translates `f (· - y)` over `μ` is almost everywhere `ξ ↦ charFun μ (-2π ξ) • 𝓕 f ξ`. -/
theorem coeFn_fourier_integral_translateLp (μ : Measure E) [IsFiniteMeasure μ]
    (f : Lp F 2 (volume : Measure E)) :
    ⇑(𝓕 (∫ y, volume.translateLp 2 (-y) f ∂μ) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ charFun μ ((-2 * Real.pi) • ξ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  have hint : Integrable (fun y ↦ volume.translateLp 2 (-y) f) μ := by
    simpa only [one_smul] using TauCeti.integrable_smul_translateLp ENNReal.ofNat_ne_top
      (integrable_const (μ := μ) (1 : ℝ)) f
  -- The Fourier transform is a continuous linear map, so it commutes with the average.
  have hcomm : (𝓕 (∫ y, volume.translateLp 2 (-y) f ∂μ) : Lp F 2 (volume : Measure E)) =
      ∫ y, 𝓕 (volume.translateLp 2 (-y) f) ∂μ :=
    ((FourierTransform.fourierCLM ℂ (Lp F 2 (volume : Measure E))).integral_comp_comm hint).symm
  rw [hcomm]
  have hint' : Integrable (fun y ↦ 𝓕 (volume.translateLp 2 (-y) f)) μ :=
    (FourierTransform.fourierCLM ℂ (Lp F 2 (volume : Measure E))).integrable_comp hint
  refine (hint'.coeFn_integral_Lp
    (X := fun y ξ ↦ (𝐞 (inner ℝ (-y) ξ) : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ) ?_
    (.of_forall fun y ↦ coeFn_fourier_translateLp (-y) f)).trans (.of_forall fun ξ ↦ ?_)
  · exact AEStronglyMeasurable.smul (by fun_prop) (Lp.aestronglyMeasurable _).comp_snd
  · dsimp only
    rw [integral_smul_const, ← TauCeti.integral_exp_neg_two_pi_inner_eq_charFun_neg_two_pi_smul]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Real.fourierChar_apply, inner_neg_left]
    push_cast
    ring_nf

/-- A Fourier multiplier of temperate growth, such as a differential operator with constant
coefficients, takes `f ∈ L²` to `g ∈ L²` in the sense of tempered distributions if and only if the
Fourier transform of `g` is almost everywhere the symbol times that of `f`. The symbol may be
unbounded. -/
theorem fourierMultiplierCLM_toTemperedDistribution_eq_iff {m : E → ℂ} (hm : m.HasTemperateGrowth)
    {f g : Lp F 2 (volume : Measure E)} :
    TemperedDistribution.fourierMultiplierCLM F m (f : 𝓢'(E, F)) = (g : 𝓢'(E, F)) ↔
      ⇑(𝓕 g : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ m ξ • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  have hrep (u : Lp F 2 (volume : Measure E)) :
      TemperedDistribution.IsRepresentedBy (u : 𝓢'(E, F)) u := by
    simpa only [Lp.toLp_coeFn] using
      TemperedDistribution.isRepresentedBy_toTemperedDistribution_toLp (Lp.memLp u)
  have hmul := (hrep (𝓕 f)).smulLeftCLM hm
  have hiff : TemperedDistribution.fourierMultiplierCLM F m (f : 𝓢'(E, F)) = (g : 𝓢'(E, F)) ↔
      TemperedDistribution.smulLeftCLM F m ((𝓕 f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
        ((𝓕 g : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
    rw [TemperedDistribution.fourierMultiplierCLM_apply, ← fourier_toTemperedDistribution_eq f,
      ← fourier_toTemperedDistribution_eq g]
    exact ⟨fun h ↦ by rw [← h, FourierTransform.fourier_fourierInv_eq],
      fun h ↦ by rw [h, FourierTransform.fourierInv_fourier_eq]⟩
  rw [hiff]
  exact ⟨fun h ↦ (hrep (𝓕 g)).ae_eq (h ▸ hmul),
    fun h ↦ hmul.unique ((hrep (𝓕 g)).congr_ae h)⟩

end MeasureTheory.Lp
