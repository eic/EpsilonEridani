/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Convolution of an Lᵖ function with a finite measure, and its Fourier transform

For a finite measure `μ` on a Euclidean space `E` and `f ∈ Lᵖ(E; F)` with `1 ≤ p < ∞`, the
convolution of `f` with `μ` is the average `∫ y, f (· - y) ∂μ` of the translates of `f`, a Bochner
integral in `Lᵖ`. It is represented by the pointwise integrals `x ↦ ∫ y, f (x - y) ∂μ`
(`MeasureTheory.Lp.coeFn_integral_translateLp`). On `L²` the Fourier transform turns it into
multiplication by the characteristic function of `μ`, evaluated at `-2π ξ` in the normalisation of
Mathlib's Fourier transform (`MeasureTheory.Lp.coeFn_fourier_integral_translateLp`).

The measure may have atoms or be singular, so this is not a statement about convolution with an
integrable kernel. TauCeti's `MeasureTheory.ComplexMeasure.convolutionLp` is the analogous operator
for a complex measure, written with vector-measure integrals.
-/

public section

open MeasureTheory
open scoped ENNReal FourierTransform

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

end MeasureTheory.Lp
