/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra

/-!
# Precomposition on essentially bounded functions

TauCeti's `MeasureTheory.Lp.compQuasiMeasurePreservingTop` preserves pointwise algebraic
operations on `L∞`. It also preserves the norm when the pushforward and target measures have
the same null sets.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α β 𝕜 A : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f : α → β} [NormedField 𝕜]

section Norm

variable [NormedAddCommGroup A] [NormedSpace 𝕜 A]

/-- Precomposition preserves the essential supremum when the target measure is also absolutely
continuous with respect to the pushforward. -/
theorem norm_compQuasiMeasurePreservingTop_of_absolutelyContinuous
    (hf : QuasiMeasurePreserving f μ ν) (hν : ν ≪ μ.map f) (a : Lp A ∞ ν) :
    ‖compQuasiMeasurePreservingTop 𝕜 hf a‖ = ‖a‖ := by
  have ha := (Lp.aestronglyMeasurable a).mono_ac hf.absolutelyContinuous
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_compQuasiMeasurePreservingTop hf a),
    ← eLpNorm_map_measure ha hf.aemeasurable, eLpNorm_exponent_top ha,
    eLpNorm_exponent_top (Lp.aestronglyMeasurable a)]
  exact congrArg ENNReal.toReal (le_antisymm (eLpNormEssSup_mono_measure _ hf.absolutelyContinuous)
    (eLpNormEssSup_mono_measure _ hν))

end Norm

/-- Precomposition on `L∞` commutes with the pointwise star operation. -/
@[simp]
theorem compQuasiMeasurePreservingTop_star [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [StarAddMonoid A] [NormedStarGroup A] (hf : QuasiMeasurePreserving f μ ν) (a : Lp A ∞ ν) :
    compQuasiMeasurePreservingTop 𝕜 hf (star a) = star (compQuasiMeasurePreservingTop 𝕜 hf a) := by
  apply Lp.ext
  filter_upwards [coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hf (star a),
    coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hf a,
    coeFn_star (compQuasiMeasurePreservingTop 𝕜 hf a), hf.ae_eq_comp (coeFn_star a)]
    with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply, Pi.star_apply] at h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₂, h₄]

variable [NormedRing A] [NormedSpace 𝕜 A]

/-- Precomposition on `L∞` preserves pointwise products. -/
@[simp]
theorem compQuasiMeasurePreservingTop_mul (hf : QuasiMeasurePreserving f μ ν) (a b : Lp A ∞ ν) :
    compQuasiMeasurePreservingTop 𝕜 hf (a * b) =
      compQuasiMeasurePreservingTop 𝕜 hf a * compQuasiMeasurePreservingTop 𝕜 hf b := by
  apply Lp.ext
  filter_upwards [coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hf (a * b),
    coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hf a,
    coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hf b,
    coeFn_mul (compQuasiMeasurePreservingTop 𝕜 hf a) (compQuasiMeasurePreservingTop 𝕜 hf b),
    hf.ae_eq_comp (coeFn_mul a b)] with x hab ha hb hmul hcomp
  simp only [Function.comp_apply, Pi.mul_apply] at hab ha hb hmul hcomp
  rw [hab, hmul, ha, hb, hcomp]

/-- Precomposition on `L∞` preserves the constant unit function. -/
@[simp]
theorem compQuasiMeasurePreservingTop_one (hf : QuasiMeasurePreserving f μ ν) :
    compQuasiMeasurePreservingTop 𝕜 hf (1 : Lp A ∞ ν) = 1 := by
  apply Lp.ext
  filter_upwards [coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hf (1 : Lp A ∞ ν),
    coeFn_one (E := A) (μ := μ), hf.ae_eq_comp (coeFn_one (E := A) (μ := ν))]
    with x h₁ h₂ h₃
  simp only [Function.comp_apply, Pi.one_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end MeasureTheory.Lp
