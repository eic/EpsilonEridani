/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Sphere.Polar
public import Mathlib.Analysis.Fourier.FourierTransform
import EpsilonEridani.SpaceAndTime.Space.SliceExtensions

/-!
# Fubini over a coordinate slice of `Space`

Extensions to `PhyslibAlpha.Mathematics.Geometry.Sphere.Polar`. That module proves that the
coordinate slice `Space.slice i : Space d.succ ≃L[ℝ] ℝ × Space d`, which splits off the `i`-th
coordinate, preserves volume (`Sphere3.slice_measurePreserving`). This file records the same
for its inverse, and the resulting Fubini identity: an integrable function on `Space d.succ`,
written in the coordinates `(z, b)` of `ℝ × Space d`, is integrable on the product, and its
integral is the iterated integral over the line coordinate `z` and then the remaining
coordinates `b`. Applied to a function times a plane wave, it gives the projection-slice theorem.

## Main statements

* `Sphere3.slice_symm_measurePreserving`: the inverse coordinate slice preserves volume.
* `Space.integrable_comp_slice_symm`: an integrable function on `Space d.succ`, composed with
  the inverse slice, is integrable on `ℝ × Space d`.
* `Space.integral_integral_slice_symm`: `∫ b, ∫ z, f ((slice i).symm (z, b)) = ∫ x, f x`.
* `Space.fourier_integral_slice_symm`: the Fourier transform of `b ↦ ∫ z, f ((slice i).symm (z, b))`
  is the restriction of the Fourier transform of `f` to the frequencies orthogonal to the line.
-/

public section

open MeasureTheory
open scoped FourierTransform

namespace Sphere3

/-- The inverse of the coordinate slice, `ℝ × Space d ≃ Space d.succ`, preserves volume. -/
lemma slice_symm_measurePreserving {d : ℕ} (i : Fin d.succ) :
    MeasurePreserving (Space.slice i).symm (volume : Measure (ℝ × Space d))
      (volume : Measure (Space d.succ)) := by
  have h := (slice_measurePreserving i).symm (Space.slice i).toHomeomorph.toMeasurableEquiv
  rwa [Homeomorph.toMeasurableEquiv_symm_coe, ContinuousLinearEquiv.coe_symm_toHomeomorph] at h

end Sphere3

namespace Space

variable {E : Type*} [NormedAddCommGroup E] {d : ℕ}

/-- An integrable function on `Space d.succ`, written in the coordinates `(z, b)` of
`ℝ × Space d` split off by the `i`-th coordinate slice, is integrable on the product. -/
lemma integrable_comp_slice_symm {f : Space d.succ → E} (hf : Integrable f) (i : Fin d.succ) :
    Integrable fun p : ℝ × Space d => f ((slice i).symm p) :=
  ((Sphere3.slice_symm_measurePreserving i).integrable_comp_emb
    (slice_symm_measurableEmbedding i)).2 hf

/-- Fubini over a coordinate slice: the integral of an integrable function on `Space d.succ`
is its iterated integral along the `i`-th coordinate line `z` and then over the remaining
coordinates `b`. -/
lemma integral_integral_slice_symm [NormedSpace ℝ E] {f : Space d.succ → E} (hf : Integrable f)
    (i : Fin d.succ) :
    ∫ b : Space d, ∫ z : ℝ, f ((slice i).symm (z, b)) = ∫ x, f x := by
  rw [← (Sphere3.slice_symm_measurePreserving i).integral_comp
    (slice_symm_measurableEmbedding i) f, Measure.volume_eq_prod,
    integral_prod_symm _ (integrable_comp_slice_symm hf i)]

/-- **The projection-slice theorem.** The Fourier transform of the integral of `f` along the lines
parallel to the `i`-th coordinate axis is the Fourier transform of `f` at the frequencies whose
`i`-th coordinate vanishes. -/
theorem fourier_integral_slice_symm [NormedSpace ℂ E]
    {f : Space d.succ → E} (hf : Integrable f) (i : Fin d.succ) (ξ : Space d) :
    𝓕 (fun b : Space d ↦ ∫ z : ℝ, f ((slice i).symm (z, b))) ξ =
      𝓕 f ((slice i).symm (0, ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_integral_slice_symm
    ((Real.fourierIntegral_convergent_iff _).2 hf) i]
  simp [inner_slice_symm, Circle.smul_def, integral_smul]

end Space
