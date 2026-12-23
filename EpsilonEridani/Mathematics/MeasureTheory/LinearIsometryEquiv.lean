/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Change of variables by a linear isometry on a product space

A linear isometry of a finite-dimensional real inner product space `E` preserves volume on the
product `ℝ × E` when acting on its second coordinate. Consequently integrability on the product
is invariant under this change of variables.
-/

public section

namespace EpsilonEridani

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Applying a linear isometry to the second coordinate of `ℝ × E` preserves volume. -/
theorem measurePreserving_prodMap_linearIsometryEquiv (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (Prod.map (id : ℝ → ℝ) R) volume volume :=
  (MeasurePreserving.id volume).prod R.measurePreserving

/-- Integrability on `ℝ × E` is invariant under a linear isometry of the second coordinate. -/
theorem integrable_comp_prodMap_linearIsometryEquiv_iff {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] (R : E ≃ₗᵢ[ℝ] E) {φ : ℝ × E → F} :
    Integrable (fun z : ℝ × E => φ (z.1, R z.2)) ↔ Integrable φ :=
  (measurePreserving_prodMap_linearIsometryEquiv R).integrable_comp_emb
    ((MeasurableEquiv.refl ℝ).prodCongr R.toMeasurableEquiv).measurableEmbedding

end EpsilonEridani
