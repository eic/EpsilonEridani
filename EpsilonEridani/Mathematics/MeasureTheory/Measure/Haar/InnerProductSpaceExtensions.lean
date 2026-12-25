/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Change of variables by a linear isometry on a product space

A linear isometry between finite-dimensional real inner product spaces preserves the product
of an arbitrary s-finite measure on the first coordinate and volume on the second coordinate.
Consequently integrability and integrals are invariant under this change of variables.
-/

public section

namespace EpsilonEridani

open MeasureTheory

variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Applying a linear isometry to the second coordinate preserves the product measure. -/
theorem _root_.LinearIsometryEquiv.measurePreserving_prodMap_id (R : E ≃ₗᵢ[ℝ] F)
    (μ : Measure α) [SFinite μ] :
    MeasurePreserving (Prod.map id R) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod R.measurePreserving

/-- Integrability on a product is invariant under a linear isometry of the second coordinate. -/
theorem _root_.LinearIsometryEquiv.integrable_comp_prodMap_id_iff {G : Type*} [TopologicalSpace G]
    [ContinuousENorm G] (R : E ≃ₗᵢ[ℝ] F) (μ : Measure α) [SFinite μ] {φ : α × F → G} :
    Integrable (fun z : α × E => φ (z.1, R z.2)) (μ.prod volume) ↔
      Integrable φ (μ.prod volume) :=
  (R.measurePreserving_prodMap_id μ).integrable_comp_emb
    ((MeasurableEquiv.refl α).prodCongr R.toMeasurableEquiv).measurableEmbedding

/-- The product integral is invariant under a linear isometry of the second coordinate. -/
theorem _root_.LinearIsometryEquiv.integral_comp_prodMap_id {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (R : E ≃ₗᵢ[ℝ] F) (μ : Measure α) [SFinite μ] (φ : α × F → G) :
    ∫ z : α × E, φ (z.1, R z.2) ∂(μ.prod volume) = ∫ z, φ z ∂(μ.prod volume) :=
  (R.measurePreserving_prodMap_id μ).integral_comp
    ((MeasurableEquiv.refl α).prodCongr R.toMeasurableEquiv).measurableEmbedding φ

end EpsilonEridani
