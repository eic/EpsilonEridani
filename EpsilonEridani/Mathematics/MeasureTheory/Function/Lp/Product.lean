/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Isometric product of Lebesgue-space functions

TauCeti's `MeasureTheory.Lp.prodMulL` is a linear isometry in the second argument when
the first argument has unit norm and the coefficient norm is multiplicative.
-/

public section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace EpsilonEridani

variable {α β A : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite ν]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NonUnitalNormedRing A] [NormMulClass A]
  [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- Taking the pointwise product with a fixed unit-norm function in the first factor
is a linear isometry from the second Lebesgue space into the product space. -/
noncomputable def prodMulₗᵢ (F : Lp A p μ) (hF : ‖F‖ = 1) :
    Lp A p ν →ₗᵢ[𝕜] Lp A p (μ.prod ν) where
  toLinearMap := (prodMulL 𝕜 F).toLinearMap
  norm_map' G := by simp [hF]

/-- The product isometry acts by taking the pointwise product of the two factors. -/
@[simp]
theorem prodMulₗᵢ_apply (F : Lp A p μ) (hF : ‖F‖ = 1) (G : Lp A p ν) :
    prodMulₗᵢ 𝕜 F hF G = prodMul F G :=
  prodMulL_apply F G

end EpsilonEridani
