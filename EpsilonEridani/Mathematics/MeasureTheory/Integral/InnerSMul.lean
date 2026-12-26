/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrated inner products of proportional vectors

If two families of vectors are proportional, `B ω = f ω • A ω`, then their integrated inner product
is the integral of the factor `f` against the measure with density `‖A‖²`
(`integral_inner_eq_integral_withDensity`). For amplitudes of a field at two positions, where `f` is
the phase given by translation covariance, this is the spectral representation of the bilocal
matrix element.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The inner product of a vector with a multiple of itself is the factor times the squared
norm. -/
theorem inner_smul_self_right (x : E) (c : 𝕜) : ⟪x, c • x⟫_𝕜 = ‖x‖ ^ 2 • c := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.real_smul_eq_coe_mul, mul_comm]
  simp

/-- The integrated inner product of `A` with `B = f • A` is the integral of `f` against the measure
weighted by `‖A‖²`. -/
theorem integral_inner_eq_integral_withDensity {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → 𝕜} {A B : α → E} (hA : AEMeasurable (fun ω => ‖A ω‖ₑ ^ 2) μ)
    (hB : ∀ᵐ ω ∂μ, B ω = f ω • A ω) :
    ∫ ω, ⟪A ω, B ω⟫_𝕜 ∂μ = ∫ ω, f ω ∂μ.withDensity fun ω => ‖A ω‖ₑ ^ 2 := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hA
    (.of_forall fun ω => ENNReal.pow_lt_top eNorm_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hB] with ω hω
  rw [hω, inner_smul_self_right]
  simp

end EpsilonEridani
