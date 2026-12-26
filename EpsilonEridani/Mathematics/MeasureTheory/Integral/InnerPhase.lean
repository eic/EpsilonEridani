/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrated inner products of vectors that differ by a phase

If two families of vectors differ by a phase, `B ω = exp(i φ(ω)) A ω`, then their integrated inner
product is the integral of the phase against the measure with density `‖A‖²`
(`integral_inner_eq_integral_exp_withDensity`). For amplitudes of a field at two positions, with the
phase given by translation covariance, this is the spectral representation of the bilocal matrix
element.
-/

public section

namespace EpsilonEridani

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The inner product of a vector with itself times a phase is the phase times the squared norm. -/
theorem inner_exp_mul_I_smul_self {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) (θ : ℝ) : ⟪x, Complex.exp (θ * Complex.I) • x⟫_ℂ =
      ‖x‖ ^ 2 • Complex.exp (θ * Complex.I) := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [mul_comm]

/-- The integrated inner product of `A` with `B = exp(i φ) A` is the integral of the phase
`exp(i φ)` against the measure weighted by `‖A‖²`. -/
theorem integral_inner_eq_integral_exp_withDensity {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure α} {φ : α → ℝ} {A B : α → E}
    (hA : AEMeasurable (fun ω => ‖A ω‖ₑ ^ 2) μ)
    (hB : ∀ᵐ ω ∂μ, B ω = Complex.exp (φ ω * Complex.I) • A ω) :
    ∫ ω, ⟪A ω, B ω⟫_ℂ ∂μ =
      ∫ ω, Complex.exp (φ ω * Complex.I) ∂μ.withDensity fun ω => ‖A ω‖ₑ ^ 2 := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hA
    (.of_forall fun ω => ENNReal.pow_lt_top eNorm_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hB] with ω hω
  rw [hω, inner_exp_mul_I_smul_self]
  simp

end EpsilonEridani
