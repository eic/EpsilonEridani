/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Moments of the norm under a dilation, and integrals of constant shifts

The image of a measure `μ` on a normed space under the dilation `x ↦ c • x` has its moments of the
norm scaled by the corresponding power of `‖c‖`:
`∫ ‖x‖ ^ n ∂(μ.map (c • ·)) = ‖c‖ ^ n * ∫ ‖x‖ ^ n ∂μ`
(`MeasureTheory.integral_norm_pow_map_smul`). No integrability is needed: both sides vanish
together when `‖x‖ ^ n` is not integrable. For `n = 2` this says that dilating a distribution by
`c` scales its root-mean-square norm by `‖c‖`.

Under a finite measure, integration commutes with a constant shift:
`∫ (c - f) dμ = μ.real univ • c - ∫ f dμ` and `∫ (f - c) dμ = ∫ f dμ - μ.real univ • c` for
integrable `f` (`MeasureTheory.integral_const_sub`, `MeasureTheory.integral_sub_const`). Under a
probability measure these read `∫ (c - f) dμ = c - ∫ f dμ` and `∫ (f - c) dμ = ∫ f dμ - c`
(`MeasureTheory.integral_const_sub_of_isProbabilityMeasure`,
`MeasureTheory.integral_sub_const_of_isProbabilityMeasure`).
-/

public section

namespace MeasureTheory

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `n`-th moment of the norm of the image of a measure under the dilation `x ↦ c • x` is
`‖c‖ ^ n` times the `n`-th moment of the norm of the measure:
`∫ ‖x‖ ^ n ∂(μ.map (c • ·)) = ‖c‖ ^ n * ∫ ‖x‖ ^ n ∂μ`. -/
theorem integral_norm_pow_map_smul (μ : Measure E) (c : 𝕜) (n : ℕ) :
    ∫ x, ‖x‖ ^ n ∂(μ.map (c • ·)) = ‖c‖ ^ n * ∫ x, ‖x‖ ^ n ∂μ := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_smul, mul_pow]
  exact integral_const_mul _ _

section ConstShift

variable {α F : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {f : α → F}

/-- Under a finite measure, the integral of `c - f` is `μ.real univ • c - ∫ f dμ`. -/
theorem integral_const_sub [IsFiniteMeasure μ] (c : F) (hf : Integrable f μ) :
    ∫ x, c - f x ∂μ = μ.real Set.univ • c - ∫ x, f x ∂μ := by
  rw [integral_sub (integrable_const c) hf, integral_const]

/-- Under a finite measure, the integral of `f - c` is `∫ f dμ - μ.real univ • c`. -/
theorem integral_sub_const [IsFiniteMeasure μ] (c : F) (hf : Integrable f μ) :
    ∫ x, f x - c ∂μ = ∫ x, f x ∂μ - μ.real Set.univ • c := by
  rw [integral_sub hf (integrable_const c), integral_const]

/-- Under a probability measure, the integral of `c - f` is `c - ∫ f dμ`. -/
theorem integral_const_sub_of_isProbabilityMeasure [IsProbabilityMeasure μ] (c : F)
    (hf : Integrable f μ) : ∫ x, c - f x ∂μ = c - ∫ x, f x ∂μ := by
  rw [integral_const_sub c hf, probReal_univ, one_smul]

/-- Under a probability measure, the integral of `f - c` is `∫ f dμ - c`. -/
theorem integral_sub_const_of_isProbabilityMeasure [IsProbabilityMeasure μ] (c : F)
    (hf : Integrable f μ) : ∫ x, f x - c ∂μ = ∫ x, f x ∂μ - c := by
  rw [integral_sub_const c hf, probReal_univ, one_smul]

end ConstShift

end MeasureTheory
