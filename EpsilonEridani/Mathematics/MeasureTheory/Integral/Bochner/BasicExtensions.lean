/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import EpsilonEridani.Mathematics.Algebra.Order.Group.PosPart

/-!
# Moments of the norm under a dilation, integrals of constant shifts, and of negative parts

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

The integral of the negative part of a real function is at most the integral of its absolute
value (`MeasureTheory.integral_negPart_le_integral_abs`), the companion of Mathlib's
`MeasureTheory.abs_integral_le_integral_abs`.

A non-negative integrable function on a normed group that does not increase with the norm,
`‖x‖ ≤ ‖y‖ → f y ≤ f x`, is at least `f y` on the whole closed ball of radius `‖y‖` about the
origin, so by Markov's inequality `MeasureTheory.mul_meas_ge_le_integral_of_nonneg`
`f y * μ.real (closedBall 0 ‖y‖) ≤ ∫ f dμ`
(`MeasureTheory.mul_measureReal_closedBall_le_integral`). Where the volume of a ball grows without
bound, this forces the decay of `f` at infinity.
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

section NegPart

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- The integral of the negative part of a real function is at most the integral of its absolute
value, provided the absolute value is integrable. -/
theorem integral_negPart_le_integral_abs {f : α → ℝ} (hf : Integrable (fun x => |f x|) μ) :
    ∫ x, (f x)⁻ ∂μ ≤ ∫ x, |f x| ∂μ :=
  integral_mono_of_nonneg (.of_forall fun x => negPart_nonneg (f x)) hf
    (.of_forall fun x => negPart_le_abs (f x))

end NegPart

section NormAntitone

variable {α : Type*} [SeminormedAddGroup α] {mα : MeasurableSpace α} {μ : Measure α}

/-- A non-negative integrable function that does not increase with the norm,
`‖x‖ ≤ ‖y‖ → f y ≤ f x`, satisfies `f y * μ.real (closedBall 0 ‖y‖) ≤ ∫ f dμ`: it is at least
`f y` on the closed ball of radius `‖y‖` about the origin. -/
theorem mul_measureReal_closedBall_le_integral {f : α → ℝ} (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ) (hf : ∀ ⦃x y : α⦄, ‖x‖ ≤ ‖y‖ → f y ≤ f x) (y : α) :
    f y * μ.real (Metric.closedBall 0 ‖y‖) ≤ ∫ x, f x ∂μ := by
  rcases le_or_gt (f y) 0 with hy | hy
  · exact (mul_nonpos_of_nonpos_of_nonneg hy measureReal_nonneg).trans
      (integral_nonneg_of_ae hf_nonneg)
  -- The ball lies in the superlevel set `{x | f y ≤ f x}`, which has finite measure since
  -- `0 < f y`; Markov's inequality bounds `f y` times its measure.
  have hsub : Metric.closedBall 0 ‖y‖ ⊆ {x | f y ≤ f x} := fun x hx =>
    hf (mem_closedBall_zero_iff.1 hx)
  calc f y * μ.real (Metric.closedBall 0 ‖y‖) ≤ f y * μ.real {x | f y ≤ f x} := by
        gcongr
        exact (hf_int.measure_ge_lt_top hy).ne
    _ ≤ ∫ x, f x ∂μ := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (f y)

end NormAntitone

end MeasureTheory
