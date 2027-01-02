/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import EpsilonEridani.Mathematics.Algebra.Order.Group.PosPart
import EpsilonEridani.Mathematics.MeasureTheory.Function.L1Space.IntegrableExtensions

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
`MeasureTheory.integral_sub_const_of_isProbabilityMeasure`). A function that stays within distance
`C` of a constant `c` therefore has its mean within `C` of `c`
(`MeasureTheory.norm_const_sub_integral_le`).

A constant factor and a difference leave the integral, `∫ k • (u - v) dμ = k • (∫ u dμ - ∫ v dμ)`,
when `v` and the scaled difference are integrable (`MeasureTheory.integral_const_smul_sub`).

The integral of the negative part of a real function is at most the integral of its absolute
value (`MeasureTheory.integral_negPart_le_integral_abs`), the companion of Mathlib's
`MeasureTheory.abs_integral_le_integral_abs`.

Markov's inequality restricted to a subset: a non-negative integrable real function that is at
least `c` on a set `s` satisfies `c * μ.real s ≤ ∫ f dμ`
(`MeasureTheory.mul_measureReal_le_integral_of_le_on`), with no measurability or finiteness
assumption on `s`.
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

/-- Under a probability measure, the mean of a function that is a.e. within distance `C` of a
constant `c` is within distance `C` of `c`. -/
theorem norm_const_sub_integral_le [IsProbabilityMeasure μ] {c : F} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hC : ∀ᵐ x ∂μ, ‖c - f x‖ ≤ C) :
    ‖c - ∫ x, f x ∂μ‖ ≤ C := by
  simpa [integral_const_sub_of_isProbabilityMeasure c (.of_bound_const_sub hf c C hC)] using
    norm_integral_le_of_norm_le_const hC

end ConstShift

/-- The integral of a scaled difference `k • (u - v)`, when it and `v` are integrable: for `k ≠ 0`
these control `u`. -/
theorem integral_const_smul_sub {α 𝕜 G : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [NormedDivisionRing 𝕜] [NormedAddCommGroup G] [NormedSpace ℝ G] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    [SMulCommClass ℝ 𝕜 G] (k : 𝕜) {u v : α → G} (hv : Integrable v μ)
    (h : Integrable (fun a => k • (u a - v a)) μ) :
    ∫ a, k • (u a - v a) ∂μ = k • (∫ a, u a ∂μ - ∫ a, v a ∂μ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [zero_smul, integral_zero]
  have hu : Integrable u μ := by
    simpa only [Pi.add_def, sub_add_cancel] using ((integrable_smul_iff hk _).mp h).add hv
  rw [integral_smul, integral_sub hu hv]

section NegPart

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- The integral of the negative part of a real function is at most the integral of its absolute
value, provided the absolute value is integrable. -/
theorem integral_negPart_le_integral_abs {f : α → ℝ} (hf : Integrable (fun x => |f x|) μ) :
    ∫ x, (f x)⁻ ∂μ ≤ ∫ x, |f x| ∂μ :=
  integral_mono_of_nonneg (.of_forall fun x => negPart_nonneg (f x)) hf
    (.of_forall fun x => negPart_le_abs (f x))

end NegPart

section Markov

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- Markov's inequality restricted to a subset: a non-negative integrable function that is at
least `c` on a set `s` satisfies `c * μ.real s ≤ ∫ f dμ`. No measurability of `s` is needed. -/
theorem mul_measureReal_le_integral_of_le_on {f : α → ℝ} {s : Set α} {c : ℝ}
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hf_int : Integrable f μ) (hc : ∀ x ∈ s, c ≤ f x) :
    c * μ.real s ≤ ∫ x, f x ∂μ := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 measureReal_nonneg).trans
      (integral_nonneg_of_ae hf_nonneg)
  -- `s` lies in the superlevel set `{x | c ≤ f x}`, which has finite measure since `0 < c`;
  -- Markov's inequality bounds `c` times its measure.
  calc c * μ.real s ≤ c * μ.real {x | c ≤ f x} := by
        gcongr
        · exact (hf_int.measure_ge_lt_top hc0).ne
        · exact hc
    _ ≤ ∫ x, f x ∂μ := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int c

end Markov

end MeasureTheory
