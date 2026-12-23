/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The law of total variance for functions with values in a real inner product space

Let `f` be a square-integrable function on a finite measure space `(α, μ)` with values in a real
Hilbert space `E`, and let `m` be a sub-σ-algebra. The conditional expectation `μ[f | m]` is the
orthogonal projection of `f` onto the square-integrable `m`-measurable functions, so the residual
`f - μ[f | m]` is orthogonal to every such function:

`∫ ⟪μ[f | m], g⟫ dμ = ∫ ⟪f, g⟫ dμ` for `g` square-integrable and `m`-measurable.

Taking `g = μ[f | m]` gives the Pythagorean decomposition of the second moment,

`∫ ‖μ[f | m]‖² dμ + ∫ ‖f - μ[f | m]‖² dμ = ∫ ‖f‖² dμ`.

On a probability space, `μ[f | m]` has the same integral as `f`, so subtracting `‖∫ f dμ‖²` from
both sides turns this into the law of total variance: the variance of `f` is the variance of its
conditional expectation plus the mean conditional variance. For real-valued `f` that is Mathlib's
`ProbabilityTheory.integral_condVar_add_variance_condExp`; Mathlib's conditional variance is
real-valued only, while complex amplitudes and, more generally, Hilbert-space-valued functions
need the form here.

## Main results

* `MeasureTheory.MemLp.integral_inner_condExp_left`: `∫ ⟪μ[f | m], g⟫ = ∫ ⟪f, g⟫` for a
  square-integrable `m`-measurable `g`.
* `MeasureTheory.MemLp.integral_norm_condExp_sq_add_integral_norm_sub_condExp_sq`:
  `∫ ‖μ[f | m]‖² + ∫ ‖f - μ[f | m]‖² = ∫ ‖f‖²`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MeasureTheory.MemLp

variable {α E : Type*} {m mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ] {f g : α → E}

/-- **The residual of a conditional expectation is orthogonal to `L²(m)`.** For square-integrable
`f` and `g` on a finite measure space with `g` almost everywhere `m`-measurable,
`∫ ⟪μ[f | m], g⟫ dμ = ∫ ⟪f, g⟫ dμ`. -/
theorem integral_inner_condExp_left (hm : m ≤ mα) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hgm : AEStronglyMeasurable[m] g μ) :
    ∫ x, ⟪μ[f | m] x, g x⟫ ∂μ = ∫ x, ⟪f x, g x⟫ ∂μ := by
  have hpull : μ[fun x ↦ ⟪f x, g x⟫ | m] =ᵐ[μ] fun x ↦ ⟪μ[f | m] x, g x⟫ :=
    condExp_bilin_of_aestronglyMeasurable_right (innerSL ℝ) hgm
      (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hf hg))
      (hf.integrable one_le_two)
  rw [← integral_congr_ae hpull, integral_condExp hm]

/-- **Pythagoras for the conditional expectation.** For a square-integrable `f` on a finite
measure space, `∫ ‖μ[f | m]‖² dμ + ∫ ‖f - μ[f | m]‖² dμ = ∫ ‖f‖² dμ`: the second moment splits
into that of the conditional expectation and the mean squared residual. On a probability space,
subtracting `‖∫ f dμ‖²` gives the law of total variance. -/
theorem integral_norm_condExp_sq_add_integral_norm_sub_condExp_sq (hf : MemLp f 2 μ) :
    ∫ x, ‖μ[f | m] x‖ ^ 2 ∂μ + ∫ x, ‖f x - μ[f | m] x‖ ^ 2 ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  by_cases hm : m ≤ mα
  swap
  · simp [condExp_of_not_le hm]
  have hc : MemLp (μ[f | m]) 2 μ := hf.condExp one_le_two
  have horth := integral_inner_condExp_left hm hf hc
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hsq {h : α → E} (hh : MemLp h 2 μ) : Integrable (fun x ↦ ‖h x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hinner : Integrable (fun x ↦ ⟪f x, μ[f | m] x⟫) μ :=
    memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hf hc)
  simp_rw [real_inner_self_eq_norm_sq] at horth
  simp_rw [norm_sub_sq_real]
  have hdiff : Integrable (fun x ↦ ‖f x‖ ^ 2 - 2 * ⟪f x, μ[f | m] x⟫) μ :=
    (hsq hf).sub (hinner.const_mul 2)
  rw [integral_add hdiff (hsq hc), integral_sub (hsq hf) (hinner.const_mul 2), integral_const_mul,
    ← horth]
  ring

end MeasureTheory.MemLp
