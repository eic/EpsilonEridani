/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
/-!

# The variance of a single random variable

Mathlib's `ProbabilityTheory.evariance_eq_zero_iff` characterises the random variables of zero
extended variance, and `ProbabilityTheory.ae_eq_integral_of_variance_eq_zero` gives one direction
for the real variance. This file records the real-valued equivalence for a square-integrable
random variable, in which form it enters the covariance matrix of a finite family
(`EpsilonEridani.ProbabilityTheory.ae_eq_integral_iff_covarianceMatrix_mulVec_eq_zero`).

The variance also measures how far averaging fails to commute with a nonlinear function: the mean
of a quadratic `a X² + b X + c` differs from its value at the mean `μ[X]` by exactly `a Var[X]`,
and the ratio `⟨X²⟩ / ⟨X⟩²` of the first two moments is `1 + Var[X] / ⟨X⟩²`, hence at least `1`.

All declarations live in the namespace `EpsilonEridani.ProbabilityTheory`.

## Main results

* `variance_eq_zero_iff`: a square-integrable random variable has zero variance exactly when it is
  almost surely equal to its integral.
* `integral_quadratic_sub_eq_mul_variance`: for a square-integrable random variable, the mean of
  `a X² + b X + c` minus its value at the mean is `a` times the variance.
* `moment_two_div_moment_one_sq_eq_one_add`, `one_le_moment_two_div_moment_one_sq`: for a
  square-integrable random variable of nonzero mean, `⟨X²⟩ / ⟨X⟩² = 1 + Var[X] / ⟨X⟩²`, hence at
  least `1`.
-/

public section

namespace EpsilonEridani
namespace ProbabilityTheory

open MeasureTheory _root_.ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Finite

variable [IsFiniteMeasure μ]

/-- A square-integrable random variable has zero variance exactly when it is almost surely equal
to its integral `μ[·]`. -/
theorem variance_eq_zero_iff {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ] = 0 ↔ Y =ᵐ[μ] fun _ => μ[Y] := by
  rw [← evariance_eq_zero_iff hY.aemeasurable, variance, ENNReal.toReal_eq_zero_iff,
    or_iff_left (evariance_lt_top hY).ne]

end Finite

section Probability

variable [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- Averaging does not commute with a nonlinear function: for a square-integrable random variable
`X`, the mean of the quadratic `a X² + b X + c` differs from its value at the mean `μ[X]` by exactly
`a` times the variance of `X`. -/
theorem integral_quadratic_sub_eq_mul_variance (hX : MemLp X 2 μ) (a b c : ℝ) :
    (∫ ω, (a * X ω ^ 2 + b * X ω + c) ∂μ) - (a * μ[X] ^ 2 + b * μ[X] + c) = a * Var[X; μ] := by
  have h2 : Integrable (fun ω => X ω ^ 2) μ := hX.integrable_sq
  have h1 : Integrable X μ := hX.integrable one_le_two
  rw [variance_eq_sub hX,
    integral_add (f := fun ω => a * X ω ^ 2 + b * X ω) ((h2.const_mul a).add (h1.const_mul b))
      (integrable_const c),
    integral_add (f := fun ω => a * X ω ^ 2) (g := fun ω => b * X ω) (h2.const_mul a)
      (h1.const_mul b), integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul]
  simp only [Pi.pow_apply]
  ring

/-- For a square-integrable random variable `X` of nonzero mean, the ratio `⟨X²⟩ / ⟨X⟩²` of its
first two moments is `1 + Var[X] / ⟨X⟩²`. -/
theorem moment_two_div_moment_one_sq_eq_one_add (hX : MemLp X 2 μ) (h1 : moment X 1 μ ≠ 0) :
    moment X 2 μ / moment X 1 μ ^ 2 = 1 + Var[X; μ] / moment X 1 μ ^ 2 := by
  rw [variance_eq_sub hX]
  simp only [moment_def, pow_one] at h1 ⊢
  field_simp
  ring

/-- For a square-integrable random variable `X` of nonzero mean, the ratio `⟨X²⟩ / ⟨X⟩²` of its
first two moments is at least `1`: the mean square is at least the square of the mean. -/
theorem one_le_moment_two_div_moment_one_sq (hX : MemLp X 2 μ) (h1 : moment X 1 μ ≠ 0) :
    1 ≤ moment X 2 μ / moment X 1 μ ^ 2 := by
  rw [moment_two_div_moment_one_sq_eq_one_add hX h1, le_add_iff_nonneg_right]
  exact div_nonneg (variance_nonneg _ _) (sq_nonneg _)

end Probability

end ProbabilityTheory
end EpsilonEridani
