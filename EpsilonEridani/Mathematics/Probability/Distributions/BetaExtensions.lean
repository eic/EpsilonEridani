/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Probability.Distributions.Beta

/-!
# The normalizing constant of the beta distribution with shape parameters `2` and `2`

Mathlib's beta distribution `ProbabilityTheory.betaMeasure α β` has density
`x ^ (α - 1) (1 - x) ^ (β - 1) / beta α β` on `(0, 1)`, with normalizing constant
`ProbabilityTheory.beta α β = Γ(α) Γ(β) / Γ(α + β)`. This file records its value
`ProbabilityTheory.beta_two_two : beta 2 2 = 1 / 6` at shape parameters `2` and `2`, the case in
which the density is the quadratic `6 x (1 - x)`.
-/

public section

namespace ProbabilityTheory

/-- The normalizing constant of the beta distribution with shape parameters `2` and `2` is
`Γ(2) Γ(2) / Γ(4) = 1 / 6`. -/
@[simp]
theorem beta_two_two : beta 2 2 = 1 / 6 := by
  rw [beta, show (2 : ℝ) + 2 = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Real.Gamma_two]
  norm_num [Nat.factorial]

end ProbabilityTheory
