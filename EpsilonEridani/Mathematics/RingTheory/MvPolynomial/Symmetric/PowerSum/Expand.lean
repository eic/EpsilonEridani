/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Variable expansion of power sums

Expanding the variables in a power sum multiplies its index by the expansion factor.
-/

public section

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*} [Fintype σ]

/-- Substituting `X i ^ p` for each variable multiplies the index of a power sum by `p`. -/
@[simp↓] theorem expand_psum [CommSemiring R] (p k : ℕ) :
    expand p (psum σ R k) = psum σ R (p * k) := by
  simp only [psum, map_sum, map_pow, expand_X, pow_mul]

end EpsilonEridani
