/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Identities
import Mathlib.Tactic.Positivity

/-!
# Nonvanishing of a product of two sums of two squares

The Brahmagupta–Fibonacci identity writes `(a² + c²) (b² + d²)` as the sum of the squares of
`a b - c d` and `a d + c b`. In an ordered ring these two therefore do not both vanish if neither of
the pairs `(a, c)` and `(b, d)` does.
-/

public section

namespace EpsilonEridani

/-- The elements `a b - c d` and `a d + c b` have square sum `(a² + c²) (b² + d²)`, so they do not
both vanish if neither of the pairs `(a, c)` and `(b, d)` does. -/
theorem mul_sub_mul_ne_zero_or_mul_add_mul_ne_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b c d : R} (hac : a ≠ 0 ∨ c ≠ 0) (hbd : b ≠ 0 ∨ d ≠ 0) :
    a * b - c * d ≠ 0 ∨ a * d + c * b ≠ 0 := by
  by_contra! h
  have hsq := sq_add_sq_mul_sq_add_sq (x₁ := a) (x₂ := c) (y₁ := b) (y₂ := d)
  rw [h.1, h.2] at hsq
  have hac' : 0 < a ^ 2 + c ^ 2 := by rcases hac with h | h <;> positivity
  have hbd' : 0 < b ^ 2 + d ^ 2 := by rcases hbd with h | h <;> positivity
  simp [hac'.ne', hbd'.ne'] at hsq

end EpsilonEridani
