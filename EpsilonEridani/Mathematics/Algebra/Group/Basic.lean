/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Group.Basic

/-!
# Conjugation by an involution is multiplicative

For an element `S` of a monoid with `S * S = 1`, the map `A ↦ S * A * S` is conjugation by the
unit `S = S⁻¹`, and therefore multiplicative. This is the step used to push a spin
representative of a discrete symmetry (a reflection, the space-time reflection) through a product
of gamma matrices.

## Main results

* `mul_mul_mul_of_mul_self_eq_one`: if `S * S = 1`, then
  `S * (A * B) * S = (S * A * S) * (S * B * S)`.
-/

public section

variable {M : Type*} [Monoid M] {S : M}

/-- **Conjugation by an involution is multiplicative**: if `S * S = 1`, then
`S * (A * B) * S = (S * A * S) * (S * B * S)`. -/
theorem mul_mul_mul_of_mul_self_eq_one (h : S * S = 1) (A B : M) :
    S * (A * B) * S = (S * A * S) * (S * B * S) := by
  simp only [mul_assoc]
  rw [← mul_assoc S S, h, one_mul]
