/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-!
# Positive and negative parts in an ordered ring

The interaction of the positive part `a⁺ = a ⊔ 0` and the negative part `a⁻ = -a ⊔ 0` with
multiplication in a linearly ordered ring. Scaling a family of signed weights by a non-negative
factor scales the parts carried by its positive and its negative members by the same factor.

## Main results

* `posPart_mul_of_nonneg_left`, `negPart_mul_of_nonneg_left`: in a linearly ordered ring, scaling
  by a non-negative factor commutes with taking the positive and negative parts.
-/

public section

variable {α : Type*} [Ring α] [LinearOrder α] [PosMulMono α] {c : α}

/-- Scaling by a non-negative factor commutes with taking the positive part. -/
lemma posPart_mul_of_nonneg_left (hc : 0 ≤ c) (a : α) : (c * a)⁺ = c * a⁺ := by
  simp only [posPart_def, mul_max_of_nonneg _ _ hc, mul_zero]

/-- Scaling by a non-negative factor commutes with taking the negative part. -/
lemma negPart_mul_of_nonneg_left (hc : 0 ≤ c) (a : α) : (c * a)⁻ = c * a⁻ := by
  simp only [negPart_def, mul_max_of_nonneg _ _ hc, mul_neg, mul_zero]
