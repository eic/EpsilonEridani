/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-!
# Extensions of the positive and negative parts

Further facts about the positive part `a⁺ = a ⊔ 0` and the negative part `a⁻ = -a ⊔ 0` (and
their multiplicative versions `a⁺ᵐ`, `a⁻ᵐ`), complementing `Mathlib.Algebra.Order.Group.PosPart`.
They are used to split a family of signed weights into the parts carried by its positive and its
negative members.

## Main results

* `oneLePart_le_mabs`, `leOnePart_le_mabs` and their additive versions `posPart_le_abs`,
  `negPart_le_abs`: both parts are bounded by the absolute value.
* `leOnePart_eq_ite_lt_mabs` and its additive version `negPart_eq_ite_lt_abs`: in a linear order
  the negative part of `a` is `|a|` when `a < 0`, and `0` otherwise.
* `posPart_mul_of_nonneg_left`, `negPart_mul_of_nonneg_left`: in a linearly ordered ring, scaling
  by a non-negative factor commutes with taking the positive and negative parts.
-/

public section

variable {α : Type*}

section Lattice

variable [Lattice α] [Group α] [MulLeftMono α] [MulRightMono α]

/-- The positive part of an element is at most its absolute value. -/
@[to_additive /-- The positive part of an element is at most its absolute value. -/]
lemma oneLePart_le_mabs (a : α) : a⁺ᵐ ≤ |a|ₘ := sup_le (le_mabs_self a) (one_le_mabs a)

/-- The negative part of an element is at most its absolute value. -/
@[to_additive /-- The negative part of an element is at most its absolute value. -/]
lemma leOnePart_le_mabs (a : α) : a⁻ᵐ ≤ |a|ₘ := sup_le (inv_le_mabs a) (one_le_mabs a)

end Lattice

section LinearOrder

variable [LinearOrder α] [Group α] [MulLeftMono α]

/-- The negative part of `a` is `|a|ₘ` when `a < 1`, and `1` otherwise. -/
@[to_additive /-- The negative part of `a` is `|a|` when `a < 0`, and `0` otherwise. -/]
lemma leOnePart_eq_ite_lt_mabs (a : α) : a⁻ᵐ = if a < 1 then |a|ₘ else 1 := by
  rw [leOnePart_eq_ite_lt]
  split_ifs with h
  exacts [(mabs_of_lt_one h).symm, rfl]

end LinearOrder

section Ring

variable [Ring α] [LinearOrder α] [PosMulMono α] {c : α}

/-- Scaling by a non-negative factor commutes with taking the positive part. -/
lemma posPart_mul_of_nonneg_left (hc : 0 ≤ c) (a : α) : (c * a)⁺ = c * a⁺ := by
  simp only [posPart_def, mul_max_of_nonneg _ _ hc, mul_zero]

/-- Scaling by a non-negative factor commutes with taking the negative part. -/
lemma negPart_mul_of_nonneg_left (hc : 0 ≤ c) (a : α) : (c * a)⁻ = c * a⁻ := by
  simp only [negPart_def, mul_max_of_nonneg _ _ hc, mul_neg, mul_zero]

end Ring
