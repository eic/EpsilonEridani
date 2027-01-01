/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# Vanishing sums of nonnegative multisets

A sum of nonnegative elements of a multiset vanishes exactly when every element does
(`Multiset.sum_eq_zero_iff_of_nonneg`), the multiset companion of Mathlib's
`Finset.sum_eq_zero_iff_of_nonneg`. Applied twice, the same holds for a double sum
`∑_{a ∈ s} ∑_{b ∈ t} w a b` of nonnegative weights
(`Multiset.sum_map_sum_map_eq_zero_iff_of_nonneg`), the form of a sum over the ordered pairs of
members of a multiset.
-/

public section

namespace Multiset

variable {α β M : Type*} [AddCommMonoid M]

/-- A double sum `∑_{a ∈ s} ∑_{b ∈ t} w a b` vanishes when every term does. -/
theorem sum_map_sum_map_eq_zero {s : Multiset α} {t : Multiset β} {w : α → β → M}
    (h : ∀ a ∈ s, ∀ b ∈ t, w a b = 0) : (s.map fun a => (t.map (w a)).sum).sum = 0 :=
  sum_eq_zero (forall_mem_map_iff.2 fun a ha => sum_eq_zero (forall_mem_map_iff.2 (h a ha)))

variable [PartialOrder M] [IsOrderedAddMonoid M]

/-- A sum of nonnegative elements of a multiset vanishes exactly when every element does. -/
theorem sum_eq_zero_iff_of_nonneg {s : Multiset M} (h : ∀ x ∈ s, 0 ≤ x) :
    s.sum = 0 ↔ ∀ x ∈ s, x = 0 :=
  ⟨all_zero_of_le_zero_le_of_sum_eq_zero h, sum_eq_zero⟩

/-- A double sum `∑_{a ∈ s} ∑_{b ∈ t} w a b` of nonnegative terms vanishes exactly when every
term does. -/
theorem sum_map_sum_map_eq_zero_iff_of_nonneg {s : Multiset α} {t : Multiset β} {w : α → β → M}
    (hw : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ w a b) :
    (s.map fun a => (t.map (w a)).sum).sum = 0 ↔ ∀ a ∈ s, ∀ b ∈ t, w a b = 0 := by
  rw [sum_eq_zero_iff_of_nonneg
    (forall_mem_map_iff.2 fun a ha => sum_nonneg (forall_mem_map_iff.2 (hw a ha))),
    forall_mem_map_iff]
  exact forall₂_congr fun a ha =>
    (sum_eq_zero_iff_of_nonneg (forall_mem_map_iff.2 (hw a ha))).trans forall_mem_map_iff

end Multiset
