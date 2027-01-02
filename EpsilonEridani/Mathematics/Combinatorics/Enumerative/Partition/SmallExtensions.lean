/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Small
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# The finite set of partitions of two

TauCeti's `Nat.Partition.sort_parts_two` identifies the two possible lists of parts.
The corresponding partitions are distinct and form the full finite set of partitions of two.
This enumeration reduces a sum over partitions of two to the terms for `(2)` and `(1, 1)`.
-/

public section

namespace Nat.Partition

/-- The partitions `(2)` and `(1, 1)` are distinct. -/
theorem indiscrete_two_ne_ones : indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := by
  intro h
  have hcard := congrArg (fun ξ : Partition 2 => ξ.parts.card) h
  simp at hcard

/-- The finite set of partitions of two consists of `(2)` and `(1, 1)`. -/
theorem univ_two : (Finset.univ : Finset (Partition 2)) =
    {indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
  refine le_antisymm (fun ξ _ => ?_) (Finset.subset_univ _)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases sort_parts_two ξ with h | h
  · left
    apply Nat.Partition.ext
    rw [indiscrete_parts (by decide : 2 ≠ 0), ← Multiset.sort_eq ξ.parts (· ≥ ·), h,
      Multiset.coe_singleton]
  · right
    apply Nat.Partition.ext
    rw [TauCeti.Nat.Partition.ones_parts, ← Multiset.coe_replicate,
      ← Multiset.sort_eq ξ.parts (· ≥ ·), h]
    simp only [List.replicate_succ, List.replicate_zero]

end Nat.Partition
