/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Set.Card

/-!
# Filtered finset cardinality

The cardinality of a finset filtered by membership in a set can be expressed as a set
intersection cardinality, as used to count rescaling exponents.
-/

public section

namespace EpsilonEridani

/-- Filtering a finset by set membership counts the elements in the intersection. -/
theorem card_filter_mem_eq_ncard_inter {β : Type*} (s : Finset β) (F : Set β)
    [DecidablePred (· ∈ F)] : (s.filter (· ∈ F)).card = ((s : Set β) ∩ F).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff]

end EpsilonEridani
