/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Elements below a pairwise disjoint family

In a partial order with a bottom element, a non-bottom element lies below at most one element of
a pairwise disjoint family (`Set.PairwiseDisjoint.eq_of_le_of_le`), since two members both above
it are not disjoint and so coincide by `Set.PairwiseDisjoint.elim`. This is the form in which a
family of disjoint subobjects assigns a unique member to each non-empty subobject of one of them.
-/

public section

namespace Set.PairwiseDisjoint

variable {α : Type*} [PartialOrder α] [OrderBot α] {M : Set α} {a b c : α}

/-- A non-bottom element lies below at most one element of a pairwise disjoint family. -/
theorem eq_of_le_of_le (hM : M.PairwiseDisjoint id) (ha : a ≠ ⊥) (hb : b ∈ M) (hc : c ∈ M)
    (hab : a ≤ b) (hac : a ≤ c) : b = c :=
  hM.elim hb hc fun hd => ha (disjoint_self.mp (hd.mono hab hac))

end Set.PairwiseDisjoint
