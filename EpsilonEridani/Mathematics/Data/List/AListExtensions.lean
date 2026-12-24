/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.List.AList

/-!
# Lookup in an association list with fewer entries

If the entries of an association list `s₁` are among those of `s₂`, every value `s₁` stores at a
key is stored by `s₂` at the same key (`AList.mem_lookup_of_entries_subset_entries`). This is the
lookup counterpart of `AList.keys_subset_keys_of_entries_subset_entries`: what is looked up in a
restriction of an association list is unchanged in the full list.
-/

public section

namespace AList

variable {α : Type*} {β : α → Type*} [DecidableEq α]

/-- If the entries of `s₁` are among those of `s₂`, every value stored by `s₁` at a key is stored
by `s₂` at the same key. -/
theorem mem_lookup_of_entries_subset_entries {s₁ s₂ : AList β} (h : s₁.entries ⊆ s₂.entries)
    {a : α} {b : β a} (hb : b ∈ s₁.lookup a) : b ∈ s₂.lookup a :=
  mem_lookup_iff.mpr (h (mem_lookup_iff.mp hb))

end AList
