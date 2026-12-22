/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Decomposing a finite set by its maximal elements

Every element of a finite set `F` in a preorder lies below a maximal element of `F`
(`Set.Finite.exists_le_maximal`), so `F` is the union of its maximal elements and of the
elements of `F` strictly below each of them (`Set.Finite.eq_union_iUnion_setOf_lt`).
-/

public section

namespace Set.Finite

variable {α : Type*} [Preorder α] {F : Set α}

/-- A finite set in a preorder is the union of its maximal elements and of its elements
strictly below each maximal element. -/
theorem eq_union_iUnion_setOf_lt (hF : F.Finite) :
    F = {γ | Maximal (· ∈ F) γ} ∪ ⋃ γ : {γ | Maximal (· ∈ F) γ}, {δ ∈ F | δ < γ} := by
  refine Subset.antisymm (fun δ hδ => ?_) (union_subset (fun _ hγ => hγ.prop) ?_)
  · obtain ⟨γ, hδγ, hγ⟩ := hF.exists_le_maximal hδ
    by_cases hγδ : γ ≤ δ
    -- `δ` lies above the maximal element `γ`, so it is maximal itself
    · exact .inl ⟨hδ, fun _ hε hδε => (hγ.2 hε (hγδ.trans hδε)).trans hγδ⟩
    · exact .inr (mem_iUnion.mpr ⟨⟨γ, hγ⟩, hδ, lt_of_le_not_ge hδγ hγδ⟩)
  · exact iUnion_subset fun _ _ hδ => hδ.1

end Set.Finite
