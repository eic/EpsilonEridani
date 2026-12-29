/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Fintype.Sets

/-!
# Enumerating finite set inclusions

The finite enumeration of a subtype embeds as a filter of the ambient enumeration.
-/

public section

namespace EpsilonEridani.Finset

/-- Enumerating a finite subset inside a finite set selects exactly the members of the subset. -/
theorem map_univ_inclusion {A : Type*} {s t : Set A} [Fintype s] [Fintype t]
    [DecidablePred fun x : t => (x : A) ∈ s] (h : s ⊆ t) :
    (Finset.univ : Finset s).map ⟨Set.inclusion h, Set.inclusion_injective h⟩ =
      Finset.univ.filter (fun x : t => (x : A) ∈ s) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

end EpsilonEridani.Finset
