/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Data.Set.Inclusion

/-!
# Enumerating nested subsets

A subset embedding identifies the enumeration of a subtype with a filter on the larger
subtype.
-/

public section

namespace EpsilonEridani.Set

/-- Applying the subset embedding gives the subtype inclusion. -/
theorem embeddingOfSubset_apply {α : Type*} {s t : Set α} (h : s ⊆ t) (x : s) :
    Set.embeddingOfSubset s t h x = Set.inclusion h x := (rfl)

end EpsilonEridani.Set

namespace EpsilonEridani.Finset

open _root_.Finset

variable {α : Type*} {s t : Set α}

/-- The subset embedding enumerates precisely the elements of the smaller set. -/
theorem map_univ_embeddingOfSubset [Fintype s] [Fintype t]
    [DecidablePred (· ∈ s)] (h : s ⊆ t) :
    univ.map (Set.embeddingOfSubset s t h) = univ.filter (fun x : t => (x : α) ∈ s) := by
  classical
  rw [Finset.map_eq_image, ← Finset.univ_filter_mem_range]
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
  exact ⟨fun ⟨y, hy⟩ => (congrArg Subtype.val hy) ▸ y.property,
    fun hx => ⟨⟨x, hx⟩, Subtype.ext rfl⟩⟩

/-- Mapping a filtered subset enumeration includes the subset condition in the ambient filter. -/
theorem map_filter_univ_embeddingOfSubset [Fintype s] [Fintype t]
    [DecidablePred (· ∈ s)] (h : s ⊆ t)
    (p : α → Prop) [DecidablePred p] :
    (univ.filter fun x : s => p x).map (Set.embeddingOfSubset s t h) =
      univ.filter (fun x : t => (x : α) ∈ s ∧ p x) := by
  calc
    _ = (univ.map (Set.embeddingOfSubset s t h)).filter (fun x : t => p x) :=
      (Finset.filter_map (p := fun x : t => p x)).symm
    _ = _ := by
      rw [map_univ_embeddingOfSubset h]
      ext x
      simp

end EpsilonEridani.Finset
