/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Logic.Embedding.Set
public import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Enumerating nested subsets

A subset embedding identifies the enumeration of a subtype with a filter on the larger
subtype.
-/

public section

namespace EpsilonEridani.Finset

open _root_.Finset

variable {α : Type*} {s t : Set α}

/-- The subset embedding enumerates precisely the elements of the smaller set. -/
@[simp]
theorem map_univ_embeddingOfSubset [Fintype s] [Fintype t]
    [DecidablePred (fun x : t => (x : α) ∈ s)] (h : s ⊆ t) :
    univ.map (Set.embeddingOfSubset s t h) = univ.filter (fun x : t => (x : α) ∈ s) := by
  classical
  rw [Finset.map_eq_image, ← Finset.univ_filter_mem_range]
  have hcoe : ⇑(Set.embeddingOfSubset s t h) = Set.inclusion h :=
    funext (EpsilonEridani.Set.embeddingOfSubset_apply h)
  simp only [hcoe, Set.range_inclusion, Set.mem_ofPred_eq]

end EpsilonEridani.Finset
