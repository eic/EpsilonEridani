/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Logic.Embedding.Set

/-!
# Enumerating nested subsets

A subset embedding identifies the enumeration of a subtype with a filter on the larger
subtype. For nested subsets, the complement is enumerated by the multiset sum of the
elements omitted at each step.
-/

public section

namespace EpsilonEridani.Finset

open _root_.Finset

variable {α : Type*} {r s t : Set α}

open Classical in
/-- The subset embedding enumerates precisely the elements of the smaller set. -/
theorem map_univ_embeddingOfSubset [Fintype s] [Fintype t] (h : s ⊆ t) :
    univ.map (Set.embeddingOfSubset s t h) = univ.filter (fun x : t => (x : α) ∈ s) := by
  rw [Finset.map_eq_image, ← Finset.univ_filter_mem_range]
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
  exact ⟨fun ⟨y, hy⟩ => (congrArg Subtype.val hy) ▸ y.property,
    fun hx => ⟨⟨x, hx⟩, Subtype.ext rfl⟩⟩

open Classical in
/-- Mapping a filtered subset enumeration includes the subset condition in the ambient filter. -/
theorem map_filter_univ_embeddingOfSubset [Fintype s] [Fintype t] (h : s ⊆ t)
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

open Classical in
/-- The elements outside the smallest set split into those inside and outside the middle set. -/
theorem filter_mem_and_notMem_val_add_filter_notMem_val [Fintype t] (h : r ⊆ s) :
    (univ.filter fun x : t => (x : α) ∈ s ∧ (x : α) ∉ r).val +
      (univ.filter fun x : t => (x : α) ∉ s).val =
        (univ.filter fun x : t => (x : α) ∉ r).val := by
  let inside := fun x : t => (x : α) ∈ s
  let outside := fun x : t => (x : α) ∉ r
  let xs := (univ : Finset t).val
  calc
    _ = (xs.filter outside).filter inside + (xs.filter outside).filter (fun x => ¬inside x) := by
      simp only [Finset.filter_val, Multiset.filter_filter, inside, outside, xs]
      congr 1
      exact Multiset.filter_congr fun _ _ =>
        ⟨fun hx => ⟨hx, fun hr => hx (h hr)⟩, And.left⟩
    _ = _ := Multiset.filter_add_not inside _

end EpsilonEridani.Finset
