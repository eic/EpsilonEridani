/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.Interval.Set.Fin

/-!
# Prefixes of finite enumerations

A bijective enumeration of a set by `Fin n` transports the closed initial intervals to
an increasing family of subsets. For an enumeration of a graph's edges, the prefixes are
the nested edge sets that index the Hepp sector variables and the restrictions spanned by
the associated spanning forest.
-/

public section

open Set

namespace EpsilonEridani

variable {β : Type*} {S : Set β} {n : ℕ}

/-- The first `j + 1` elements in the enumeration of `S`. For an edge set, this is the edge
prefix through index `j`. -/
def prefixSet (σ : Fin n ≃ S) (j : Fin n) : Set β :=
  Subtype.val '' (σ '' Iic j)

/-- A prefix is the image of the corresponding closed initial interval in the ambient type. -/
theorem prefixSet_def (σ : Fin n ≃ S) (j : Fin n) :
    prefixSet σ j = (fun i => (σ i : β)) '' Iic j := by
  exact Set.image_image Subtype.val σ (Iic j)

/-- An ambient element belongs to a prefix if it belongs to the enumerated set and its index
lies in the prefix. -/
theorem mem_prefixSet_iff (σ : Fin n ≃ S) {e : β} {j : Fin n} :
    e ∈ prefixSet σ j ↔ ∃ he : e ∈ S, σ.symm ⟨e, he⟩ ≤ j := by
  simp only [prefixSet, Subtype.coe_image, mem_ofPred_eq, Set.mem_image_equiv, Set.mem_Iic]

@[simp]
theorem apply_mem_prefixSet_iff (σ : Fin n ≃ S) (i j : Fin n) :
    (σ i : β) ∈ prefixSet σ j ↔ i ≤ j := by
  rw [mem_prefixSet_iff]
  simp

/-- Every prefix is contained in the enumerated set. -/
theorem prefixSet_subset (σ : Fin n ≃ S) (j : Fin n) : prefixSet σ j ⊆ S :=
  Subtype.coe_image_subset S _

/-- The prefixes increase in the given order. -/
theorem prefixSet_mono (σ : Fin n ≃ S) : Monotone (prefixSet σ) :=
  fun _ _ h => image_mono (image_mono (Iic_subset_Iic.mpr h))

@[simp]
theorem prefixSet_subset_prefixSet_iff (σ : Fin n ≃ S) (i j : Fin n) :
    prefixSet σ i ⊆ prefixSet σ j ↔ i ≤ j :=
  ⟨fun h => (apply_mem_prefixSet_iff σ i j).mp <|
    h ((apply_mem_prefixSet_iff σ i i).mpr le_rfl), fun h => prefixSet_mono σ h⟩

@[simp]
theorem prefixSet_last {k : ℕ} (σ : Fin (k + 1) ≃ S) : prefixSet σ (Fin.last k) = S := by
  rw [prefixSet, ← Fin.top_eq_last, Iic_top,
    image_univ_of_surjective σ.surjective, Subtype.coe_image_univ]

end EpsilonEridani
