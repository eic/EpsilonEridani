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
  fun _ he => ((mem_prefixSet_iff σ).mp he).fst

/-- The prefixes increase in the given order. -/
theorem prefixSet_monotone (σ : Fin n ≃ S) : Monotone (prefixSet σ) := by
  intro i j hij e he
  obtain ⟨heS, hi⟩ := (mem_prefixSet_iff σ).mp he
  exact (mem_prefixSet_iff σ).mpr ⟨heS, hi.trans hij⟩

@[simp]
theorem prefixSet_subset_prefixSet_iff (σ : Fin n ≃ S) (i j : Fin n) :
    prefixSet σ i ⊆ prefixSet σ j ↔ i ≤ j := by
  exact ⟨fun h => (apply_mem_prefixSet_iff σ i j).mp
    (h ((apply_mem_prefixSet_iff σ i i).mpr le_rfl)), fun h => prefixSet_monotone σ h⟩

@[simp]
theorem prefixSet_last {k : ℕ} (σ : Fin (k + 1) ≃ S) : prefixSet σ (Fin.last k) = S := by
  exact (prefixSet_subset σ _).antisymm fun e he =>
    (mem_prefixSet_iff σ).mpr ⟨he, Fin.le_last _⟩

end EpsilonEridani
