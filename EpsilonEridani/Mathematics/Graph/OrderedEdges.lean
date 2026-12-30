/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.CycleMatroid
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator
import TauCeti.Combinatorics.Matroid.MaxWeightBase

/-!
# Spanning forests of ordered edges

An ordering of the edges determines a unique spanning forest whose intersection with every
prefix spans that prefix. The forest corresponds to a maximum-weight base of the cycle matroid
by `Graph.cycleMatroid_isBase_iff` and
`Graph.isSpanningForest_restrict_iff_cycleMatroid_isBasis'`.
We use `Matroid.exists_isMaxWeightBase` and `Matroid.isMaxWeightBase_sum_indicator_iff_isBasis'`
with the sum of the prefix indicators as the weight. The prefixes distinguish individual edges,
so `Matroid.IsMaxWeightBase.eq_of_injOn` gives uniqueness.
-/

public section

open Graph Set

namespace EpsilonEridani

section Prefix

variable {β : Type*} {S : Set β} {n : ℕ}

/-- The first `j + 1` elements in the enumeration of `S`. For an edge set, this is the edge
prefix through index `j`. -/
def edgePrefix (σ : Fin n ≃ S) (j : Fin n) : Set β :=
  (fun i => (σ i : β)) '' Iic j

/-- An ambient element belongs to a prefix if it belongs to the enumerated set and its index
lies in the prefix. -/
theorem mem_edgePrefix_iff (σ : Fin n ≃ S) {e : β} {j : Fin n} :
    e ∈ edgePrefix σ j ↔ ∃ he : e ∈ S, σ.symm ⟨e, he⟩ ≤ j := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(σ i).property, by simpa using hi⟩
  · rintro ⟨he, h⟩
    exact ⟨σ.symm ⟨e, he⟩, h, congrArg Subtype.val (σ.apply_symm_apply ⟨e, he⟩)⟩

@[simp]
theorem apply_mem_edgePrefix_iff (σ : Fin n ≃ S) (i j : Fin n) :
    (σ i : β) ∈ edgePrefix σ j ↔ i ≤ j := by
  rw [mem_edgePrefix_iff]
  simp

/-- Every prefix is contained in the enumerated set. -/
theorem edgePrefix_subset (σ : Fin n ≃ S) (j : Fin n) : edgePrefix σ j ⊆ S :=
  fun _ h => ((mem_edgePrefix_iff σ).mp h).choose

/-- The prefixes increase in the given order. -/
theorem edgePrefix_mono (σ : Fin n ≃ S) : Monotone (edgePrefix σ) :=
  fun _ _ h => image_mono (Iic_subset_Iic.mpr h)

@[simp]
theorem edgePrefix_last {k : ℕ} (σ : Fin (k + 1) ≃ S) : edgePrefix σ (Fin.last k) = S :=
  Subset.antisymm (edgePrefix_subset σ _) fun e he =>
    (mem_edgePrefix_iff σ).mpr ⟨he, Fin.le_last (σ.symm ⟨e, he⟩)⟩

end Prefix

/-- Exactly one spanning forest meets every edge prefix in a spanning forest of that prefix. -/
theorem existsUnique_isSpanningForest_edgePrefix {α β : Type*} {G : Graph α β} {n : ℕ}
    (σ : Fin n ≃ E(G)) :
    ∃! T, G.IsSpanningForest T ∧
      ∀ j, (G.restrict (edgePrefix σ j)).IsSpanningForest (T ∩ edgePrefix σ j) := by
  classical
  let : Finite E(G) := Finite.of_equiv (Fin n) σ
  let prefixes := Finset.univ.image (edgePrefix σ)
  have hmem (j : Fin n) : edgePrefix σ j ∈ prefixes :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hchain : IsChain (· ⊆ ·) (prefixes : Set (Set β)) := by
    intro F hF H hH _
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hH
    exact (le_total i j).imp (fun h => edgePrefix_mono σ h) (fun h => edgePrefix_mono σ h)
  have hpositive : ∀ F ∈ prefixes, 0 < (fun _ : Set β => (1 : ℕ)) F :=
    fun _ _ => Nat.one_pos
  let w : β → ℕ := ∑ F ∈ prefixes, F.indicator fun _ => 1
  have hmax {T : Set β} : G.cycleMatroid.IsMaxWeightBase w T ↔
      G.IsSpanningForest T ∧
        ∀ j, (G.restrict (edgePrefix σ j)).IsSpanningForest (T ∩ edgePrefix σ j) := by
    rw [Matroid.isMaxWeightBase_sum_indicator_iff_isBasis' hchain hpositive,
      cycleMatroid_isBase_iff]
    refine and_congr_right fun _ => ⟨fun h j => ?_, fun h F hF => ?_⟩
    · exact isSpanningForest_restrict_iff_cycleMatroid_isBasis'.mpr (h _ (hmem j))
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
      exact isSpanningForest_restrict_iff_cycleMatroid_isBasis'.mp (h j)
  have hinj : InjOn w G.cycleMatroid.E := by
    rw [cycleMatroid_ground]
    intro e he f hf hef
    obtain ⟨i, hi⟩ := σ.surjective ⟨e, he⟩
    obtain ⟨j, hj⟩ := σ.surjective ⟨f, hf⟩
    have hei : (σ i : β) = e := congrArg Subtype.val hi
    have hfj : (σ j : β) = f := congrArg Subtype.val hj
    rw [← hei, ← hfj] at hef ⊢
    have index_le {k l : Fin n} (hkl : w (σ k) ≤ w (σ l)) : l ≤ k := by
      have hw := (IsChain.sum_indicator_apply_le_iff hchain hpositive).mp hkl _ (hmem k)
      exact (apply_mem_edgePrefix_iff σ l k).mp (hw ((apply_mem_edgePrefix_iff σ k k).mpr le_rfl))
    exact congrArg (fun k => (σ k : β)) (le_antisymm (index_le hef.ge) (index_le hef.le))
  obtain ⟨T, hT⟩ := G.cycleMatroid.exists_isMaxWeightBase w
  exact ⟨T, hmax.mp hT, fun U hU => (hmax.mpr hU).eq_of_injOn hT hinj⟩

end EpsilonEridani
