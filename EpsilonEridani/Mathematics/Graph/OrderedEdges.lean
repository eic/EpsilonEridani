/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.CycleMatroid
public import EpsilonEridani.Mathematics.Order.Interval.Set.Fin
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
so `Matroid.IsMaxWeightBase.eq_of_injOn` gives uniqueness. On a graph with finite vertex set,
this forest simultaneously minimizes the number of omitted edges in every prefix. Its complement
supplies the unique monomial of lowest sector exponents in the first Symanzik polynomial.
-/

public section

open Graph Set

namespace EpsilonEridani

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
    simpa only [prefixes, Fintype.coe_image_univ] using (edgePrefix_mono σ).isChain_range
  have hpositive : ∀ F ∈ prefixes, 0 < (fun _ : Set β => (1 : ℕ)) F :=
    fun _ _ => Nat.one_pos
  let w : β → ℕ := ∑ F ∈ prefixes, F.indicator fun _ => 1
  have hmax {T : Set β} : G.cycleMatroid.IsMaxWeightBase w T ↔
      G.IsSpanningForest T ∧
        ∀ j, (G.restrict (edgePrefix σ j)).IsSpanningForest (T ∩ edgePrefix σ j) := by
    rw [Matroid.isMaxWeightBase_sum_indicator_iff_isBasis' hchain hpositive,
      cycleMatroid_isBase_iff]
    simp only [prefixes, Finset.forall_mem_image, Finset.mem_univ, true_implies,
      isSpanningForest_restrict_iff_cycleMatroid_isBasis']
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
