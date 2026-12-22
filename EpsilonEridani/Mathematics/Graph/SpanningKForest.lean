/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.CycleMatroid

/-!
# Spanning k-forests of multigraphs

A spanning `k`-forest is an acyclic set of edges whose spanning restriction has `k - 1`
more connected components than the original graph. On a connected graph it therefore has
exactly `k` components, and for `k = 1` it is an ordinary spanning forest.

Every spanning `k`-forest is obtained by deleting `k - 1` edges of a spanning forest.
For finite graphs its complement has `loopNumber G + k - 1` edges. In particular, the
complements of spanning two-forests index the monomials of the momentum-dependent part of
the second Symanzik polynomial, and determine their degree.
-/

public section

open Set Graph

namespace EpsilonEridani

variable {α β : Type*} {G : Graph α β} {F : Set β} {k : ℕ}

/-- A spanning `k`-forest of a multigraph with finitely many vertices comprises edges of the
original graph, contains no cycle and has `k - 1` extra connected components. The condition
`0 < k` excludes the zero index. The component counts use `Graph.componentCount`. -/
@[mk_iff]
structure IsSpanningKForest (k : ℕ) (G : Graph α β) (F : Set β) [Finite V(G)] : Prop where
  /-- The forest index is positive. -/
  pos : 0 < k
  /-- The forest consists of edges of the original graph. -/
  subset_edgeSet : F ⊆ E(G)
  /-- The spanning restriction has no cycles. -/
  isForest : (G.restrict F).IsForest
  /-- The spanning restriction has `k - 1` additional components. -/
  componentCount_restrict : (G.restrict F).componentCount = G.componentCount + (k - 1)

variable [Finite V(G)]

/-- Zero is not a spanning-forest index. -/
@[simp]
theorem not_isSpanningKForest_zero : ¬ IsSpanningKForest 0 G F :=
  fun h => Nat.not_lt_zero _ h.pos

/-- For a connected graph the spanning restriction in a spanning `k`-forest has exactly
`k` connected components. -/
theorem IsSpanningKForest.componentCount_restrict_of_connected (hF : IsSpanningKForest k G F)
    (hG : G.Connected) : (G.restrict F).componentCount = k := by
  rw [hF.componentCount_restrict, componentCount_eq_one_iff.mpr hG]
  have := hF.pos
  omega

/-- For a connected graph, spanning `k`-forests are precisely acyclic edge sets with
`k` connected components in their spanning restriction. -/
theorem isSpanningKForest_iff_of_connected (hG : G.Connected) : IsSpanningKForest k G F ↔
    F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = k := by
  refine ⟨fun h => ⟨h.subset_edgeSet, h.isForest, h.componentCount_restrict_of_connected hG⟩,
    fun ⟨hFE, hF, hc⟩ => ?_⟩
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by
    have hv := componentCount_eq_zero_iff.mp (hc.trans hk)
    rw [vertexSet_restrict] at hv
    exact hG.nonempty.ne_empty hv
  refine ⟨hk, hFE, hF, ?_⟩
  rw [hc, componentCount_eq_one_iff.mpr hG]
  omega

/-- There are only finitely many spanning `k`-forests of a finite graph. -/
theorem finite_setOf_isSpanningKForest [Finite E(G)] :
    {F | IsSpanningKForest k G F}.Finite :=
  (toFinite E(G)).finite_subsets.subset fun _ h => h.subset_edgeSet

/-- A spanning `1`-forest is precisely a spanning forest. -/
@[simp]
theorem isSpanningKForest_one_iff :
    IsSpanningKForest 1 G F ↔ G.IsSpanningForest F := by
  rw [isSpanningKForest_iff, isSpanningForest_iff_componentCount_restrict_eq]
  simp

/-- A spanning `k`-forest of a finite-vertex graph has `k - 1` fewer edges than a spanning forest.
This characterizes spanning `k`-forests among acyclic sets of actual edges. -/
theorem isSpanningKForest_iff_ncard_add : IsSpanningKForest k G F ↔
    0 < k ∧ F ⊆ E(G) ∧ (G.restrict F).IsForest ∧
      F.ncard + G.componentCount + (k - 1) = V(G).ncard := by
  rw [isSpanningKForest_iff]
  refine and_congr_right fun _ => and_congr_right fun hFE => and_congr_right fun hF => ?_
  -- All edges of a forest are bridges, and a finite-vertex graph has finitely many bridges.
  have hfin : E(G.restrict F).Finite :=
    finite_bridgeSet.subset fun _ he => mem_bridgeSet.mpr (hF.isBridge he)
  let : Finite E(G.restrict F) := hfin.to_subtype
  have hEuler := hF.ncard_edgeSet_add_componentCount
  rw [edgeSet_restrict_of_subset hFE, vertexSet_restrict] at hEuler
  omega

/-- The number of edges of a spanning `k`-forest plus its component count equals the number
of vertices. The component count is `c(G) + k - 1`. -/
theorem IsSpanningKForest.ncard_add_componentCount
    (h : IsSpanningKForest k G F) :
    F.ncard + G.componentCount + (k - 1) = V(G).ncard :=
  (isSpanningKForest_iff_ncard_add.mp h).2.2.2

/-- The complement of a spanning `k`-forest contains the loop number plus `k - 1` edges. -/
theorem IsSpanningKForest.ncard_sdiff_eq_loopNumber_add [Finite E(G)]
    (h : IsSpanningKForest k G F) : (E(G) \ F).ncard = G.loopNumber + (k - 1) := by
  have hF := h.ncard_add_componentCount
  have hL := G.loopNumber_add_ncard_vertexSet
  have hdiff := ncard_sdiff_add_ncard_of_subset h.subset_edgeSet
  omega

/-- A spanning `k`-forest is obtained by deleting exactly `k - 1` edges from a spanning forest.
Conversely, removing that many edges from any spanning forest gives a spanning `k`-forest. -/
theorem isSpanningKForest_iff_exists_isSpanningForest :
    IsSpanningKForest k G F ↔ 0 < k ∧ ∃ T, G.IsSpanningForest T ∧ F ⊆ T ∧
      (T \ F).ncard = k - 1 := by
  rw [isSpanningKForest_iff_ncard_add]
  refine and_congr_right fun hk => ?_
  have hdiff_iff (T : Set β) (hT : G.IsSpanningForest T) (hFT : F ⊆ T) :
      (T \ F).ncard = k - 1 ↔ F.ncard + G.componentCount + (k - 1) = V(G).ncard := by
    have ht := (isSpanningKForest_one_iff.mpr hT).ncard_add_componentCount
    have hfin : T.Finite := by
      rw [← edgeSet_restrict_of_subset hT.subset_edgeSet]
      exact finite_bridgeSet.subset fun _ he => mem_bridgeSet.mpr (hT.isForest.isBridge he)
    have hdiff := ncard_sdiff_add_ncard_of_subset hFT hfin
    omega
  constructor
  · rintro ⟨hFE, hF, hcard⟩
    obtain ⟨T, hT, hFT⟩ := (cycleMatroid_indep_iff.mpr ⟨hFE, hF⟩).exists_isBase_superset
    have hT' := cycleMatroid_isBase_iff.mp hT
    exact ⟨T, hT', hFT, (hdiff_iff T hT' hFT).mpr hcard⟩
  · rintro ⟨T, hT, hFT, hdiff⟩
    exact ⟨hFT.trans hT.subset_edgeSet, hT.isForest.anti (G.restrict_mono_right hFT),
      (hdiff_iff T hT hFT).mp hdiff⟩

/-- The possible positive spanning-forest indices range from `1` through the index of the
edgeless spanning restriction, namely `|V(G)| - c(G) + 1`. -/
theorem exists_isSpanningKForest_iff :
    (∃ F, IsSpanningKForest k G F) ↔ 0 < k ∧ G.componentCount + (k - 1) ≤ V(G).ncard := by
  constructor
  · rintro ⟨F, hF⟩
    have hcard := hF.ncard_add_componentCount
    exact ⟨hF.pos, by omega⟩
  · rintro ⟨hk, hle⟩
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have hcard := (isSpanningKForest_one_iff.mpr hT).ncard_add_componentCount
    obtain ⟨F, hFT, hFc⟩ := exists_subset_card_eq (s := T)
      (n := V(G).ncard - (G.componentCount + (k - 1))) (by omega)
    exact ⟨F, isSpanningKForest_iff_ncard_add.mpr
      ⟨hk, hFT.trans hT.subset_edgeSet, hT.isForest.anti (G.restrict_mono_right hFT), by omega⟩⟩

end EpsilonEridani
