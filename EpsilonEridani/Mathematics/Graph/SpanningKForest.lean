/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.CycleMatroid
import EpsilonEridani.Mathematics.Graph.Bridge

/-!
# Spanning k-forests of multigraphs

For `0 < k`, a spanning `k`-forest is obtained by deleting `k - 1` edges of an ordinary
spanning forest. On a graph with finitely many vertices, it is equivalently an acyclic
set of edges whose spanning restriction has `k - 1` more connected components than the
original graph. On a finite connected graph it therefore has exactly `k` components.

For finite graphs its complement has `loopNumber G + k - 1` edges. In particular, the
complements of spanning two-forests index the summands of the momentum-dependent part of
the second Symanzik polynomial, and determine their degree.
-/

public section

open Set

namespace Graph

variable {α β : Type*} {G : Graph α β} {F : Set β} {k : ℕ}

/-- A spanning `k`-forest of a multigraph is obtained by deleting exactly `k - 1` edges
from a spanning forest. The extended cardinality `Set.encard` ensures that the deletion
is finite even for infinite graphs. The index `k` is positive. -/
@[mk_iff]
structure IsSpanningKForest (G : Graph α β) (k : ℕ) (F : Set β) : Prop where
  /-- The forest index is positive. -/
  pos : 0 < k
  /-- The forest extends to a spanning forest by adding exactly `k - 1` edges. -/
  exists_isSpanningForest : ∃ T, G.IsSpanningForest T ∧ F ⊆ T ∧ (T \ F).encard = ↑(k - 1 : ℕ)

/-- Zero is not a spanning-forest index. -/
@[simp]
theorem not_isSpanningKForest_zero : ¬ G.IsSpanningKForest 0 F :=
  fun h => Nat.not_lt_zero _ h.pos

/-- A spanning `k`-forest consists of edges of the original graph. -/
theorem IsSpanningKForest.subset_edgeSet (h : G.IsSpanningKForest k F) : F ⊆ E(G) := by
  obtain ⟨T, hT, hFT, _⟩ := h.exists_isSpanningForest
  exact hFT.trans hT.subset_edgeSet

/-- The spanning restriction in a spanning `k`-forest contains no cycles. -/
theorem IsSpanningKForest.isForest (h : G.IsSpanningKForest k F) : (G.restrict F).IsForest := by
  obtain ⟨T, hT, hFT, _⟩ := h.exists_isSpanningForest
  exact hT.isForest.anti (G.restrict_mono_right hFT)

/-- There are only finitely many spanning `k`-forests of a graph with finitely many edges. -/
theorem finite_setOf_isSpanningKForest [Finite E(G)] :
    {F | G.IsSpanningKForest k F}.Finite :=
  (toFinite E(G)).finite_subsets.subset fun _ h => h.subset_edgeSet

/-- A spanning `1`-forest is precisely a spanning forest. -/
@[simp]
theorem isSpanningKForest_one_iff : G.IsSpanningKForest 1 F ↔ G.IsSpanningForest F := by
  constructor
  · intro h
    obtain ⟨T, hT, hFT, hdiff⟩ := h.exists_isSpanningForest
    have hTF : T ⊆ F := sdiff_eq_empty.mp (by simpa using hdiff)
    rwa [hFT.antisymm hTF]
  · intro h
    exact ⟨by decide, F, h, subset_rfl, by simp⟩

variable [Finite V(G)]

/-- For `0 < k`, a spanning `k`-forest of a finite-vertex graph is obtained by deleting exactly
`k - 1` edges from a spanning forest, measured by `Set.ncard`. -/
theorem isSpanningKForest_iff_exists_isSpanningForest :
    G.IsSpanningKForest k F ↔ 0 < k ∧ ∃ T, G.IsSpanningForest T ∧ F ⊆ T ∧
      (T \ F).ncard = k - 1 := by
  rw [isSpanningKForest_iff]
  refine and_congr_right fun _ => exists_congr fun T => and_congr_right fun hT =>
    and_congr_right fun _ => ?_
  have hfin : T.Finite := by
    simpa only [edgeSet_restrict_of_subset hT.subset_edgeSet] using hT.isForest.finite_edgeSet
  rw [← hfin.sdiff.cast_ncard_eq, Nat.cast_inj]

/-- A spanning `k`-forest of a finite-vertex graph has `k - 1` fewer edges than a spanning forest.
This characterizes spanning `k`-forests among acyclic sets of actual edges. -/
theorem isSpanningKForest_iff_ncard_add : G.IsSpanningKForest k F ↔
    0 < k ∧ F ⊆ E(G) ∧ (G.restrict F).IsForest ∧
      F.ncard + G.componentCount + (k - 1) = V(G).ncard := by
  rw [isSpanningKForest_iff_exists_isSpanningForest]
  refine and_congr_right fun _ => ?_
  have hdiff_iff (T : Set β) (hT : G.IsSpanningForest T) (hFT : F ⊆ T) :
      (T \ F).ncard = k - 1 ↔ F.ncard + G.componentCount + (k - 1) = V(G).ncard := by
    have ht := hT.ncard_add_componentCount
    have hfin : T.Finite := by
      simpa only [edgeSet_restrict_of_subset hT.subset_edgeSet] using hT.isForest.finite_edgeSet
    have hdiff := ncard_sdiff_add_ncard_of_subset hFT hfin
    omega
  constructor
  · rintro ⟨T, hT, hFT, hdiff⟩
    exact ⟨hFT.trans hT.subset_edgeSet, hT.isForest.anti (G.restrict_mono_right hFT),
      (hdiff_iff T hT hFT).mp hdiff⟩
  · rintro ⟨hFE, hF, hcard⟩
    obtain ⟨T, hT, hFT⟩ := (cycleMatroid_indep_iff.mpr ⟨hFE, hF⟩).exists_isBase_superset
    have hT' := cycleMatroid_isBase_iff.mp hT
    exact ⟨T, hT', hFT, (hdiff_iff T hT' hFT).mpr hcard⟩

/-- On a finite-vertex graph, spanning `k`-forests are precisely acyclic edge sets whose
spanning restrictions have `k - 1` additional connected components, for a positive index. -/
theorem isSpanningKForest_iff_componentCount_restrict_eq : G.IsSpanningKForest k F ↔
    0 < k ∧ F ⊆ E(G) ∧ (G.restrict F).IsForest ∧
      (G.restrict F).componentCount = G.componentCount + (k - 1) := by
  rw [isSpanningKForest_iff_ncard_add]
  refine and_congr_right fun _ => and_congr_right fun hFE => and_congr_right fun hF => ?_
  have hEuler := hF.ncard_edgeSet_add_componentCount
  rw [edgeSet_restrict_of_subset hFE, vertexSet_restrict] at hEuler
  omega

/-- A spanning `k`-forest has `k - 1` additional connected components. -/
theorem IsSpanningKForest.componentCount_restrict (h : G.IsSpanningKForest k F) :
    (G.restrict F).componentCount = G.componentCount + (k - 1) :=
  (isSpanningKForest_iff_componentCount_restrict_eq.mp h).2.2.2

/-- For a connected finite-vertex graph the spanning restriction in a spanning `k`-forest
has exactly `k` connected components. -/
theorem IsSpanningKForest.componentCount_restrict_of_connected (hF : G.IsSpanningKForest k F)
    (hG : G.Connected) : (G.restrict F).componentCount = k := by
  rw [hF.componentCount_restrict, componentCount_eq_one_iff.mpr hG]
  have := hF.pos
  omega

/-- For a connected finite-vertex graph, spanning `k`-forests are precisely acyclic edge sets
with `k` connected components in their spanning restriction. -/
theorem isSpanningKForest_iff_of_connected (hG : G.Connected) : G.IsSpanningKForest k F ↔
    F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = k := by
  refine ⟨fun h => ⟨h.subset_edgeSet, h.isForest, h.componentCount_restrict_of_connected hG⟩,
    fun ⟨hFE, hF, hc⟩ => ?_⟩
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by
    have hv := componentCount_eq_zero_iff.mp (hc.trans hk)
    rw [vertexSet_restrict] at hv
    exact hG.nonempty.ne_empty hv
  refine isSpanningKForest_iff_componentCount_restrict_eq.mpr ⟨hk, hFE, hF, ?_⟩
  rw [hc, componentCount_eq_one_iff.mpr hG]
  omega

/-- The number of edges of a spanning `k`-forest plus its component count equals the number
of vertices. The component count is `c(G) + k - 1`. -/
theorem IsSpanningKForest.ncard_add_componentCount
    (h : G.IsSpanningKForest k F) :
    F.ncard + G.componentCount + (k - 1) = V(G).ncard :=
  (isSpanningKForest_iff_ncard_add.mp h).2.2.2

/-- The complement of a spanning `k`-forest contains the loop number plus `k - 1` edges. -/
theorem IsSpanningKForest.ncard_sdiff_eq_loopNumber_add [Finite E(G)]
    (h : G.IsSpanningKForest k F) : (E(G) \ F).ncard = G.loopNumber + (k - 1) := by
  have hF := h.ncard_add_componentCount
  have hL := G.loopNumber_add_ncard_vertexSet
  have hdiff := ncard_sdiff_add_ncard_of_subset h.subset_edgeSet
  omega

/-- The possible positive spanning-forest indices range from `1` through the index of the
edgeless spanning restriction, namely `|V(G)| - c(G) + 1`. -/
theorem exists_isSpanningKForest_iff :
    (∃ F, G.IsSpanningKForest k F) ↔ 0 < k ∧ G.componentCount + (k - 1) ≤ V(G).ncard := by
  constructor
  · rintro ⟨F, hF⟩
    have hcard := hF.ncard_add_componentCount
    exact ⟨hF.pos, by omega⟩
  · rintro ⟨hk, hle⟩
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have hcard := hT.ncard_add_componentCount
    obtain ⟨F, hFT, hFc⟩ := exists_subset_card_eq (s := T)
      (n := V(G).ncard - (G.componentCount + (k - 1))) (by omega)
    exact ⟨F, isSpanningKForest_iff_ncard_add.mpr
      ⟨hk, hFT.trans hT.subset_edgeSet, hT.isForest.anti (G.restrict_mono_right hFT), by omega⟩⟩

end Graph
