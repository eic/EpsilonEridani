/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.CycleMatroid

/-!
# Spanning k-forests of multigraphs

For `0 < k`, a spanning `k`-forest is obtained by deleting `k - 1` edges of an ordinary
spanning forest. On a graph with finitely many connected components, it is equivalently an
acyclic set of edges whose spanning restriction has `k - 1` more connected components than
the original graph. On a connected graph it therefore has exactly `k` components.

For finite graphs its complement has `loopNumber G + k - 1` edges. In particular, the
complements of spanning two-forests index the summands of the momentum-dependent part of
the second Symanzik polynomial, and determine their degree.

The component-count characterization uses TauCeti's
`Graph.componentCount_deleteEdges_of_subset_bridgeSet_of_finite`
(`TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic`) through
`Graph.IsSpanningForest.componentCount_restrict_sdiff`.

## References

* Christian Bogner and Stefan Weinzierl, "Feynman graph polynomials",
  Int. J. Mod. Phys. A 25 (2010), 2585–2618, §§2–3.
* James Oxley, *Matroid Theory*, second edition, Oxford University Press, 2011, Chapter 1
  (extension of independent sets to bases).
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

/-- Deleting exactly `k - 1` edges of a spanning forest yields a spanning `k`-forest
for a positive index. -/
theorem IsSpanningForest.isSpanningKForest_sdiff (hF : G.IsSpanningForest F) {D : Set β}
    (hDF : D ⊆ F) (hD : D.encard = ↑(k - 1 : ℕ)) (hk : 0 < k) :
    G.IsSpanningKForest k (F \ D) :=
  ⟨hk, F, hF, sdiff_subset, by rwa [sdiff_sdiff_cancel_left hDF]⟩

/-- Deleting a finite subset of a spanning `k`-forest increases its index by the number
of deleted edges. -/
theorem IsSpanningKForest.sdiff (h : G.IsSpanningKForest k F) {D : Set β}
    (hDF : D ⊆ F) (hD : D.Finite) : G.IsSpanningKForest (k + D.ncard) (F \ D) := by
  obtain ⟨T, hT, hFT, hcard⟩ := h.exists_isSpanningForest
  have hk := h.pos
  refine ⟨by omega, T, hT, sdiff_subset.trans hFT, ?_⟩
  rw [sdiff_sdiff_eq_sdiff_union (hDF.trans hFT),
    encard_union_eq (disjoint_sdiff_self_left.mono_right hDF), hcard,
    ← hD.cast_ncard_eq, ← Nat.cast_add, Nat.cast_inj]
  omega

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

/-- On a graph with finitely many connected components, spanning `k`-forests are precisely
acyclic edge sets whose spanning restrictions have `k - 1` additional connected components,
for a positive index. -/
theorem isSpanningKForest_iff_componentCount_restrict_eq [Finite G.ConnectedComponent] :
    G.IsSpanningKForest k F ↔ 0 < k ∧ F ⊆ E(G) ∧ (G.restrict F).IsForest ∧
      (G.restrict F).componentCount = G.componentCount + (k - 1) := by
  constructor
  · intro h
    obtain ⟨T, hT, hFT, hdiff⟩ := h.exists_isSpanningForest
    have hfin := finite_of_encard_eq_coe hdiff
    have hcard := hT.componentCount_restrict_sdiff sdiff_subset hfin
    rw [sdiff_sdiff_cancel_left hFT] at hcard
    rw [← hfin.cast_ncard_eq, Nat.cast_inj] at hdiff
    exact ⟨h.pos, h.subset_edgeSet, h.isForest, hcard.trans (by rw [hdiff])⟩
  · rintro ⟨hk, hFE, hF, hc⟩
    obtain ⟨T, hT, hFT⟩ := exists_isSpanningForest_superset hFE hF
    have : Finite (G.restrict F).ConnectedComponent :=
      finite_connectedComponent_of_componentCount_le (G := G) (by simp) (by rw [hc]; omega)
    have hfin := hT.finite_sdiff_of_finite_connectedComponent hFT
    have hcard := hT.componentCount_restrict_sdiff sdiff_subset hfin
    rw [sdiff_sdiff_cancel_left hFT, hc] at hcard
    refine ⟨hk, T, hT, hFT, ?_⟩
    rw [← hfin.cast_ncard_eq, Nat.cast_inj]
    omega

/-- A spanning `k`-forest of a graph with finitely many components has `k - 1` additional
connected components. -/
theorem IsSpanningKForest.componentCount_restrict [Finite G.ConnectedComponent]
    (h : G.IsSpanningKForest k F) :
    (G.restrict F).componentCount = G.componentCount + (k - 1) :=
  (isSpanningKForest_iff_componentCount_restrict_eq.mp h).2.2.2

/-- For a connected graph the spanning restriction in a spanning `k`-forest has exactly
`k` connected components. -/
theorem IsSpanningKForest.componentCount_restrict_of_connected (hF : G.IsSpanningKForest k F)
    (hG : G.Connected) : (G.restrict F).componentCount = k := by
  have hGcount := componentCount_eq_one_iff.mpr hG
  have := hG.finite_connectedComponent
  rw [hF.componentCount_restrict, hGcount]
  have := hF.pos
  omega

/-- For a connected graph, spanning `k`-forests are precisely acyclic edge sets with
`k` connected components in their spanning restriction, for a positive index. Positivity
excludes restrictions with infinitely many components, whose natural component count is zero. -/
theorem isSpanningKForest_iff_componentCount_restrict_eq_of_connected (hG : G.Connected) :
    G.IsSpanningKForest k F ↔
    0 < k ∧ F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = k := by
  have hGcount := componentCount_eq_one_iff.mpr hG
  have := hG.finite_connectedComponent
  rw [isSpanningKForest_iff_componentCount_restrict_eq, hGcount]
  refine and_congr_right fun hk => and_congr_right fun _ => and_congr_right fun _ => ?_
  omega

/-- The extended cardinality of the complement of a spanning `k`-forest is the
extended cardinality of the complement of any spanning forest plus `k - 1`. -/
theorem _root_.EpsilonEridani.encard_sdiff_eq_add_of_isSpanningKForest {T : Set β}
    (hF : G.IsSpanningKForest k F) (hT : G.IsSpanningForest T) :
    (E(G) \ F).encard = (E(G) \ T).encard + ((k - 1 : ℕ) : ℕ∞) := by
  obtain ⟨S, hS, hFS, hcard⟩ := hF.exists_isSpanningForest
  have hST : (E(G) \ S).encard = (E(G) \ T).encard := by
    simpa only [cycleMatroid_ground] using
      (cycleMatroid_isBase_iff.mpr hS).compl_isBase_dual.encard_eq_encard_of_isBase
        (cycleMatroid_isBase_iff.mpr hT).compl_isBase_dual
  have h := Set.encard_sdiff_add_encard_of_subset
    (sdiff_subset_sdiff_right hFS : E(G) \ S ⊆ E(G) \ F)
  rw [sdiff_sdiff_sdiff_cancel_left hS.subset_edgeSet, hcard, hST, add_comm] at h
  exact h.symm

/-- If a spanning forest omits finitely many edges, the complement of a spanning
`k`-forest has `k - 1` more edges than that forest's complement. -/
theorem _root_.EpsilonEridani.ncard_sdiff_eq_add_of_isSpanningKForest {T : Set β}
    (hF : G.IsSpanningKForest k F) (hT : G.IsSpanningForest T) (hfin : (E(G) \ T).Finite) :
    (E(G) \ F).ncard = (E(G) \ T).ncard + (k - 1) := by
  rw [Set.ncard_def, EpsilonEridani.encard_sdiff_eq_add_of_isSpanningKForest hF hT,
    ENat.toNat_add hfin.encard_lt_top.ne (ENat.natCast_ne_top _),
    ENat.toNat_natCast, ← Set.ncard_def]

variable [Finite V(G)]

/-- For `0 < k`, a spanning `k`-forest of a finite-vertex graph is obtained by deleting exactly
`k - 1` edges from a spanning forest, measured by `Set.ncard`. -/
theorem isSpanningKForest_iff_exists_isSpanningForest :
    G.IsSpanningKForest k F ↔ 0 < k ∧ ∃ T, G.IsSpanningForest T ∧ F ⊆ T ∧
      (T \ F).ncard = k - 1 := by
  rw [isSpanningKForest_iff]
  refine and_congr_right fun _ => exists_congr fun T => and_congr_right fun hT =>
    and_congr_right fun _ => ?_
  rw [← hT.finite.sdiff.cast_ncard_eq, Nat.cast_inj]

/-- A spanning `k`-forest of a finite-vertex graph has `k - 1` fewer edges than a spanning forest.
This characterizes spanning `k`-forests among acyclic sets of actual edges. -/
theorem isSpanningKForest_iff_ncard_add_componentCount : G.IsSpanningKForest k F ↔
    0 < k ∧ F ⊆ E(G) ∧ (G.restrict F).IsForest ∧
      F.ncard + G.componentCount + (k - 1) = V(G).ncard := by
  have hdiff_iff (T : Set β) (hT : G.IsSpanningForest T) (hFT : F ⊆ T) :
      (T \ F).ncard = k - 1 ↔ F.ncard + G.componentCount + (k - 1) = V(G).ncard := by
    have ht := hT.ncard_add_componentCount
    have hdiff := ncard_sdiff_add_ncard_of_subset hFT hT.finite
    omega
  constructor
  · intro h
    obtain ⟨hk, T, hT, hFT, hdiff⟩ := isSpanningKForest_iff_exists_isSpanningForest.mp h
    exact ⟨hk, h.subset_edgeSet, h.isForest, (hdiff_iff T hT hFT).mp hdiff⟩
  · rintro ⟨hk, hFE, hF, hcard⟩
    obtain ⟨T, hT, hFT⟩ := exists_isSpanningForest_superset hFE hF
    exact isSpanningKForest_iff_exists_isSpanningForest.mpr
      ⟨hk, T, hT, hFT, (hdiff_iff T hT hFT).mpr hcard⟩

/-- The number of edges of a spanning `k`-forest plus its component count equals the number
of vertices. The component count is `c(G) + k - 1`. -/
theorem IsSpanningKForest.ncard_add_componentCount
    (h : G.IsSpanningKForest k F) :
    F.ncard + G.componentCount + (k - 1) = V(G).ncard :=
  (isSpanningKForest_iff_ncard_add_componentCount.mp h).2.2.2

/-- The complement of a spanning `k`-forest contains the loop number plus `k - 1` edges. -/
theorem IsSpanningKForest.ncard_sdiff_eq_loopNumber_add [Finite E(G)]
    (h : G.IsSpanningKForest k F) : (E(G) \ F).ncard = G.loopNumber + (k - 1) := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  simpa only [hT.ncard_sdiff_eq_loopNumber] using
    EpsilonEridani.ncard_sdiff_eq_add_of_isSpanningKForest h hT (Set.toFinite _)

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
    obtain ⟨D, hDT, hDc⟩ := exists_subset_card_eq (s := T) (n := k - 1) (by omega)
    exact ⟨T \ D, hT.isSpanningKForest_sdiff hDT
      (by rwa [← (hT.finite.subset hDT).cast_ncard_eq, Nat.cast_inj]) hk⟩

end Graph
