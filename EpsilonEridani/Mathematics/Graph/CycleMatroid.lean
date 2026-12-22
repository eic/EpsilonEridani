/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Graph.LoopNumber
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Minor.Delete
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Spanning forests and the cycle matroid of a finite multigraph

A *spanning forest* of a multigraph `G` is a set of edges of `G` that contains no cycle and joins
every pair of vertices that `G` joins, so that it meets every connected component of `G` in a
spanning tree of that component. The *cycle matroid* of a multigraph with finitely many vertices
and edges is the matroid on the edges whose ground set is `E(G)` and whose independent sets are
the sets of edges containing no cycle. Unlike the cycle matroid of a simple graph, its elements
are the edges themselves: parallel edges are distinct elements, and the loops of the matroid are
the self-loops of the graph.

Its bases are the spanning forests. Euler's identity for forests then gives the rank formula
`r + c = |V|`, with `c` the number of connected components, so every spanning forest has
`|V| - c` edges and its complement has `loopNumber G` edges, the rank of the dual matroid.
Deleting edges of the graph deletes them from the matroid.

TauCeti's `TauCeti.SerreGraph.IsSpanningForest` is the analogous notion for a Serre graph with a
chosen orientation; here a spanning forest is a set of edges of a `Graph α β`, with no orientation.
The construction follows the cycle matroid of a simple graph in TauCeti
(`SimpleGraph.cycleMatroid` in `TauCeti.Combinatorics.Matroid.Graphic`): the independence
axioms are facts about forests, and the augmentation axiom is the exchange property
`Graph.IsForest.exists_isLink_not_reachable_of_ncard_lt`, which here is a consequence of Euler's
identity for the cycle rank.

## Main definitions

* `Graph.IsSpanningForest G F`: `F` is a spanning forest of `G`.
* `Graph.cycleMatroid G`: the cycle matroid of a multigraph with finitely many vertices and edges.

## Main results

* `Graph.cycleMatroid_isBase_iff`: the bases of the cycle matroid are the spanning forests.
* `Graph.cycleMatroid_isLoop_iff`: the loops of the cycle matroid are the self-loops.
* `Graph.exists_isSpanningForest`: every finite multigraph has a spanning forest.
* `Graph.isSpanningForest_iff_componentCount_restrict_eq`: a forest of edges of `G` is spanning
  exactly when it has as many connected components as `G`.
* `Graph.IsSpanningForest.ncard_add_componentCount` and
  `Graph.IsSpanningForest.ncard_sdiff_eq_loopNumber`: a spanning forest has `|V| - c` edges and
  its complement has `loopNumber G` edges.
* `Graph.eRank_cycleMatroid_add_componentCount` and `Graph.eRank_dual_cycleMatroid`: the rank of
  the cycle matroid is `|V| - c` and the rank of its dual is the loop number.
* `Graph.cycleMatroid_delete`: deletion of edges commutes with the cycle matroid.

## References

* James Oxley, *Matroid Theory*, second edition, Oxford University Press, 2011, Chapters 1 and 5.
* Noboru Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach, 1971, Chapter 1.
-/

public section

open Set

namespace Graph

variable {α β : Type*} {G : Graph α β} {F I : Set β} {e : β}

/-! ### Spanning forests -/

/-- A *spanning forest* of `G` is a set `F` of edges of `G` that contains no cycle and joins every
pair of vertices joined in `G`. It meets each connected component of `G` in a spanning tree of
that component; for a connected graph it is a spanning tree. -/
@[mk_iff]
structure IsSpanningForest (G : Graph α β) (F : Set β) : Prop where
  /-- A spanning forest consists of edges of the graph. -/
  subset_edgeSet : F ⊆ E(G)
  /-- A spanning forest contains no cycle. -/
  isForest : (G.restrict F).IsForest
  /-- A spanning forest joins every pair of vertices that the graph joins. -/
  reachable : ∀ ⦃x y⦄, G.Reachable x y → (G.restrict F).Reachable x y

/-- Two vertices are joined by a spanning forest exactly when they are joined in the graph. -/
theorem IsSpanningForest.reachable_restrict_iff (hF : G.IsSpanningForest F) {x y : α} :
    (G.restrict F).Reachable x y ↔ G.Reachable x y :=
  ⟨fun h => h.mono restrict_le, fun h => hF.reachable h⟩

/-- A spanning forest has as many connected components as the graph. -/
theorem IsSpanningForest.componentCount_restrict [Finite V(G)] (hF : G.IsSpanningForest F) :
    (G.restrict F).componentCount = G.componentCount :=
  le_antisymm (componentCount_le_of_reachable_le (by simp) fun _ _ h => hF.reachable h)
    (componentCount_le_of_reachable_le (by simp) (reachable_mono restrict_le))

/-- A spanning forest has as many edges as vertices, less the number of connected components. -/
theorem IsSpanningForest.ncard_add_componentCount [Finite V(G)] [Finite E(G)]
    (hF : G.IsSpanningForest F) : F.ncard + G.componentCount = V(G).ncard := by
  have h := hF.isForest.ncard_edgeSet_add_componentCount
  rwa [edgeSet_restrict, inter_eq_right.mpr hF.subset_edgeSet, hF.componentCount_restrict,
    vertexSet_restrict] at h

/-- The complement of a spanning forest has `loopNumber G` edges. -/
theorem IsSpanningForest.ncard_sdiff_eq_loopNumber [Finite V(G)] [Finite E(G)]
    (hF : G.IsSpanningForest F) : (E(G) \ F).ncard = loopNumber G := by
  have hF' := hF.ncard_add_componentCount
  have hL := loopNumber_add_ncard_vertexSet G
  have hle : F.ncard ≤ E(G).ncard := ncard_le_ncard hF.subset_edgeSet
  rw [ncard_sdiff hF.subset_edgeSet ((toFinite E(G)).subset hF.subset_edgeSet)]
  omega

/-- A spanning forest of a connected graph, that is a spanning tree, has one edge fewer than
the graph has vertices. -/
theorem IsSpanningForest.ncard_add_one_of_connected [Finite V(G)] [Finite E(G)]
    (hF : G.IsSpanningForest F) (hG : G.Connected) : F.ncard + 1 = V(G).ncard := by
  rw [← componentCount_eq_one_iff.mpr hG]
  exact hF.ncard_add_componentCount

/-! ### The cycle matroid -/

/-- The *cycle matroid* of a multigraph with finitely many vertices and edges: the matroid on
the edges whose ground set is `E(G)` and whose independent sets are the sets of edges of `G`
containing no cycle. -/
noncomputable def cycleMatroid (G : Graph α β) [Finite V(G)] [Finite E(G)] : Matroid β :=
  (IndepMatroid.ofFinite (toFinite E(G)) (fun I => I ⊆ E(G) ∧ (G.restrict I).IsForest)
    ⟨empty_subset _, isForest_iff_forall_isBridge.mpr fun _ he => by simp at he⟩
    (fun _ _ hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.anti (G.restrict_mono_right hIJ)⟩)
    (fun I J hI hJ hlt => by
      have hIe : E(G.restrict I) = I := by rw [edgeSet_restrict, inter_eq_right.mpr hI.1]
      have hJe : E(G.restrict J) = J := by rw [edgeSet_restrict, inter_eq_right.mpr hJ.1]
      obtain ⟨e, x, y, hlink, hxy⟩ :=
        hJ.2.exists_isLink_not_reachable_of_ncard_lt (H := G.restrict I) (by simp)
          (by rwa [hIe, hJe])
      obtain ⟨heJ, he⟩ : e ∈ J ∧ G.IsLink e x y := by simpa using hlink
      refine ⟨e, heJ, fun heI => hxy (IsLink.reachable (e := e) (by simpa [heI] using he)),
        insert_subset he.edge_mem hI.1, hI.2.restrict_insert_of_not_reachable he hxy⟩)
    (fun _ h => h.1)).matroid

variable [Finite V(G)] [Finite E(G)]

/-- The ground set of the cycle matroid is the edge set of the graph. -/
@[simp]
theorem cycleMatroid_ground : (cycleMatroid G).E = E(G) := (rfl)

/-- A set of edges is independent in the cycle matroid exactly when it is a set of edges of the
graph containing no cycle. -/
@[simp]
theorem cycleMatroid_indep_iff :
    (cycleMatroid G).Indep I ↔ I ⊆ E(G) ∧ (G.restrict I).IsForest := by
  simp [cycleMatroid]

/-- The cycle matroid of a finite multigraph is finite. -/
instance : (cycleMatroid G).Finite :=
  ⟨by rw [cycleMatroid_ground]; exact toFinite _⟩

/-- An edge is a loop of the cycle matroid exactly when it is a self-loop of the graph. -/
@[simp]
theorem cycleMatroid_isLoop_iff : (cycleMatroid G).IsLoop e ↔ ∃ x, G.IsLoopAt e x := by
  rw [← Matroid.singleton_dep, Matroid.dep_iff, cycleMatroid_indep_iff, cycleMatroid_ground,
    singleton_subset_iff]
  constructor
  · rintro ⟨hnot, he⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    refine ⟨x, ?_⟩
    by_contra hloop
    have hne : x ≠ y := fun h => hloop (h ▸ hxy)
    -- An edge with distinct ends is a bridge of the graph consisting of that edge alone.
    refine hnot ⟨he, isForest_iff_forall_isBridge.mpr fun f hf => ?_⟩
    obtain rfl : f = e := by simpa using hf.2
    have hlink : (G.restrict {f}).IsLink f x y := by simpa using hxy
    rw [hlink.isBridge_iff_not_reachable_deleteEdges, deleteEdges_restrict, Set.sdiff_self]
    exact fun h => hne (h.eq_of_edgeSet_eq_empty (by simp))
  · rintro ⟨x, hx⟩
    refine ⟨fun ⟨_, hF⟩ => ?_, hx.edge_mem⟩
    have := hF.loopless
    exact (G.restrict {e}).not_isLoopAt e x (restrict_isLoopAt.mpr ⟨hx, rfl⟩)

/-- **The bases of the cycle matroid are the spanning forests.** -/
theorem cycleMatroid_isBase_iff : (cycleMatroid G).IsBase F ↔ G.IsSpanningForest F := by
  constructor
  · intro hB
    have hF := cycleMatroid_indep_iff.mp hB.indep
    refine ⟨hF.1, hF.2, fun x y hxy => hxy.of_forall_isLink hxy.left_mem fun f a b hf => ?_⟩
    -- An edge of `G` whose ends are not joined by `F` could be added to the base.
    by_contra hab
    have hfF : f ∉ F := fun h => hab (IsLink.reachable (e := f) (by simpa [h] using hf))
    exact (hB.insert_dep ⟨hf.edge_mem, hfF⟩).not_indep (cycleMatroid_indep_iff.mpr
      ⟨insert_subset hf.edge_mem hF.1, hF.2.restrict_insert_of_not_reachable hf hab⟩)
  · intro hF
    refine (cycleMatroid_indep_iff.mpr ⟨hF.subset_edgeSet, hF.isForest⟩).isBase_of_forall_insert
      fun f hf hind => ?_
    -- An edge `f ∉ F` closes a cycle with the path of `F` joining its ends, so it is not a bridge
    -- of the edges `insert f F`, which are therefore not a forest.
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet hf.1
    have hlink : (G.restrict (insert f F)).IsLink f x y := by simpa using hxy
    refine hlink.isBridge_iff_not_reachable_deleteEdges.mp
      ((cycleMatroid_indep_iff.mp hind).2.isBridge hlink.edge_mem) ?_
    rw [deleteEdges_restrict, insert_sdiff_self_of_notMem hf.2]
    exact hF.reachable hxy.reachable

/-- Every finite multigraph has a spanning forest. -/
theorem exists_isSpanningForest : ∃ F, G.IsSpanningForest F := by
  obtain ⟨B, hB⟩ := (cycleMatroid G).exists_isBase
  exact ⟨B, cycleMatroid_isBase_iff.mp hB⟩

/-- A set of edges of `G` containing no cycle is a spanning forest exactly when it has as many
connected components as `G`. -/
theorem isSpanningForest_iff_componentCount_restrict_eq : G.IsSpanningForest F ↔
    F ⊆ E(G) ∧ (G.restrict F).IsForest ∧ (G.restrict F).componentCount = G.componentCount := by
  refine ⟨fun hF => ⟨hF.subset_edgeSet, hF.isForest, hF.componentCount_restrict⟩,
    fun ⟨hFE, hF, hc⟩ => ?_⟩
  -- Extend `F` to a base; both have `|V| - c` edges, so they are equal.
  obtain ⟨B, hB, hFB⟩ := (cycleMatroid_indep_iff.mpr ⟨hFE, hF⟩).exists_isBase_superset
  have hB' := cycleMatroid_isBase_iff.mp hB
  have hFn := hF.ncard_edgeSet_add_componentCount
  rw [edgeSet_restrict, inter_eq_right.mpr hFE, hc, vertexSet_restrict] at hFn
  have hBn := hB'.ncard_add_componentCount
  rw [eq_of_subset_of_ncard_le hFB (by omega) ((toFinite E(G)).subset hB'.subset_edgeSet)]
  exact hB'

/-- The rank of the cycle matroid is the number of vertices less the number of connected
components. -/
theorem eRank_cycleMatroid_add_componentCount :
    (cycleMatroid G).eRank + G.componentCount = V(G).ncard := by
  obtain ⟨B, hB⟩ := (cycleMatroid G).exists_isBase
  have hBfin : B.Finite := (toFinite E(G)).subset hB.subset_ground
  rw [← hB.encard_eq_eRank, ← hBfin.cast_ncard_eq,
    ← (cycleMatroid_isBase_iff.mp hB).ncard_add_componentCount]
  norm_cast

/-- The rank of the dual of the cycle matroid is the loop number. -/
theorem eRank_dual_cycleMatroid : (cycleMatroid G)✶.eRank = loopNumber G := by
  obtain ⟨B, hB⟩ := (cycleMatroid G).exists_isBase
  rw [← hB.encard_compl_eq, cycleMatroid_ground,
    ← ((toFinite E(G)).subset sdiff_subset).cast_ncard_eq,
    (cycleMatroid_isBase_iff.mp hB).ncard_sdiff_eq_loopNumber]

/-- Deleting a set of edges from the cycle matroid gives the cycle matroid of the graph with those
edges deleted. -/
@[simp]
theorem cycleMatroid_delete (D : Set β) :
    (cycleMatroid G).delete D = cycleMatroid (G.deleteEdges D) := by
  refine Matroid.ext_indep (by simp) fun I hI => ?_
  rw [Matroid.delete_ground, cycleMatroid_ground] at hI
  have hIe : I ⊆ E(G) := hI.trans sdiff_subset
  have hgraph : (G.deleteEdges D).restrict I = G.restrict I := by
    rw [← restrict_edgeSet_sdiff_eq_deleteEdges, restrict_restrict, inter_eq_right.mpr hI]
  simp only [Matroid.delete_indep_iff, cycleMatroid_indep_iff, edgeSet_deleteEdges, hgraph,
    subset_sdiff, hIe, true_and]
  tauto

end Graph
