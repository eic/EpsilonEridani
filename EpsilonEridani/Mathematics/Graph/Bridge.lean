/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Forest
public import EpsilonEridani.Mathematics.Graph.Component
public import EpsilonEridani.Mathematics.Graph.Delete

/-!
# Bridge components and forests of a multigraph

Bridgeless subgraphs avoid all ambient bridges, and the bridge components partition the
non-bridge edges, and a bridge is not a self-loop at either of its ends.

For forests spanned by edge sets of a fixed multigraph, a cycle on a larger edge set leaves the
forest, adding an edge keeps a forest exactly when its ends are not already joined, and a set of
edges forms a forest when each of its finite subsets does. These give the finitary axiom of the
cycle matroid and the forest step of its augmentation axiom. The finiteness of cycles is adapted
from TauCeti's `SimpleGraph.isAcyclic_fromEdgeSet_iff_forall_finite` (in
`TauCeti.Combinatorics.SimpleGraph.Acyclic`).
-/

public section

namespace Graph

open Set

variable {α β : Type*} {G H : Graph α β} {e : β}

/-- A bridge is not a self-loop at either of its ends. -/
theorem IsBridge.isNonloopAt {x y : α} (hb : G.IsBridge e) (hxy : G.IsLink e x y) :
    G.IsNonloopAt e x :=
  isNonloopAt_iff_inc_not_isLoopAt.mpr ⟨hxy.inc_left, fun hl => hl.not_isBridge hb⟩

/-- A bridgeless subgraph is contained in the graph obtained by deleting all ambient bridges. -/
theorem le_deleteEdges_bridgeSet_of_forall_not_isBridge
    (hH : ∀ e, ¬ H.IsBridge e) (hle : H ≤ G) : H ≤ G.deleteEdges G.bridgeSet := by
  refine ⟨by simpa using hle.vertexSet_mono, fun e x y hxy => ?_⟩
  exact (deleteEdges_isLink ..).mpr ⟨hxy.mono hle, fun he =>
    hH e ((mem_bridgeSet.mp he).anti_of_mem hle hxy.edge_mem)⟩

/-- The edge sets of the bridge components partition precisely the non-bridge edges. -/
theorem mem_edgeSet_sdiff_bridgeSet_iff_existsUnique_bridgeComponent :
    e ∈ E(G) \ G.bridgeSet ↔ ∃! C : G.BridgeComponent, e ∈ E(C.val) := by
  simpa only [edgeSet_deleteEdges] using
    (mem_edgeSet_iff_existsUnique_connectedComponent
      (G := G.deleteEdges G.bridgeSet) (e := e))

/-- A cycle of the edges `I` of `G` uses an edge outside any forest `J ⊆ I` of `G`. -/
theorem IsForest.exists_mem_edges_notMem_of_isCycle {I J : Set β}
    (hJ : (G.restrict J).IsForest) (hJI : J ⊆ I) {u : α} {p : (G.restrict I).Walk u u}
    (hp : p.IsCycle) : ∃ f ∈ p.edges, f ∉ J := by
  by_contra! hpJ
  have hpJ' : ∀ f ∈ p.edges, f ∈ E(G.restrict J) := fun f hf => by
    rw [edgeSet_restrict]
    exact ⟨restrict_le.edgeSet_mono (p.edges_subset_edgeSet hf), hpJ f hf⟩
  exact isForest_def.mp hJ _
    ((Walk.isCycle_transfer (G.restrict_mono_right hJI) p hpJ').mpr hp)

/-- If the edges `I` of `G` form a forest and an edge `e ∉ I` of `G` joins `x` and `y`, then
`insert e I` forms a forest exactly when `x` and `y` are not joined by `I`. -/
theorem IsForest.isForest_restrict_insert_iff {I : Set β} {x y : α}
    (hI : (G.restrict I).IsForest) (he : G.IsLink e x y) (heI : e ∉ I) :
    (G.restrict (insert e I)).IsForest ↔ ¬ (G.restrict I).Reachable x y := by
  have hdel : (G.restrict (insert e I)).deleteEdges {e} = G.restrict I := by
    rw [restrict_deleteEdges, insert_sdiff_self_of_notMem heI]
  have hlink : (G.restrict (insert e I)).IsLink e x y := by
    rw [restrict_isLink]
    exact ⟨mem_insert e I, he⟩
  rw [← hdel, ← hlink.isBridge_iff_not_reachable_deleteEdges]
  refine ⟨fun h => h.isBridge hlink.edge_mem, fun hb => isForest_def.mpr fun u p hp => ?_⟩
  -- A cycle uses an edge of `insert e I` outside `I`, that is the bridge `e`.
  obtain ⟨f, hf, hfI⟩ := hI.exists_mem_edges_notMem_of_isCycle (subset_insert e I) hp
  have hfE := p.edges_subset_edgeSet hf
  rw [edgeSet_restrict] at hfE
  obtain rfl := (mem_insert_iff.mp hfE.2).resolve_right hfI
  exact hb.notMem_edges_of_isCycle hp hf

/-- A forest with finitely many vertices has finitely many edges. -/
theorem IsForest.finite_edgeSet [Finite V(G)] (h : G.IsForest) : E(G).Finite :=
  finite_bridgeSet.subset fun _ he => mem_bridgeSet.mpr (h.isBridge he)

/-- A graph without edges is a forest. -/
theorem isForest_of_edgeSet_eq_empty (h : E(G) = ∅) : G.IsForest :=
  isForest_iff_forall_isBridge.mpr fun _ he => by simp [h] at he

/-- **Cycles are finite.** The edges `I` of `G` form a forest exactly when every finite subset
of `I` does. -/
theorem isForest_restrict_iff_forall_finite {I : Set β} :
    (G.restrict I).IsForest ↔ ∀ J ⊆ I, J.Finite → (G.restrict J).IsForest := by
  refine ⟨fun h J hJ _ => h.anti (G.restrict_mono_right hJ), fun h => ?_⟩
  refine isForest_def.mpr fun u p hp => ?_
  -- The edges of a cycle form a finite subset of `I` that is not a forest.
  have hJI : {f | f ∈ p.edges} ⊆ I := fun f hf => by
    have hfE := p.edges_subset_edgeSet hf
    rw [edgeSet_restrict] at hfE
    exact hfE.2
  obtain ⟨f, hf, hfJ⟩ :=
    (h _ hJI p.edges.finite_toSet).exists_mem_edges_notMem_of_isCycle hJI hp
  exact hfJ hf

end Graph
