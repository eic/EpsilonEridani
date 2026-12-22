/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import EpsilonEridani.Mathematics.Graph.Contract
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis
import TauCeti.Combinatorics.Graph.Serre.Cycle.Component
import TauCeti.Combinatorics.Graph.Serre.OfGraph.ToGraph

/-!
# Loop number of a finite multigraph

The number of independent loops is the cycle rank `|E| + c - |V|`, where `c` counts
connected components, including isolated vertices. We prove Euler's identity in a form
that avoids truncated natural-number subtraction, characterize zero loop number by
acyclicity, and prove additivity under contraction of an arbitrary subgraph. The cycle rank
is invariant under graph isomorphisms and additive under disjoint unions and one-vertex
gluings.

For finite graphs, deleting a bridge preserves the loop number, whereas deleting any
other edge decreases it by one. For a finite forest Euler's identity reads `|E| + c = |V|`.
It gives the exchange property of forests: a graph with fewer edges than a forest on the same
vertices leaves the ends of some edge of the forest unjoined. Adding such an edge to a forest
keeps it a forest. Together these give the augmentation axiom of the cycle matroid.

The underlying theory of connected components and bridges is from TauCeti, as is the
cycle-rank formula
`TauCeti.SerreGraph.finrank_ker_incidenceBoundary_add_card` for the associated Serre graph.

This is the graph-theoretic loop number used in power counting (see Nakanishi,
*Graph Theory and Feynman Integrals*, ch. 1).
-/

public section

open Set

namespace Graph

variable {α β : Type*} {G H : Graph α β} {e : β}

/-- The cycle rank of a finite multigraph, counting independent loops. Each infinite cardinality
in the formula is replaced by zero, following `Set.ncard` and `Graph.componentCount`.
The cycle-rank interpretation applies to finite graphs. -/
noncomputable def loopNumber (G : Graph α β) : ℕ :=
  E(G).ncard + G.componentCount - V(G).ncard

/-- The loop number in terms of edge, vertex and connected-component counts. -/
theorem loopNumber_def (G : Graph α β) :
    loopNumber G = E(G).ncard + G.componentCount - V(G).ncard := (rfl)

/-- A graph with no edges has zero loop number. -/
theorem loopNumber_eq_zero_of_edgeSet_eq_empty (h : E(G) = ∅) : loopNumber G = 0 := by
  simp [loopNumber_def, h, Graph.componentCount_eq_ncard_vertexSet_of_edgeSet_eq_empty h]

/-- In a graph with finitely many edges, the natural cardinality of the vertex set is
at most the number of edges plus the natural cardinality of the set of connected components. -/
theorem ncard_vertexSet_le_ncard_edgeSet_add_componentCount (G : Graph α β)
    [Finite E(G)] : V(G).ncard ≤ E(G).ncard + G.componentCount := by
  rcases V(G).finite_or_infinite.symm with hV | hV
  · simp [hV.ncard]
  have : Finite G.toSerreGraph.V := hV.to_subtype
  let O : Set G.toSerreGraph.E := {d | d.2 = true}
  have hO : G.toSerreGraph.IsOrientation O := G.toSerreGraph_isOrientation
  let edgeEquiv : O ≃ E(G) :=
    (Equiv.ofBijective _ hO.bijective_edge).trans G.toSerreGraphEdgeEquiv.symm
  have : Finite O := Finite.of_equiv _ edgeEquiv.symm
  have h := TauCeti.SerreGraph.finrank_ker_incidenceBoundary_add_card
    (Γ := G.toSerreGraph) (O := O) (R := ℤ)
  have hVertex : Nat.card G.toSerreGraph.V = V(G).ncard := Nat.card_coe_set_eq _
  rw [hVertex, Nat.card_congr edgeEquiv, Nat.card_coe_set_eq,
    ← hO.componentCount_toGraph_eq_card_connectedComponent_supportGraph,
    ← G.toSerreGraphToGraphIso.componentCount_eq] at h
  omega

/-- Euler's identity for a multigraph with finitely many edges, using natural cardinalities. -/
theorem loopNumber_add_ncard_vertexSet (G : Graph α β) [Finite E(G)] :
    loopNumber G + V(G).ncard = E(G).ncard + G.componentCount := by
  rw [loopNumber_def, Nat.sub_add_cancel (ncard_vertexSet_le_ncard_edgeSet_add_componentCount G)]

/-- In a connected finite graph, the cycle rank is the number of edges plus one minus vertices. -/
theorem loopNumber_of_connected (h : G.Connected) :
    loopNumber G = E(G).ncard + 1 - V(G).ncard := by
  rw [loopNumber_def, Graph.componentCount_eq_one_iff.mpr h]

/-- Euler's identity for a connected graph with finitely many edges, without subtraction. -/
theorem loopNumber_add_ncard_vertexSet_of_connected [Finite E(G)] (h : G.Connected) :
    loopNumber G + V(G).ncard = E(G).ncard + 1 := by
  rw [loopNumber_add_ncard_vertexSet, Graph.componentCount_eq_one_iff.mpr h]

/-- Deleting a bridge preserves the loop number. -/
theorem IsBridge.loopNumber_deleteEdges [Finite G.ConnectedComponent] [Finite E(G)]
    (h : G.IsBridge e) :
    loopNumber (G.deleteEdges {e}) = loopNumber G := by
  rw [loopNumber_def, loopNumber_def, Graph.vertexSet_deleteEdges, Graph.edgeSet_deleteEdges,
    h.componentCount_deleteEdges]
  have hec := Set.ncard_sdiff_singleton_add_one h.mem_edgeSet
  omega

/-- In a graph with finitely many edges, deleting a non-bridge edge removes one independent loop. -/
theorem loopNumber_deleteEdges_add_one_of_not_isBridge [Finite E(G)]
    (he : e ∈ E(G)) (hb : ¬ G.IsBridge e) : loopNumber (G.deleteEdges {e}) + 1 = loopNumber G := by
  rw [loopNumber_def, loopNumber_def, Graph.vertexSet_deleteEdges, Graph.edgeSet_deleteEdges,
    Graph.componentCount_deleteEdges_of_not_isBridge hb]
  have hv : V(G).ncard ≤ (E(G) \ {e}).ncard + G.componentCount := by
    simpa only [Graph.vertexSet_deleteEdges, Graph.edgeSet_deleteEdges,
      Graph.componentCount_deleteEdges_of_not_isBridge hb] using
      ncard_vertexSet_le_ncard_edgeSet_add_componentCount (G.deleteEdges {e})
  have hec := Set.ncard_sdiff_singleton_add_one he
  omega

/-- A finite multigraph has no independent loops exactly when it is a forest. -/
@[simp]
theorem loopNumber_eq_zero_iff [Finite V(G)] [Finite E(G)] : loopNumber G = 0 ↔ G.IsForest := by
  constructor
  · intro h
    refine Graph.isForest_iff_forall_isBridge.mpr fun e he => ?_
    by_contra hb
    have := loopNumber_deleteEdges_add_one_of_not_isBridge he hb
    omega
  · intro h
    have hc := Graph.componentCount_deleteEdges_of_subset_bridgeSet_of_finite
      (F := E(G)) (G := G) (fun e he => Graph.mem_bridgeSet.mpr (h.isBridge he)) (Set.toFinite E(G))
    have hempty : E(G.deleteEdges E(G)) = ∅ := by simp
    rw [Graph.componentCount_eq_ncard_vertexSet_of_edgeSet_eq_empty hempty,
      Graph.vertexSet_deleteEdges] at hc
    rw [loopNumber_def]
    omega

/-- Euler's identity for a finite forest: its edges and its components together count its
vertices. -/
theorem IsForest.ncard_edgeSet_add_componentCount [Finite V(G)] [Finite E(G)] (h : G.IsForest) :
    E(G).ncard + G.componentCount = V(G).ncard := by
  have := loopNumber_add_ncard_vertexSet G
  rw [loopNumber_eq_zero_iff.mpr h] at this
  omega

/-- **Exchange for forests.** If a graph `H` with finitely many edges has fewer edges than a
forest `G` on the same finite vertex set, then some edge of `G` joins two vertices that are not
reachable from each other in `H`. -/
theorem IsForest.exists_isLink_not_reachable_of_ncard_lt [Finite V(G)] [Finite E(G)]
    [Finite E(H)] (hG : G.IsForest) (hV : V(H) = V(G)) (h : E(H).ncard < E(G).ncard) :
    ∃ e x y, G.IsLink e x y ∧ ¬ H.Reachable x y := by
  by_contra! hreach
  have hc : H.componentCount ≤ G.componentCount :=
    componentCount_le_of_reachable_le hV.subset fun x y hxy =>
      hxy.of_forall_isLink (by rw [hV]; exact hxy.left_mem) fun e a b hl => hreach e a b hl
  have hH := ncard_vertexSet_le_ncard_edgeSet_add_componentCount H
  have hG' := hG.ncard_edgeSet_add_componentCount
  rw [hV] at hH
  omega

/-- If the edges `I` of `G` form a forest and the ends of an edge `e` of `G` are not joined by `I`,
then `insert e I` forms a forest as well. -/
theorem IsForest.restrict_insert_of_not_reachable [Finite V(G)] [Finite E(G)] {I : Set β}
    {x y : α} (hI : (G.restrict I).IsForest) (he : G.IsLink e x y)
    (hxy : ¬ (G.restrict I).Reachable x y) : (G.restrict (insert e I)).IsForest := by
  have heI : e ∉ I := fun h => hxy (IsLink.reachable (e := e) (by simpa [h] using he))
  have hdel : (G.restrict (insert e I)).deleteEdges {e} = G.restrict I := by
    rw [deleteEdges_restrict, Set.insert_sdiff_self_of_notMem heI]
  have hlink : (G.restrict (insert e I)).IsLink e x y := by simpa using he
  by_cases hb : (G.restrict (insert e I)).IsBridge e
  · rw [← loopNumber_eq_zero_iff, ← hb.loopNumber_deleteEdges, hdel, loopNumber_eq_zero_iff]
    exact hI
  · rw [hlink.isBridge_iff_not_reachable_deleteEdges, not_not, hdel] at hb
    exact absurd hb hxy

/-- Adding isolated vertices does not change the cycle rank. More precisely, a subgraph
with the same edge set as its supergraph has the same loop number. -/
theorem loopNumber_eq_of_le_of_edgeSet_eq [Finite V(G)] [Finite E(G)]
    (hle : H ≤ G) (hedges : E(H) = E(G)) : loopNumber H = loopNumber G := by
  classical
  induction hn : E(G).ncard using Nat.strong_induction_on generalizing G H with
  | ind n ih =>
    by_cases hempty : E(G) = ∅
    · rw [loopNumber_eq_zero_of_edgeSet_eq_empty hempty,
        loopNumber_eq_zero_of_edgeSet_eq_empty (hedges.trans hempty)]
    obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.mp hempty
    have heH : e ∈ E(H) := hedges.symm ▸ he
    have : Finite V(H) := ((Set.toFinite V(G)).subset hle.vertexSet_mono).to_subtype
    have : Finite E(H) := by rwa [hedges]
    have hdel : H.deleteEdges {e} ≤ G.deleteEdges {e} := Graph.deleteEdges_mono_left hle _
    have heq : E(H.deleteEdges {e}) = E(G.deleteEdges {e}) := by simp [hedges]
    have hlt : E(G.deleteEdges {e}).ncard < n := by
      rw [Graph.edgeSet_deleteEdges, ← hn]
      exact Set.ncard_sdiff_singleton_lt_of_mem he
    have hIH := ih _ hlt hdel heq rfl
    have hclosed : H ≤c G := IsClosedSubgraph.mk' hle fun _ _ he _ => hedges.symm ▸ he.edge_mem
    have hb := (hclosed.isBridge_iff heH).symm
    by_cases hbridge : G.IsBridge e
    · rwa [(hb.mpr hbridge).loopNumber_deleteEdges, hbridge.loopNumber_deleteEdges] at hIH
    · have hH := loopNumber_deleteEdges_add_one_of_not_isBridge heH (mt hb.mp hbridge)
      have hG := loopNumber_deleteEdges_add_one_of_not_isBridge he hbridge
      omega

/-- Contracting an arbitrary edge set splits the cycle rank into the contribution from its
spanning restriction and that from the quotient graph. -/
theorem loopNumber_restrict_add_contract (G : Graph α β) [Finite E(G)] (F : Set β) :
    loopNumber (G.restrict F) + loopNumber (G.contract F) = loopNumber G := by
  have hR := loopNumber_add_ncard_vertexSet (G.restrict F)
  have hC := loopNumber_add_ncard_vertexSet (G.contract F)
  have hG := loopNumber_add_ncard_vertexSet G
  rw [Graph.vertexSet_restrict, Graph.edgeSet_restrict] at hR
  rw [Graph.ncard_vertexSet_contract, Graph.edgeSet_contract, Graph.componentCount_contract] at hC
  have hE := Set.ncard_inter_add_ncard_sdiff_eq_ncard E(G) F (Set.toFinite E(G))
  omega

/-- Cycle rank is additive under contraction of any subgraph, including one that omits vertices
of the ambient graph. -/
theorem loopNumber_add_contract [Finite V(G)] [Finite E(G)] (hle : H ≤ G) :
    loopNumber H + loopNumber (G.contract E(H)) = loopNumber G := by
  have hle' : H ≤ G.restrict E(H) := by
    constructor
    · simpa using hle.vertexSet_mono
    · intro e x y h
      rw [Graph.restrict_isLink]
      exact ⟨h.edge_mem, h.mono hle⟩
  have heq : E(H) = E(G.restrict E(H)) := by
    simp [Set.inter_eq_right.mpr hle.edgeSet_mono]
  rw [loopNumber_eq_of_le_of_edgeSet_eq hle' heq]
  exact loopNumber_restrict_add_contract G E(H)

/-- Edgeless graphs, including graphs with arbitrarily many isolated vertices, have no loops. -/
@[simp]
theorem loopNumber_noEdge (X : Set α) : loopNumber (Graph.noEdge X β) = 0 :=
  loopNumber_eq_zero_of_edgeSet_eq_empty (by simp)

/-- For a bouquet, the loop number equals the natural cardinality of its edge set. -/
@[simp]
theorem loopNumber_bouquet (v : α) (F : Set β) :
    loopNumber (Graph.bouquet v F) = F.ncard := by
  rw [loopNumber_def, Graph.componentCount_eq_one_of_vertexSet_eq_singleton
    (Graph.vertexSet_bouquet v F), Graph.vertexSet_bouquet]
  simp

/-- A bundle of parallel edges between distinct vertices has cycle rank
`F.ncard - 1` (with natural-number subtraction). -/
@[simp]
theorem loopNumber_banana {u v : α} (huv : u ≠ v) {F : Set β} :
    loopNumber (Graph.banana u v F) = F.ncard - 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  rw [loopNumber_def, Graph.componentCount_banana hF, Graph.vertexSet_banana, Set.ncard_pair huv]
  simp

/-- Relabelling the vertices and edges of a multigraph preserves its cycle rank. -/
theorem Iso.loopNumber_eq {α' β' : Type*} {K : Graph α' β'} (f : Graph.Iso G K) :
    K.loopNumber = G.loopNumber := by
  have hV := Nat.card_congr f.vertexEquiv
  have hE := Nat.card_congr f.edgeEquiv
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hV hE
  rw [Graph.loopNumber_def, Graph.loopNumber_def, ← hV, ← hE, f.componentCount_eq]

/-- Cycle rank is additive over a union of multigraphs with disjoint vertex and edge sets. -/
theorem loopNumber_union_of_disjoint [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)]
    (hE : Disjoint E(G) E(H)) (hV : Disjoint V(G) V(H)) :
    (Compatible.of_disjoint_edgeSet hE).union.loopNumber = G.loopNumber + H.loopNumber := by
  let h := Compatible.of_disjoint_edgeSet hE
  have hU := loopNumber_add_ncard_vertexSet h.union
  rw [h.vertexSet_union, h.edgeSet_union, Set.ncard_union_eq hV (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hE (Set.toFinite _) (Set.toFinite _),
    h.componentCount_union_of_disjoint hV] at hU
  have hG := loopNumber_add_ncard_vertexSet G
  have hH := loopNumber_add_ncard_vertexSet H
  omega

/-- Gluing two multigraphs at exactly one vertex, keeping the edge sets disjoint,
adds their cycle ranks. -/
theorem loopNumber_union_of_inter_vertexSet_eq_singleton
    [Finite V(G)] [Finite V(H)] [Finite E(G)] [Finite E(H)]
    (hE : Disjoint E(G) E(H))
    {x : α} (hV : V(G) ∩ V(H) = {x}) :
    (Compatible.of_disjoint_edgeSet hE).union.loopNumber = G.loopNumber + H.loopNumber := by
  let h := Compatible.of_disjoint_edgeSet hE
  have hU := loopNumber_add_ncard_vertexSet h.union
  rw [h.vertexSet_union, h.edgeSet_union,
    Set.ncard_union_eq hE (Set.toFinite _) (Set.toFinite _),
    h.componentCount_union_of_inter_vertexSet_eq_singleton hV] at hU
  have hv := Set.ncard_union_add_ncard_inter V(G) V(H) (Set.toFinite _) (Set.toFinite _)
  rw [hV, Set.ncard_singleton] at hv
  have hg := loopNumber_add_ncard_vertexSet G
  have hh := loopNumber_add_ncard_vertexSet H
  have hx : x ∈ V(G) ∩ V(H) := hV ▸ Set.mem_singleton x
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentOf x hx.1⟩
  have hc : 0 < G.componentCount := by rw [componentCount_def]; exact Nat.card_pos
  omega

end Graph
