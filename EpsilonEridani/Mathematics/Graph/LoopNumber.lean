/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Graph.Contract
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

/-!
# Loop number of a finite multigraph

The number of independent loops is the cycle rank `|E| + c - |V|`, where `c` counts
connected components, including isolated vertices. We prove Euler's identity in a form
that avoids truncated natural-number subtraction, characterize zero loop number by
acyclicity, and prove additivity under contraction of an arbitrary subgraph.

For finite graphs, deleting a bridge preserves the loop number, whereas deleting any
other edge decreases it by one. The underlying theory of connected components and bridges
is from TauCeti.

This is the graph-theoretic loop number used in power counting (see Nakanishi,
*Graph Theory and Feynman Integrals*, ch. 1).
-/

public section

open Graph Set

namespace EpsilonEridani

variable {α β : Type*} {G H : Graph α β} {e : β}

/-- The cycle rank of a finite multigraph, counting independent loops. As for `Set.ncard`
and `Graph.componentCount`, infinite cardinalities are represented by zero. -/
noncomputable def loopNumber (G : Graph α β) : ℕ :=
  E(G).ncard + G.componentCount - V(G).ncard

/-- The loop number in terms of edge, vertex and connected-component counts. -/
theorem loopNumber_def (G : Graph α β) :
    loopNumber G = E(G).ncard + G.componentCount - V(G).ncard := (rfl)

/-- A graph with no edges has zero loop number. -/
theorem loopNumber_eq_zero_of_edgeSet_eq_empty (h : E(G) = ∅) : loopNumber G = 0 := by
  simp [loopNumber_def, h, Graph.componentCount_eq_ncard_vertexSet_of_edgeSet_eq_empty h]

/-- Every finite graph has at least as many edges as vertices minus components. -/
theorem ncard_vertexSet_le_ncard_edgeSet_add_componentCount (G : Graph α β)
    [Finite V(G)] [Finite E(G)] : V(G).ncard ≤ E(G).ncard + G.componentCount := by
  classical
  -- Delete one edge at a time; each deletion adds at most one component.
  induction hn : E(G).ncard using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hempty : E(G) = ∅
    · simp [Graph.componentCount_eq_ncard_vertexSet_of_edgeSet_eq_empty hempty]
    obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    let D := G.deleteEdges {e}
    have hDcard : E(D).ncard + 1 = E(G).ncard := by
      simpa [D] using Set.ncard_sdiff_singleton_add_one he
    have : Finite V(D) := by simpa [D] using (inferInstance : Finite V(G))
    have : Finite E(D) := by
      simpa [D] using ((Set.toFinite E(G)).sdiff.to_subtype : Finite ↑(E(G) \ {e}))
    have hD := ih E(D).ncard (by omega) D rfl
    have hv : V(D) = V(G) := by simp [D]
    rw [hv] at hD
    by_cases hb : G.IsBridge e
    · have hc : D.componentCount = G.componentCount + 1 := hb.componentCount_deleteEdges
      omega
    · have hc : D.componentCount = G.componentCount :=
        Graph.componentCount_deleteEdges_of_not_isBridge hb
      omega

/-- Euler's identity for a finite multigraph. -/
theorem loopNumber_add_ncard_vertexSet (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    loopNumber G + V(G).ncard = E(G).ncard + G.componentCount := by
  rw [loopNumber_def, Nat.sub_add_cancel (ncard_vertexSet_le_ncard_edgeSet_add_componentCount G)]

/-- In a connected finite graph, the cycle rank is the number of edges plus one minus vertices. -/
theorem loopNumber_of_connected (h : G.Connected) :
    loopNumber G = E(G).ncard + 1 - V(G).ncard := by
  rw [loopNumber_def, Graph.componentCount_eq_one_iff.mpr h]

/-- Deleting a bridge preserves the loop number. -/
theorem loopNumber_deleteEdges_of_isBridge [Finite G.ConnectedComponent] [Finite E(G)]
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
    rcases (V(G)).finite_or_infinite with hV | hV
    · have : Finite V(G.deleteEdges {e}) := by
        rw [Graph.vertexSet_deleteEdges]
        exact hV.to_subtype
      have : Finite E(G.deleteEdges {e}) := by
        rw [Graph.edgeSet_deleteEdges]
        exact (Set.toFinite E(G)).sdiff.to_subtype
      simpa only [Graph.vertexSet_deleteEdges, Graph.edgeSet_deleteEdges,
        Graph.componentCount_deleteEdges_of_not_isBridge hb] using
        ncard_vertexSet_le_ncard_edgeSet_add_componentCount (G.deleteEdges {e})
    · simp [hV.ncard]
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
    obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have heH : e ∈ E(H) := hedges.symm ▸ he
    have : Finite V(H) := ((Set.toFinite V(G)).subset hle.vertexSet_mono).to_subtype
    have : Finite E(H) := by rwa [hedges]
    have hdel : H.deleteEdges {e} ≤ G.deleteEdges {e} := Graph.deleteEdges_mono_left hle _
    have heq : E(H.deleteEdges {e}) = E(G.deleteEdges {e}) := by simp [hedges]
    have : Finite V(G.deleteEdges {e}) := by rwa [Graph.vertexSet_deleteEdges]
    have : Finite E(G.deleteEdges {e}) := by
      rw [Graph.edgeSet_deleteEdges]
      exact (Set.toFinite E(G)).sdiff.to_subtype
    have hlt : E(G.deleteEdges {e}).ncard < n := by
      rw [Graph.edgeSet_deleteEdges, ← hn]
      exact Set.ncard_sdiff_singleton_lt_of_mem he
    have hIH := ih _ hlt hdel heq rfl
    -- With equal edge sets, every walk between the endpoints of an actual edge
    -- transfers to the subgraph, even after deleting that edge.
    obtain ⟨x, y, hlink⟩ := Graph.exists_isLink_of_mem_edgeSet heH
    have hb : H.IsBridge e ↔ G.IsBridge e := by
      rw [hlink.isBridge_iff_not_reachable_deleteEdges,
        (hlink.mono hle).isBridge_iff_not_reachable_deleteEdges]
      refine not_congr ⟨fun h => h.mono hdel, fun h => ?_⟩
      obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp h
      exact Graph.reachable_def.mpr ⟨by simpa using hlink.left_mem,
        ⟨p.transfer hdel fun f hf => heq.symm ▸ p.edges_subset_edgeSet hf⟩⟩
    by_cases hbridge : G.IsBridge e
    · rwa [loopNumber_deleteEdges_of_isBridge (hb.mpr hbridge),
        loopNumber_deleteEdges_of_isBridge hbridge] at hIH
    · have hH := loopNumber_deleteEdges_add_one_of_not_isBridge heH (mt hb.mp hbridge)
      have hG := loopNumber_deleteEdges_add_one_of_not_isBridge he hbridge
      omega

/-- Contracting an arbitrary edge set splits the cycle rank into the contribution from its
spanning restriction and that from the quotient graph. -/
theorem loopNumber_restrict_add_contract (G : Graph α β) [Finite V(G)] [Finite E(G)] (F : Set β) :
    loopNumber (G.restrict F) + loopNumber (G.contract F) = loopNumber G := by
  have : Finite V(G.restrict F) := by simpa using (inferInstance : Finite V(G))
  have : Finite E(G.restrict F) := by
    rw [Graph.edgeSet_restrict]
    exact ((Set.toFinite E(G)).inter_of_left _).to_subtype
  have : Finite V(G.contract F) := by
    rw [Graph.vertexSet_contract]
    exact ((Set.toFinite V(G)).image _).to_subtype
  have : Finite E(G.contract F) := by
    rw [Graph.edgeSet_contract]
    exact (Set.toFinite E(G)).sdiff.to_subtype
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
  have : Finite V(G.restrict E(H)) := by simpa using (inferInstance : Finite V(G))
  have : Finite E(G.restrict E(H)) := by
    rw [Graph.edgeSet_restrict]
    exact ((Set.toFinite E(G)).inter_of_left _).to_subtype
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

/-- A nonempty bundle of parallel edges between distinct vertices has one fewer independent
loop than edges. -/
theorem loopNumber_banana {u v : α} (huv : u ≠ v) {F : Set β} (hF : F.Nonempty) :
    loopNumber (Graph.banana u v F) = F.ncard - 1 := by
  rw [loopNumber_def, Graph.componentCount_banana hF, Graph.vertexSet_banana, Set.ncard_pair huv]
  simp

end EpsilonEridani
