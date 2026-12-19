/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Graph.Component
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Forest
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity

/-!
# One-particle irreducibility and bridge components

A one-particle-irreducible (1PI) graph is a nonempty connected multigraph that cannot
be disconnected by deleting one internal edge. External legs play no role in this property.
The maximal 1PI subgraphs are exactly TauCeti's `Graph.BridgeComponent`s, the connected
components obtained by deleting every bridge. In particular every non-bridge edge lies in
exactly one such block, including self-loops. This identifies the irreducible pieces of an
arbitrary subgraph, as needed in the combinatorics of subdivergences.

## References

* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 1.
* W. Zimmermann, *Commun. Math. Phys.* **15** (1969), 208–234, §2.
-/

public section

namespace EpsilonEridani

open Graph Set

variable {α β : Type*} {G H : Graph α β} {e : β}

/-- A graph is one-particle irreducible if it is connected and has no bridges. A single
vertex is 1PI, whereas the empty graph is excluded by connectedness. -/
def IsOneParticleIrreducible (G : Graph α β) : Prop :=
  G.Connected ∧ ∀ e, ¬ G.IsBridge e

/-- Characterization of one-particle irreducibility by connectedness and absence of bridges. -/
theorem isOneParticleIrreducible_iff : IsOneParticleIrreducible G ↔
    G.Connected ∧ ∀ e, ¬ G.IsBridge e := Iff.rfl

/-- The internal graph of a one-particle-irreducible graph is connected. -/
theorem IsOneParticleIrreducible.connected (h : IsOneParticleIrreducible G) : G.Connected :=
  (isOneParticleIrreducible_iff.mp h).1

/-- A one-particle-irreducible graph has no bridges. -/
theorem IsOneParticleIrreducible.not_isBridge (h : IsOneParticleIrreducible G) (e : β) :
    ¬ G.IsBridge e :=
  (isOneParticleIrreducible_iff.mp h).2 e

/-- The empty graph is excluded from the one-particle-irreducible graphs. -/
@[simp] theorem not_isOneParticleIrreducible_bot :
    ¬ IsOneParticleIrreducible (⊥ : Graph α β) := fun h => not_connected_bot h.connected

/-- One-particle irreducibility is two-edge-connectedness with at least one actual vertex. -/
theorem isOneParticleIrreducible_iff_nonempty_and_isEdgeConnected_two : IsOneParticleIrreducible G ↔
    V(G).Nonempty ∧ G.IsEdgeConnected 2 := by
  constructor
  · intro h
    obtain ⟨hc, hb⟩ := isOneParticleIrreducible_iff.mp h
    exact ⟨hc.nonempty, (isEdgeConnected_two_iff_connected_and_forall_not_isBridge
      hc.nonempty).mpr ⟨hc, hb⟩⟩
  · rintro ⟨hv, h⟩
    exact isOneParticleIrreducible_iff.mpr
      ((isEdgeConnected_two_iff_connected_and_forall_not_isBridge hv).mp h)

/-- A 1PI graph is connected and remains connected after cutting any individual edge. -/
theorem isOneParticleIrreducible_iff_connected_deleteEdges : IsOneParticleIrreducible G ↔
    G.Connected ∧ ∀ e, (G.deleteEdges {e}).Connected := by
  rw [isOneParticleIrreducible_iff]
  refine and_congr_right fun hc => ⟨fun hb e => ?_, fun h e he => ?_⟩
  · rw [connected_iff_forall_reachable]
    simpa only [vertexSet_deleteEdges, hc.nonempty, true_and,
      reachable_deleteEdges_iff_of_not_isBridge (hb e)] using
      (connected_iff_forall_reachable.mp hc).2
  · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he.mem_edgeSet
    exact he.not_reachable_deleteEdges hxy ((h e).reachable
      (by simpa using hxy.left_mem) (by simpa using hxy.right_mem))

/-- A bridgeless subgraph is contained in the graph obtained by deleting all ambient bridges. -/
theorem le_deleteEdges_bridgeSet_of_forall_not_isBridge
    (hH : ∀ e, ¬ H.IsBridge e) (hle : H ≤ G) : H ≤ G.deleteEdges G.bridgeSet := by
  refine ⟨by simpa using hle.vertexSet_mono, fun e x y hxy => ?_⟩
  exact (deleteEdges_isLink ..).mpr ⟨hxy.mono hle, fun he =>
    hH e ((mem_bridgeSet.mp he).anti_of_mem hle hxy.edge_mem)⟩

/-- Compatible 1PI graphs meeting at a vertex have a 1PI union. -/
theorem IsOneParticleIrreducible.union (hG : IsOneParticleIrreducible G)
    (hH : IsOneParticleIrreducible H) (h : G.Compatible H)
    (hinter : (V(G) ∩ V(H)).Nonempty) : IsOneParticleIrreducible h.union := by
  refine isOneParticleIrreducible_iff.mpr
    ⟨h.connected_union hG.connected hH.connected hinter, fun e he => ?_⟩
  rcases h.edgeSet_union ▸ he.mem_edgeSet with heG | heH
  · exact hG.not_isBridge e (he.anti_of_mem h.left_le_union heG)
  · exact hH.not_isBridge e (he.anti_of_mem h.right_le_union heH)

/-- Every bridge component is one-particle irreducible. -/
theorem isOneParticleIrreducible_bridgeComponent (C : G.BridgeComponent) :
    IsOneParticleIrreducible C.1 :=
  isOneParticleIrreducible_iff.mpr ⟨C.property.connected, C.not_isBridge⟩

/-- Every 1PI subgraph lies in the bridge component of each of its vertices. -/
theorem IsOneParticleIrreducible.le_bridgeComponentOf (hH : IsOneParticleIrreducible H)
    (hle : H ≤ G) {x : α} (hx : x ∈ V(H)) :
    H ≤ (G.bridgeComponentOf x (hle.vertexSet_mono hx)).1 := by
  have hdel := le_deleteEdges_bridgeSet_of_forall_not_isBridge hH.not_isBridge hle
  apply (G.bridgeComponentOf x (hle.vertexSet_mono hx)).property.isInducedSubgraph.le_of_le_subset
    hdel
  intro y hy
  exact (mem_vertexSet_bridgeComponentOf_iff (hle.vertexSet_mono hx)).mpr
    ((hH.connected.reachable hx hy).mono hdel)

/-- A 1PI subgraph is contained in exactly one bridge component of its ambient graph. -/
theorem IsOneParticleIrreducible.existsUnique_le_bridgeComponent (hH : IsOneParticleIrreducible H)
    (hle : H ≤ G) : ∃! C : G.BridgeComponent, H ≤ C.1 := by
  obtain ⟨x, hx⟩ := hH.connected.nonempty
  refine ⟨G.bridgeComponentOf x (hle.vertexSet_mono hx), hH.le_bridgeComponentOf hle hx,
    fun C hC => ?_⟩
  exact ConnectedComponent.eq_of_mem_of_mem (hC.vertexSet_mono hx)
    (mem_vertexSet_bridgeComponentOf_self (hle.vertexSet_mono hx))

/-- The maximal one-particle-irreducible subgraphs of a graph are its bridge components. -/
theorem maximal_isOneParticleIrreducible_iff_isConnectedComponentOf :
    Maximal (fun K => K ≤ G ∧ IsOneParticleIrreducible K) H ↔
      H.IsConnectedComponentOf (G.deleteEdges G.bridgeSet) := by
  constructor
  · intro h
    obtain ⟨C, hHC, _⟩ := h.prop.2.existsUnique_le_bridgeComponent h.prop.1
    have heq : H = C.1 := h.eq_of_le
      ⟨C.property.le.trans deleteEdges_le, isOneParticleIrreducible_bridgeComponent C⟩ hHC
    exact heq ▸ C.property
  · intro h
    let C : G.BridgeComponent := ⟨H, h⟩
    refine ⟨⟨h.le.trans deleteEdges_le, isOneParticleIrreducible_bridgeComponent C⟩,
      fun K hK hHK => ?_⟩
    obtain ⟨D, hKD, _⟩ := hK.2.existsUnique_le_bridgeComponent hK.1
    obtain ⟨x, hx⟩ := h.nonempty
    have hCD : C = D := ConnectedComponent.eq_of_mem_of_mem hx
      ((hHK.trans hKD).vertexSet_mono hx)
    exact hKD.trans (le_of_eq (congrArg Subtype.val hCD.symm))

/-- The edge sets of the 1PI blocks partition precisely the non-bridge edges. -/
theorem mem_edgeSet_sdiff_bridgeSet_iff_existsUnique_bridgeComponent :
    e ∈ E(G) \ G.bridgeSet ↔ ∃! C : G.BridgeComponent, e ∈ E(C.1) := by
  simpa only [edgeSet_deleteEdges] using
    (mem_edgeSet_iff_existsUnique_connectedComponent (G := G.deleteEdges G.bridgeSet) (e := e))

/-- A graph with exactly one vertex, in particular a bare vertex or a bouquet of self-loops,
is one-particle irreducible. -/
theorem isOneParticleIrreducible_of_vertexSet_eq_singleton {x : α} (hx : V(G) = {x}) :
    IsOneParticleIrreducible G := by
  rw [isOneParticleIrreducible_iff_nonempty_and_isEdgeConnected_two]
  exact ⟨by simp [hx], IsEdgeConnected.of_subsingleton (by simp [hx])⟩

/-- Two distinct vertices connected by parallel edges form a 1PI graph exactly when there
are at least two such edges. -/
theorem isOneParticleIrreducible_banana_iff {u v : α} {F : Set β} (huv : u ≠ v) :
    IsOneParticleIrreducible (Graph.banana u v F) ↔ 2 ≤ F.encard := by
  rw [isOneParticleIrreducible_iff_nonempty_and_isEdgeConnected_two, isEdgeConnected_banana_iff huv]
  simp

/-- Two overlapping 1PI subgraphs can have a reducible intersection. In a graph of three
parallel edges, two distinct pairs of edges are 1PI and meet in a single bridge. -/
theorem exists_overlapping_isOneParticleIrreducible_not_isOneParticleIrreducible_inf :
    ∃ H K : Graph Bool (Fin 3), IsOneParticleIrreducible H ∧ IsOneParticleIrreducible K ∧
      ¬ Disjoint H K ∧ ¬ H ≤ K ∧ ¬ K ≤ H ∧ ¬ IsOneParticleIrreducible (H ⊓ K) := by
  let H := Graph.banana false true ({0, 1} : Set (Fin 3))
  let K := Graph.banana false true ({1, 2} : Set (Fin 3))
  have huv : false ≠ true := by decide
  refine ⟨H, K, (isOneParticleIrreducible_banana_iff huv).mpr ?_,
    (isOneParticleIrreducible_banana_iff huv).mpr ?_, ?_, ?_, ?_, ?_⟩
  · rw [encard_pair (by decide : (0 : Fin 3) ≠ 1)]
  · rw [encard_pair (by decide : (1 : Fin 3) ≠ 2)]
  · rw [Graph.disjoint_iff, Set.not_disjoint_iff]
    exact ⟨false, by simp [H], by simp [K]⟩
  · intro h
    have hmem : (0 : Fin 3) ∈ E(H) := by simp [H]
    have he := h.edgeSet_mono hmem
    simp [K] at he
  · intro h
    have hmem : (2 : Fin 3) ∈ E(K) := by simp [K]
    have he := h.edgeSet_mono hmem
    simp [H] at he
  · have hinf : H ⊓ K = Graph.banana false true ({1} : Set (Fin 3)) := by
      refine Graph.ext (by simp [H, K]) fun e x y => ?_
      simp only [H, K, inf_isLink, banana_isLink, mem_insert_iff, mem_singleton_iff]
      grind
    rw [hinf, isOneParticleIrreducible_banana_iff huv, encard_singleton]
    decide

end EpsilonEridani
