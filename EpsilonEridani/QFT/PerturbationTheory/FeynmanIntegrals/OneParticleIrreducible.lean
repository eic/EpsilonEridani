/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity
public import EpsilonEridani.Mathematics.Graph.Bridge
public import EpsilonEridani.Mathematics.Graph.Contract.Subgraph
import EpsilonEridani.Mathematics.Graph.Subgraph
public import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# One-particle irreducibility and bridge components

A one-particle-irreducible (1PI) graph is a nonempty connected multigraph that cannot
be disconnected by deleting one internal edge. External legs play no role in this property.
The maximal 1PI subgraphs are exactly TauCeti's `Graph.BridgeComponent`s, the connected
components obtained by deleting every bridge. In particular every non-bridge edge lies in
exactly one such block, including self-loops. This identifies the irreducible pieces of an
arbitrary subgraph, as needed in the combinatorics of subdivergences. Contracting edges that
are not bridges preserves and reflects one-particle irreducibility
(`Graph.isOneParticleIrreducible_contract_iff`).

## References

* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 1.
* W. Zimmermann, *Commun. Math. Phys.* **15** (1969), 208–234, §2.
-/

public section

namespace Graph

open Set

variable {α β : Type*} {G H : Graph α β}

/-- A graph is one-particle irreducible if it is connected and has no bridges. A single
vertex is 1PI, whereas the empty graph is excluded by connectedness. -/
def IsOneParticleIrreducible (G : Graph α β) : Prop :=
  G.Connected ∧ ∀ e, ¬ G.IsBridge e

/-- Characterization of one-particle irreducibility by connectedness and absence of bridges. -/
@[simp low] theorem isOneParticleIrreducible_iff : IsOneParticleIrreducible G ↔
    G.Connected ∧ ∀ e, ¬ G.IsBridge e := Iff.rfl

/-- A one-particle-irreducible graph is connected. -/
theorem IsOneParticleIrreducible.connected (h : IsOneParticleIrreducible G) : G.Connected :=
  h.1

/-- A one-particle-irreducible graph has no bridges. -/
theorem IsOneParticleIrreducible.not_isBridge (h : IsOneParticleIrreducible G) (e : β) :
    ¬ G.IsBridge e :=
  h.2 e

/-- One-particle irreducibility is two-edge-connectedness with at least one actual vertex. -/
theorem isOneParticleIrreducible_iff_nonempty_and_isEdgeConnected_two : IsOneParticleIrreducible G ↔
    V(G).Nonempty ∧ G.IsEdgeConnected 2 := by
  rw [IsOneParticleIrreducible]
  constructor
  · rintro ⟨hc, hb⟩
    exact ⟨hc.nonempty, (isEdgeConnected_two_iff_connected_and_forall_not_isBridge
      hc.nonempty).mpr ⟨hc, hb⟩⟩
  · rintro ⟨hv, h⟩
    exact (isEdgeConnected_two_iff_connected_and_forall_not_isBridge hv).mp h

/-- A 1PI graph is connected and remains connected after cutting any individual edge. -/
theorem isOneParticleIrreducible_iff_connected_deleteEdges : IsOneParticleIrreducible G ↔
    G.Connected ∧ ∀ e, (G.deleteEdges {e}).Connected := by
  rw [IsOneParticleIrreducible]
  refine and_congr_right fun hc => ⟨fun hb e => ?_, fun h e he => ?_⟩
  · rw [connected_iff_forall_reachable]
    simpa only [vertexSet_deleteEdges, hc.nonempty, true_and,
      reachable_deleteEdges_iff_of_not_isBridge (hb e)] using
      (connected_iff_forall_reachable.mp hc).2
  · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he.mem_edgeSet
    exact he.not_reachable_deleteEdges hxy ((h e).reachable
      (by simpa using hxy.left_mem) (by simpa using hxy.right_mem))

/-- Compatible 1PI graphs meeting at a vertex have a 1PI union. -/
theorem IsOneParticleIrreducible.union (hG : IsOneParticleIrreducible G)
    (hH : IsOneParticleIrreducible H) (h : G.Compatible H)
    (hinter : (V(G) ∩ V(H)).Nonempty) : IsOneParticleIrreducible h.union := by
  refine ⟨h.connected_union hG.connected hH.connected hinter, fun e he => ?_⟩
  rcases h.edgeSet_union ▸ he.mem_edgeSet with heG | heH
  · exact hG.not_isBridge e (he.anti_of_mem h.left_le_union heG)
  · exact hH.not_isBridge e (he.anti_of_mem h.right_le_union heH)

/-- Every bridge component is one-particle irreducible. -/
theorem BridgeComponent.isOneParticleIrreducible (C : G.BridgeComponent) :
    IsOneParticleIrreducible C.val :=
  ⟨C.property.connected, C.not_isBridge⟩

/-- Every 1PI subgraph lies in the bridge component of each of its vertices. -/
theorem IsOneParticleIrreducible.le_bridgeComponentOf (hH : IsOneParticleIrreducible H)
    (hle : H ≤ G) {x : α} (hx : x ∈ V(H)) :
    H ≤ (G.bridgeComponentOf x (hle.vertexSet_mono hx)).val := by
  rw [ConnectedComponent.eq_connectedComponentOf
    (mem_vertexSet_bridgeComponentOf_self (hle.vertexSet_mono hx))]
  exact hH.connected.le_connectedComponentOf
    (le_deleteEdges_bridgeSet_of_forall_not_isBridge hH.not_isBridge hle) hx

/-- A 1PI subgraph is contained in exactly one bridge component of its ambient graph. -/
theorem IsOneParticleIrreducible.existsUnique_le_bridgeComponent (hH : IsOneParticleIrreducible H)
    (hle : H ≤ G) : ∃! C : G.BridgeComponent, H ≤ C.val :=
  hH.connected.existsUnique_le_connectedComponent
    (le_deleteEdges_bridgeSet_of_forall_not_isBridge hH.not_isBridge hle)

/-- The maximal one-particle-irreducible subgraphs of a graph are its bridge components. -/
theorem maximal_isOneParticleIrreducible_iff_isConnectedComponentOf_deleteEdges_bridgeSet :
    Maximal (fun K => K ≤ G ∧ IsOneParticleIrreducible K) H ↔
      H.IsConnectedComponentOf (G.deleteEdges G.bridgeSet) := by
  constructor
  · intro h
    obtain ⟨C, hHC, _⟩ := h.prop.2.existsUnique_le_bridgeComponent h.prop.1
    have heq : H = C.val := h.eq_of_le
      ⟨C.property.le.trans deleteEdges_le, C.isOneParticleIrreducible⟩ hHC
    exact heq ▸ C.property
  · intro h
    let C : G.BridgeComponent := ⟨H, h⟩
    refine ⟨⟨h.le.trans deleteEdges_le, C.isOneParticleIrreducible⟩,
      fun K hK hHK => ?_⟩
    obtain ⟨D, hKD, _⟩ := hK.2.existsUnique_le_bridgeComponent hK.1
    obtain ⟨x, hx⟩ := h.nonempty
    have hCD : C = D := ConnectedComponent.eq_of_mem_of_mem hx
      ((hHK.trans hKD).vertexSet_mono hx)
    exact hKD.trans (le_of_eq (congrArg Subtype.val hCD.symm))

/-- A graph with exactly one vertex, in particular a bare vertex or a bouquet of self-loops,
is one-particle irreducible. -/
theorem isOneParticleIrreducible_of_vertexSet_eq_singleton {x : α} (hx : V(G) = {x}) :
    IsOneParticleIrreducible G := by
  rw [isOneParticleIrreducible_iff_nonempty_and_isEdgeConnected_two]
  exact ⟨by simp [hx], IsEdgeConnected.of_subsingleton (by simp [hx])⟩

/-- Two distinct vertices connected by parallel edges form a 1PI graph exactly when there
are at least two such edges. -/
@[simp] theorem isOneParticleIrreducible_banana_iff {u v : α} {F : Set β} (huv : u ≠ v) :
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
  have hover : ¬ TauCeti.NestedOrDisjoint H K :=
    not_nestedOrDisjoint_banana (by simp [insert_subset_iff]) (by simp [insert_subset_iff])
  refine ⟨H, K, (isOneParticleIrreducible_banana_iff huv).mpr ?_,
    (isOneParticleIrreducible_banana_iff huv).mpr ?_, ?_, ?_, ?_, ?_⟩
  · rw [encard_pair (by decide : (0 : Fin 3) ≠ 1)]
  · rw [encard_pair (by decide : (1 : Fin 3) ≠ 2)]
  · exact fun h => hover (.of_disjoint h)
  · exact fun h => hover (.of_le h)
  · exact fun h => hover (.of_ge h)
  · have hinf : H ⊓ K = Graph.banana false true ({1} : Set (Fin 3)) := by
      refine Graph.ext (by simp [H, K]) fun e x y => ?_
      simp only [H, K, inf_isLink, banana_isLink, mem_insert_iff, mem_singleton_iff]
      grind
    rw [hinf, isOneParticleIrreducible_banana_iff huv, encard_singleton]
    decide

end Graph

namespace EpsilonEridani.GraphIso

/-- One-particle irreducibility is invariant under multigraph isomorphism. -/
theorem isOneParticleIrreducible_iff {α β α' β' : Type*}
    {G : Graph α β} {H : Graph α' β'} (f : G.Iso H) :
    H.IsOneParticleIrreducible ↔ G.IsOneParticleIrreducible := by
  simp only [Graph.isOneParticleIrreducible_iff_nonempty_and_isEdgeConnected_two,
    f.isEdgeConnected_iff, ← Set.nonempty_coe_sort, f.vertexEquiv.nonempty_congr]

end EpsilonEridani.GraphIso

namespace Graph

open Set EpsilonEridani

variable {α β : Type*} {G H : Graph α β}

/-- Contracting a set of edges none of which is a bridge preserves and reflects one-particle
irreducibility. -/
theorem isOneParticleIrreducible_contract_iff {F : Set β} (hF : ∀ e ∈ F, ¬ G.IsBridge e) :
    (G.contract F).IsOneParticleIrreducible ↔ G.IsOneParticleIrreducible := by
  simp only [isOneParticleIrreducible_iff, connected_contract_iff, isBridge_contract_iff, not_and]
  exact and_congr_right fun _ => forall_congr' fun e =>
    ⟨fun h he => hF e (by_contra fun heF => h heF he) he, fun h _ => h⟩

/-- Let each member of a family `M` of bridgeless subgraphs of `G` be contained in `H` or disjoint
from `H`. The image of `H` in the contraction of `G` by `M` is 1PI exactly when `H` is. -/
theorem isOneParticleIrreducible_contractSubgraph_iff {M : Set (Graph α β)} (hM : M ⊆ Iic G)
    (hb : ∀ γ ∈ M, ∀ e, ¬ γ.IsBridge e) (hH : H ≤ G) (hMH : ∀ γ ∈ M, γ ≤ H ∨ Disjoint γ H) :
    (G.contractSubgraph (⋃ γ ∈ M, E(γ)) H).IsOneParticleIrreducible ↔
      H.IsOneParticleIrreducible := by
  rw [GraphIso.isOneParticleIrreducible_iff
    (contractSubgraphIso (isClosedSubgraph_restrict_biUnion_edgeSet hM hH hMH))]
  refine isOneParticleIrreducible_contract_iff fun e he hbr => ?_
  -- A bridge of `H` on an edge of a member `γ` would be a bridge of `γ`.
  obtain ⟨γ, hγ, heγ⟩ := mem_iUnion₂.mp he
  have hle := (hMH γ hγ).resolve_right
    ((Compatible.of_le_le (hM hγ) hH).not_disjoint_of_mem_edgeSet heγ hbr.mem_edgeSet)
  exact hb γ hγ e (hbr.anti_of_mem hle heγ)

end Graph
