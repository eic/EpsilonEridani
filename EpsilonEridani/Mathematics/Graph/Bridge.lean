/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Forest
public import EpsilonEridani.Mathematics.Graph.Component

/-!
# Bridge components of a multigraph

Bridgeless subgraphs avoid all ambient bridges, and the bridge components partition the
non-bridge edges.
-/

public section

namespace EpsilonEridani

open Graph Set

variable {α β : Type*} {G H : Graph α β} {e : β}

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
    (Graph.mem_edgeSet_iff_existsUnique_connectedComponent
      (G := G.deleteEdges G.bridgeSet) (e := e))

end EpsilonEridani
