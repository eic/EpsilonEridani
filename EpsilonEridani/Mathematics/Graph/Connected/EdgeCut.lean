/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Combinatorics.Graph.Connected.EdgeCut

/-!
# Bridges in subgraphs

Adding isolated vertices preserves the bridge predicate.
-/

public section

namespace Graph

variable {α β : Type*} {G H : Graph α β} {e : β}

/-- In a subgraph with the same edge set as its supergraph, the bridges are the same. -/
theorem isBridge_iff_of_le_of_edgeSet_eq (hle : H ≤ G) (hE : E(H) = E(G)) :
    H.IsBridge e ↔ G.IsBridge e := by
  have hclosed : H ≤c G := IsClosedSubgraph.mk' hle fun _ _ he _ => hE.symm ▸ he.edge_mem
  exact ⟨fun hb => hb.of_isClosedSubgraph hclosed,
    fun hb => hb.anti_of_mem hle (hE.symm ▸ hb.mem_edgeSet)⟩

end Graph
