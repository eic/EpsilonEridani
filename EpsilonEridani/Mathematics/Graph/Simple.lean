/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Combinatorics.Graph.Simple
import TauCeti.Combinatorics.Graph.EdgeEnds
import Mathlib.Data.Set.Finite.Range

/-!
# Finiteness of the underlying simple graph's edge set

Forgetting loops and parallel edge identities preserves finiteness of the edge set.
-/

public section

namespace EpsilonEridani.Graph

open scoped _root_.Graph

variable {α β : Type*} {K : Graph α β}

/-- If a multigraph has finitely many edges, so does its underlying simple graph. -/
theorem finite_toSimpleGraph_edgeSet [Finite E(K)] :
    K.toSimpleGraph.edgeSet.Finite :=
  (Set.finite_range K.edgeEnds).subset <| by
    intro s hs
    induction s using Sym2.ind with
    | mk x y =>
      rw [SimpleGraph.mem_edgeSet, K.toSimpleGraph_adj] at hs
      obtain ⟨e, he⟩ := hs.2
      exact ⟨⟨e, he.edge_mem⟩, (K.edgeEnds_eq_iff_isLink _ x y).mpr he⟩

end EpsilonEridani.Graph
