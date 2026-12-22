/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Combinatorics.Graph.Union
public import Mathlib.Data.Set.Finite.Basic

/-!
# Unions of compatible multigraphs

Closed subgraphs of one piece remain closed in a compatible union when their vertices are
disjoint from the other piece. Compatible unions also preserve finiteness of edge sets.
These properties support component-count and cycle-rank formulas for disjoint unions and
one-vertex gluings.
-/

public section

namespace Graph.Compatible

open Set

variable {α β : Type*} {G H K : Graph α β}

/-- A closed subgraph of the left piece remains closed in a compatible union if its vertices
are disjoint from the right piece. -/
theorem isClosedSubgraph_union_left_of_disjoint (h : G.Compatible H) (hK : K ≤c G)
    (hd : Disjoint V(K) V(H)) : K ≤c h.union := by
  refine IsClosedSubgraph.mk' (hK.le.trans h.left_le_union) fun e x he hx => ?_
  rcases h.union_inc_iff.mp he with he | he
  · exact hK.closed he hx
  · exact (Set.disjoint_left.mp hd hx he.vertex_mem).elim

/-- A closed subgraph of the right piece remains closed in a compatible union if its vertices
are disjoint from the left piece. -/
theorem isClosedSubgraph_union_right_of_disjoint (h : G.Compatible H) (hK : K ≤c H)
    (hd : Disjoint V(K) V(G)) : K ≤c h.union := by
  rw [h.union_comm]
  exact h.symm.isClosedSubgraph_union_left_of_disjoint hK hd

/-- A compatible union of graphs with finite edge sets has a finite edge set. -/
instance [Finite E(G)] [Finite E(H)] (h : G.Compatible H) : Finite E(h.union) := by
  rw [h.edgeSet_union]
  infer_instance

end Graph.Compatible
