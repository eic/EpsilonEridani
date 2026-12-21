/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finiteness of graphs under edge restriction and deletion

Restricting or deleting edges preserves finiteness of the vertex and edge sets.
-/

public section

open Set

namespace Graph

variable {α β : Type*} {G : Graph α β} {F : Set β}

instance [Finite V(G)] : Finite V(G.restrict F) := by
  rw [vertexSet_restrict]
  infer_instance

instance [Finite E(G)] : Finite E(G.restrict F) :=
  ((Set.toFinite E(G)).subset restrict_le.edgeSet_mono).to_subtype

instance [Finite V(G)] : Finite V(G.deleteEdges F) := by
  rw [vertexSet_deleteEdges]
  infer_instance

instance [Finite E(G)] : Finite E(G.deleteEdges F) :=
  ((Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono).to_subtype

end Graph
