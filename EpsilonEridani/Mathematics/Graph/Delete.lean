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

Restricting or deleting edges preserves finiteness of the vertex and edge sets, and deleting
edges from a restriction is again a restriction.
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

/-- Deleting edges from a restriction restricts to the remaining edges. -/
@[simp]
theorem deleteEdges_restrict (G : Graph α β) (F D : Set β) :
    (G.restrict F).deleteEdges D = G.restrict (F \ D) :=
  Graph.ext (by simp) fun e x y => by
    simp only [deleteEdges_isLink, restrict_isLink, mem_sdiff]
    tauto

end Graph
