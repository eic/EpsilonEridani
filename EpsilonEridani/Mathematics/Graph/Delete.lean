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

Restricting or deleting edges preserves finiteness of the vertex and edge sets, restricting to
a set of edges of the graph keeps exactly those edges, a subgraph lies in the restriction of the
graph to its edges, restricting to the complement of a set of edges deletes the set, and deleting
edges from a restriction is again a restriction, as is restricting a graph with edges deleted;
restricting to edges disjoint from the deleted ones undoes the deletion. Each edge has finitely many
ends, and inducing on a set of vertices that contains every end of every edge keeps every edge.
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

/-- Restricting to a set of edges of the graph keeps exactly that set of edges. -/
theorem edgeSet_restrict_of_subset (h : F ⊆ E(G)) : E(G.restrict F) = F := by
  rw [edgeSet_restrict, inter_eq_right.mpr h]

/-- A subgraph lies in the spanning subgraph of the graph on the edges of the subgraph. -/
theorem le_restrict_edgeSet {H : Graph α β} (h : H ≤ G) : H ≤ G.restrict E(H) := by
  simpa using restrict_mono_left h E(H)

/-- Each edge has finitely many ends. -/
theorem finite_setOf_inc (G : Graph α β) (e : β) : {x | G.Inc e x}.Finite := by
  by_cases he : e ∈ E(G)
  · obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
    exact (toFinite {a, b}).subset fun _ hz => hz.eq_or_eq_of_isLink hab
  · exact finite_empty.subset fun _ hz => he hz.edge_mem

/-- Inducing on a set of vertices containing every end of every edge keeps every edge. -/
theorem edgeSet_induce_of_forall_inc {X : Set α} (h : ∀ ⦃e x⦄, G.Inc e x → x ∈ X) :
    E(G.induce X) = E(G) := by
  rw [edgeSet_induce]
  refine Subset.antisymm (fun _ ⟨_, _, he, _⟩ => he.edge_mem) fun e he => ?_
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
  exact ⟨a, b, hab, h hab.inc_left, h hab.inc_right⟩

/-- Restricting to the complement of a set of edges deletes the set. -/
@[simp]
theorem restrict_compl (G : Graph α β) (F : Set β) : G.restrict Fᶜ = G.deleteEdges F := by
  rw [← restrict_edgeSet_sdiff_eq_deleteEdges, sdiff_eq, restrict_edgeSet_inter]

/-- Deleting edges from a restriction restricts to the remaining edges. -/
@[simp]
theorem restrict_deleteEdges (G : Graph α β) (F D : Set β) :
    (G.restrict F).deleteEdges D = G.restrict (F \ D) :=
  Graph.ext (by simp) fun e x y => by
    simp only [deleteEdges_isLink, restrict_isLink, mem_sdiff]
    tauto

/-- Restricting a graph with edges deleted restricts to the remaining edges. -/
@[simp]
theorem deleteEdges_restrict (G : Graph α β) (F D : Set β) :
    (G.deleteEdges D).restrict F = G.restrict (F \ D) :=
  Graph.ext (by simp) fun e x y => by
    simp only [restrict_isLink, deleteEdges_isLink, mem_sdiff]
    tauto

/-- Restricting to edges disjoint from the deleted ones undoes the deletion. -/
theorem deleteEdges_restrict_of_disjoint {D : Set β} (h : Disjoint F D) :
    (G.deleteEdges D).restrict F = G.restrict F := by
  rw [deleteEdges_restrict, sdiff_eq_left.mpr h]

end Graph
