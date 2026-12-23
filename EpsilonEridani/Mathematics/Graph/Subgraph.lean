/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Data.Set.Card
public import TauCeti.Order.NestedOrDisjoint
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Basic.Finite.Prod

/-!
# Finiteness of the subgraph lattice

A subgraph of `G` is determined by its vertex and edge sets, because its incidences are those of
`G`. Hence a graph with finitely many vertices and edges has finitely many subgraphs, and every
family of its subgraphs is finite. This is what makes sums over families of subgraphs, such as
the forests of a Feynman graph, finite sums. A proper subgraph of a finite graph has fewer
vertices and edges in total (`Graph.ncard_vertexSet_add_ncard_edgeSet_lt_of_lt`), which makes
recursion over proper subgraphs of finite graphs, such as the R-operation of renormalisation,
well founded.

Two banana graphs on the same two vertices are never disjoint, and one lies inside the other only
if its edge set does; so when neither edge set contains the other they overlap
(`Graph.not_nestedOrDisjoint_banana`), the basic example of overlapping subgraphs.
-/

public section

namespace Graph

open Set

variable {α β : Type*} {G : Graph α β}

/-- A graph with finitely many vertices and edges has finitely many subgraphs. -/
theorem finite_Iic [Finite V(G)] [Finite E(G)] : (Iic G).Finite := by
  refine Finite.of_finite_image (f := fun H : Graph α β => (V(H), E(H)))
    (((toFinite V(G)).finite_subsets.prod (toFinite E(G)).finite_subsets).subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩
    exact ⟨hH.vertexSet_mono, hH.edgeSet_mono⟩
  · intro H₁ hH₁ H₂ hH₂ h
    exact (Compatible.of_le_le hH₁ hH₂).ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- A proper subgraph of a finite graph has strictly fewer vertices and edges in total. -/
theorem ncard_vertexSet_add_ncard_edgeSet_lt_of_lt [Finite V(G)] [Finite E(G)] {H : Graph α β}
    (h : H < G) : V(H).ncard + E(H).ncard < V(G).ncard + E(G).ncard := by
  have hV := ncard_le_ncard h.le.vertexSet_mono
  have hE := ncard_le_ncard h.le.edgeSet_mono
  by_contra hlt
  exact h.ne ((Compatible.of_le_le h.le le_rfl).ext
    (eq_of_subset_of_ncard_le h.le.vertexSet_mono (by omega))
    (eq_of_subset_of_ncard_le h.le.edgeSet_mono (by omega)))

/-- Two sets of parallel lines between the same two vertices, neither contained in the other,
overlap: they share the two vertices, and each has a line the other lacks. -/
theorem not_nestedOrDisjoint_banana {u v : α} {S T : Set β} (hST : ¬ S ⊆ T) (hTS : ¬ T ⊆ S) :
    ¬ TauCeti.NestedOrDisjoint (banana u v S) (banana u v T) := by
  rw [TauCeti.nestedOrDisjoint_def]
  rintro (h | h | h)
  · exact hST (by simpa using h.edgeSet_mono)
  · exact hTS (by simpa using h.edgeSet_mono)
  · exact not_disjoint_of_mem_mem (x := u) (by simp) (by simp) h

end Graph
