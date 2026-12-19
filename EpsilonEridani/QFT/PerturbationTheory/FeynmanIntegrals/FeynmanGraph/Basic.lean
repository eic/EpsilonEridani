/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.Degree
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Feynman graphs: finite multigraphs with external legs

A Feynman graph is a multigraph `G : Graph α β` with finitely many vertices and edges, together
with a finite type `L` of external legs and an attachment of each leg to a vertex. The edges of
`G` are the internal lines; an edge may be a self-loop, and several edges may join the same two
vertices.
The external legs are *not* edges: they carry the external momenta but no Schwinger parameter, so
they contribute no variable to the Symanzik polynomials and enter the second one only through the
momenta they carry. Were an external line modelled as an edge to a univalent vertex it would be a
bridge, and no graph with external lines would be one-particle irreducible.

This file defines `FeynmanGraph α β L`, the degree of a vertex (the number of ends of internal
lines at it, a self-loop counting twice, plus the number of legs attached to it) and the valence
profile, the multiset of the degrees of the vertices. The main result is the handshake identity
`FeynmanGraph.sum_degree_eq_two_mul_ncard_edgeSet_add_natCard`: the degrees add up to twice the
number of internal lines plus the number of external legs. The three basic multigraphs of
Mathlib, `Graph.noEdge`, `Graph.banana` and `Graph.bouquet`, give the tree-level contact graph, the
multi-line two-point graph and the tadpole graphs, and their degrees are computed.

Every definition here sees the multigraph only as a term of `Graph α β`, so a graph rebuilt with
`Graph.copy` gives the same Feynman graph by `Graph.copy_eq`.

## References

* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 1.
* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A **25** (2010)
  2585, §2.
-/

public section

open Set Graph

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

/-- A Feynman graph with vertices in `α`, internal lines in `β` and external legs in `L`: a
multigraph with finitely many vertices and edges, and a vertex for each of the finitely many
external legs. Self-loops and parallel edges are allowed. The legs are a separate type, not edges
of the multigraph. -/
@[ext]
structure FeynmanGraph (α β L : Type*) [Finite L] where
  /-- The underlying multigraph; its edges are the internal lines. -/
  graph : Graph α β
  /-- The graph has finitely many vertices. -/
  finite_vertexSet : V(graph).Finite
  /-- The graph has finitely many internal lines. -/
  finite_edgeSet : E(graph).Finite
  /-- The vertex to which each external leg is attached. -/
  legVertex : L → α
  /-- Each external leg is attached to a vertex of the graph. -/
  legVertex_mem : ∀ l, legVertex l ∈ V(graph)

namespace FeynmanGraph

variable {α β L : Type*} [Finite L] (G : FeynmanGraph α β L)

instance : Finite V(G.graph) := G.finite_vertexSet.to_subtype

instance : Finite E(G.graph) := G.finite_edgeSet.to_subtype

/-- The degree of `v` in a Feynman graph: the number of ends of internal lines at `v`, a self-loop
counting twice, plus the number of external legs attached to `v`. -/
noncomputable def degree (v : α) : ℕ :=
  G.graph.degree v + (G.legVertex ⁻¹' {v}).ncard

/-- The degree is the graph degree plus the number of legs attached at the vertex. -/
theorem degree_def (v : α) : G.degree v = G.graph.degree v + (G.legVertex ⁻¹' {v}).ncard := (rfl)

variable {G} in
/-- A point that is not a vertex has degree zero. -/
theorem degree_eq_zero_of_notMem {v : α} (hv : v ∉ V(G.graph)) : G.degree v = 0 := by
  have hlegs : G.legVertex ⁻¹' {v} = ∅ :=
    eq_empty_of_forall_notMem fun l hl ↦ hv (mem_singleton_iff.mp hl ▸ G.legVertex_mem l)
  rw [degree, Graph.degree_eq_zero_of_notMem hv, hlegs, ncard_empty]

/-- **The handshake identity.** Summed over any finite set containing the vertices, the degrees of
a Feynman graph add up to twice the number of internal lines plus the number of external legs. -/
theorem sum_degree_eq_two_mul_ncard_edgeSet_add_natCard {s : Finset α} (hs : V(G.graph) ⊆ s) :
    ∑ v ∈ s, G.degree v = 2 * E(G.graph).ncard + Nat.card L := by
  classical
  have : Fintype L := Fintype.ofFinite L
  simp_rw [degree_def, Finset.sum_add_distrib]
  rw [Graph.sum_degree_eq_two_mul_ncard_edgeSet hs, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := G.legVertex) (t := s)
      fun l _ ↦ hs (G.legVertex_mem l)]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← ncard_coe_finset]
  congr 1
  ext l
  simp [eq_comm]

/-- The valence profile of a Feynman graph: the multiset of the degrees of its vertices. -/
noncomputable def valenceProfile : Multiset ℕ :=
  G.finite_vertexSet.toFinset.val.map G.degree

/-- A number occurs in the valence profile exactly when it is the degree of a vertex. -/
@[simp]
theorem mem_valenceProfile {n : ℕ} : n ∈ G.valenceProfile ↔ ∃ v ∈ V(G.graph), G.degree v = n := by
  simp [valenceProfile]

/-- The valence profile has one entry for each vertex. -/
@[simp]
theorem card_valenceProfile : G.valenceProfile.card = V(G.graph).ncard := by
  rw [valenceProfile, Multiset.card_map, ← Finset.card_def,
    ncard_eq_toFinset_card _ G.finite_vertexSet]

/-- The multiplicity of `n` in the valence profile is the number of vertices of degree `n`. -/
theorem count_valenceProfile (n : ℕ) :
    G.valenceProfile.count n = {v ∈ V(G.graph) | G.degree v = n}.ncard := by
  classical
  rw [valenceProfile, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
    ← ncard_coe_finset]
  congr 1
  ext v
  simp [eq_comm]

/-- The handshake identity for the valence profile: its entries add up to twice the number of
internal lines plus the number of external legs. -/
theorem sum_valenceProfile_eq_two_mul_ncard_edgeSet_add_natCard :
    G.valenceProfile.sum = 2 * E(G.graph).ncard + Nat.card L := by
  rw [valenceProfile, ← Finset.sum_eq_multiset_sum,
    G.sum_degree_eq_two_mul_ncard_edgeSet_add_natCard G.finite_vertexSet.coe_toFinset.symm.subset]

/-! ## The basic examples -/

/-- The Feynman graph with no internal lines on a finite set `X` of vertices, with legs attached
by `f`. For a single vertex this is the tree-level contact graph of an interaction. -/
def noEdge (X : Set α) (hX : X.Finite) (f : L → α) (hf : ∀ l, f l ∈ X) :
    FeynmanGraph α β L where
  graph := Graph.noEdge X β
  finite_vertexSet := hX
  finite_edgeSet := by simp
  legVertex := f
  legVertex_mem := hf

/-- The underlying multigraph of `FeynmanGraph.noEdge` is `Graph.noEdge`. -/
@[simp]
theorem noEdge_graph (X : Set α) (hX : X.Finite) (f : L → α) (hf : ∀ l, f l ∈ X) :
    (noEdge (β := β) X hX f hf).graph = Graph.noEdge X β := (rfl)

/-- The legs of `FeynmanGraph.noEdge` are attached by the given map. -/
@[simp]
theorem noEdge_legVertex (X : Set α) (hX : X.Finite) (f : L → α) (hf : ∀ l, f l ∈ X) :
    (noEdge (β := β) X hX f hf).legVertex = f := (rfl)

/-- In a Feynman graph with no internal lines, the degree of a vertex is the number of legs
attached to it. -/
@[simp]
theorem degree_noEdge (X : Set α) (hX : X.Finite) (f : L → α) (hf : ∀ l, f l ∈ X)
    (v : α) : (noEdge (β := β) X hX f hf).degree v = (f ⁻¹' {v}).ncard := by
  simp [degree]

/-- The two-point graph with internal lines `E` joining `u` to `v`, and one external leg at each
end: leg `0` at `u` and leg `1` at `v`. For two distinct vertices and `E` with `n ≥ 1` elements
this is the `(n - 1)`-loop two-point graph: one line is the propagator, two lines the one-loop
bubble and three lines the two-loop sunrise. -/
def banana (u v : α) (E : Set β) (hE : E.Finite) : FeynmanGraph α β (Fin 2) where
  graph := Graph.banana u v E
  finite_vertexSet := by simp
  finite_edgeSet := by simpa using hE
  legVertex := ![u, v]
  legVertex_mem i := by fin_cases i <;> simp

/-- The underlying multigraph of `FeynmanGraph.banana` is `Graph.banana`. -/
@[simp]
theorem banana_graph (u v : α) (E : Set β) (hE : E.Finite) :
    (banana u v E hE).graph = Graph.banana u v E := (rfl)

/-- The two legs of `FeynmanGraph.banana` are attached at `u` and at `v`. -/
@[simp]
theorem banana_legVertex (u v : α) (E : Set β) (hE : E.Finite) :
    (banana u v E hE).legVertex = ![u, v] := (rfl)

/-- In the two-point banana graph with distinct ends, the left end carries every internal line and
one external leg. -/
@[simp]
theorem degree_banana_left {u v : α} (E : Set β) (hE : E.Finite) (huv : u ≠ v) :
    (banana u v E hE).degree u = E.ncard + 1 := by
  have hlegs : (![u, v] : Fin 2 → α) ⁻¹' {u} = {0} := by
    ext i
    fin_cases i <;> simp [huv.symm]
  simp [degree, huv, hlegs]

/-- In the two-point banana graph with distinct ends, the right end carries every internal line
and one external leg. -/
@[simp]
theorem degree_banana_right {u v : α} (E : Set β) (hE : E.Finite) (huv : u ≠ v) :
    (banana u v E hE).degree v = E.ncard + 1 := by
  have hlegs : (![u, v] : Fin 2 → α) ⁻¹' {v} = {1} := by
    ext i
    fin_cases i <;> simp [huv]
  simp [degree, huv, hlegs]

/-- The graph with a single vertex `v`, the internal lines `E` as self-loops at `v`, and every
external leg of `L` attached at `v`. With two lines and no legs it is the two-loop figure-eight
vacuum graph, and with one line and two legs it is the one-loop tadpole correction to the
propagator in a quartic theory. -/
def bouquet (v : α) (E : Set β) (hE : E.Finite) (L : Type*) [Finite L] : FeynmanGraph α β L where
  graph := Graph.bouquet v E
  finite_vertexSet := by simp
  finite_edgeSet := by simpa using hE
  legVertex _ := v
  legVertex_mem _ := by simp

/-- The underlying multigraph of `FeynmanGraph.bouquet` is `Graph.bouquet`. -/
@[simp]
theorem bouquet_graph (v : α) (E : Set β) (hE : E.Finite) (L : Type*) [Finite L] :
    (bouquet v E hE L).graph = Graph.bouquet v E := (rfl)

/-- Every leg of `FeynmanGraph.bouquet` is attached at its vertex. -/
@[simp]
theorem bouquet_legVertex (v : α) (E : Set β) (hE : E.Finite) (L : Type*) [Finite L] :
    (bouquet v E hE L).legVertex = fun _ ↦ v := (rfl)

/-- At the vertex of a bouquet every internal line contributes two ends and every external leg
one. -/
@[simp]
theorem degree_bouquet (v : α) (E : Set β) (hE : E.Finite) :
    (bouquet v E hE L).degree v = 2 * E.ncard + Nat.card L := by
  simp [degree, preimage_const_of_mem (mem_singleton v)]

end FeynmanGraph

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
