/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Combinatorics.Graph.Incidence.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The degree of a vertex of a multigraph

For a multigraph `G : Graph α β`, `G.degree x` is the number of ends of edges at `x`: every edge
incident to `x` contributes one, and a self-loop at `x` contributes a second time. Parallel edges
are counted separately. Tau Ceti's `Graph.incidenceCount` counts a self-loop once; the degree here
adds the self-loops at `x` again, so that the two ends of every edge are counted.

The main result is the handshake identity `Graph.sum_degree_eq_two_mul_ncard_edgeSet`: for a
multigraph with finitely many edges, the degrees summed over any finite set containing the vertex
set give twice the number of edges. This is the identity that a Feynman graph inherits, with the
external legs added, and it is the reason the self-loop must be counted twice.

Like `Graph.incidenceCount`, the degree is defined with `Set.ncard`, which is zero on an infinite
set, so the degree is only meaningful at a vertex with finitely many incident edges; the handshake
identity assumes finitely many edges.

The loop convention differs from that of Tau Ceti's `Graph.IsRegularOfDegree`, which counts a
self-loop once: regularity is phrased with `Graph.incidenceCount` (see
`Graph.IsRegularOfDegree.incidenceCount_eq`), not with `Graph.degree`, and the two agree only on
loopless multigraphs (`Graph.degree_eq_incidenceCount`).

## References

* B. Bollobás, *Modern Graph Theory*, Springer (1998), §I.1.
-/

public section

open Set

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- The degree of `x` in the multigraph `G`: the number of edges incident to `x`, with each
self-loop at `x` counted twice and parallel edges counted separately. Both terms are `Set.ncard`s,
which vanish on infinite sets, so the value is only meaningful when finitely many edges are
incident to `x`. Unlike `Graph.IsRegularOfDegree`, which counts a self-loop once, this counts it
twice. -/
noncomputable def degree (x : α) : ℕ :=
  G.incidenceCount x + (G.loopSet x).ncard

/-- The degree is the incidence count plus the number of self-loops at the vertex. -/
theorem degree_def (x : α) : G.degree x = G.incidenceCount x + (G.loopSet x).ncard := (rfl)

/-- With finitely many incident edges, the degree counts every non-self-loop edge at `x` once and
every self-loop at `x` twice. -/
theorem degree_eq_nonloopIncidenceCount_add_two_mul_ncard_loopSet {x : α}
    (hfin : (G.incidenceSet x).Finite) :
    G.degree x = G.nonloopIncidenceCount x + 2 * (G.loopSet x).ncard := by
  rw [degree, ← G.nonloopIncidenceCount_add_ncard_loopSet x hfin]
  omega

/-- On a loopless multigraph the degree is the incidence count. -/
@[simp]
theorem degree_eq_incidenceCount [G.Loopless] (x : α) : G.degree x = G.incidenceCount x := by
  simp [degree]

variable {G}

/-- A point that is not a vertex has degree zero. -/
theorem degree_eq_zero_of_notMem {x : α} (hx : x ∉ V(G)) : G.degree x = 0 := by
  have hinc : G.incidenceSet x = ∅ :=
    eq_empty_of_forall_notMem fun _ he ↦ hx (Inc.vertex_mem he)
  have hloop : G.loopSet x = ∅ := subset_empty_iff.mp (hinc ▸ G.loopSet_subset_incidenceSet x)
  rw [degree, incidenceCount_def, hinc, hloop]
  simp

/-- The contribution of one edge to the degrees: summed over a finite set containing the vertex
set, the number of incidences plus the number of self-loop incidences is two. -/
private theorem sum_inc_add_isLoopAt_eq_two [∀ e x, Decidable (G.Inc e x)]
    [∀ e x, Decidable (G.IsLoopAt e x)] {s : Finset α} (hs : V(G) ⊆ s) {e : β}
    (he : e ∈ E(G)) :
    ∑ z ∈ s, ((if G.Inc e z then 1 else 0) + (if G.IsLoopAt e z then 1 else 0)) = 2 := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_isLink_of_mem_edgeSet he
  have hinc : ∀ z, G.Inc e z ↔ z = x ∨ z = y := fun z ↦
    ⟨fun h ↦ h.eq_or_eq_of_isLink hxy, by rintro (rfl | rfl); exacts [hxy.inc_left, hxy.inc_right]⟩
  have hloop : ∀ z, G.IsLoopAt e z ↔ z = x ∧ x = y := fun z ↦ by
    rw [← isLink_self_iff, hxy.isLink_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
  -- Each summand is the indicator of `z = x` plus that of `z = y`; a self-loop (`x = y`) gives
  -- `1 + 1` at its vertex, an ordinary edge `1` at each end.
  have hterm : ∀ z, (if G.Inc e z then 1 else 0) + (if G.IsLoopAt e z then 1 else 0) =
      (if z = x then 1 else 0) + (if z = y then 1 else 0) := fun z ↦ by
    by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all
  have hx : x ∈ s := hs hxy.left_mem
  have hy : y ∈ s := hs hxy.right_mem
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp [hx, hy]

/-- **The handshake identity.** For a multigraph with finitely many edges, the degrees summed over
any finite set of points containing the vertex set add up to twice the number of edges. -/
theorem sum_degree_eq_two_mul_ncard_edgeSet [Finite E(G)] {s : Finset α} (hs : V(G) ⊆ s) :
    ∑ x ∈ s, G.degree x = 2 * E(G).ncard := by
  classical
  set E := E(G).toFinite.toFinset with hE
  have hcount : ∀ t : Set β, t ⊆ E(G) → t.ncard = (E.filter (· ∈ t)).card := fun t ht ↦ by
    rw [← ncard_coe_finset]
    congr 1
    ext e
    simpa [hE] using fun h ↦ ht h
  have hdeg : ∀ x, G.degree x =
      ∑ e ∈ E, ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0)) := fun x ↦ by
    simp only [degree, incidenceCount_def, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    rw [hcount _ (G.incidenceSet_subset_edgeSet x),
      hcount _ ((G.loopSet_subset_incidenceSet x).trans (G.incidenceSet_subset_edgeSet x))]
    simp only [mem_incidenceSet, mem_loopSet]
  simp_rw [hdeg]
  rw [Finset.sum_comm, ncard_eq_toFinset_card _ E(G).toFinite, ← hE, Finset.card_eq_sum_ones,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he ↦
    (sum_inc_add_isLoopAt_eq_two hs (by simpa [hE] using he)).trans (mul_one 2).symm

/-! ## The degrees of the basic examples -/

/-- A multigraph with no edges has degree zero everywhere. -/
@[simp]
theorem degree_noEdge (X : Set α) (x : α) : (Graph.noEdge X β).degree x = 0 := by
  simp [degree]

/-- In a banana graph with distinct ends, each edge contributes one to the degree of the left end,
which is therefore the number of edges (zero if there are infinitely many). -/
@[simp]
theorem degree_banana_left {x y : α} (E : Set β) (hxy : x ≠ y) :
    (Graph.banana x y E).degree x = E.ncard := by
  simp [degree, hxy]

/-- In a banana graph with distinct ends, the degree of the right end is the number of edges. -/
@[simp]
theorem degree_banana_right {x y : α} (E : Set β) (hxy : x ≠ y) :
    (Graph.banana x y E).degree y = E.ncard := by
  rw [banana_comm, degree_banana_left E hxy.symm]

/-- Every edge of a bouquet is a self-loop at its unique vertex, so the degree there is twice the
number of edges (zero if there are infinitely many). -/
@[simp]
theorem degree_bouquet (x : α) (E : Set β) : (Graph.bouquet x E).degree x = 2 * E.ncard := by
  rw [degree, incidenceCount_def, incidenceSet_bouquet, loopSet_bouquet]
  omega

end Graph
