/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.IncidenceMatrix
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Momentum routings of a Feynman graph

Let `G` be a multigraph with an orientation and finitely many edges, the internal lines of a
Feynman graph. External legs are the elements of a finite type `L`; the leg `l` is attached to the
vertex `a l` and carries the momentum `p l`, an element of a module `M`. A *momentum routing*
assigns to each edge `e` a momentum `k e`, flowing from the tail to the head of `e`, so that
momentum is conserved at every vertex: the momenta on the edges leaving the vertex, minus those on
the edges entering it, plus the external momenta attached to it, sum to zero. In this convention
the external momenta flow out of the graph.

The routings form an affine subspace `momentumRoutings R o a p` of `E(G) → M`. The momentum-space
Feynman integral is an integral over this space. It is nonempty exactly when the external momenta
attached to each connected component sum to zero. When a routing exists, the direction of the space
consists of the routings without external momenta, the `M`-valued cycles.

## Main definitions

* `momentumRoutings`: the affine subspace of momentum routings.

## Main results

* `sum_edgeDifferential_smul_add_sum_smul_eq_zero`: conservation at each vertex, summed against a
  function of the vertices. For the indicator function of a set of vertices this is conservation of
  momentum across the corresponding cut.
* `nonempty_momentumRoutings_iff`: a routing exists if and only if the external momenta attached
  to each connected component sum to zero.
* `direction_momentumRoutings_eq_ker` and `mem_direction_momentumRoutings_iff`: the direction of the
  space of routings, when a routing exists.
* `mem_momentumRoutings_reverseOn_iff`: reversing an edge negates its momentum.
* `comp_mem_momentumRoutings`: a linear map applied to all momenta sends routings to routings.

## References

* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 1.
* C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill (1980), §6-2.
-/

public section

open Finset Graph

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L R M : Type*} {G : Graph α β} [DecidableEq V(G)] [Fintype E(G)] [Fintype L]
  [Ring R] [AddCommGroup M] [Module R M]

variable (R) in
/-- The momentum routings of a graph with orientation `o` and external legs `l : L` attached to the
vertices `a l` and carrying the momenta `p l` out of the graph: the assignments of momenta to the
edges that conserve momentum at every vertex. -/
def momentumRoutings (o : G.Orientation) (a : L → V(G)) (p : L → M) :
    AffineSubspace R (E(G) → M) :=
  (AffineSubspace.mk' (-fun v => ∑ l with a l = v, p l) ⊥).comap
    (boundaryLinear R o.tail o.head).toAffineMap

variable {o : G.Orientation} {a : L → V(G)} {p : L → M} {k : E(G) → M}

/-- The momentum routings are the edge momenta whose boundary is minus the external momenta. -/
theorem mem_momentumRoutings_iff_boundaryLinear_eq :
    k ∈ momentumRoutings R o a p ↔
      boundaryLinear R o.tail o.head k = -fun v => ∑ l with a l = v, p l := by
  simp [momentumRoutings, AffineSubspace.mem_mk', add_eq_zero_iff_eq_neg]

/-- The boundary of a momentum routing is the source with the elements `-p l` at the vertices
`a l`. -/
theorem boundaryLinear_eq_of_mem_momentumRoutings (hk : k ∈ momentumRoutings R o a p) :
    boundaryLinear R o.tail o.head k = fun v => ∑ l with a l = v, -p l := by
  rw [mem_momentumRoutings_iff_boundaryLinear_eq.mp hk]
  ext v
  simp

/-- An assignment of edge momenta is a routing exactly when, at every vertex, the outgoing minus
the incoming edge momenta plus the external momenta vanish. -/
@[simp]
theorem mem_momentumRoutings_iff :
    k ∈ momentumRoutings R o a p ↔ ∀ v, (∑ e with o.tail e = v, k e) -
      (∑ e with o.head e = v, k e) + ∑ l with a l = v, p l = 0 := by
  simp [mem_momentumRoutings_iff_boundaryLinear_eq, funext_iff, add_eq_zero_iff_eq_neg]

/-- The momentum routings are the same over every ring of scalars. -/
theorem mem_momentumRoutings_iff_int :
    k ∈ momentumRoutings R o a p ↔ k ∈ momentumRoutings ℤ o a p := by
  simp only [mem_momentumRoutings_iff]

/-- For scalar momenta, the routings without external momenta are the cycles of the graph. -/
theorem mem_momentumRoutings_zero_iff_mem_cycleSpace {S : Type*} [CommRing S] {k : E(G) → S} :
    k ∈ momentumRoutings S o a (0 : L → S) ↔ k ∈ cycleSpace S o := by
  rw [mem_cycleSpace_iff_forall_vertex]
  simp only [mem_momentumRoutings_iff, Pi.zero_apply, sum_const_zero, add_zero, sub_eq_zero]

/-- Reversing the orientation of a set of edges corresponds to negating the momenta on them. -/
theorem mem_momentumRoutings_reverseOn_iff (q : E(G) → Prop) [DecidablePred q] :
    k ∈ momentumRoutings R (o.reverseOn q) a p ↔
      TauCeti.piSignChange R q k ∈ momentumRoutings R o a p := by
  rw [mem_momentumRoutings_iff_boundaryLinear_eq, mem_momentumRoutings_iff_boundaryLinear_eq,
    ← boundaryLinear_reverseOn_piSignChange R o q, TauCeti.piSignChange_piSignChange]

/-- A linear map applied to all edge momenta sends the routings with external momenta `p` to
routings with the external momenta transformed by the same map. -/
theorem comp_mem_momentumRoutings {M' : Type*} [AddCommGroup M'] [Module R M']
    (hk : k ∈ momentumRoutings R o a p) (f : M →ₗ[R] M') :
    f ∘ k ∈ momentumRoutings R o a (f ∘ p) := by
  rw [mem_momentumRoutings_iff] at hk ⊢
  intro v
  simpa using congrArg f (hk v)

/-- **Conservation of momentum against a function of the vertices.** For every function `f` on the
vertices, the edge momenta weighted by the differences `f (tail e) - f (head e)` and the external
momenta weighted by the values of `f` sum to zero. When `f` is the indicator function of a set of
vertices, only the edges with exactly one end in the set contribute, and the identity is
conservation of momentum across that cut. -/
theorem sum_edgeDifferential_smul_add_sum_smul_eq_zero (hk : k ∈ momentumRoutings R o a p)
    (f : V(G) → R) :
    ∑ e, edgeDifferential o.tail o.head f e • k e + ∑ l, f (a l) • p l = 0 := by
  rw [sum_edgeDifferential_smul_eq_sum_smul_of_boundaryLinear_eq R
    (boundaryLinear_eq_of_mem_momentumRoutings hk) f]
  simp

open Classical in
/-- A momentum routing exists if and only if the external momenta attached to each connected
component of the graph sum to zero. -/
theorem nonempty_momentumRoutings_iff :
    (momentumRoutings R o a p : Set (E(G) → M)).Nonempty ↔
      ∀ v : V(G), ∑ l with G.Reachable v (a l), p l = 0 := by
  have h : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty ↔
      -(fun v => ∑ l with a l = v, p l) ∈ LinearMap.range (boundaryLinear R o.tail o.head) :=
    exists_congr fun _ => mem_momentumRoutings_iff_boundaryLinear_eq
  rw [h, neg_mem_iff, mem_range_boundaryLinear_iff, SimpleGraph.ConnectedComponent.forall]
  simp only [← toSimpleGraph_connectedComponentMk_eq_iff, eq_comm]

/-- For a connected graph, a momentum routing exists if and only if the external momenta sum to
zero. -/
theorem nonempty_momentumRoutings_iff_of_connected (hG : G.Connected) :
    (momentumRoutings R o a p : Set (E(G) → M)).Nonempty ↔ ∑ l, p l = 0 := by
  classical
  rw [nonempty_momentumRoutings_iff]
  have h (v : V(G)) : ∑ l with G.Reachable v (a l), p l = ∑ l, p l := by
    rw [filter_true_of_mem fun l _ => hG.reachable v.property (a l).property]
  obtain ⟨v, hv⟩ := hG.nonempty
  exact ⟨fun hp => (h ⟨v, hv⟩).symm.trans (hp _), fun hp w => (h w).trans hp⟩

/-- When a routing exists, the direction of the space of routings is the kernel of the boundary map,
the space of `M`-valued cycles. -/
theorem direction_momentumRoutings_eq_ker
    (h : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty) :
    (momentumRoutings R o a p).direction = LinearMap.ker (boundaryLinear R o.tail o.head) := by
  rw [momentumRoutings, AffineSubspace.direction_comap
    ((AffineSubspace.nonempty_iff_ne_bot _).mp h), AffineSubspace.direction_mk',
    LinearMap.toAffineMap_linear, Submodule.comap_bot]

/-- When a routing exists, the direction of the space of routings consists of the routings with
vanishing external momenta. -/
theorem mem_direction_momentumRoutings_iff
    (h : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty) :
    k ∈ (momentumRoutings R o a p).direction ↔ k ∈ momentumRoutings R o a (0 : L → M) := by
  rw [direction_momentumRoutings_eq_ker h, LinearMap.mem_ker,
    mem_momentumRoutings_iff_boundaryLinear_eq]
  simp [funext_iff]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
