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
attached to each connected component sum to zero, and its direction consists of the routings
without external momenta, the `M`-valued cycles.

## Main definitions

* `momentumRoutings`: the affine subspace of momentum routings.

## Main results

* `sum_edgeDifferential_smul_add_sum_smul_eq_zero`: conservation at each vertex, summed against a
  function of the vertices. For the indicator function of a set of vertices this is conservation of
  momentum across the corresponding cut.
* `nonempty_momentumRoutings_iff`: a routing exists if and only if the external momenta attached
  to each connected component sum to zero.
* `mem_direction_momentumRoutings_iff`: the direction of the space of routings.
* `mem_momentumRoutings_reverseOn_iff`: reversing an edge negates its momentum.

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
    AffineSubspace R (E(G) → M) where
  carrier := {k | ∀ v, (∑ e with o.tail e = v, k e) - (∑ e with o.head e = v, k e) +
    ∑ l with a l = v, p l = 0}
  smul_vsub_vadd_mem' c k₁ k₂ k₃ h₁ h₂ h₃ v := by
    have h : ∀ k : E(G) → M, (∑ e with o.tail e = v, k e) - (∑ e with o.head e = v, k e) +
        ∑ l with a l = v, p l = 0 → (∑ e with o.tail e = v, k e) - (∑ e with o.head e = v, k e) =
          -∑ l with a l = v, p l := fun k hk => eq_neg_of_add_eq_zero_left hk
    simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      sum_add_distrib, ← smul_sum, sum_sub_distrib]
    have h₁₂ := (h k₁ (h₁ v)).trans (h k₂ (h₂ v)).symm
    rw [add_sub_add_comm, ← smul_sub, sub_sub_sub_comm, h₁₂, sub_self, smul_zero, zero_add, h₃ v]

variable {o : G.Orientation} {a : L → V(G)} {p : L → M} {k : E(G) → M}

/-- An assignment of edge momenta is a routing exactly when, at every vertex, the outgoing minus
the incoming edge momenta plus the external momenta vanish. -/
@[simp]
theorem mem_momentumRoutings_iff :
    k ∈ momentumRoutings R o a p ↔ ∀ v, (∑ e with o.tail e = v, k e) -
      (∑ e with o.head e = v, k e) + ∑ l with a l = v, p l = 0 :=
  Iff.rfl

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
  simp only [mem_momentumRoutings_iff]
  refine forall_congr' fun v => ?_
  simp only [sum_filter, ← sum_sub_distrib]
  have h : ∀ e, ((if (o.reverseOn q).tail e = v then k e else 0) -
      if (o.reverseOn q).head e = v then k e else 0) =
      (if o.tail e = v then TauCeti.piSignChange R q k e else 0) -
        if o.head e = v then TauCeti.piSignChange R q k e else 0 := fun e => by
    by_cases hq : q e
    · simp only [Orientation.reverseOn_tail, Orientation.reverseOn_head, hq, ite_true,
        TauCeti.piSignChange_apply]
      split_ifs <;> simp
    · simp [hq]
  simp only [h]

omit [Fintype E(G)] in
/-- Summing over the fibres of a map weighted by a function on its values. -/
private theorem sum_smul_sum_fiber {ι : Type*} [Fintype ι] {s : Finset V(G)} (f : V(G) → R)
    {g : ι → V(G)} (hg : ∀ i, g i ∈ s) (x : ι → M) :
    ∑ v ∈ s, f v • ∑ i with g i = v, x i = ∑ i, f (g i) • x i := by
  rw [← sum_fiberwise_of_maps_to (fun i _ => hg i)]
  refine sum_congr rfl fun v _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- **Conservation of momentum against a function of the vertices.** For every function `f` on the
vertices, the edge momenta weighted by the differences `f (tail e) - f (head e)` and the external
momenta weighted by the values of `f` sum to zero. When `f` is the indicator function of a set of
vertices, only the edges with exactly one end in the set contribute, and the identity is
conservation of momentum across that cut. -/
theorem sum_edgeDifferential_smul_add_sum_smul_eq_zero (hk : k ∈ momentumRoutings R o a p)
    (f : V(G) → R) :
    ∑ e, edgeDifferential o.tail o.head f e • k e + ∑ l, f (a l) • p l = 0 := by
  let s := univ.image o.tail ∪ univ.image o.head ∪ univ.image a
  have h : ∑ v ∈ s, f v • ((∑ e with o.tail e = v, k e) - (∑ e with o.head e = v, k e) +
      ∑ l with a l = v, p l) = 0 :=
    sum_eq_zero fun v _ => by rw [mem_momentumRoutings_iff.mp hk v, smul_zero]
  simp only [smul_add, smul_sub, sum_add_distrib, sum_sub_distrib] at h
  rw [sum_smul_sum_fiber f (by simp [s]), sum_smul_sum_fiber f (by simp [s]),
    sum_smul_sum_fiber f (by simp [s])] at h
  simpa only [edgeDifferential_apply, sub_smul, sum_sub_distrib] using h

open Classical in
/-- A momentum routing exists if and only if the external momenta attached to each connected
component of the graph sum to zero. -/
theorem nonempty_momentumRoutings_iff :
    (momentumRoutings R o a p : Set (E(G) → M)).Nonempty ↔
      ∀ v : V(G), ∑ l with G.Reachable v (a l), p l = 0 := by
  constructor
  · rintro ⟨k, hk⟩ v
    let f : V(G) → ℤ := fun w => if G.Reachable v w then 1 else 0
    have hf : edgeDifferential o.tail o.head f = 0 :=
      (edgeDifferential_eq_zero_iff o f).mpr fun x y hxy => by
        have : G.Reachable v x ↔ G.Reachable v y :=
          ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
        simp only [f, this]
    have h := sum_edgeDifferential_smul_add_sum_smul_eq_zero
      (mem_momentumRoutings_iff_int.mp hk) f
    rw [hf] at h
    simpa [f, ite_smul, sum_filter] using h
  · intro hp
    -- Carry each external momentum between the vertex of its leg and the representative of its
    -- component; these representatives then receive the total momentum of their component, zero.
    obtain ⟨r, c, hc⟩ := exists_component_chains ℤ o
    let C : L → G.toSimpleGraph.ConnectedComponent := fun l =>
      G.toSimpleGraph.connectedComponentMk (a l)
    refine ⟨fun e => -∑ l, c (a l) e • p l, fun v => ?_⟩
    have hroot : ∑ l with r (C l) = v, p l = 0 := by
      rw [← sum_fiberwise_of_maps_to (g := C) (t := univ.image C) (by simp)]
      refine sum_eq_zero fun D hD => ?_
      obtain ⟨l₀, -, rfl⟩ := mem_image.mp hD
      by_cases h : r (C l₀) = v
      · rw [← hp (a l₀), filter_filter]
        refine sum_congr (filter_congr fun l _ => ?_) fun _ _ => rfl
        rw [← toSimpleGraph_connectedComponentMk_eq_iff]
        exact ⟨fun hl => hl.2.symm, fun hl => ⟨(congrArg r hl).symm.trans h, hl.symm⟩⟩
      · refine sum_eq_zero fun l hl => (h ?_).elim
        rw [mem_filter, mem_filter] at hl
        rw [← hl.2, hl.1.2]
    have hswap (g : E(G) → V(G)) : ∑ e with g e = v, -∑ l, c (a l) e • p l =
        -∑ l, (∑ e with g e = v, c (a l) e) • p l := by
      simp only [sum_neg_distrib, sum_smul]
      rw [sum_comm]
    have hl (l : L) : (∑ e with o.tail e = v, c (a l) e) - ∑ e with o.head e = v, c (a l) e =
        (if a l = v then 1 else 0) - if r (C l) = v then 1 else 0 := by
      rw [← transpose_signedIncMatrix_mulVec_apply, ← Matrix.mulVecLin_apply, hc]
      simp [C, Pi.single_apply, eq_comm]
    rw [hswap, hswap, neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
    simp only [← sub_smul, hl]
    simp only [sub_smul, ite_smul, one_smul, zero_smul, sum_sub_distrib, ← sum_filter, hroot,
      sub_zero, neg_add_cancel]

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

/-- When a routing exists, the direction of the space of routings consists of the routings with
vanishing external momenta. -/
theorem mem_direction_momentumRoutings_iff
    (h : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty) :
    k ∈ (momentumRoutings R o a p).direction ↔ k ∈ momentumRoutings R o a (0 : L → M) := by
  obtain ⟨k₀, hk₀⟩ := h
  rw [← AffineSubspace.vadd_mem_iff_mem_direction k hk₀]
  simp only [mem_momentumRoutings_iff, vadd_eq_add, Pi.add_apply, sum_add_distrib, Pi.zero_apply,
    sum_const_zero, add_zero]
  refine forall_congr' fun v => ?_
  rw [add_sub_add_comm, add_assoc, mem_momentumRoutings_iff.mp hk₀ v, add_zero]

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
