/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.FundamentalCycleMatrix.Basic
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.Basic

/-!
# Loop momenta

Fix a spanning forest `T` of a Feynman graph. The momenta of the edges outside `T` are the *loop
momenta*: when a routing exists they can be chosen freely, and together with the external momenta
they determine the momentum of every other edge. Explicitly, a momentum routing `k` with loop
momenta `ℓ` is

`k e = ∑ i, C i e • ℓ i + q e`.

Here `C` is the integral matrix `fundamentalCycleMatrix` of the fundamental cycles of `T`, whose
entries are the signs with which the loop momenta run through the edge `e`. The second term is the
routing `q` of the external momenta through the forest: it vanishes outside `T`, and on an edge `e`
of `T` it is minus the sum of the external momenta attached to the part of the forest that
contains the tail of `e` once `e` is removed. It follows that, when a routing exists, the direction
of the space of routings has dimension `G.loopNumber * finrank R M` for a finite free module `M`,
and that the momentum of a bridge is fixed by the external momenta.

This split is the starting point for integrating out the loop momenta: the Gram matrix of `C`
weighted by the Schwinger parameters is `Matrix.weightedGram`.

## Main definitions

* `loopRouting`: the linear map from loop momenta to edge momenta.
* `loopBasisCoefficient`: the signed coefficient of a loop or external momentum at an internal edge.
* `loopBasisSupport`: the loop and external momenta with nonzero coefficient at each internal edge.
* `treeRouting`: the linear map from external momenta to edge momenta supported on a set of edges.
  For a spanning forest it gives a routing whenever one exists.

## Main results

* `eq_loopRouting_add_treeRouting`: every routing is the sum of the routings of its loop momenta
  and of the external momenta.
* `eq_sum_loopBasisSupport`: an edge momentum is the sum of the signed loop and external
  momenta in its routing support.
* `loopRouting_add_treeRouting_mem_momentumRoutings`: conversely, when a routing exists, every
  choice of loop momenta gives one.
* `treeRouting_apply_eq_sum_smul`: the routing of the external momenta through the forest is a sum
  of scalar flows, one for each leg.
* `finrank_direction_momentumRoutings`: the dimension of the direction of the space of routings,
  when a routing exists.
* `apply_eq_neg_sum_of_isBridge_of_mem_momentumRoutings`: the momentum of a bridge.

## References

* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 1.
* C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill (1980), §6-2.
-/

public section

open Finset Graph

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L R M : Type*} {G : Graph α β} {T : Set β}

variable (R M) in
open Classical in
/-- The linear map from external momenta `p`, attached at the vertices `a`, to edge momenta
supported on a set of edges `T`. It vanishes on the edges outside `T`. On an edge `e` of `T` it is
minus the sum of the external momenta attached to the vertices that remain joined to the tail of `e`
by the edges of `T` other than `e`. The definition makes sense for every `T`. When `T` is a spanning
forest and the external momenta attached to each connected component sum to zero, the result lies in
`momentumRoutings`: it is the routing of the external momenta through the forest, with vanishing
loop momenta. -/
noncomputable def treeRouting [Fintype L] [Semiring R] [AddCommGroup M] [Module R M] (T : Set β)
    (o : G.Orientation) (a : L → V(G)) : (L → M) →ₗ[R] (E(G) → M) :=
  LinearMap.pi fun e =>
    if e.val ∈ T then
      -∑ l with (G.restrict (T \ {e.val})).Reachable (o.tail e) (a l), LinearMap.proj l
    else 0

section TreeRouting

variable [Fintype L] [Semiring R] [AddCommGroup M] [Module R M] {o : G.Orientation} {a : L → V(G)}
  {p : L → M} {e : E(G)}

open Classical in
/-- On an edge of `T`, the tree routing is minus the sum of the external momenta attached on
the side of the tail. -/
@[simp]
theorem treeRouting_apply_of_mem (he : e.val ∈ T) : treeRouting R M T o a p e =
    -∑ l with (G.restrict (T \ {e.val})).Reachable (o.tail e) (a l), p l := by
  simp [treeRouting, he]

/-- The tree routing vanishes outside `T`. -/
@[simp]
theorem treeRouting_apply_of_notMem (he : e.val ∉ T) : treeRouting R M T o a p e = 0 := by
  simp [treeRouting, he]

/-- The external momenta contribute nothing to the loop momenta. -/
@[simp]
theorem treeRouting_comp_inclusion :
    treeRouting R M T o a p ∘ Set.inclusion (Set.sdiff_subset (s := E(G)) (t := T)) = 0 :=
  funext fun i => treeRouting_apply_of_notMem i.property.2

end TreeRouting

/-- The tree routing carries the external momentum of each leg `l` along a scalar flow, the tree
routing of a unit external momentum at `l`. -/
theorem treeRouting_apply_eq_sum_smul [Fintype L] [DecidableEq L] [Ring R] [AddCommGroup M]
    [Module R M] (o : G.Orientation) (a : L → V(G)) (p : L → M) (e : E(G)) :
    treeRouting R M T o a p e = ∑ l, treeRouting R R T o a (Pi.single l 1) e • p l := by
  classical
  by_cases he : e.val ∈ T
  · simp only [treeRouting_apply_of_mem he, sum_filter, Pi.single_apply, neg_smul, sum_neg_distrib]
    refine congrArg _ (sum_congr rfl fun l _ => ?_)
    rw [sum_eq_single l (by simp +contextual) (by simp)]
    simp
  · simp [he]

variable [DecidableEq V(G)] [Fintype E(G)] [Fintype (E(G) \ T : Set β)] [Ring R] [AddCommGroup M]
  [Module R M]

variable (R M) in
/-- The edge momenta produced by loop momenta `ℓ` on the edges outside a spanning forest: each loop
momentum runs around its fundamental cycle. -/
noncomputable def loopRouting (o : G.Orientation) (hT : G.IsSpanningForest T) :
    ((E(G) \ T : Set β) → M) →ₗ[R] (E(G) → M) :=
  LinearMap.pi fun e => ∑ i, fundamentalCycleMatrix o hT i e • LinearMap.proj i

variable (o : G.Orientation) (hT : G.IsSpanningForest T)

/-- The momentum of an edge is the signed sum of the loop momenta running through it. -/
theorem loopRouting_apply (ℓ : (E(G) \ T : Set β) → M) (e : E(G)) :
    loopRouting R M o hT ℓ e = ∑ i, fundamentalCycleMatrix o hT i e • ℓ i := by
  simp [loopRouting]

/-- The momentum of an edge outside the forest is its loop momentum. -/
@[simp]
theorem loopRouting_apply_of_notMem (ℓ : (E(G) \ T : Set β) → M) {e : E(G)} (he : e.val ∉ T) :
    loopRouting R M o hT ℓ e = ℓ ⟨e.val, e.property, he⟩ := by
  classical
  rw [loopRouting_apply, Fintype.sum_eq_single ⟨e.val, e.property, he⟩]
  · simp [-fundamentalCycleMatrix_apply, fundamentalCycleMatrix_apply_of_notMem o hT he]
  · intro i hi
    rw [fundamentalCycleMatrix_apply_of_notMem o hT he, ite_eq_right fun h => hi (Subtype.ext h),
      zero_smul]

/-- Reading off the momenta of the edges outside the forest gives back the loop momenta. -/
@[simp]
theorem loopRouting_comp_inclusion (ℓ : (E(G) \ T : Set β) → M) :
    loopRouting R M o hT ℓ ∘ Set.inclusion Set.sdiff_subset = ℓ :=
  funext fun i => loopRouting_apply_of_notMem o hT ℓ i.property.2

/-- The loop momenta are determined by the edge momenta. -/
theorem loopRouting_injective : Function.Injective (loopRouting R M o hT) :=
  Function.LeftInverse.injective (g := (· ∘ Set.inclusion Set.sdiff_subset))
    (loopRouting_comp_inclusion o hT)

variable {o} [Fintype L] {a : L → V(G)} {p : L → M} {k : E(G) → M}

/-- The loop momenta alone give a routing without external momenta. -/
theorem loopRouting_mem_momentumRoutings_zero (ℓ : (E(G) \ T : Set β) → M) :
    loopRouting R M o hT ℓ ∈ momentumRoutings R o a (0 : L → M) := by
  have h : loopRouting R M o hT ℓ = ∑ i, fun e => fundamentalCycleMatrix o hT i e • ℓ i := by
    ext e
    rw [loopRouting_apply, Finset.sum_apply]
  have hC (i : (E(G) \ T : Set β)) :
      boundaryLinear ℤ o.tail o.head (fundamentalCycleMatrix o hT i) = 0 := by
    rw [← transpose_signedIncMatrix_mulVec_eq_boundaryLinear, ← mem_cycleSpace_iff,
      funext (fundamentalCycleMatrix_apply o hT i)]
    exact (hT.cycleBasis ℤ o i).property
  rw [mem_momentumRoutings_iff_boundaryLinear_eq, h, map_sum]
  simp only [boundaryLinear_smul_const ℤ, hC]
  ext v
  simp

/-- **Every momentum routing is determined by its loop momenta and the external momenta.** -/
theorem eq_loopRouting_add_treeRouting (hk : k ∈ momentumRoutings R o a p) :
    k = loopRouting R M o hT (k ∘ Set.inclusion Set.sdiff_subset) + treeRouting R M T o a p := by
  classical
  ext e
  by_cases he : e.val ∈ T
  · have hb : (G.restrict T).IsBridge e.val := hT.isForest.isBridge (by simp [he])
    have h := apply_add_sum_edgeDifferential_tailSide_smul_eq_sum o ℤ hb
      (boundaryLinear_eq_of_mem_momentumRoutings (mem_momentumRoutings_iff_int.mp hk))
    rw [Pi.add_apply, loopRouting_apply, treeRouting_apply_of_mem he, ← sum_neg_distrib, ← h]
    simp only [fundamentalCycleMatrix_apply_of_mem o hT he, neg_smul, sum_neg_distrib,
      Function.comp_apply]
    abel
  · rw [Pi.add_apply, loopRouting_apply_of_notMem o hT _ he, treeRouting_apply_of_notMem he,
      add_zero, Function.comp_apply, Set.inclusion_right Set.sdiff_subset e ⟨e.property, he⟩]

/-- When a routing of the external momenta exists, every choice of loop momenta gives one. -/
theorem loopRouting_add_treeRouting_mem_momentumRoutings
    (h : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty) (ℓ : (E(G) \ T : Set β) → M) :
    loopRouting R M o hT ℓ + treeRouting R M T o a p ∈ momentumRoutings R o a p := by
  obtain ⟨k, hk⟩ := h
  have hsub : loopRouting R M o hT ℓ + treeRouting R M T o a p =
      loopRouting R M o hT (ℓ - k ∘ Set.inclusion Set.sdiff_subset) +ᵥ k := by
    rw [eq_sub_of_add_eq' (eq_loopRouting_add_treeRouting hT hk).symm, map_sub, vadd_eq_add]
    abel
  rw [hsub, AffineSubspace.vadd_mem_iff_mem_direction _ hk,
    mem_direction_momentumRoutings_iff ⟨k, hk⟩]
  exact loopRouting_mem_momentumRoutings_zero hT _

include hT in
omit [Fintype (E(G) \ T : Set β)] in
/-- When a routing of the external momenta exists, the routing through a spanning forest is one. -/
theorem treeRouting_mem_momentumRoutings
    (h : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty) :
    treeRouting R M T o a p ∈ momentumRoutings R o a p := by
  have := Fintype.ofFinite (E(G) \ T : Set β)
  simpa using loopRouting_add_treeRouting_mem_momentumRoutings hT h 0

omit [Fintype (E(G) \ T : Set β)] in
/-- On a connected graph, the tree routings of a unit external momentum at the legs `l'` and `l`
differ by a unit flow from the vertex of `l` to the vertex of `l'`. -/
theorem boundaryLinear_treeRouting_single_sub_single [DecidableEq L] (hG : G.Connected)
    (hT : G.IsSpanningForest T) (a : L → V(G)) (l l' : L) :
    boundaryLinear R o.tail o.head
        (treeRouting R R T o a (Pi.single l' 1) - treeRouting R R T o a (Pi.single l 1)) =
      Pi.single (a l) 1 - Pi.single (a l') 1 := by
  have h := treeRouting_mem_momentumRoutings (R := R) (o := o) (a := a)
    (p := (Pi.single l' 1 - Pi.single l 1 : L → R)) hT
    ((nonempty_momentumRoutings_iff_of_connected hG).mpr (by simp))
  rw [← map_sub, mem_momentumRoutings_iff_boundaryLinear_eq.mp h]
  ext v
  simp [Pi.single_apply, eq_comm]

/-- When a routing exists, the direction of the space of routings is the image of the loop
momenta. -/
theorem direction_momentumRoutings_eq_range_loopRouting
    (h : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty) :
    (momentumRoutings R o a p).direction = LinearMap.range (loopRouting R M o hT) := by
  ext k
  rw [mem_direction_momentumRoutings_iff h, LinearMap.mem_range]
  constructor
  · intro hk
    exact ⟨_, by simpa using (eq_loopRouting_add_treeRouting hT hk).symm⟩
  · rintro ⟨ℓ, rfl⟩
    exact loopRouting_mem_momentumRoutings_zero hT ℓ

omit [Fintype (E(G) \ T : Set β)] in
/-- **The dimension of the space of momentum routings.** When a routing exists, the direction of the
space of routings has dimension the number of loops times the dimension of the space of momenta. -/
theorem finrank_direction_momentumRoutings [Finite V(G)] [StrongRankCondition R] [Module.Free R M]
    [Module.Finite R M] (h : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty) :
    Module.finrank R (momentumRoutings R o a p).direction =
      G.loopNumber * Module.finrank R M := by
  classical
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  have : Fintype (E(G) \ T : Set β) := Fintype.ofFinite _
  rw [direction_momentumRoutings_eq_range_loopRouting hT h,
    LinearMap.finrank_range_of_inj (loopRouting_injective o hT)]
  simp [Module.finrank_pi_fintype, ← hT.ncard_sdiff_eq_loopNumber]

omit [Fintype (E(G) \ T : Set β)] in
open Classical in
/-- The momentum of a bridge of the graph is fixed by the external momenta: it is minus the sum of
the external momenta attached on the side of its tail. -/
theorem apply_eq_neg_sum_of_isBridge_of_mem_momentumRoutings {e : E(G)} (he : G.IsBridge e.val)
    (hk : k ∈ momentumRoutings R o a p) :
    k e = -∑ l with (G.deleteEdges {e.val}).Reachable (o.tail e) (a l), p l := by
  have : IsEmpty (E(G) \ E(G) : Set β) := by simp
  have h := apply_add_sum_edgeDifferential_tailSide_smul_eq_sum (F := E(G)) o R (e := e)
    (by simpa using he) (boundaryLinear_eq_of_mem_momentumRoutings hk)
  rwa [univ_eq_empty, sum_empty, add_zero, restrict_edgeSet_sdiff_eq_deleteEdges,
    sum_neg_distrib] at h

/-- No loop momentum runs through a bridge. -/
theorem loopRouting_apply_of_isBridge (ℓ : (E(G) \ T : Set β) → M) {e : E(G)}
    (he : G.IsBridge e.val) : loopRouting R M o hT ℓ e = 0 := by
  rw [loopRouting_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [fundamentalCycleMatrix_apply, apply_eq_zero_of_mem_cycleSpace_of_isBridge_restrict ℤ o
    (F := E(G)) (by simpa using he) (hT.cycleBasis ℤ o i).property
    fun d hd => (hd d.property).elim, zero_smul]

section LoopBasisSupport

variable {α β L N : Type*} {G : Graph α β} {T : Set β}
variable [DecidableEq V(G)] [Fintype E(G)]
variable (o : G.Orientation) (hT : G.IsSpanningForest T) (a : L → V(G))

/-- The coefficient of a loop or external momentum in an internal edge's momentum. External
momenta are outgoing, so their tree coefficients are minus one on the tail side of the cut. -/
noncomputable def loopBasisCoefficient (e : E(G)) : (E(G) \ T : Set β) ⊕ L → ℤ := by
  classical
  exact Sum.elim (fun i => fundamentalCycleMatrix o hT i e) fun l =>
    if e.val ∈ T ∧ (G.restrict (T \ {e.val})).Reachable (o.tail e) (a l) then -1 else 0

@[simp]
theorem loopBasisCoefficient_inl (e : E(G)) (i : (E(G) \ T : Set β)) :
    loopBasisCoefficient o hT a e (.inl i) = fundamentalCycleMatrix o hT i e := (rfl)

@[simp]
theorem loopBasisCoefficient_inr (e : E(G)) (l : L) :
    loopBasisCoefficient o hT a e (.inr l) =
      open Classical in
      if e.val ∈ T ∧ (G.restrict (T \ {e.val})).Reachable (o.tail e) (a l) then -1 else 0 := (rfl)

variable [Fintype (E(G) \ T : Set β)] [Fintype L]

/-- The loop and external momenta that contribute to an internal edge. -/
noncomputable def loopBasisSupport (e : E(G)) : Finset ((E(G) \ T : Set β) ⊕ L) := by
  classical
  exact univ.filter fun i => loopBasisCoefficient o hT a e i ≠ 0

@[simp]
theorem mem_loopBasisSupport {e : E(G)} {i : (E(G) \ T : Set β) ⊕ L} :
    i ∈ loopBasisSupport o hT a e ↔ loopBasisCoefficient o hT a e i ≠ 0 := by
  simp [loopBasisSupport]

/-- An edge outside the forest uses its own loop momentum alone. -/
@[simp]
theorem loopBasisSupport_chord (i : (E(G) \ T : Set β)) :
    loopBasisSupport o hT a (Set.inclusion Set.sdiff_subset i) = {Sum.inl i} := by
  classical
  ext j
  rw [mem_loopBasisSupport, Finset.mem_singleton]
  cases j with
  | inl j =>
    rw [loopBasisCoefficient_inl, fundamentalCycleMatrix_apply_of_notMem o hT i.property.2]
    simp [Subtype.ext_iff]
  | inr l => simp [i.property.2]

variable {o hT a} [AddCommGroup N]

/-- Express an internal momentum as a sum over the loop and external momenta with nonzero
coefficients in its routing. -/
theorem eq_sum_loopBasisSupport {q : E(G) → N} {p₀ : L → N}
    (hq : q ∈ momentumRoutings ℤ o a p₀) (e : E(G)) :
    q e = ∑ i ∈ loopBasisSupport o hT a e, loopBasisCoefficient o hT a e i •
      Sum.elim (q ∘ Set.inclusion Set.sdiff_subset) p₀ i := by
  classical
  rw [loopBasisSupport, Finset.sum_subset (Finset.filter_subset _ _)]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, loopBasisCoefficient_inl, loopBasisCoefficient_inr]
    have h := congrFun (eq_loopRouting_add_treeRouting hT hq) e
    simp only [Pi.add_apply, loopRouting_apply] at h
    by_cases he : e.val ∈ T
    · rw [treeRouting_apply_of_mem he, ← sum_neg_distrib, Finset.sum_filter] at h
      simpa [he, ite_smul] using h
    · simpa [he] using h
  · intro i _ hi
    have hc : loopBasisCoefficient o hT a e i = 0 := by simpa using hi
    simp [hc]

end LoopBasisSupport

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
