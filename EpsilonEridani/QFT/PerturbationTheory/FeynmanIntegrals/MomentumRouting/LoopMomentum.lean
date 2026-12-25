/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.FundamentalCycleMatrix
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.Basic

/-!
# Loop momenta

Fix a spanning forest `T` of a Feynman graph. The momenta of the edges outside `T` are the *loop
momenta*: they can be chosen freely, and together with the external momenta they determine the
momentum of every other edge. Explicitly, a momentum routing `k` with loop momenta `ℓ` is

`k e = ∑ i, C i e • ℓ i + q e`.

Here `C` is the integral matrix `fundamentalCycleMatrix` of the fundamental cycles of `T`, whose
entries are the signs with which the loop momenta run through the edge `e`. The second term is the
routing `q` of the external momenta through the forest: it vanishes outside `T`, and on an edge `e`
of `T` it is minus the sum of the external momenta attached to the part of the forest that
contains the tail of `e` once `e` is removed. It follows that the space of routings has dimension
`G.loopNumber * finrank R M`, and that the momentum of a bridge is fixed by the external momenta.

This split is the starting point for integrating out the loop momenta: the Gram matrix of `C`
weighted by the Schwinger parameters is `loopMatrix`.

## Main definitions

* `loopRouting`: the linear map from loop momenta to edge momenta.
* `treeRouting`: the linear map from external momenta to their routing through a set of edges.

## Main results

* `eq_loopRouting_add_treeRouting`: every routing is the sum of the routings of its loop momenta
  and of the external momenta.
* `loopRouting_add_treeRouting_mem_momentumRoutings`: conversely every choice of loop momenta gives
  a routing.
* `finrank_direction_momentumRoutings`: the dimension of the space of routings.
* `apply_eq_neg_sum_of_isBridge_of_mem_momentumRoutings`: the momentum of a bridge.

## References

* N. Nakanishi, *Graph Theory and Feynman Integrals*, Gordon and Breach (1971), ch. 1.
* C. Itzykson and J.-B. Zuber, *Quantum Field Theory*, McGraw-Hill (1980), §6-2.
-/

public section

open Finset Graph

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L R M : Type*} {G : Graph α β} {T : Set β}

section Cut

variable (o : G.Orientation) {F : Set β} {e : E(G)} [DecidableEq V(G)] [Fintype E(G)] [Fintype L]
  [AddCommGroup M] {a : L → V(G)} {p : L → M} {k : E(G) → M}

open Classical in
/-- Conservation of momentum across the cut that separates the two ends of a bridge `e` of the
subgraph with edge set `F`. The edges across the cut are `e` and edges outside `F`. -/
private theorem apply_add_sum_add_sum_eq_zero [Fintype (E(G) \ F : Set β)]
    (hb : (G.restrict F).IsBridge e.val) (hk : k ∈ momentumRoutings ℤ o a p) :
    k e + ∑ i : (E(G) \ F : Set β), edgeDifferential o.tail o.head (o.tailSide ℤ F e)
        (Set.inclusion Set.sdiff_subset i) • k (Set.inclusion Set.sdiff_subset i) +
      ∑ l with (G.restrict (F \ {e.val})).Reachable (o.tail e) (a l), p l = 0 := by
  have he : e.val ∈ F := by simpa using hb.mem_edgeSet
  have h := sum_edgeDifferential_smul_add_sum_smul_eq_zero hk (o.tailSide ℤ F e)
  have hin : ∑ d with d.val ∈ F, edgeDifferential o.tail o.head (o.tailSide ℤ F e) d • k d =
      k e := by
    rw [sum_eq_single_of_mem e (by simpa using he) fun d hd hde => by
      rw [edgeDifferential_tailSide_of_mem o ℤ (mem_filter.mp hd).2 hde, zero_smul],
      edgeDifferential_tailSide_self o ℤ hb, one_smul]
  have hout : ∑ d with d.val ∉ F, edgeDifferential o.tail o.head (o.tailSide ℤ F e) d • k d =
      ∑ i : (E(G) \ F : Set β), edgeDifferential o.tail o.head (o.tailSide ℤ F e)
        (Set.inclusion Set.sdiff_subset i) • k (Set.inclusion Set.sdiff_subset i) :=
    (sum_bij (fun i _ => Set.inclusion Set.sdiff_subset i) (fun i _ => by simpa using i.property.2)
      (fun _ _ _ _ h => Set.inclusion_injective _ h)
      (fun d hd => ⟨⟨d.val, d.property, (mem_filter.mp hd).2⟩, mem_univ _, rfl⟩)
      fun _ _ => rfl).symm
  rw [← sum_filter_add_sum_filter_not univ (fun d : E(G) => d.val ∈ F), hin, hout] at h
  simpa [Orientation.tailSide_apply, ite_smul, sum_filter] using h

end Cut

variable (R M) in
open Classical in
/-- The routing of external momenta `p`, attached at the vertices `a`, through a forest `T`, as a
linear map in `p`. It vanishes on the edges outside `T`. On an edge `e` of `T` it is minus the sum
of the external momenta attached to the vertices that remain joined to the tail of `e` when `e` is
removed from `T`. -/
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
/-- On an edge of the forest, the tree routing is minus the sum of the external momenta attached on
the side of the tail. -/
@[simp]
theorem treeRouting_of_mem (he : e.val ∈ T) : treeRouting R M T o a p e =
    -∑ l with (G.restrict (T \ {e.val})).Reachable (o.tail e) (a l), p l := by
  simp [treeRouting, he]

/-- The tree routing vanishes outside the forest. -/
@[simp]
theorem treeRouting_of_notMem (he : e.val ∉ T) : treeRouting R M T o a p e = 0 := by
  simp [treeRouting, he]

/-- The external momenta contribute nothing to the loop momenta. -/
@[simp]
theorem treeRouting_comp_inclusion :
    treeRouting R M T o a p ∘ Set.inclusion (Set.sdiff_subset (s := E(G)) (t := T)) = 0 :=
  funext fun i => treeRouting_of_notMem i.property.2

end TreeRouting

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
  · simp [he]
  · intro i hi
    have : (⟨i.val, i.property.1⟩ : E(G)) ≠ e := fun h => hi (by simpa [Subtype.ext_iff] using h)
    simp [he, Pi.single_eq_of_ne this.symm]

/-- Reading off the momenta of the edges outside the forest gives back the loop momenta. -/
@[simp]
theorem loopRouting_comp_inclusion (ℓ : (E(G) \ T : Set β) → M) :
    loopRouting R M o hT ℓ ∘ Set.inclusion Set.sdiff_subset = ℓ :=
  funext fun i => loopRouting_apply_of_notMem o hT ℓ i.property.2

/-- The loop momenta are determined by the edge momenta. -/
theorem loopRouting_injective : Function.Injective (loopRouting R M o hT) :=
  Function.LeftInverse.injective (g := (· ∘ Set.inclusion Set.sdiff_subset))
    (loopRouting_comp_inclusion o hT)

omit [Fintype (E(G) \ T : Set β)] in
/-- The cut that separates the two ends of an edge `e` of the forest, applied to a fundamental
cycle, computes the coefficient of its loop momentum on `e`. -/
private theorem edgeDifferential_tailSide_chord {e : E(G)} (he : e.val ∈ T)
    (i : (E(G) \ T : Set β)) : edgeDifferential o.tail o.head (o.tailSide ℤ T e)
      (Set.inclusion Set.sdiff_subset i) = -fundamentalCycleMatrix o hT i e := by
  classical
  have : Fintype (E(G) \ T : Set β) := Fintype.ofFinite _
  have hb : (G.restrict T).IsBridge e.val := hT.isForest.isBridge (by simp [he])
  have h := apply_add_sum_add_sum_eq_zero (a := Empty.elim) (p := 0) o hb
    (mem_momentumRoutings_zero_iff_mem_cycleSpace.mpr (hT.cycleBasis ℤ o i).property)
  have hi (j : (E(G) \ T : Set β)) : (hT.cycleBasis ℤ o i).val (Set.inclusion Set.sdiff_subset j) =
      (Pi.single i 1 : (E(G) \ T : Set β) → ℤ) j := by
    rw [← hT.cycleChordCoordinates_cycleBasis ℤ o i]
    exact (cycleChordCoordinates_apply ..).symm
  rw [fundamentalCycleMatrix_apply]
  simp only [hi, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true, Pi.zero_apply, sum_const_zero, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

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
    have h := apply_add_sum_add_sum_eq_zero o hb (mem_momentumRoutings_iff_int.mp hk)
    simp only [edgeDifferential_tailSide_chord o hT he, neg_smul, sum_neg_distrib] at h
    rw [Pi.add_apply, loopRouting_apply, treeRouting_of_mem he]
    simp only [Function.comp_apply]
    rw [← sub_eq_zero, ← h]
    abel
  · rw [Pi.add_apply, loopRouting_apply_of_notMem o hT _ he, treeRouting_of_notMem he, add_zero]
    rfl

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
/-- **The dimension of the space of momentum routings** is the number of loops times the dimension
of the space of momenta. -/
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
  have h := apply_add_sum_add_sum_eq_zero (F := E(G)) o (e := e) (by simpa using he)
    (mem_momentumRoutings_iff_int.mp hk)
  rw [univ_eq_empty, sum_empty, add_zero, restrict_edgeSet_sdiff_eq_deleteEdges] at h
  exact eq_neg_of_add_eq_zero_left h

/-- No loop momentum runs through a bridge. -/
theorem loopRouting_apply_of_isBridge (ℓ : (E(G) \ T : Set β) → M) {e : E(G)}
    (he : G.IsBridge e.val) : loopRouting R M o hT ℓ e = 0 := by
  simpa using apply_eq_neg_sum_of_isBridge_of_mem_momentumRoutings he
    (loopRouting_mem_momentumRoutings_zero (a := Empty.elim) hT ℓ)

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
