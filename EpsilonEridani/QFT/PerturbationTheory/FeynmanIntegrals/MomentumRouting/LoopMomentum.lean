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
* `treeRouting`: the routing of the external momenta through a set of edges.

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

open Classical in
/-- The indicator function of the vertices joined to the tail of `e` by the edges of `F` other than
`e`. -/
private noncomputable def tailSide (o : G.Orientation) (F : Set β) (e : E(G)) : V(G) → ℤ :=
  fun v => if (G.restrict (F \ {e.val})).Reachable (o.tail e) v then 1 else 0

variable (o : G.Orientation) {F : Set β} {e : E(G)}

private theorem edgeDifferential_tailSide_self (hb : (G.restrict F).IsBridge e.val) :
    edgeDifferential o.tail o.head (tailSide o F e) e = 1 := by
  have he : e.val ∈ F := by simpa using hb.mem_edgeSet
  have hl : (G.restrict F).IsLink e.val (o.tail e).val (o.head e).val :=
    (restrict_isLink ..).mpr ⟨he, o.isLink e⟩
  have hn := hb.not_reachable_deleteEdges hl
  rw [restrict_deleteEdges] at hn
  simp [edgeDifferential_apply, tailSide, hn]

private theorem edgeDifferential_tailSide_of_mem {d : E(G)} (hd : d.val ∈ F) (hde : d ≠ e) :
    edgeDifferential o.tail o.head (tailSide o F e) d = 0 := by
  have hl : (G.restrict (F \ {e.val})).IsLink d.val (o.tail d).val (o.head d).val :=
    (restrict_isLink ..).mpr ⟨⟨hd, fun h => hde (Subtype.ext h)⟩, o.isLink d⟩
  have h : (G.restrict (F \ {e.val})).Reachable (o.tail e) (o.tail d) ↔
      (G.restrict (F \ {e.val})).Reachable (o.tail e) (o.head d) :=
    ⟨fun h => h.trans hl.reachable, fun h => h.trans hl.reachable.symm⟩
  rw [edgeDifferential_apply, sub_eq_zero]
  classical exact if_congr h rfl rfl

variable [DecidableEq V(G)] [Fintype E(G)] [Fintype L] [AddCommGroup M] {a : L → V(G)} {p : L → M}
  {k : E(G) → M}

open Classical in
/-- Conservation of momentum across the cut that separates the two ends of a bridge `e` of the
subgraph with edge set `F`. The edges across the cut are `e` and edges outside `F`. -/
private theorem apply_add_sum_add_sum_eq_zero [Fintype (E(G) \ F : Set β)]
    (hb : (G.restrict F).IsBridge e.val) (hk : k ∈ momentumRoutings ℤ o a p) :
    k e + ∑ i : (E(G) \ F : Set β), edgeDifferential o.tail o.head (tailSide o F e)
        (Set.inclusion Set.sdiff_subset i) • k (Set.inclusion Set.sdiff_subset i) +
      ∑ l with (G.restrict (F \ {e.val})).Reachable (o.tail e) (a l), p l = 0 := by
  have he : e.val ∈ F := by simpa using hb.mem_edgeSet
  have h := sum_edgeDifferential_smul_add_sum_smul_eq_zero hk (tailSide o F e)
  have hin : ∑ d with d.val ∈ F, edgeDifferential o.tail o.head (tailSide o F e) d • k d = k e := by
    rw [sum_eq_single_of_mem e (by simpa using he) fun d hd hde => by
      rw [edgeDifferential_tailSide_of_mem o (mem_filter.mp hd).2 hde, zero_smul],
      edgeDifferential_tailSide_self o hb, one_smul]
  have hout : ∑ d with d.val ∉ F, edgeDifferential o.tail o.head (tailSide o F e) d • k d =
      ∑ i : (E(G) \ F : Set β), edgeDifferential o.tail o.head (tailSide o F e)
        (Set.inclusion Set.sdiff_subset i) • k (Set.inclusion Set.sdiff_subset i) :=
    (sum_bij (fun i _ => Set.inclusion Set.sdiff_subset i) (fun i _ => by simpa using i.property.2)
      (fun _ _ _ _ h => Set.inclusion_injective _ h)
      (fun d hd => ⟨⟨d.val, d.property, (mem_filter.mp hd).2⟩, mem_univ _, rfl⟩)
      fun _ _ => rfl).symm
  rw [← sum_filter_add_sum_filter_not univ (fun d : E(G) => d.val ∈ F), hin, hout] at h
  simpa [tailSide, ite_smul, sum_filter] using h

end Cut

open Classical in
/-- The routing of external momenta `p`, attached at the vertices `a`, through a forest `T`. It
vanishes on the edges outside `T`. On an edge `e` of `T` it is minus the sum of the external momenta
attached to the vertices that remain joined to the tail of `e` when `e` is removed from `T`. -/
noncomputable def treeRouting [Fintype L] [AddCommGroup M] (T : Set β) (o : G.Orientation)
    (a : L → V(G)) (p : L → M) (e : E(G)) : M :=
  if e.val ∈ T then -∑ l with (G.restrict (T \ {e.val})).Reachable (o.tail e) (a l), p l else 0

section TreeRouting

variable [Fintype L] [AddCommGroup M] {o : G.Orientation} {a : L → V(G)} {p : L → M} {e : E(G)}

open Classical in
/-- On an edge of the forest, the tree routing is minus the sum of the external momenta attached on
the side of the tail. -/
theorem treeRouting_of_mem (he : e.val ∈ T) : treeRouting T o a p e =
    -∑ l with (G.restrict (T \ {e.val})).Reachable (o.tail e) (a l), p l := by
  simp [treeRouting, he]

/-- The tree routing vanishes outside the forest. -/
@[simp]
theorem treeRouting_of_notMem (he : e.val ∉ T) : treeRouting T o a p e = 0 := by
  simp [treeRouting, he]

/-- Without external momenta the tree routing vanishes. -/
@[simp]
theorem treeRouting_zero : treeRouting T o a (0 : L → M) = 0 := by
  ext e
  simp [treeRouting]

/-- The tree routing is additive in the external momenta. -/
@[simp]
theorem treeRouting_add (p p' : L → M) :
    treeRouting T o a (p + p') = treeRouting T o a p + treeRouting T o a p' := by
  classical
  ext e
  by_cases he : e.val ∈ T
  · simp only [Pi.add_apply, treeRouting_of_mem he, sum_add_distrib, neg_add]
  · simp [he]

/-- The tree routing commutes with multiplication of the external momenta by scalars. -/
@[simp]
theorem treeRouting_smul {S : Type*} [Monoid S] [DistribMulAction S M] (c : S) (p : L → M) :
    treeRouting T o a (c • p) = c • treeRouting T o a p := by
  classical
  ext e
  by_cases he : e.val ∈ T
  · simp only [Pi.smul_apply, treeRouting_of_mem he, smul_neg, smul_sum]
  · simp [he]

/-- Negating the external momenta negates the tree routing. -/
@[simp]
theorem treeRouting_neg (p : L → M) : treeRouting T o a (-p) = -treeRouting T o a p := by
  simpa using treeRouting_smul (T := T) (o := o) (a := a) (-1 : ℤ) p

/-- The tree routing of a difference of external momenta is the difference of the tree routings. -/
@[simp]
theorem treeRouting_sub (p p' : L → M) :
    treeRouting T o a (p - p') = treeRouting T o a p - treeRouting T o a p' := by
  simp only [sub_eq_add_neg, treeRouting_add, treeRouting_neg]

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

/-- The loop momenta are determined by the edge momenta. -/
theorem loopRouting_injective : Function.Injective (loopRouting R M o hT) := fun ℓ ℓ' h =>
  funext fun i => by
    simpa [i.property.2] using congrFun h ⟨i.val, i.property.1⟩

variable {o} [Fintype L] {a : L → V(G)} {p : L → M} {k : E(G) → M}

/-- The loop momenta alone give a routing without external momenta. -/
theorem loopRouting_mem_momentumRoutings_zero (ℓ : (E(G) \ T : Set β) → M) :
    loopRouting R M o hT ℓ ∈ momentumRoutings R o a (0 : L → M) := by
  rw [mem_momentumRoutings_iff]
  intro v
  simp only [loopRouting_apply, Pi.zero_apply, sum_const_zero, add_zero]
  rw [sum_comm, sum_comm (s := univ.filter fun e => o.head e = v), ← sum_sub_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_smul, ← sum_smul, ← sub_smul, sub_eq_zero.mpr, zero_smul]
  simpa using (mem_cycleSpace_iff_forall_vertex ℤ o _).mp (hT.cycleBasis ℤ o i).property v

/-- **Every momentum routing is determined by its loop momenta and the external momenta.** -/
theorem eq_loopRouting_add_treeRouting (hk : k ∈ momentumRoutings R o a p) :
    k = loopRouting R M o hT (k ∘ Set.inclusion Set.sdiff_subset) + treeRouting T o a p := by
  classical
  ext e
  by_cases he : e.val ∈ T
  · have hb : (G.restrict T).IsBridge e.val := hT.isForest.isBridge (by simp [he])
    have h := apply_add_sum_add_sum_eq_zero o hb (mem_momentumRoutings_iff_int.mp hk)
    -- The same cut, applied to a fundamental cycle, computes the coefficient of its loop momentum.
    have hC (i : (E(G) \ T : Set β)) : edgeDifferential o.tail o.head (tailSide o T e)
        (Set.inclusion Set.sdiff_subset i) = -fundamentalCycleMatrix o hT i e := by
      have hi := apply_add_sum_add_sum_eq_zero (a := Empty.elim) (p := 0) o hb
        (mem_momentumRoutings_zero_iff_mem_cycleSpace.mpr (hT.cycleBasis ℤ o i).property)
      rw [Fintype.sum_eq_single i fun j hj => by
        rw [hT.cycleBasis_apply_chord ℤ o i _ j.property.2, Pi.single_eq_of_ne, smul_zero]
        exact fun h => hj (by simpa [Subtype.ext_iff] using h),
        hT.cycleBasis_apply_chord ℤ o i (Set.inclusion Set.sdiff_subset i) i.property.2] at hi
      simp only [Set.inclusion, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply,
        sum_const_zero, add_zero] at hi
      rw [fundamentalCycleMatrix_apply]
      exact eq_neg_of_add_eq_zero_right hi
    simp only [hC, neg_smul, sum_neg_distrib] at h
    rw [Pi.add_apply, loopRouting_apply, treeRouting_of_mem he, ← sub_eq_add_neg, eq_sub_iff_add_eq,
      ← sub_eq_zero, ← h]
    simp only [Function.comp_apply]
    abel
  · simp [he, Set.inclusion]

/-- When a routing of the external momenta exists, every choice of loop momenta gives one. -/
theorem loopRouting_add_treeRouting_mem_momentumRoutings
    (h : (momentumRoutings R o a p : Set (E(G) → M)).Nonempty) (ℓ : (E(G) \ T : Set β) → M) :
    loopRouting R M o hT ℓ + treeRouting T o a p ∈ momentumRoutings R o a p := by
  obtain ⟨k, hk⟩ := h
  have hsub : loopRouting R M o hT ℓ + treeRouting T o a p =
      loopRouting R M o hT (ℓ - k ∘ Set.inclusion Set.sdiff_subset) +ᵥ k := by
    rw [eq_sub_of_add_eq' (eq_loopRouting_add_treeRouting hT hk).symm, map_sub, vadd_eq_add]
    abel
  rw [hsub, AffineSubspace.vadd_mem_iff_mem_direction _ hk,
    mem_direction_momentumRoutings_iff ⟨k, hk⟩]
  exact loopRouting_mem_momentumRoutings_zero hT _

/-- When a routing exists, the direction of the space of routings is the image of the loop
momenta. -/
theorem direction_momentumRoutings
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
  rw [direction_momentumRoutings hT h, LinearMap.finrank_range_of_inj (loopRouting_injective o hT)]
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
