/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Direction
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import Mathlib.Topology.Separation.Basic

/-!
# Face directions of a polyhedron

The constraints `c i ≤ f i k` of the polyhedron `TauCeti.polyhedron f c` that are active at a
point `k` cut out a face of the polyhedron through `k`: the extreme subset
`TauCeti.polyhedron f c ∩ {x | TauCeti.activeSet f c k ⊆ TauCeti.activeSet f c x}` of the points
where every constraint active at `k` remains active. The directions along that face are the
vectors annihilated by the active constraints: for finitely many constraints, the vector span of
the face is `faceDirection f c k`, the intersection of the kernels of the active `f i`
(`vectorSpan_polyhedron_inter_setOf_subset_activeSet_eq`). The identification is
`TauCeti.vectorSpan_setOf_active_eq` applied to the centered affine constraints
`x ↦ c i - f i x`: all its content is in the strict slack the point `k` has in the inactive
constraints.

Active sets only shrink nearby: a constraint inactive at `k` stays inactive in a neighbourhood
of `k` as soon as the `f i` are continuous at `k` (`eventually_activeSet_subset`), so
`faceDirection f c k` is contained in `faceDirection f c k'` for every `k'` near `k`
(`eventually_faceDirection_le`). A tangent space that does not shrink near a point is what a
gluing argument over the faces of a polyhedral domain needs: face directions serve as the
tangent spaces of the boundary strata.

## Main definitions

* `EpsilonEridani.faceDirection f c k`: the common kernel of the constraints `c i ≤ f i k`
  active at `k`.

## Main results

* `EpsilonEridani.vectorSpan_polyhedron_inter_setOf_subset_activeSet_eq`: for a point `k` of the
  polyhedron, the face direction is the vector span of the face of the polyhedron through `k`.
* `EpsilonEridani.eventually_activeSet_subset`: active sets of a polyhedron only shrink near a
  point.
* `EpsilonEridani.eventually_faceDirection_le`: face directions of a polyhedron do not shrink
  near a point.
* `EpsilonEridani.polyhedron_proj_neg_proj_eq_Icc` and
  `EpsilonEridani.mem_faceDirection_proj_neg_proj`: coordinate bounds describe a box and
  its face directions.
* `EpsilonEridani.isClosed_polyhedron`: a polyhedron cut out by continuous linear forms is
  closed.

## References

* The identification of the direction of a face with the common kernel of the constraints
  active at a point is `TauCeti.vectorSpan_setOf_active_eq`, itself adapted from
  `Mei/Geometry/Convex/Polyhedron/Direction.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei).
-/

public section

namespace EpsilonEridani

open Filter Topology

variable {𝕜 κ E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The directions at `k` that keep active every constraint `c i ≤ f i k` which is active at
`k`: the common kernel of the `f i` with `i ∈ TauCeti.activeSet f c k`. For `k` in the polyhedron
`TauCeti.polyhedron f c` and a finite index type `κ`, this is the vector span of the face of the
polyhedron through `k`, by `vectorSpan_polyhedron_inter_setOf_subset_activeSet_eq`. -/
def faceDirection (f : κ → Module.Dual 𝕜 E) (c : κ → 𝕜) (k : E) : Submodule 𝕜 E :=
  ⨅ i ∈ TauCeti.activeSet f c k, LinearMap.ker (f i)

@[simp]
theorem mem_faceDirection {f : κ → Module.Dual 𝕜 E} {c : κ → 𝕜} {k v : E} :
    v ∈ faceDirection f c k ↔ ∀ i, f i k = c i → f i v = 0 := by
  simp [faceDirection]

section Box

variable {a b x v : κ → 𝕜}

/-- The lower and upper coordinate half-spaces cut out the box `Icc a b`. -/
@[simp]
theorem polyhedron_proj_neg_proj_eq_Icc [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    TauCeti.polyhedron (Sum.elim (LinearMap.proj : κ → (κ → 𝕜) →ₗ[𝕜] 𝕜)
      fun i ↦ -LinearMap.proj i) (Sum.elim a fun i ↦ -b i) = Set.Icc a b := by
  ext x
  simp [Sum.forall, Pi.le_def]

/-- A direction of the box face through `x` fixes every coordinate at a bound. -/
@[simp high]
theorem mem_faceDirection_proj_neg_proj :
    v ∈ faceDirection (Sum.elim (LinearMap.proj : κ → (κ → 𝕜) →ₗ[𝕜] 𝕜)
      fun i ↦ -LinearMap.proj i) (Sum.elim a fun i ↦ -b i) x ↔
      ∀ i, x i = a i ∨ x i = b i → v i = 0 := by
  simp only [mem_faceDirection, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.neg_apply, LinearMap.proj_apply, neg_inj, neg_eq_zero]
  constructor
  · rintro ⟨hl, hu⟩ i (hi | hi)
    · exact hl i hi
    · exact hu i hi
  · exact fun h ↦ ⟨fun i hi ↦ h i (.inl hi), fun i hi ↦ h i (.inr hi)⟩

end Box

section Real

variable [Module ℝ E] {f : κ → Module.Dual ℝ E} {c : κ → ℝ}

/-- **The face direction is the direction of the face.** For a point `k` of the polyhedron
`TauCeti.polyhedron f c`, the vector span of the face through `k` — the extreme subset
`TauCeti.polyhedron f c ∩ {x | TauCeti.activeSet f c k ⊆ TauCeti.activeSet f c x}` of
`TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet`, on which the constraints active at
`k` remain active — is the common kernel `faceDirection f c k` of those constraints. The
finiteness of `κ` is needed: it enters through `TauCeti.vectorSpan_setOf_active_eq`. -/
theorem vectorSpan_polyhedron_inter_setOf_subset_activeSet_eq [Finite κ] {k : E}
    (hk : k ∈ TauCeti.polyhedron f c) :
    vectorSpan ℝ (TauCeti.polyhedron f c ∩
        {x | TauCeti.activeSet f c k ⊆ TauCeti.activeSet f c x}) =
      faceDirection f c k := by
  -- Center the constraints at their offsets: `x ↦ c i - f i x` is affine, with linear part
  -- `- f i`, so that `TauCeti.polyhedron f c` is the set where every centered constraint is
  -- nonpositive, and the constraints active at `k` are exactly the centered constraints
  -- vanishing at `k`.
  have hcoe : ∀ i (x : E),
      (AffineMap.const ℝ E (c i) - (f i).toAffineMap) x = c i - f i x := fun i x => by simp
  have h := TauCeti.vectorSpan_setOf_active_eq
    (fun i => AffineMap.const ℝ E (c i) - (f i).toAffineMap) (⊤ : AffineSubspace ℝ E)
    (TauCeti.activeSet f c k) (AffineSubspace.mem_top ℝ E k)
    (fun i hi => by rw [hcoe i, TauCeti.mem_activeSet.1 hi, sub_self])
    (fun i hi => by
      have hlt := TauCeti.lt_of_mem_polyhedron_of_notMem_activeSet hk hi
      rw [hcoe i]
      linarith)
  rw [AffineSubspace.direction_top, top_inf_eq] at h
  have hset : TauCeti.polyhedron f c ∩ {x | TauCeti.activeSet f c k ⊆ TauCeti.activeSet f c x} =
      {x | x ∈ (⊤ : AffineSubspace ℝ E) ∧
        (∀ i, (AffineMap.const ℝ E (c i) - (f i).toAffineMap) x ≤ 0) ∧
        ∀ i ∈ TauCeti.activeSet f c k, (AffineMap.const ℝ E (c i) - (f i).toAffineMap) x = 0} := by
    ext x
    simp [hcoe, TauCeti.mem_polyhedron, TauCeti.mem_activeSet, Set.subset_def, sub_eq_zero,
      @eq_comm ℝ (c _)]
  rw [hset, h]
  -- The linear part of the centered constraint `x ↦ c i - f i x` is `- f i`, whose kernel is
  -- that of `f i`.
  simp only [AffineMap.sub_linear, AffineMap.const_linear, LinearMap.toAffineMap_linear,
    zero_sub, LinearMap.ker_neg, faceDirection]

end Real

section

variable [TopologicalSpace 𝕜] [TopologicalSpace E] {f : κ → Module.Dual 𝕜 E} {c : κ → 𝕜}

/-- A polyhedron cut out by continuous linear forms is closed: it is an intersection of closed
half-spaces. -/
theorem isClosed_polyhedron [LinearOrder 𝕜] [OrderClosedTopology 𝕜]
    (hf : ∀ i, Continuous (f i)) :
    IsClosed (TauCeti.polyhedron f c) := by
  have h : TauCeti.polyhedron f c = ⋂ i, {x | c i ≤ f i x} := by
    ext x
    simp [TauCeti.mem_polyhedron]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le continuous_const (hf i)

/-- **Active sets only shrink nearby.** If the `f i` are continuous at `k`, then near `k` every
active constraint is among those active at `k`: a constraint inactive at `k` has `f i k ≠ c i`,
which persists in a neighbourhood of `k`. -/
theorem eventually_activeSet_subset [T1Space 𝕜] [Finite κ] (k : E)
    (hf : ∀ i, ContinuousAt (f i) k) :
    ∀ᶠ k' in 𝓝 k, TauCeti.activeSet f c k' ⊆ TauCeti.activeSet f c k := by
  have hact : ∀ i, ∀ᶠ k' in 𝓝 k, f i k' = c i → f i k = c i := fun i => by
    by_cases hi : f i k = c i
    · exact Eventually.of_forall fun _ _ => hi
    · exact ((hf i).eventually_ne hi).mono fun _ h' h'' => absurd h'' h'
  filter_upwards [eventually_all.mpr hact] with k' hk' i hi
  exact TauCeti.mem_activeSet.2 (hk' i (TauCeti.mem_activeSet.1 hi))

/-- Near a point `k`, the active constraints are among those active at `k`
(`eventually_activeSet_subset`), so the face directions at `k` are face directions at every
nearby point. -/
theorem eventually_faceDirection_le [T1Space 𝕜] [Finite κ] (k : E)
    (hf : ∀ i, ContinuousAt (f i) k) :
    ∀ᶠ k' in 𝓝 k, faceDirection f c k ≤ faceDirection f c k' := by
  filter_upwards [eventually_activeSet_subset (c := c) k hf] with k' hk'
  exact biInf_mono fun i hi => hk' hi

end

end EpsilonEridani
