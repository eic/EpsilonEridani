/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import EpsilonEridani.Mathematics.Analysis.Convex.Polyhedron.Direction
import EpsilonEridani.Mathematics.LinearAlgebra.Alternative.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Deformation directions of an integration contour

Let `K` be a closed subset of a finite-dimensional real vector space `E`, and let `D j`,
for `j` in a finite index type, be real functions on `E`: the denominators of an integrand
`N / ∏ j, (D j + i ε) ^ (a j)` integrated over `K`. The contour-deformation argument for such
integrals displaces the integration domain to `k ↦ k + i t v k`, for small `t > 0`, along a
vector field `v` which points, at every `k ∈ K`, into the region where each vanishing `D j`
acquires a positive imaginary part, and which is tangent to the boundary of `K`. Writing `S k`
for the directions tangent to the boundary stratum of `K` through `k`, the condition on `v` at
`k` is that `v k` lies in

`admissibleDirections D S k = {v ∈ S k | ∀ j, D j k = 0 → 0 < fderiv ℝ (D j) k v}`.

This file proves the two facts that reduce the existence of such a vector field to a pointwise
statement about the denominators.

* At one point, the set `admissibleDirections D S k` is nonempty exactly when the Landau
  equations have no solution there: there are no multipliers `α j ≥ 0`, not all zero, with
  `α j * D j k = 0` for each `j` and `∑ j, α j • fderiv ℝ (D j) k` vanishing on `S k`. This is the
  theorem of alternatives `EpsilonEridani.exists_mem_forall_apply_pos_iff` applied to the
  gradients of the denominators vanishing at `k`. For `S k = ⊤` and `D j = -g j` it is the case
  without equality constraints of the dual form of the Mangasarian–Fromovitz condition,
  `TauCeti.NonlinearProgramming.mfcq_iff_forall_eq_zero_of_sum_smul_fderiv_eq_zero`. That form
  takes the tangent space as the common kernel of the derivatives of finitely many equality
  constraints with linearly independent derivatives. In finite dimension every subspace `S k`
  has such a presentation (a basis of its annihilator), but this file does not choose one, and
  its pointwise statement also covers subspaces of infinite codimension in an
  infinite-dimensional `E`.
* Local to global: if `admissibleDirections D S k` is nonempty at every `k ∈ K`, then there is a
  smooth vector field `v : E → E` with `v k ∈ admissibleDirections D S k` for all `k ∈ K`. A
  direction admissible at `k` stays admissible at nearby points of `K` (the vanishing
  denominators near `k` are among those vanishing at `k`, and the strict inequalities persist by
  continuity of the derivatives), and the sets of admissible directions are convex, so the local
  constant choices are glued by a smooth partition of unity.

For the second step the tangent spaces must not shrink as one moves away from a point:
`S k ≤ S k'` for `k'` near `k` in `K`. This holds when `K` is a polyhedron
`TauCeti.polyhedron f c = {k | ∀ i, c i ≤ f i k}` with finitely many constraints and `S k` is
the space `faceDirection f c k` of directions along which every constraint active at `k`
stays active: that space is the direction of the face of the polyhedron through `k`
(`vectorSpan_polyhedron_inter_setOf_subset_activeSet_eq`), and it does not shrink near `k`
because the constraints inactive at `k` stay inactive nearby
(`eventually_faceDirection_le`); both are in
`EpsilonEridani.Mathematics.Analysis.Convex.Polyhedron.Direction`. The gluing theorem for
this case is `exists_contDiff_forall_mem_admissibleDirections_faceDirection`, with no
hypotheses on `K` or `S` left over. The simplex of Feynman parameters is of this form.

## Main definitions

* `EpsilonEridani.admissibleDirections D S k`: the directions in `S k` along which every
  denominator vanishing at `k` increases.

## Main results

* `EpsilonEridani.admissibleDirections_nonempty_iff`: admissible directions exist at `k` exactly
  when the Landau equations have no solution at `k`.
* `EpsilonEridani.eventually_mem_admissibleDirections`: a direction admissible at `k` is
  admissible at all points of `K` near `k`.
* `EpsilonEridani.exists_contDiff_forall_mem_admissibleDirections`: pointwise admissible
  directions on a closed set `K` glue to a smooth vector field.
* `EpsilonEridani.exists_contDiff_forall_mem_admissibleDirections_faceDirection`: the same on a
  polyhedron with finitely many constraints, tangent to its faces.

## References

* R. J. Eden, P. V. Landshoff, D. I. Olive and J. C. Polkinghorne, *The Analytic S-Matrix*,
  Cambridge University Press (1966), §2.1.
* G. Sterman, *An Introduction to Quantum Field Theory*, Cambridge University Press (1993),
  §13.1.
* The gluing step is Mathlib's `exists_contMDiffMap_forall_mem_convex_of_local_const`.
-/

public section

namespace EpsilonEridani

open Filter Set Topology
open scoped ContDiff Manifold

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Admissible

/-- The directions at `k` in which the contour may be displaced: the vectors `v` of the
tangent space `S k` along which every denominator `D j` vanishing at `k` has positive
derivative. -/
def admissibleDirections (D : ι → E → ℝ) (S : E → Submodule ℝ E) (k : E) : Set E :=
  {v | v ∈ S k ∧ ∀ j, D j k = 0 → 0 < fderiv ℝ (D j) k v}

variable {D : ι → E → ℝ} {S : E → Submodule ℝ E} {k v : E}

@[simp]
theorem mem_admissibleDirections :
    v ∈ admissibleDirections D S k ↔ v ∈ S k ∧ ∀ j, D j k = 0 → 0 < fderiv ℝ (D j) k v :=
  (Iff.rfl)

theorem convex_admissibleDirections (D : ι → E → ℝ) (S : E → Submodule ℝ E) (k : E) :
    Convex ℝ (admissibleDirections D S k) := by
  have : admissibleDirections D S k =
      (S k : Set E) ∩ ⋂ j, ⋂ (_ : D j k = 0), {v | 0 < fderiv ℝ (D j) k v} := by
    ext v
    simp
  rw [this]
  exact (S k).convex.inter <| convex_iInter fun j => convex_iInter fun _ =>
    convex_halfSpace_gt (fderiv ℝ (D j) k).isLinear 0

/-- **The Landau equations as the obstruction to deforming a contour.** At a point `k`, some
direction in `S k` increases every denominator vanishing at `k` exactly when the Landau equations
have no solution at `k`: every family of multipliers `α j ≥ 0` with `α j * D j k = 0` for each
`j` and `∑ j, α j * fderiv ℝ (D j) k v = 0` for all `v ∈ S k` is zero. -/
theorem admissibleDirections_nonempty_iff [Fintype ι] :
    (admissibleDirections D S k).Nonempty ↔
      ∀ α : ι → ℝ, 0 ≤ α → (∀ j, α j * D j k = 0) →
        (∀ v ∈ S k, ∑ j, α j * fderiv ℝ (D j) k v = 0) → α = 0 := by
  classical
  constructor
  · rintro ⟨v, hvS, hv⟩ α hα hαD hαS
    -- Evaluated at `v`, the multiplier relation is a vanishing sum of nonnegative terms.
    have hterm : ∀ j, 0 ≤ α j * fderiv ℝ (D j) k v := fun j => by
      by_cases hj : D j k = 0
      · exact mul_nonneg (hα j) (hv j hj).le
      · simp [(mul_eq_zero.mp (hαD j)).resolve_right hj]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).mp (hαS v hvS)
    funext j
    by_cases hj : D j k = 0
    · exact (mul_eq_zero.mp (hzero j (Finset.mem_univ j))).resolve_right (hv j hj).ne'
    · exact (mul_eq_zero.mp (hαD j)).resolve_right hj
  · intro H
    -- Apply the theorem of alternatives to the gradients of the vanishing denominators.
    obtain ⟨v, hvS, hv⟩ := (exists_mem_forall_apply_pos_iff
      (fun j : {j // D j k = 0} => (fderiv ℝ (D j) k : E →ₗ[ℝ] ℝ)) (S k)).mpr <| by
        intro x hx hxS
        let α : ι → ℝ := fun j => if h : D j k = 0 then x ⟨j, h⟩ else 0
        have hsum : ∀ w, ∑ j, α j * fderiv ℝ (D j) k w =
            (∑ j : {j // D j k = 0}, x j • (fderiv ℝ (D j) k : E →ₗ[ℝ] ℝ)) w := fun w => by
          rw [LinearMap.sum_apply]
          refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_).symm
          · intro j hj
            have h : D j k ≠ 0 := fun h => hj ⟨⟨j, h⟩, rfl⟩
            simp [α, h]
          · intro j
            simp [α, j.property]
        have hα := H α (fun j => by
            by_cases h : D j k = 0
            · simpa [α, h] using hx ⟨j, h⟩
            · simp [α, h])
          (fun j => by by_cases h : D j k = 0 <;> simp [α, h])
          (fun w hw => (hsum w).trans (hxS w hw))
        funext j
        simpa [α, j.property] using congr_fun hα j.val
    exact ⟨v, hvS, fun j hj => hv ⟨j, hj⟩⟩

/-- **Admissibility is an open condition along `K`.** If the denominators and their derivatives
are continuous at `k` within `K`, and the tangent spaces `S` do not shrink near `k`, then a
direction admissible at `k` is admissible at every point of `K` near `k`. -/
theorem eventually_mem_admissibleDirections [Finite ι] {K : Set E}
    (hD : ∀ j, ContinuousWithinAt (D j) K k)
    (hD' : ∀ j, ContinuousWithinAt (fderiv ℝ (D j)) K k)
    (hS : ∀ᶠ k' in 𝓝[K] k, S k ≤ S k') (hv : v ∈ admissibleDirections D S k) :
    ∀ᶠ k' in 𝓝[K] k, v ∈ admissibleDirections D S k' := by
  simp only [mem_admissibleDirections, eventually_and, eventually_all] at hv ⊢
  refine ⟨hS.mono fun k' hk' => hk' hv.1, fun j => ?_⟩
  by_cases hj : D j k = 0
  · -- The derivative along `v` stays positive near `k`.
    have hcont : ContinuousWithinAt (fun k' => fderiv ℝ (D j) k' v) K k :=
      (hD' j).clm_apply continuousWithinAt_const
    exact (continuousWithinAt_const.eventually_lt hcont (hv.2 j hj)).mono fun _ h _ => h
  · -- A denominator not vanishing at `k` does not vanish near `k`.
    exact ((hD j).eventually_ne hj).mono fun _ h h' => absurd h' h

/-- **Local to global for deformation directions.** If every point of a closed set `K` has an
admissible direction, the denominators are continuous with continuous derivatives on `K`, and
the tangent spaces `S` do not shrink near points of `K`, then there is a smooth vector field
whose value at every point of `K` is admissible there. -/
theorem exists_contDiff_forall_mem_admissibleDirections [Finite ι] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsClosed K) (hD : ∀ j, ContinuousOn (D j) K)
    (hD' : ∀ j, ContinuousOn (fderiv ℝ (D j)) K) (hS : ∀ k ∈ K, ∀ᶠ k' in 𝓝[K] k, S k ≤ S k')
    (hne : ∀ k ∈ K, (admissibleDirections D S k).Nonempty) :
    ∃ v : E → E, ContDiff ℝ ∞ v ∧ ∀ k ∈ K, v k ∈ admissibleDirections D S k := by
  -- Off `K` every direction is allowed.
  let t : E → Set E := fun k => ⋂ (_ : k ∈ K), admissibleDirections D S k
  have hloc : ∀ k, ∃ c : E, ∀ᶠ k' in 𝓝 k, c ∈ t k' := fun k => by
    by_cases hk : k ∈ K
    · obtain ⟨c, hc⟩ := hne k hk
      have h := eventually_mem_admissibleDirections (fun j => hD j k hk) (fun j => hD' j k hk)
        (hS k hk) hc
      exact ⟨c, (eventually_nhdsWithin_iff.mp h).mono fun _ h' => mem_iInter.mpr h'⟩
    · exact ⟨0, eventually_of_mem (hK.isOpen_compl.mem_nhds hk) fun k' hk' =>
        mem_iInter.mpr fun h => absurd h hk'⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, E) (n := ⊤)
    (fun k => convex_iInter fun _ => convex_admissibleDirections D S k) hloc
  exact ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, fun k hk => mem_iInter.mp (hg k) hk⟩

/-- **Local to global on a polyhedron.** On the polyhedron `TauCeti.polyhedron f c` cut out by
finitely many constraints `c i ≤ f i k`, with the tangent space at `k` the direction
`faceDirection f c k` of the face through `k`, pointwise admissible directions glue to a smooth
vector field tangent to the faces. The polyhedron is closed and its face directions do not
shrink nearby (`eventually_faceDirection_le`), so only the hypotheses on the denominators
remain. -/
theorem exists_contDiff_forall_mem_admissibleDirections_faceDirection {κ : Type*} [Finite ι]
    [Finite κ] [FiniteDimensional ℝ E] {f : κ → Module.Dual ℝ E} {c : κ → ℝ}
    (hD : ∀ j, ContinuousOn (D j) (TauCeti.polyhedron f c))
    (hD' : ∀ j, ContinuousOn (fderiv ℝ (D j)) (TauCeti.polyhedron f c))
    (hne : ∀ k ∈ TauCeti.polyhedron f c,
      (admissibleDirections D (faceDirection f c) k).Nonempty) :
    ∃ v : E → E, ContDiff ℝ ∞ v ∧
      ∀ k ∈ TauCeti.polyhedron f c, v k ∈ admissibleDirections D (faceDirection f c) k := by
  have hf : ∀ i, Continuous (f i) := fun i => LinearMap.continuous_of_finiteDimensional (f i)
  have hK : IsClosed (TauCeti.polyhedron f c) := by
    have h : TauCeti.polyhedron f c = ⋂ i, {x | c i ≤ f i x} := by
      ext x
      simp [TauCeti.mem_polyhedron]
    rw [h]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hf i)
  exact exists_contDiff_forall_mem_admissibleDirections hK hD hD'
    (fun k _ => nhdsWithin_le_nhds (eventually_faceDirection_le k fun i => (hf i).continuousAt))
    hne

end Admissible

end EpsilonEridani
