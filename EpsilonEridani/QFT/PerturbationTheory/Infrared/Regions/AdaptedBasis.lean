/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.LoopMomentum
public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Regions.Assignment

/-!
# Scaling reconstruction in an adapted loop-momentum basis

A spanning forest supplies a loop-momentum basis: the independent internal coordinates are the
momenta on the edges outside the forest. Each internal momentum is a signed sum of these
coordinates and external momenta, via the fundamental cycles and cuts in
`FeynmanIntegrals.eq_loopRouting_add_treeRouting`.

For each edge and each light-cone component, a unique smallest exponent among the terms with
nonzero coefficient makes the minimum sharp. The minimizing term can differ across components.
Under this condition, the basis and external scalings extend uniquely to the exact scalings of
the routed momenta, and the extension passes the vertex admissibility test.
-/

public section

open Finset Filter Graph
open scoped Topology

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

namespace RegionAssignment

variable {α β Leg : Type*} {G : Graph α β} {T : Set β}
variable [Fintype E(G)] [DecidableEq V(G)]

variable (o : G.Orientation) (hT : G.IsSpanningForest T) (a : Leg → V(G))

variable [Fintype (E(G) \ T : Set β)] [Fintype Leg]

/-- The forest basis is adapted to the independent scalings when each edge and each component
has a unique smallest exponent among its nonzero terms. -/
def IsLoopBasisAdapted (σ : (E(G) \ T : Set β) ⊕ Leg → Scaling) : Prop := by
  classical
  exact ∀ e, let S := loopBasisSupport o hT a e
    (∃ i ∈ S, ∀ j ∈ S.erase i, (σ i).plus < (σ j).plus) ∧
    (∃ i ∈ S, ∀ j ∈ S.erase i, (σ i).minus < (σ j).minus) ∧
    (∃ i ∈ S, ∀ j ∈ S.erase i, (σ i).transverse < (σ j).transverse)

/-- The adaptation test in terms of strict inequalities on each routing support. -/
theorem isLoopBasisAdapted_def {σ : (E(G) \ T : Set β) ⊕ Leg → Scaling} :
    IsLoopBasisAdapted o hT a σ ↔
      open Classical in
      ∀ e, let S := loopBasisSupport o hT a e
        (∃ i ∈ S, ∀ j ∈ S.erase i, (σ i).plus < (σ j).plus) ∧
        (∃ i ∈ S, ∀ j ∈ S.erase i, (σ i).minus < (σ j).minus) ∧
        (∃ i ∈ S, ∀ j ∈ S.erase i, (σ i).transverse < (σ j).transverse) := (Iff.rfl)

variable {o hT a} {σ : (E(G) \ T : Set β) ⊕ Leg → Scaling}

/-- An adapted basis has at least one source for every internal edge. -/
theorem IsLoopBasisAdapted.nonempty_support (h : IsLoopBasisAdapted o hT a σ) (e : E(G)) :
    (loopBasisSupport o hT a e).Nonempty :=
  (((isLoopBasisAdapted_def o hT a).mp h e).1).imp fun _ hi => hi.1

/-- Extend the independent scalings by taking the componentwise minimum on each edge's support. -/
noncomputable def IsLoopBasisAdapted.extend (h : IsLoopBasisAdapted o hT a σ) :
    RegionAssignment G Leg :=
  Sum.elim (fun e => (loopBasisSupport o hT a e).inf' (h.nonempty_support e) σ)
    (fun l => σ (.inr l))

@[simp]
theorem IsLoopBasisAdapted.extend_inl (h : IsLoopBasisAdapted o hT a σ) (e : E(G)) :
    h.extend (.inl e) = (loopBasisSupport o hT a e).inf' (h.nonempty_support e) σ := (rfl)

@[simp]
theorem IsLoopBasisAdapted.extend_inr (h : IsLoopBasisAdapted o hT a σ) (l : Leg) :
    h.extend (.inr l) = σ (.inr l) := (rfl)

/-- The full assignment recovers the original scaling on each edge outside the forest. -/
@[simp]
theorem IsLoopBasisAdapted.extend_chord (h : IsLoopBasisAdapted o hT a σ) (i : (E(G) \ T : Set β)) :
    h.extend (.inl (Set.inclusion Set.sdiff_subset i)) = σ (.inl i) := by
  simp

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {B : LinearMap.BilinForm ℝ M}
variable {L : B.LightConeBasis} {Q : ℝ} {k : ℝ → E(G) → M} {p : ℝ → Leg → M}

/-- An adapted basis with exact independent scalings gives the exact scaling of every line
of an eventually conserved routing. -/
theorem IsLoopBasisAdapted.hasScaling_extend (h : IsLoopBasisAdapted o hT a σ)
    (hB : B.IsSymm) (htr : ∀ w ∈ L.transverse, B w w ≤ 0)
    (hr : ∀ᶠ lam in 𝓝[>] 0, k lam ∈ momentumRoutings ℤ o a (p lam))
    (hs : ∀ i, HasScaling L (σ i) Q
      (fun lam => Sum.elim (k lam ∘ Set.inclusion Set.sdiff_subset) (p lam) i))
    (i : E(G) ⊕ Leg) :
    HasScaling L (h.extend i) Q (fun lam => Sum.elim (k lam) (p lam) i) := by
  classical
  cases i with
  | inr l => simpa using hs (.inr l)
  | inl e =>
    obtain ⟨hp, hm, ht⟩ := (isLoopBasisAdapted_def o hT a).mp h e
    let term (j : (E(G) \ T : Set β) ⊕ Leg) (lam : ℝ) :=
      loopBasisCoefficient o hT a e j •
        Sum.elim (k lam ∘ Set.inclusion Set.sdiff_subset) (p lam) j
    rw [h.extend_inl]
    refine HasScaling.congr'
      (HasScaling.sum_of_strict_min hB htr (h.nonempty_support e) (k := term) ?_ hp hm ht) ?_
    · intro i hi
      have hc : (loopBasisCoefficient o hT a e i : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr ((mem_loopBasisSupport o hT a).mp hi)
      refine ((hs i).const_smul hc).congr' (.of_forall fun lam => ?_)
      simp only [term, Pi.smul_apply, Int.cast_smul_eq_zsmul]
    · exact hr.mono fun lam hlam => (eq_sum_loopBasisSupport hlam e).symm

/-- For an eventually conserved routing with exact scalings the extension is admissible. -/
theorem IsLoopBasisAdapted.isAdmissible_extend [DecidableEq E(G)] [DecidableEq Leg]
    (h : IsLoopBasisAdapted o hT a σ)
    (hB : B.IsSymm) (htr : ∀ w ∈ L.transverse, B w w ≤ 0) (hQ : Q ≠ 0)
    (hr : ∀ᶠ lam in 𝓝[>] 0, k lam ∈ momentumRoutings ℤ o a (p lam))
    (hs : ∀ i, HasScaling L (σ i) Q
      (fun lam => Sum.elim (k lam ∘ Set.inclusion Set.sdiff_subset) (p lam) i)) :
    h.extend.IsAdmissible a := by
  classical
  exact RegionAssignment.isAdmissible_of_eventually_mem_momentumRoutings hB htr hQ hr
    fun i _ => h.hasScaling_extend hB htr hr hs i

/-- The extension from an adapted basis is the unique exact scaling assignment for the
routing at a nonzero reference scale. -/
theorem IsLoopBasisAdapted.hasScaling_iff_eq_extend (h : IsLoopBasisAdapted o hT a σ)
    (hB : B.IsSymm) (htr : ∀ w ∈ L.transverse, B w w ≤ 0) (hQ : Q ≠ 0)
    (hr : ∀ᶠ lam in 𝓝[>] 0, k lam ∈ momentumRoutings ℤ o a (p lam))
    (hs : ∀ i, HasScaling L (σ i) Q
      (fun lam => Sum.elim (k lam ∘ Set.inclusion Set.sdiff_subset) (p lam) i))
    {τ : RegionAssignment G Leg} :
    (∀ i, HasScaling L (τ i) Q (fun lam => Sum.elim (k lam) (p lam) i)) ↔ τ = h.extend := by
  refine ⟨fun hτ => funext fun i => (hτ i).unique (h.hasScaling_extend hB htr hr hs i) hQ, ?_⟩
  rintro rfl
  exact h.hasScaling_extend hB htr hr hs

end RegionAssignment

end EpsilonEridani.QFT.PerturbationTheory.Infrared
