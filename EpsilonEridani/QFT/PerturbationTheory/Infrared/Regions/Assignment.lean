/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.MomentumRouting.Basic
public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Regions.Scaling

/-!
# Admissible scaling assignments on Feynman graphs

A region assignment labels internal edges and external legs by light-cone exponent triples.
Momentum conservation requires the smallest exponent of each component at a vertex to occur
at least twice among the lines contributing to that vertex's conservation equation. An
internal self-loop has zero net incidence, so its scaling does not enter that equation.

The necessity theorem uses the signed conservation law of
`FeynmanIntegrals.sum_edgeDifferential_smul_add_sum_smul_eq_zero` and the componentwise
finite-sum bound for `HasScalingLE`. It applies to exact scalings of the momentum families
as the positive scaling parameter tends to zero.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge (2011), §§5.5 and 5.8.
-/

public section

open Finset Filter Graph
open scoped Topology

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β Leg : Type*} {G : Graph α β} [DecidableEq V(G)]

/-- A light-cone scaling for each internal edge and external leg of a graph. -/
abbrev RegionAssignment (G : Graph α β) (Leg : Type*) := E(G) ⊕ Leg → Scaling

/-- The signed incidence in the conservation equation at `v`. External momenta are taken
outgoing, so an external leg contributes with coefficient one at its attachment vertex. -/
def vertexLineSign (a : Leg → V(G)) (o : G.Orientation) (v : V(G)) : E(G) ⊕ Leg → ℤ :=
  Sum.elim (edgeDifferential o.tail o.head fun w => if w = v then 1 else 0)
    (fun l => if a l = v then 1 else 0)

@[simp]
theorem vertexLineSign_inl (a : Leg → V(G)) (o : G.Orientation) (v : V(G)) (e : E(G)) :
    vertexLineSign a o v (.inl e) = (if o.tail e = v then 1 else 0) -
      (if o.head e = v then 1 else 0) := by
  simp [vertexLineSign]

@[simp]
theorem vertexLineSign_inr (a : Leg → V(G)) (o : G.Orientation) (v : V(G)) (l : Leg) :
    vertexLineSign a o v (.inr l) = if a l = v then 1 else 0 :=
  (rfl)

variable [Fintype E(G)] [Fintype Leg]

/-- The lines appearing with nonzero coefficient in the conservation equation at a vertex. -/
def vertexLines (a : Leg → V(G)) (o : G.Orientation) (v : V(G)) : Finset (E(G) ⊕ Leg) :=
  univ.filter fun i => vertexLineSign a o v i ≠ 0

@[simp]
theorem mem_vertexLines_inl {a : Leg → V(G)} {o : G.Orientation} {v : V(G)} {e : E(G)} :
    Sum.inl e ∈ vertexLines a o v ↔ ¬ (o.tail e = v ↔ o.head e = v) := by
  by_cases ht : o.tail e = v <;> by_cases hh : o.head e = v <;> simp [vertexLines, ht, hh]

@[simp]
theorem mem_vertexLines_inr {a : Leg → V(G)} {o : G.Orientation} {v : V(G)} {l : Leg} :
    Sum.inr l ∈ vertexLines a o v ↔ a l = v := by
  by_cases h : a l = v <;> simp [vertexLines, h]

variable [DecidableEq E(G)] [DecidableEq Leg]

/-- Each component exponent of a line contributing at a vertex is at least the corresponding
exponent of some other contributing line. The other line may differ across components.
In particular, an isolated vertex satisfies this condition and a vertex with a single
contributing line fails it. -/
def RegionAssignment.IsAdmissible (σ : RegionAssignment G Leg)
    (a : Leg → V(G)) (o : G.Orientation) : Prop :=
  ∀ v, ∀ i ∈ vertexLines a o v,
    (∃ j ∈ (vertexLines a o v).erase i, (σ j).plus ≤ (σ i).plus) ∧
    (∃ j ∈ (vertexLines a o v).erase i, (σ j).minus ≤ (σ i).minus) ∧
    (∃ j ∈ (vertexLines a o v).erase i, (σ j).transverse ≤ (σ i).transverse)

/-- The vertexwise test for admissibility in terms of comparisons of individual exponents. -/
theorem RegionAssignment.isAdmissible_def (σ : RegionAssignment G Leg)
    (a : Leg → V(G)) (o : G.Orientation) :
    σ.IsAdmissible a o ↔ ∀ v, ∀ i ∈ vertexLines a o v,
      (∃ j ∈ (vertexLines a o v).erase i, (σ j).plus ≤ (σ i).plus) ∧
      (∃ j ∈ (vertexLines a o v).erase i, (σ j).minus ≤ (σ i).minus) ∧
      (∃ j ∈ (vertexLines a o v).erase i, (σ j).transverse ≤ (σ i).transverse) :=
  (Iff.rfl)

/-- Admissibility is the componentwise minimum test on the other lines at every vertex. -/
theorem RegionAssignment.isAdmissible_iff (σ : RegionAssignment G Leg)
    (a : Leg → V(G)) (o : G.Orientation) :
    σ.IsAdmissible a o ↔ ∀ v, ∀ i ∈ vertexLines a o v,
      ∃ h : ((vertexLines a o v).erase i).Nonempty,
        ((vertexLines a o v).erase i).inf' h σ ≤ σ i := by
  rw [σ.isAdmissible_def a o]
  refine forall_congr' fun v => forall_congr' fun i => imp_congr_right fun _ => ?_
  simp only [Scaling.le_def, Finset.apply_inf'_eq_inf'_comp _ Scaling.plus Scaling.inf_plus,
    Finset.apply_inf'_eq_inf'_comp _ Scaling.minus Scaling.inf_minus,
    Finset.apply_inf'_eq_inf'_comp _ Scaling.transverse Scaling.inf_transverse,
    Finset.inf'_le_iff, Function.comp_apply]
  exact ⟨fun h => ⟨h.1.imp fun _ hj => hj.1, h⟩, fun ⟨_, h⟩ => h⟩

noncomputable instance [Fintype V(G)] (σ : RegionAssignment G Leg) (a : Leg → V(G))
    (o : G.Orientation) : Decidable (σ.IsAdmissible a o) := by
  rw [σ.isAdmissible_def a o]
  infer_instance

/-- The finite set of admissible assignments with scaling triples drawn from `palette`. -/
noncomputable def admissibleRegionAssignments [Fintype V(G)] (a : Leg → V(G)) (o : G.Orientation)
    (palette : Finset Scaling) : Finset ((E(G) ⊕ Leg) → palette) := by
  classical
  exact univ.filter fun σ => RegionAssignment.IsAdmissible (fun i => (σ i).val) a o

@[simp]
theorem mem_admissibleRegionAssignments [Fintype V(G)] {a : Leg → V(G)} {o : G.Orientation}
    {palette : Finset Scaling} {σ : (E(G) ⊕ Leg) → palette} :
    σ ∈ admissibleRegionAssignments a o palette ↔
      RegionAssignment.IsAdmissible (fun i => (σ i).val) a o := by
  simp [admissibleRegionAssignments]

omit [DecidableEq E(G)] [DecidableEq Leg] in
private theorem vertexLineSign_eq_one_or_eq_neg_one {a : Leg → V(G)} {o : G.Orientation}
    {v : V(G)} {i : E(G) ⊕ Leg} (hi : i ∈ vertexLines a o v) :
    vertexLineSign a o v i = 1 ∨ vertexLineSign a o v i = -1 := by
  cases i with
  | inl e =>
    by_cases ht : o.tail e = v <;> by_cases hh : o.head e = v <;> simp_all
  | inr l => simp_all

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {B : LinearMap.BilinForm ℝ M}
  {L : B.LightConeBasis} {Q : ℝ} {a : Leg → V(G)} {o : G.Orientation}
  {σ : RegionAssignment G Leg} {k : ℝ → E(G) → M} {p : ℝ → Leg → M}

omit [DecidableEq E(G)] [DecidableEq Leg] [Module ℝ M] in
private theorem sum_vertexLines_zsmul_eq_zero {k₀ : E(G) → M} {p₀ : Leg → M}
    (hr : k₀ ∈ momentumRoutings ℤ o a p₀) (v : V(G)) :
    ∑ i ∈ vertexLines a o v, vertexLineSign a o v i • Sum.elim k₀ p₀ i = 0 := by
  have heq : ∑ i ∈ vertexLines a o v, vertexLineSign a o v i • Sum.elim k₀ p₀ i =
      ∑ i : E(G) ⊕ Leg, vertexLineSign a o v i • Sum.elim k₀ p₀ i := by
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro i _ hi
    have hz : vertexLineSign a o v i = 0 := by simpa [vertexLines] using hi
    rw [hz, zero_smul]
  rw [heq, Fintype.sum_sum_type]
  simpa [edgeDifferential_apply] using
    sum_edgeDifferential_smul_add_sum_smul_eq_zero hr (fun w => if w = v then 1 else 0)

/-- Momentum conservation forces admissibility for an assignment realized by exact scalings.
Only eventual routing, for sufficiently small positive values of the parameter, is needed. -/
theorem RegionAssignment.isAdmissible_of_eventually_mem_momentumRoutings
    (hB : B.IsSymm) (htr : ∀ w ∈ L.transverse, B w w ≤ 0) (hQ : Q ≠ 0)
    (hr : ∀ᶠ lam in 𝓝[>] 0, k lam ∈ momentumRoutings ℤ o a (p lam))
    (hs : ∀ i, (∃ v, i ∈ vertexLines a o v) →
      HasScaling L (σ i) Q (fun lam => Sum.elim (k lam) (p lam) i)) :
    σ.IsAdmissible a o := by
  refine (σ.isAdmissible_iff a o).mpr ?_
  intro v i hi
  let signed (j : E(G) ⊕ Leg) (lam : ℝ) :=
    vertexLineSign a o v j • Sum.elim (k lam) (p lam) j
  have hscale (j : E(G) ⊕ Leg) (hj : j ∈ vertexLines a o v) :
      HasScaling L (σ j) Q (signed j) := by
    have h := hs j ⟨v, hj⟩
    rcases vertexLineSign_eq_one_or_eq_neg_one hj with hsign | hsign
    · simpa [signed, hsign] using h
    · simpa [signed, hsign, Pi.neg_def] using h.neg
  have hzero : (fun lam => ∑ j ∈ vertexLines a o v, signed j lam) =ᶠ[𝓝[>] 0] 0 :=
    hr.mono fun _ hlam => sum_vertexLines_zsmul_eq_zero hlam v
  have hne : ((vertexLines a o v).erase i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff,
      or_iff_right (Finset.ne_empty_of_mem hi)] at h
    exact (hscale i hi).not_eventuallyEq_zero hQ (by simpa [h] using hzero)
  exact ⟨hne, (hscale i hi).inf'_erase_le_of_eventually_sum_eq_zero hB htr hi hne
    (fun j hj => (hscale j (Finset.mem_of_mem_erase hj)).hasScalingLE) hzero hQ⟩

end EpsilonEridani.QFT.PerturbationTheory.Infrared
