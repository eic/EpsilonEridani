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

For a symmetric bilinear form nonpositive on transverse vectors and a nonzero reference scale,
`RegionAssignment.isAdmissible_of_eventually_mem_momentumRoutings` proves admissibility when
every contributing line has its assigned exact scaling and the momenta satisfy the routing
equations for all sufficiently small positive values of the scaling parameter.
`admissibleRegionAssignments` enumerates the admissible assignments from a finite palette
of exponent triples.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge (2011), §§5.5 and 5.8.
-/

public section

open Finset Filter Graph
open scoped Topology

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β Leg : Type*} {G : Graph α β}

/-- A light-cone scaling for each internal edge and external leg of a graph. -/
abbrev RegionAssignment (G : Graph α β) (Leg : Type*) := E(G) ⊕ Leg → Scaling

variable [Fintype E(G)] [Fintype Leg] [DecidableEq E(G)] [DecidableEq Leg]

/-- Each component exponent of a line contributing at a vertex is at least the corresponding
exponent of some other contributing line. The other line may differ across components.
In particular, an isolated vertex satisfies this condition and a vertex with a single
contributing line fails it. -/
def RegionAssignment.IsAdmissible (σ : RegionAssignment G Leg)
    (a : Leg → V(G)) : Prop :=
  ∀ v, ∀ i ∈ vertexLines a v,
    (∃ j ∈ (vertexLines a v).erase i, (σ j).plus ≤ (σ i).plus) ∧
    (∃ j ∈ (vertexLines a v).erase i, (σ j).minus ≤ (σ i).minus) ∧
    (∃ j ∈ (vertexLines a v).erase i, (σ j).transverse ≤ (σ i).transverse)

/-- For each line contributing at a vertex and each component, admissibility requires another
contributing line whose exponent in that component is at most that of the given line. -/
theorem RegionAssignment.isAdmissible_def (σ : RegionAssignment G Leg)
    (a : Leg → V(G)) :
    σ.IsAdmissible a ↔ ∀ v, ∀ i ∈ vertexLines a v,
      (∃ j ∈ (vertexLines a v).erase i, (σ j).plus ≤ (σ i).plus) ∧
      (∃ j ∈ (vertexLines a v).erase i, (σ j).minus ≤ (σ i).minus) ∧
      (∃ j ∈ (vertexLines a v).erase i, (σ j).transverse ≤ (σ i).transverse) :=
  (Iff.rfl)

/-- Admissibility is the componentwise minimum test on the other lines at every vertex. -/
theorem RegionAssignment.isAdmissible_iff (σ : RegionAssignment G Leg)
    (a : Leg → V(G)) :
    σ.IsAdmissible a ↔ ∀ v, ∀ i ∈ vertexLines a v,
      ∃ h : ((vertexLines a v).erase i).Nonempty,
        ((vertexLines a v).erase i).inf' h σ ≤ σ i := by
  rw [σ.isAdmissible_def a]
  refine forall_congr' fun v => forall_congr' fun i => imp_congr_right fun _ => ?_
  simp only [Scaling.le_def, Finset.apply_inf'_eq_inf'_comp _ Scaling.plus Scaling.inf_plus,
    Finset.apply_inf'_eq_inf'_comp _ Scaling.minus Scaling.inf_minus,
    Finset.apply_inf'_eq_inf'_comp _ Scaling.transverse Scaling.inf_transverse,
    Finset.inf'_le_iff, Function.comp_apply]
  exact ⟨fun h => ⟨h.1.imp fun _ hj => hj.1, h⟩, fun ⟨_, h⟩ => h⟩

/-- Finite vertex and line types make the admissibility test decidable, so
`admissibleRegionAssignments` can filter the finite space of assignments. -/
noncomputable instance [Fintype V(G)] (σ : RegionAssignment G Leg) (a : Leg → V(G)) :
    Decidable (σ.IsAdmissible a) := by
  rw [σ.isAdmissible_def a]
  infer_instance

/-- The finite set of admissible assignments with scaling triples drawn from `palette`. -/
noncomputable def admissibleRegionAssignments [Fintype V(G)] (a : Leg → V(G))
    (palette : Finset Scaling) : Finset ((E(G) ⊕ Leg) → palette) := by
  classical
  exact univ.filter fun σ => RegionAssignment.IsAdmissible (fun i => (σ i).val) a

@[simp]
theorem mem_admissibleRegionAssignments [Fintype V(G)] {a : Leg → V(G)}
    {palette : Finset Scaling} {σ : (E(G) ⊕ Leg) → palette} :
    σ ∈ admissibleRegionAssignments a palette ↔
      RegionAssignment.IsAdmissible (fun i => (σ i).val) a := by
  simp [admissibleRegionAssignments]

variable [DecidableEq V(G)] {M : Type*} [AddCommGroup M] [Module ℝ M] {B : LinearMap.BilinForm ℝ M}
  {L : B.LightConeBasis} {Q : ℝ} {a : Leg → V(G)} {o : G.Orientation}
  {σ : RegionAssignment G Leg} {k : ℝ → E(G) → M} {p : ℝ → Leg → M}

/-- Momentum conservation forces admissibility for an assignment realized by exact scalings.
Only eventual routing, for sufficiently small positive values of the parameter, is needed. -/
theorem RegionAssignment.isAdmissible_of_eventually_mem_momentumRoutings
    (hB : B.IsSymm) (htr : ∀ w ∈ L.transverse, B w w ≤ 0) (hQ : Q ≠ 0)
    (hr : ∀ᶠ lam in 𝓝[>] 0, k lam ∈ momentumRoutings ℤ o a (p lam))
    (hs : ∀ i, (∃ v, i ∈ vertexLines a v) →
      HasScaling L (σ i) Q (fun lam => Sum.elim (k lam) (p lam) i)) :
    σ.IsAdmissible a := by
  refine (σ.isAdmissible_iff a).mpr ?_
  intro v i hi
  let signed (j : E(G) ⊕ Leg) (lam : ℝ) :=
    vertexLineSign a o v j • Sum.elim (k lam) (p lam) j
  have hscale (j : E(G) ⊕ Leg) (hj : j ∈ vertexLines a v) :
      HasScaling L (σ j) Q (signed j) := by
    have h := hs j ⟨v, hj⟩
    rcases vertexLineSign_eq_one_or_eq_neg_one_of_mem_vertexLines (o := o) hj with hsign | hsign
    · simpa [signed, hsign] using h
    · simpa [signed, hsign, Pi.neg_def] using h.neg
  have hzero : (fun lam => ∑ j ∈ vertexLines a v, signed j lam) =ᶠ[𝓝[>] 0] 0 :=
    hr.mono fun _ hlam => sum_vertexLines_zsmul_eq_zero hlam v
  have hne := (hscale i hi).nonempty_erase_of_eventually_sum_eq_zero hi hzero hQ
  exact ⟨hne, (hscale i hi).inf'_erase_le_of_eventually_sum_eq_zero hB htr hi hne
    (fun j hj => (hscale j (Finset.mem_of_mem_erase hj)).hasScalingLE) hzero hQ⟩

end EpsilonEridani.QFT.PerturbationTheory.Infrared
