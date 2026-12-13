/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.PhysicalRegion
/-!

# Target-elastic and target-dissociative diffractive events

In a diffractive event `e(k) + p(P) → e(k') + X + Y(P')` the target-side system `Y` is either
the target itself, scattered elastically and on shell with `M_Y = M`, or a dissociated system of
invariant mass `M_Y > M`. The physical region `physicalRegion g M M_Y` fixes the target-side
mass; this file assembles these regions over all target-side masses and splits the result
according to the two possibilities.

* `diffractiveRegion g M` is the union over all target-side masses of the physical regions for a
  target of mass `M` (`mem_diffractiveRegion_iff`); an event lies in it exactly when it lies in
  the physical region for its own target-side mass `targetSideMass g K = √(M_Y²)`
  (`mem_diffractiveRegion_iff_mem_physicalRegion_targetSideMass`), and on it `M ≤ M_Y`
  (`le_targetSideMass_of_mem_diffractiveRegion`).
* `targetDissociativeRegion g M` is the part of it with `M² < M_Y²`.

The diffractive region is the disjoint union of the target-elastic region
`physicalRegion g M M` and the target-dissociative region
(`physicalRegion_union_targetDissociativeRegion`,
`disjoint_physicalRegion_targetDissociativeRegion`). For a target of non-negative mass the two
parts are cut out of the diffractive region by `M_Y ≤ M` and `M < M_Y` respectively
(`targetSideMass_le_iff_mem_physicalRegion_self`,
`mem_targetDissociativeRegion_iff_lt_targetSideMass`), which is how the dissociation bound
`M_Y ≤ M_Y^max` of a cross section recovers the target-elastic case at `M_Y^max = M`.

## References

* G. Wolf, *Review of high energy diffraction in real and virtual photon proton scattering at
  HERA*, Rept. Prog. Phys. **73** (2010) 116202, §2.
* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, §2.

-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive
namespace Kinematics

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} {M : ℝ} {K : DisKinematics V}

/-- On the physical region for a target-side mass `M_Y`, the target-side system has invariant
mass `|M_Y|`. -/
theorem targetSideMass_of_mem_physicalRegion {MY : ℝ} (hK : K ∈ physicalRegion g M MY) :
    targetSideMass g K = |MY| := by
  rw [targetSideMass_def, MY2_of_mem_physicalRegion hK, Real.sqrt_sq_eq_abs]

/-- **The diffractive region** for a target of mass `M`: the events of the physical region
`physicalRegion g M M_Y` for some target-side mass `M_Y`, the target-elastic `M_Y = M` and the
target-dissociative `M_Y > M` together. -/
def diffractiveRegion (g : Bilin V) (M : ℝ) : Set (DisKinematics V) :=
  ⋃ MY : ℝ, physicalRegion g M MY

lemma diffractiveRegion_def (g : Bilin V) (M : ℝ) :
    diffractiveRegion g M = ⋃ MY : ℝ, physicalRegion g M MY := (rfl)

/-- Membership in the diffractive region: the event lies in the physical region for some
target-side mass. -/
@[simp]
theorem mem_diffractiveRegion_iff :
    K ∈ diffractiveRegion g M ↔ ∃ MY : ℝ, K ∈ physicalRegion g M MY :=
  Set.mem_iUnion

/-- An event is in the diffractive region exactly when it is in the physical region for its own
target-side mass. -/
theorem mem_diffractiveRegion_iff_mem_physicalRegion_targetSideMass :
    K ∈ diffractiveRegion g M ↔ K ∈ physicalRegion g M (targetSideMass g K) := by
  refine ⟨fun hK => ?_, fun hK => mem_diffractiveRegion_iff.mpr ⟨_, hK⟩⟩
  obtain ⟨MY, hK⟩ := mem_diffractiveRegion_iff.mp hK
  have hsq : targetSideMass g K ^ 2 = MY ^ 2 := by
    rw [targetSideMass_of_mem_physicalRegion hK, sq_abs]
  rwa [physicalRegion_congr_sq hsq]

/-- Each physical region for a target of mass `M` lies in the diffractive region. -/
theorem physicalRegion_subset_diffractiveRegion (g : Bilin V) (M MY : ℝ) :
    physicalRegion g M MY ⊆ diffractiveRegion g M :=
  Set.subset_iUnion (physicalRegion g M) MY

/-- On the diffractive region the target-side system is at least as heavy as the target,
`M² ≤ M_Y²`. -/
theorem sq_le_MY2_of_mem_diffractiveRegion (hK : K ∈ diffractiveRegion g M) :
    M ^ 2 ≤ MY2 g K := by
  obtain ⟨MY, hK⟩ := mem_diffractiveRegion_iff.mp hK
  rw [MY2_of_mem_physicalRegion hK]
  exact sq_le_sq_of_mem_physicalRegion hK

/-- On the diffractive region the target-side system is at least as heavy as the target,
`M ≤ M_Y`. -/
theorem le_targetSideMass_of_mem_diffractiveRegion (hK : K ∈ diffractiveRegion g M) :
    M ≤ targetSideMass g K := by
  rw [targetSideMass_def]
  exact Real.le_sqrt_of_sq_le (sq_le_MY2_of_mem_diffractiveRegion hK)

/-- **The target-dissociative region** for a target of mass `M`: the events of the diffractive
region whose target-side system is strictly heavier than the target, `M² < M_Y²`. -/
def targetDissociativeRegion (g : Bilin V) (M : ℝ) : Set (DisKinematics V) :=
  {K | K ∈ diffractiveRegion g M ∧ M ^ 2 < MY2 g K}

/-- Membership in the target-dissociative region. -/
@[simp]
theorem mem_targetDissociativeRegion_iff :
    K ∈ targetDissociativeRegion g M ↔ K ∈ diffractiveRegion g M ∧ M ^ 2 < MY2 g K :=
  (Iff.rfl)

/-- The target-dissociative region is the union of the physical regions with `M² < M_Y²`. -/
theorem targetDissociativeRegion_eq_iUnion (g : Bilin V) (M : ℝ) :
    targetDissociativeRegion g M = ⋃ (MY : ℝ) (_ : M ^ 2 < MY ^ 2), physicalRegion g M MY := by
  ext K
  simp only [mem_targetDissociativeRegion_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hK, hlt⟩
    obtain ⟨MY, hK⟩ := mem_diffractiveRegion_iff.mp hK
    exact ⟨MY, by rwa [← MY2_of_mem_physicalRegion hK], hK⟩
  · rintro ⟨MY, hlt, hK⟩
    exact ⟨physicalRegion_subset_diffractiveRegion g M MY hK,
      by rwa [MY2_of_mem_physicalRegion hK]⟩

/-- The target-dissociative region lies in the diffractive region. -/
theorem targetDissociativeRegion_subset_diffractiveRegion (g : Bilin V) (M : ℝ) :
    targetDissociativeRegion g M ⊆ diffractiveRegion g M :=
  fun _ hK => hK.1

/-- An event of the diffractive region is target-elastic, `K ∈ physicalRegion g M M`, exactly
when its target-side system has the mass of the target, `M_Y² = M²`. -/
theorem mem_physicalRegion_self_iff :
    K ∈ physicalRegion g M M ↔ K ∈ diffractiveRegion g M ∧ MY2 g K = M ^ 2 :=
  ⟨fun hK => ⟨physicalRegion_subset_diffractiveRegion g M M hK, MY2_of_mem_physicalRegion hK⟩,
    fun ⟨hK, hMY⟩ => by
      obtain ⟨MY, hK⟩ := mem_diffractiveRegion_iff.mp hK
      have hsq : MY ^ 2 = M ^ 2 := by rw [← MY2_of_mem_physicalRegion hK, hMY]
      rwa [physicalRegion_congr_sq hsq] at hK⟩

/-- The target-elastic and target-dissociative regions are disjoint. -/
theorem disjoint_physicalRegion_targetDissociativeRegion (g : Bilin V) (M : ℝ) :
    Disjoint (physicalRegion g M M) (targetDissociativeRegion g M) :=
  Set.disjoint_left.mpr fun _ hel hdis =>
    (hdis.2.trans_eq (MY2_of_mem_physicalRegion hel)).false

/-- **The elastic/dissociative partition.** The diffractive region is the union of the
target-elastic region `physicalRegion g M M` and the target-dissociative region; the two are
disjoint by `disjoint_physicalRegion_targetDissociativeRegion`. -/
theorem physicalRegion_union_targetDissociativeRegion (g : Bilin V) (M : ℝ) :
    physicalRegion g M M ∪ targetDissociativeRegion g M = diffractiveRegion g M := by
  refine Set.Subset.antisymm (Set.union_subset (physicalRegion_subset_diffractiveRegion g M M)
    (targetDissociativeRegion_subset_diffractiveRegion g M)) fun K hK => ?_
  rcases (sq_le_MY2_of_mem_diffractiveRegion hK).eq_or_lt with h | h
  · exact Or.inl (mem_physicalRegion_self_iff.mpr ⟨hK, h.symm⟩)
  · exact Or.inr ⟨hK, h⟩

/-- For a target of non-negative mass, an event of the diffractive region is target-elastic
exactly when its target-side mass is at most the target mass, `M_Y ≤ M`: a dissociation bound
equal to the target mass selects the target-elastic events. -/
theorem targetSideMass_le_iff_mem_physicalRegion_self (hM : 0 ≤ M)
    (hK : K ∈ diffractiveRegion g M) : targetSideMass g K ≤ M ↔ K ∈ physicalRegion g M M := by
  rw [mem_physicalRegion_self_iff, and_iff_right hK, targetSideMass_def,
    Real.sqrt_le_left hM]
  exact ⟨fun h => le_antisymm h (sq_le_MY2_of_mem_diffractiveRegion hK), le_of_eq⟩

/-- For a target of non-negative mass, an event is target-dissociative exactly when it lies in
the diffractive region with target-side mass strictly above the target mass, `M < M_Y`. -/
theorem mem_targetDissociativeRegion_iff_lt_targetSideMass (hM : 0 ≤ M) :
    K ∈ targetDissociativeRegion g M ↔ K ∈ diffractiveRegion g M ∧ M < targetSideMass g K := by
  rw [mem_targetDissociativeRegion_iff, targetSideMass_def, Real.lt_sqrt hM]

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
