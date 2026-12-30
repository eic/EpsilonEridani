/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Basic

/-!
# Matroid bases along a flag

A finite increasing flag of subsets admits a single base whose intersections with the subsets
are bases of the corresponding restrictions. Each basis can be extended to the next restriction
while keeping its intersection with the earlier subsets fixed.
-/

public section

open Set

namespace EpsilonEridani

/-- A matroid has a base that meets each member of a finite increasing flag in a basis. Flag
members may include elements outside the ground set, which do not contribute to their bases. -/
theorem exists_isBase_forall_isBasis'_inter {α : Type*} (M : Matroid α) {n : ℕ}
    (F : Fin n → Set α) (hF : Monotone F) :
    ∃ B, M.IsBase B ∧ ∀ i, M.IsBasis' (B ∩ F i) (F i) := by
  induction n with
  | zero =>
    obtain ⟨B, hB⟩ := M.exists_isBase
    exact ⟨B, hB, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨B, hB, hbasis⟩ := ih (F ∘ Fin.castSucc) (hF.comp (fun _ _ h => h))
    obtain ⟨I, hI, hBI⟩ := (hB.indep.inter_right (F (Fin.last n))).subset_isBasis'_of_subset
      inter_subset_right
    obtain ⟨C, hC, hIC⟩ := hI.indep.exists_isBase_superset
    refine ⟨C, hC, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · rwa [hI.inter_eq_of_subset_indep hIC hC.indep]
    · have hsub : B ∩ F j.castSucc ⊆ C :=
        (inter_subset_inter_right B (hF (Fin.le_last j.castSucc))).trans (hBI.trans hIC)
      have hj : M.IsBasis' (B ∩ F j.castSucc) (F j.castSucc) := hbasis j
      rwa [hj.inter_eq_of_subset_indep hsub hC.indep]

end EpsilonEridani
