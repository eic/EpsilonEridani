/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract

/-!
# Bases of a contraction through a basis of the contracted set

This file extends `Mathlib.Combinatorics.Matroid.Minor.Contract`. Mathlib describes the bases of
`M ／ I` for an independent set `I` (`Matroid.Indep.contract_isBase_iff`). Here the contracted set
`X` is arbitrary: if `I` is a basis of `X`, the bases of `M ／ X` are the sets `J` disjoint from
`X` for which `J ∪ I` is a base of `M`. In particular every base of `M ／ X` extends, by any basis
of `X`, to a base of `M`, and a base of `M` meeting `X` in a basis of `X` restricts outside `X` to
a base of `M ／ X`. This is the matroid statement behind the factorisation of a basis generating
function, such as the first Symanzik polynomial of a graph, into the parts belonging to a
restriction and to the complementary contraction.

## Main results

* `Matroid.IsBasis'.contract_isBase_iff`: if `I` is a basis of `X`, then `J` is a base of `M ／ X`
  exactly when `J ∪ I` is a base of `M` and `J` is disjoint from `X`.

## References

* James Oxley, *Matroid Theory*, second edition, Oxford University Press, 2011, §3.1.
-/

public section

open Set

namespace Matroid

variable {α : Type*} {M : Matroid α} {I J X : Set α}

/-- **Bases of a contraction.** If `I` is a basis of `X`, the bases of `M ／ X` are the sets `J`
disjoint from `X` for which `J ∪ I` is a base of `M`. -/
lemma IsBasis'.contract_isBase_iff (hI : M.IsBasis' I X) :
    (M ／ X).IsBase J ↔ M.IsBase (J ∪ I) ∧ Disjoint J X := by
  have hIX := hI.subset
  have hS : (M.E \ I) \ (X \ I) ∪ I ⊆ M.E :=
    union_subset (sdiff_subset.trans sdiff_subset) hI.indep.subset_ground
  -- Contracting `X` is contracting its basis `I` and deleting the rest of `X`.
  rw [hI.contract_eq_contract_delete, delete_isBase_iff, contract_ground]
  refine ⟨fun hJ => ⟨?_, ?_⟩, fun ⟨hB, hJX⟩ => ?_⟩
  · -- `J ∪ I` is a basis of a set whose closure contains `X` and everything outside `X`.
    refine (hI.indep.union_isBasis_union_of_contract_isBasis hJ).isBase_of_spanning ?_
    rw [spanning_iff_ground_subset_closure hS]
    intro e he
    by_cases heX : e ∈ X
    · exact M.closure_subset_closure subset_union_right
        (hI.isBasis_inter_ground.subset_closure ⟨heX, he⟩)
    · exact M.subset_closure _ hS (Or.inl ⟨⟨he, fun h => heX (hIX h)⟩, fun h => heX h.1⟩)
  · exact disjoint_left.mpr fun e he heX =>
      (hJ.subset he).2 ⟨heX, (hJ.subset he).1.2⟩
  · have hJ : (M ／ I).IsBase J := hI.indep.contract_isBase_iff.mpr ⟨hB, hJX.mono_right hIX⟩
    have hJE : J ⊆ M.E \ I := by simpa using hJ.subset_ground
    exact IsBase.isBasis_of_subset (by rw [contract_ground]; exact sdiff_subset) hJ
      fun e he => ⟨hJE he, fun h => disjoint_left.mp hJX he h.1⟩

end Matroid
