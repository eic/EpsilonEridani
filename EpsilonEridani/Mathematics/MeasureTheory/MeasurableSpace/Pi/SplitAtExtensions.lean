/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt
public import Mathlib.Data.Fintype.BigOperators

/-!
# Assignments rebuilt from one coordinate and the others

The inverse of `MeasurableEquiv.piSplitAt i α` rebuilds an assignment from its value at `i` and its
values at the other indices. This file expresses a condition on all coordinates of the rebuilt
assignment, and a product or sum over a finite set of its coordinates, through the two components.
-/

public section

namespace MeasurableEquiv

variable {ι : Type*} [DecidableEq ι]

/-- A condition holds at every coordinate of a rebuilt assignment if and only if it holds for the
chosen coordinate and for each of the others. -/
theorem forall_piSplitAt_symm_apply {α : ι → Type*} [∀ j, MeasurableSpace (α j)]
    {P : ∀ j, α j → Prop} {i : ι} {p : α i × (∀ j : {j // j ≠ i}, α j)} :
    (∀ j, P j ((piSplitAt i α).symm p j)) ↔ P i p.1 ∧ ∀ j : {j // j ≠ i}, P j (p.2 j) := by
  refine ⟨fun h => ⟨by simpa using h i, fun j => by simpa [j.property] using h j⟩, ?_⟩
  rintro ⟨hi, hne⟩ j
  obtain rfl | hj := eq_or_ne j i
  · simpa using hi
  · simpa [hj] using hne ⟨j, hj⟩

/-- A product of coordinates of a rebuilt assignment over a finite set that contains the chosen
index is the chosen coordinate times the product of the others in the set. -/
@[to_additive /-- A sum of coordinates of a rebuilt assignment over a finite set that contains the
chosen index is the chosen coordinate plus the sum of the others in the set. -/]
theorem prod_piSplitAt_symm_apply {M : Type*} [CommMonoid M] [MeasurableSpace M] [Fintype ι]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (p : M × ({j // j ≠ i} → M)) :
    ∏ j ∈ s, (piSplitAt i fun _ => M).symm p j = p.1 * ∏ j with j.val ∈ s, p.2 j := by
  have hne (j : {j // j ≠ i}) : (piSplitAt i fun _ => M).symm p j = p.2 j :=
    piSplitAt_symm_apply_ne (α := fun _ => M) i p j j.property
  rw [← Finset.prod_ite_mem_eq, Fintype.prod_eq_mul_prod_subtype_ne _ i, Finset.prod_filter]
  simp [hi, hne]

end MeasurableEquiv
