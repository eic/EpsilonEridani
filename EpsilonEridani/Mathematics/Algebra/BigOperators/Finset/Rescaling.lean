/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Set.Card
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Simultaneous rescaling along a finite family of sets

Each index supplies a factor on the elements of its set. The factors multiply on overlaps.
TauCeti's `Finset.prod_prod_filter_eq_prod_pow_card` counts the occurrences of each variable
in a product of rescaling factors. For graph edge sets, these factors implement simultaneous
rescaling of Schwinger parameters. Taking a full chain of edge prefixes gives Hepp coordinates.
-/

public section

open Finset Set

namespace EpsilonEridani

variable {β ι A : Type*} [Fintype ι] [CommMonoid A]

open scoped Classical in
/-- The factor multiplying a parameter when each set in a finite family is rescaled by
its own variable. -/
noncomputable def rescalingFactor (F : ι → Set β) (t : ι → A) (e : β) : A :=
  ∏ j ∈ univ with e ∈ F j, t j

open scoped Classical in
/-- The factor is the product over exactly the sets containing the element. -/
theorem rescalingFactor_def (F : ι → Set β) (t : ι → A) (e : β) :
    rescalingFactor F t e = ∏ j ∈ univ with e ∈ F j, t j := (rfl)

@[simp]
theorem rescalingFactor_of_forall_notMem {F : ι → Set β} (t : ι → A) {e : β}
    (h : ∀ j, e ∉ F j) : rescalingFactor F t e = 1 := by
  classical
  simp [rescalingFactor_def, h]

/-- In the product of rescaling factors over `S`, each variable is raised to the number
of elements of `S` in its set. -/
theorem prod_rescalingFactor (F : ι → Set β) (t : ι → A) (S : Finset β) :
    ∏ e ∈ S, rescalingFactor F t e = ∏ j, t j ^ ((S : Set β) ∩ F j).ncard := by
  classical
  simp only [rescalingFactor_def]
  rw [Finset.prod_prod_filter_eq_prod_pow_card S univ t (fun j e => e ∈ F j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Set.ncard_coe_finset, Finset.coe_filter, Set.inter_def]
  simp only [Finset.mem_coe]

end EpsilonEridani
