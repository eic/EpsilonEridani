/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Defs

/-!
# Simultaneous rescaling along a finite family of sets

Each index supplies a factor on the elements of its set. The factors multiply on overlaps.
-/

public section

open Finset Set

namespace EpsilonEridani

variable {β ι A : Type*} [Fintype ι] [CommMonoid A]

open scoped Classical in
/-- The factor multiplying a parameter when each set in a finite family is rescaled by
its own variable. -/
noncomputable def edgeRescalingParameters (F : ι → Set β) (t : ι → A) (e : β) : A :=
  ∏ j ∈ univ with e ∈ F j, t j

open scoped Classical in
/-- The factor is the product over exactly the sets containing the element. -/
theorem edgeRescalingParameters_def (F : ι → Set β) (t : ι → A) (e : β) :
    edgeRescalingParameters F t e = ∏ j ∈ univ with e ∈ F j, t j := (rfl)

end EpsilonEridani
