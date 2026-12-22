/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Ring.Defs

/-!
# Topological support under the reflection `x ↦ 1 - x`

The reflection `x ↦ 1 - x` maps the open interval `(0, 1)` onto itself, so a function whose
topological support lies in `(0, 1)` keeps this property when composed with the reflection
(`tsupport_comp_one_sub_subset_Ioo`). This is what makes `φ (1 - ·)` an admissible test function
on `(0, 1)` whenever `φ` is, as in the reflection `z ↦ 1 - z` of splitting kernels.
-/

public section

namespace EpsilonEridani

open Set

/-- **The reflection `x ↦ 1 - x` keeps topological support inside `(0, 1)`.** If the topological
support of `f` lies in the open interval `(0, 1)`, so does that of `x ↦ f (1 - x)`. -/
theorem tsupport_comp_one_sub_subset_Ioo {R α : Type*} [Ring R] [PartialOrder R]
    [IsOrderedAddMonoid R] [TopologicalSpace R] [ContinuousSub R] [Zero α] {f : R → α}
    (hf : tsupport f ⊆ Ioo 0 1) : tsupport (fun x => f (1 - x)) ⊆ Ioo 0 1 := by
  have hcomp : (fun x => f (1 - x)) = f ∘ fun x => 1 - x :=
    (Function.comp_def f _).symm
  intro x hx
  rw [hcomp] at hx
  obtain ⟨h0, h1⟩ := hf (tsupport_comp_subset_preimage f (continuous_const.sub continuous_id) hx)
  exact ⟨(sub_lt_self_iff 1).1 h1, sub_pos.1 h0⟩

end EpsilonEridani
