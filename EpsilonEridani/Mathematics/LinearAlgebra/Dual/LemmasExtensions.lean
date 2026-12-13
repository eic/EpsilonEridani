/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual extensions

Extensions to `Mathlib.LinearAlgebra.Dual.Lemmas`: for a vector `w` off a subspace `p` there is a
linear form vanishing on `p` and equal to `1` at `w`,
`Submodule.exists_dual_forall_apply_eq_zero_and_apply_eq_one_of_notMem`.
-/

public section

namespace Submodule

/-- For a vector `w` off a subspace `p` there is a linear form vanishing on `p` and equal to `1`
at `w`. -/
theorem exists_dual_forall_apply_eq_zero_and_apply_eq_one_of_notMem {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] {p : Submodule K V} {w : V} (hw : w ∉ p) :
    ∃ g : Module.Dual K V, (∀ v ∈ p, g v = 0) ∧ g w = 1 := by
  obtain ⟨g, hgw, hg⟩ := exists_dual_map_eq_bot_of_notMem hw inferInstance
  refine ⟨(g w)⁻¹ • g, fun v hv => ?_, by simp [hgw]⟩
  simp [(Submodule.eq_bot_iff _).1 hg _ (mem_map_of_mem hv)]

end Submodule
