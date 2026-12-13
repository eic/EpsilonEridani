/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual extensions

Extensions to `Mathlib.LinearAlgebra.Dual.Lemmas`: for a vector `w` off the line `K ∙ n` there is
a linear form vanishing at `n` and equal to `1` at `w`,
`Submodule.exists_dual_apply_eq_zero_and_apply_eq_one_of_notMem_span_singleton`.
-/

public section

namespace Submodule

/-- For a vector `w` off the line `K ∙ n` there is a linear form vanishing at `n` and equal to `1`
at `w`. -/
theorem exists_dual_apply_eq_zero_and_apply_eq_one_of_notMem_span_singleton {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] {n w : V} (hw : w ∉ K ∙ n) :
    ∃ g : Module.Dual K V, g n = 0 ∧ g w = 1 := by
  obtain ⟨g, hgw, hg⟩ := exists_dual_map_eq_bot_of_notMem hw inferInstance
  refine ⟨(g w)⁻¹ • g, ?_, by simp [hgw]⟩
  simp [(Submodule.eq_bot_iff _).1 hg _ (mem_map_of_mem (mem_span_singleton_self n))]

end Submodule
