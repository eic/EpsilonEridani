/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Span extensions

Extensions to `Mathlib.LinearAlgebra.Span.Basic`: over a division ring, a non-zero vector on the
line through `y` spans that line, so `y` lies on its line,
`Submodule.mem_span_singleton_of_mem_span_singleton_of_ne_zero`.
-/

public section

namespace Submodule

/-- Over a division ring, if a non-zero vector `x` lies on the line `K ∙ y`, then `y` lies on the
line `K ∙ x`. -/
theorem mem_span_singleton_of_mem_span_singleton_of_ne_zero {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {x y : V} (h : x ∈ K ∙ y) (hx : x ≠ 0) : y ∈ K ∙ x := by
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 h
  exact mem_span_singleton.2
    ⟨a⁻¹, by rw [smul_smul, inv_mul_cancel₀ (left_ne_zero_of_smul hx), one_smul]⟩

end Submodule
