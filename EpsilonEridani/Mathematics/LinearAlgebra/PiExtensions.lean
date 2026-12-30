/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Postcomposition of module-valued functions

The pointwise action of a linear map on a function agrees with ordinary postcomposition.
-/

public section

namespace EpsilonEridani

/-- Applying `LinearMap.compLeft` to a function gives its postcomposition with the linear map. -/
theorem compLeft_eq_comp {R ι M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {f : M →ₗ[R] N} (X : ι → M) : f.compLeft ι X = f ∘ X :=
  funext (LinearMap.compLeft_apply f ι X)

end EpsilonEridani
