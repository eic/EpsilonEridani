/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-!
# Inverse bilinear isometries as linear equivalences

The inverse of the underlying linear equivalence acts by the inverse bilinear isometry.
This identifies the inverse maps used by constructions that take either type of equivalence.
-/

public section

namespace EpsilonEridani

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [AddCommMonoid W]
  [Module R V] [Module R W] {g : LinearMap.BilinForm R V} {h : LinearMap.BilinForm R W}

/-- The inverse of the underlying linear equivalence acts by the inverse bilinear isometry. -/
@[simp]
theorem coe_bilinFormIsometryEquiv_symm_toLinearEquiv (e : g.IsometryEquiv h) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  (rfl)

end EpsilonEridani
