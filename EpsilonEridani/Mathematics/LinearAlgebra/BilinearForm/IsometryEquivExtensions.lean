/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

/-!
# Inverses of bilinear isometry equivalences

The underlying bilinear isometries compose to the identity on the source and on the target.

## Main statements

* `LinearMap.BilinForm.IsometryEquiv.symm_toIsometry_comp_toIsometry` cancels on the source.
* `LinearMap.BilinForm.IsometryEquiv.toIsometry_comp_symm_toIsometry` cancels on the target.

Both lemmas are available to `simp` after importing this module.
-/

public section

namespace LinearMap.BilinForm.IsometryEquiv

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [AddCommMonoid W]
  [Module R V] [Module R W] {g : LinearMap.BilinForm R V} {h : LinearMap.BilinForm R W}

/-- Composing a bilinear isometry with its inverse gives the identity on the source. -/
@[simp]
theorem symm_toIsometry_comp_toIsometry (e : g.IsometryEquiv h) :
    e.symm.toIsometry.comp e.toIsometry = .id g :=
  LinearMap.BilinForm.Isometry.ext fun x => by simp

/-- Composing the inverse with the original bilinear isometry gives the identity on the target. -/
@[simp]
theorem toIsometry_comp_symm_toIsometry (e : g.IsometryEquiv h) :
    e.toIsometry.comp e.symm.toIsometry = .id h :=
  LinearMap.BilinForm.Isometry.ext fun x => by simp

end LinearMap.BilinForm.IsometryEquiv
