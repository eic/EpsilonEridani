/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

/-!
# Inverses of bilinear isometry equivalences

The inverse of the underlying linear equivalence acts by the inverse bilinear isometry.
This identifies the inverse maps used by constructions that take either type of equivalence.
The underlying bilinear isometries compose to the identity on the source and on the target.

## Main statements

* `EpsilonEridani.coe_bilinFormIsometryEquiv_symm_toLinearEquiv` identifies the inverse functions.
* `EpsilonEridani.bilinFormIsometryEquiv_symm_toIsometry_comp_toIsometry` cancels on the source.
* `EpsilonEridani.bilinFormIsometryEquiv_toIsometry_comp_symm_toIsometry` cancels on the target.

All three lemmas are available to `simp` after importing this module.
-/

public section

namespace EpsilonEridani

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [AddCommMonoid W]
  [Module R V] [Module R W] {g : LinearMap.BilinForm R V} {h : LinearMap.BilinForm R W}

/-- The inverse of the underlying linear equivalence acts by the inverse bilinear isometry. -/
@[simp]
theorem coe_bilinFormIsometryEquiv_symm_toLinearEquiv (e : g.IsometryEquiv h) :
    ⇑e.toLinearEquiv.symm = e.symm := by
  funext x
  exact e.toLinearEquiv.symm_apply_eq.mpr (by simp only [e.coe_toLinearEquiv, e.apply_symm_apply])

/-- Composing a bilinear isometry with its inverse gives the identity on the source. -/
@[simp]
theorem bilinFormIsometryEquiv_symm_toIsometry_comp_toIsometry (e : g.IsometryEquiv h) :
    e.symm.toIsometry.comp e.toIsometry = .id g :=
  LinearMap.BilinForm.Isometry.ext fun x => by simp

/-- Composing the inverse with the original bilinear isometry gives the identity on the target. -/
@[simp]
theorem bilinFormIsometryEquiv_toIsometry_comp_symm_toIsometry (e : g.IsometryEquiv h) :
    e.toIsometry.comp e.symm.toIsometry = .id h :=
  LinearMap.BilinForm.Isometry.ext fun x => by simp

end EpsilonEridani
