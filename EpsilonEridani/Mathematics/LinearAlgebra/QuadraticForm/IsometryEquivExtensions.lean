/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Isometries of quadratic and symmetric bilinear forms

When multiplication by two is injective, an isometry of the quadratic form associated to a
symmetric bilinear form also preserves the bilinear form. This allows quadratic-form isometries
to be used with the orthogonality API for bilinear forms.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An isometric equivalence of the quadratic form of a symmetric bilinear form preserves
the bilinear form if multiplication by two is injective. -/
lemma isOrthogonal_of_isometryEquiv {g : BilinForm R M} (h2 : IsLeftRegular (2 : R))
    (hSymm : g.IsSymm) (e : g.toQuadraticMap.IsometryEquiv g.toQuadraticMap) :
    g.IsOrthogonal e.toLinearEquiv.toLinearMap := by
  apply LinearMap.isOrthogonal_of_forall_apply_same _ h2 (isSymm_iff.mp hSymm)
  intro x
  simpa only [LinearEquiv.coe_toLinearMap, QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
    LinearMap.BilinMap.toQuadraticMap_apply] using e.map_app x

end LinearMap.BilinForm
