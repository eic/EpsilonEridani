/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Isometry
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The inclusion of a submodule as an isometry of bilinear forms

This file extends `Mathlib.LinearAlgebra.BilinearForm.Isometry`. The inclusion of a submodule `W`
preserves the values of a bilinear form `B`, so it is an isometry from the restriction
`B.restrict W` to `B`.

## Main definitions

* `LinearMap.BilinForm.restrictIsometry`: the inclusion of `W`, as an isometry
  `B.restrict W →bᵢ B`.
-/

public section

namespace LinearMap.BilinForm

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The inclusion of a submodule, as an isometry from the restricted form. -/
def restrictIsometry (B : LinearMap.BilinForm R M) (W : Submodule R M) : B.restrict W →bᵢ B where
  __ := W.subtype
  map_app' _ _ := by simp [restrict_apply]

@[simp]
theorem restrictIsometry_apply (B : LinearMap.BilinForm R M) (W : Submodule R M) (w : W) :
    B.restrictIsometry W w = w :=
  (rfl)

@[simp]
theorem toLinearMap_restrictIsometry (B : LinearMap.BilinForm R M) (W : Submodule R M) :
    (B.restrictIsometry W).toLinearMap = W.subtype :=
  (rfl)

end LinearMap.BilinForm
