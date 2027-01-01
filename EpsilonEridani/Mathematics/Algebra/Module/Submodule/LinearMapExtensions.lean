/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Linearity of the restriction of a linear map to a submodule

`LinearMap.domRestrict` is additive and homogeneous in the linear map. Mathlib has the
restriction as a linear map, `LinearMap.domRestrict'`; the lemmas here rewrite
`LinearMap.domRestrict` itself.

## Main results

* `LinearMap.domRestrict_add`: the restriction of a sum is the sum of the restrictions.
* `LinearMap.domRestrict_smul`: the restriction of a scalar multiple is the scalar multiple of the
  restriction.
-/

public section

namespace LinearMap

variable {R R₂ S M M₂ : Type*} [Semiring R] [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂]
  [Module R M] [Module R₂ M₂] {σ : R →+* R₂}

/-- The restriction of a sum of linear maps is the sum of the restrictions. -/
theorem domRestrict_add (f g : M →ₛₗ[σ] M₂) (p : Submodule R M) :
    (f + g).domRestrict p = f.domRestrict p + g.domRestrict p := by
  ext x
  simp only [domRestrict_apply, LinearMap.add_apply]

/-- The restriction of a scalar multiple of a linear map is the scalar multiple of the
restriction. -/
theorem domRestrict_smul [Monoid S] [DistribMulAction S M₂] [SMulCommClass R₂ S M₂] (c : S)
    (f : M →ₛₗ[σ] M₂) (p : Submodule R M) : (c • f).domRestrict p = c • f.domRestrict p := by
  ext x
  simp only [domRestrict_apply, LinearMap.smul_apply]

end LinearMap
