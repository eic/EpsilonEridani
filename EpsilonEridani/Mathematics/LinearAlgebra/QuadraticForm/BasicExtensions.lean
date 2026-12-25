/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The polar form of half a symmetric bilinear form

The polar form `(x, y) ↦ Q (x + y) - Q x - Q y` of the quadratic form `v ↦ B v v` of a bilinear
form `B` is `B x y + B y x` (`LinearMap.BilinMap.polar_toQuadraticMap`). For a symmetric form over
a commutative ring in which `2` is invertible, the quadratic form `v ↦ ½ B v v` therefore has polar
form `B` itself. Results stated for the un-halved polar form of a quadratic form, such as TauCeti's
Eichler transvections `QuadraticMap.transvection` and hyperbolic-pair tori
`TauCeti.QuadraticMap.hyperbolicPairTorus`, then apply to `B` through `⅟2 • B.toQuadraticMap`.

## Main statements

* `LinearMap.BilinForm.IsSymm.polar_invOf_two_smul_toQuadraticMap`: for symmetric `B`,
  `polar (⅟2 • B.toQuadraticMap) x y = B x y`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Invertible (2 : R)]
  {B : BilinForm R M}

/-- For a symmetric bilinear form `B`, the quadratic form `v ↦ ½ B v v` has polar form `B`. -/
theorem IsSymm.polar_invOf_two_smul_toQuadraticMap (hS : B.IsSymm) (x y : M) :
    QuadraticMap.polar ((⅟2 : R) • B.toQuadraticMap) x y = B x y := by
  rw [FunLike.coe_smul, QuadraticMap.polar_smul, BilinMap.polar_toQuadraticMap, hS.eq y x,
    smul_eq_mul]
  linear_combination B x y * invOf_two_add_invOf_two (R := R)

end LinearMap.BilinForm
