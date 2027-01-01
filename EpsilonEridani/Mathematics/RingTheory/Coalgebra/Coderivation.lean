/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Coderivations and the convolution product

A coderivation of a coalgebra `C` is a linear map `d : C → C` with
`Δ ∘ d = (d ⊗ id + id ⊗ d) ∘ Δ`. Composition with `d` is then a derivation of the convolution
product of linear maps out of `C`. Since the counit is the unit of the convolution product of linear
forms, it vanishes on the range of `d` if addition of scalars is cancellative.

## Main statements

* `LinearMap.convMul_comp_of_comul_comp_eq`: the Leibniz rule for the convolution product.
* `LinearMap.counit_apply_eq_zero_of_comul_comp_eq`: the counit vanishes on the range of a
  coderivation.
-/

public section

open Coalgebra WithConv

namespace LinearMap

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] {d : C →ₗ[R] C}

/-- **The Leibniz rule for the convolution product**: on linear maps from a coalgebra to an algebra,
not necessarily unital or associative, composition with a coderivation `d` satisfies
`(f * g) ∘ d = (f ∘ d) * g + f * (g ∘ d)`. -/
theorem convMul_comp_of_comul_comp_eq [CoalgebraStruct R C]
    (hd : comul ∘ₗ d = (d.rTensor C + d.lTensor C) ∘ₗ comul) {S : Type*}
    [NonUnitalNonAssocSemiring S] [Module R S] [SMulCommClass R S S] [IsScalarTower R S S]
    (f g : WithConv (C →ₗ[R] S)) :
    toConv ((f * g).ofConv ∘ₗ d) = toConv (f.ofConv ∘ₗ d) * g + f * toConv (g.ofConv ∘ₗ d) := by
  simp only [convMul_def, ofConv_toConv, comp_assoc, hd, ← toConv_add, add_comp, comp_add]
  simp only [← comp_assoc _ _ (TensorProduct.map _ _), map_comp_rTensor, map_comp_lTensor]

/-- The counit vanishes on the range of a coderivation if addition of scalars is cancellative. -/
theorem counit_apply_eq_zero_of_comul_comp_eq [Coalgebra R C] [IsCancelAdd R]
    (hd : comul ∘ₗ d = (d.rTensor C + d.lTensor C) ∘ₗ comul) (x : C) :
    counit (R := R) (d x) = 0 := by
  -- The counit is the unit of the convolution product, and a derivation vanishes on the unit.
  have h := congr($(convMul_comp_of_comul_comp_eq hd (1 : WithConv (C →ₗ[R] R)) 1) x)
  simpa using h

end LinearMap
