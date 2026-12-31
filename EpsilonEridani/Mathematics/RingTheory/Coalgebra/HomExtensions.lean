/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom

/-!
# Maps preserving the comultiplication and the counit

The counit of a coalgebra is determined by the comultiplication. A linear map that preserves the
comultiplication therefore also preserves the counit as soon as it has a linear left inverse.

## Main statements

* `LinearMap.counit_comp_eq_of_leftInverse`: preservation of the counit.
-/

public section

open Coalgebra

/-- A linear map between coalgebras that preserves the comultiplication and has a linear left
inverse preserves the counit. -/
theorem LinearMap.counit_comp_eq_of_leftInverse {R C D : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D] {f : C →ₗ[R] D}
    {g : D →ₗ[R] C} (hgf : g ∘ₗ f = LinearMap.id)
    (hf : TensorProduct.map f f ∘ₗ comul = comul ∘ₗ f) :
    counit ∘ₗ f = counit (R := R) (A := C) := by
  -- `ε ∘ f` is a left counit of `C`, and a left counit agrees with the right counit `ε`.
  have h : (counit ∘ₗ f).rTensor C ∘ₗ comul = TensorProduct.mk R R C 1 := by
    calc (counit ∘ₗ f).rTensor C ∘ₗ comul
        = TensorProduct.map counit g ∘ₗ TensorProduct.map f f ∘ₗ comul := by
          rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, hgf, LinearMap.rTensor]
      _ = g.lTensor R ∘ₗ counit.rTensor D ∘ₗ comul ∘ₗ f := by
          rw [hf, ← LinearMap.comp_assoc (comul ∘ₗ f), LinearMap.lTensor_comp_rTensor]
      _ = TensorProduct.mk R R C 1 := by
          ext x
          simpa using congr((1 : R) ⊗ₜ[R] $hgf x)
  ext x
  have hx := congr(TensorProduct.lid R R (counit.lTensor R ($h x)))
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.lTensor _ _),
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
    lTensor_counit_comul] at hx
  simpa using hx
