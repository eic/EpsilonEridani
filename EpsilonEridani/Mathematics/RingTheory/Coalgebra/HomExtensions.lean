/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Maps preserving the comultiplication and the counit

The counit of a coalgebra is determined by the comultiplication. A linear map that preserves the
comultiplication therefore also preserves the counit as soon as it has a linear left inverse.

## Main statements

* `LinearMap.counit_comp_eq_of_leftInverse`: preservation of the counit.
-/

public section

open Coalgebra WithConv

/-- A linear map between coalgebras that preserves the comultiplication and has a linear left
inverse preserves the counit. -/
theorem LinearMap.counit_comp_eq_of_leftInverse {R C D : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D] {f : C →ₗ[R] D}
    {g : D →ₗ[R] C} (hgf : g ∘ₗ f = LinearMap.id)
    (hf : TensorProduct.map f f ∘ₗ comul = comul ∘ₗ f) :
    counit ∘ₗ f = counit (R := R) (A := C) := by
  -- In the convolution semiring of linear forms on `C`, `ε ∘ f` is a left unit for the linear form
  -- `ε ∘ g ∘ f = ε`, which is the unit.
  have hC : toConv (counit (R := R) (A := C)) = 1 := by ext; simp
  have hD : toConv (counit (R := R) (A := D)) = 1 := by ext; simp
  have h : toConv ((toConv counit * toConv (counit ∘ₗ g)).ofConv ∘ₗ f) =
      toConv (counit ∘ₗ f) * toConv ((counit ∘ₗ g) ∘ₗ f) := by
    simp only [LinearMap.convMul_def, ofConv_toConv]
    rw [TensorProduct.map_comp counit _ f f, LinearMap.comp_assoc, LinearMap.comp_assoc,
      LinearMap.comp_assoc, hf]
  rw [hD, one_mul, ofConv_toConv, LinearMap.comp_assoc, hgf, LinearMap.comp_id, hC, mul_one,
    ← hC] at h
  exact (toConv_injective h).symm
