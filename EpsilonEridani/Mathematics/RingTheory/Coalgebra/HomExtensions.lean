/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.Convolution

/-!
# Maps preserving the comultiplication and the counit

The counit of a coalgebra is determined by the comultiplication. An injective linear map that
preserves the comultiplication therefore also preserves the counit.

## Main statements

* `LinearMap.counit_comp_eq_of_injective`: preservation of the counit.
-/

public section

open Coalgebra

/-- An injective linear map between coalgebras that preserves the comultiplication preserves the
counit. -/
theorem LinearMap.counit_comp_eq_of_injective {R C D : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D] {f : C →ₗ[R] D}
    (hinj : Function.Injective f) (hf : TensorProduct.map f f ∘ₗ comul = comul ∘ₗ f) :
    counit ∘ₗ f = counit (R := R) (A := C) := by
  ext x
  -- Contracting the second factor of `Δ x` against `ε ∘ f` gives `x`, because it does so after `f`.
  have h : tensorComponent (counit ∘ₗ f) (comul (R := R) x) = x := hinj <| by
    rw [← tensorComponent_map, ← comp_apply (TensorProduct.map f f), hf, comp_apply,
      tensorComponent_def, comp_apply, lTensor_counit_comul]
    simp
  rw [← counit_tensorComponent_comul (counit ∘ₗ f) x, h]
