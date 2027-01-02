/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.Coalgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
import EpsilonEridani.Mathematics.Algebra.Module.GradedModule.TensorProduct.BasicExtensions

/-!
# The comultiplication of a graded coalgebra on homogeneous elements

If the comultiplication of a coalgebra `C`, graded by `𝒞 : ι → Submodule R C`, preserves degree,
then `Δ x` lies in the piece of `C ⊗ C` whose total degree is that of `x`. A linear map out of
`C ⊗ C` is therefore determined at `Δ x` by its values on tensors of homogeneous elements
(`TauCeti.InternalGrading.apply_eq_of_mem_tensorProduct_piece`).

## Main statements

* `LinearMap.apply_comul_congr_of_mem`: two linear maps that agree on the tensors of total degree
  `n` agree on `Δ x` for `x` of degree `n`.
-/

public section

open scoped TensorProduct
open TauCeti

/-- If the comultiplication preserves degree, two linear maps out of `C ⊗ C` agree at `Δ x`, for `x`
of degree `n`, as soon as they agree on `y ⊗ z` for all homogeneous `y` and `z` whose degrees add up
to `n`. -/
theorem LinearMap.apply_comul_congr_of_mem {R C M ι : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [CoalgebraStruct R C] [AddCommMonoid M] [Module R M] [DecidableEq ι] [AddMonoid ι]
    {𝒞 : ι → Submodule R C} [DirectSum.Decomposition 𝒞]
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
      ((InternalGrading.ofDecomposition 𝒞).tensorProduct
        (InternalGrading.ofDecomposition 𝒞)).piece 0)
    {f g : C ⊗[R] C →ₗ[R] M} {n : ι} {x : C} (hx : x ∈ 𝒞 n)
    (h : ∀ i j, i + j = n → ∀ y ∈ 𝒞 i, ∀ z ∈ 𝒞 j, f (y ⊗ₜ z) = g (y ⊗ₜ z)) :
    f (Coalgebra.comul (R := R) x) = g (Coalgebra.comul (R := R) x) :=
  InternalGrading.apply_eq_of_mem_tensorProduct_piece (InternalGrading.ofDecomposition 𝒞)
    (InternalGrading.ofDecomposition 𝒞) (by simpa using hΔ.map_mem hx) (by simpa using h)
