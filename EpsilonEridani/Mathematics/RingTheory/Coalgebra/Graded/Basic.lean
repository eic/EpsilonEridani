/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import Mathlib.RingTheory.Coalgebra.Basic

/-!
# The comultiplication of a graded coalgebra on homogeneous elements

If the comultiplication of a coalgebra `C`, graded by `𝒞 : ι → Submodule R C`, preserves degree,
then `Δ c` is a sum of tensors `x ⊗ y` of homogeneous elements whose degrees add up to that of `c`.
A linear map out of `C ⊗ C` is therefore determined at `Δ c` by its values on such tensors. The
statement and its proof generalise Tau Ceti's `LinearMap.convMul_apply_congr_of_mem`
(`TauCeti.Algebra.Coalgebra.Graded.Convolution`) from convolution products to arbitrary linear maps.

## Main statements

* `LinearMap.apply_comul_congr_of_mem`: two linear maps that agree on the tensors of total degree
  `n` agree on `Δ c` for `c` of degree `n`.
-/

public section

open scoped TensorProduct
open TauCeti

/-- If the comultiplication preserves degree, two linear maps out of `C ⊗ C` agree at `Δ c`, for `c`
of degree `n`, as soon as they agree on `x ⊗ y` for all homogeneous `x` and `y` whose degrees add up
to `n`. -/
theorem LinearMap.apply_comul_congr_of_mem {R C M ι : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [CoalgebraStruct R C] [AddCommMonoid M] [Module R M] [DecidableEq ι] [AddMonoid ι]
    {𝒞 : ι → Submodule R C} [DirectSum.Decomposition 𝒞]
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
      ((InternalGrading.ofDecomposition 𝒞).tensorProduct
        (InternalGrading.ofDecomposition 𝒞)).piece 0)
    {f g : C ⊗[R] C →ₗ[R] M} {n : ι} {c : C} (hc : c ∈ 𝒞 n)
    (h : ∀ i j, i + j = n → ∀ x ∈ 𝒞 i, ∀ y ∈ 𝒞 j, f (x ⊗ₜ y) = g (x ⊗ₜ y)) :
    f (Coalgebra.comul (R := R) c) = g (Coalgebra.comul (R := R) c) := by
  have hmem := hΔ.map_mem hc
  rw [add_zero] at hmem
  refine LinearMap.mem_eqLocus.mp (InternalGrading.tensorProduct_piece_le_of_add_eq _ _
    (C := LinearMap.eqLocus f g) (fun i j hij x hx y hy => ?_) hmem)
  rw [InternalGrading.ofDecomposition_piece] at hx hy
  exact LinearMap.mem_eqLocus.mpr (h i j hij x hx y hy)
