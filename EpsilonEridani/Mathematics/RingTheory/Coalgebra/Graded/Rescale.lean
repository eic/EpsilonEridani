/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.RingTheory.Coalgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LinearAlgebra.End.DiagonalAction
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.BasicExtensions
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.Graded.Basic
import TauCeti.Algebra.Coalgebra.Graded.Convolution
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Rescaling a graded coalgebra by a character of the degrees

Let `C` be a coalgebra over `R` graded by `𝒞 : ι → Submodule R C`, whose comultiplication preserves
degree, and let `χ` be an additive character of the degrees. The operator that multiplies an element
of degree `i` by `χ i`, given by Tau Ceti's `DirectSum.IsInternal.diagonalAlgHom`, preserves the
comultiplication, because `χ` turns the sum of the degrees of the two tensor factors into a product.
This is the multiplicative counterpart of `EpsilonEridani.comul_comp_diagonalAlgHom`, where an
additive map in place of `χ` gives a coderivation.

Preservation of the counit needs a further hypothesis. It holds if addition of degrees is right
cancellative, because the counit then vanishes in every degree `i ≠ 0`, and it holds for every `ι`
if `χ` is invertible, because the counit is determined by the comultiplication.

## Main statements

* `EpsilonEridani.map_diagonalAlgHom_comp_comul`: rescaling preserves the comultiplication.
* `EpsilonEridani.counit_comp_diagonalAlgHom`: rescaling preserves the counit for right cancellative
  degrees.
* `EpsilonEridani.counit_comp_diagonalAlgHom_of_isUnit`: rescaling by an invertible character
  preserves the counit.
-/

public section

open DirectSum TauCeti

namespace EpsilonEridani

variable {R C ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [DecidableEq ι]
  [AddMonoid ι] {𝒞 : ι → Submodule R C} [Decomposition 𝒞]

/-- Rescaling by an additive character of the degrees preserves the comultiplication of a graded
coalgebra whose comultiplication preserves degree. -/
theorem map_diagonalAlgHom_comp_comul [CoalgebraStruct R C]
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
      ((InternalGrading.ofDecomposition 𝒞).tensorProduct
        (InternalGrading.ofDecomposition 𝒞)).piece 0) (χ : AddChar ι R) :
    TensorProduct.map ((Decomposition.isInternal 𝒞).diagonalAlgHom χ)
        ((Decomposition.isInternal 𝒞).diagonalAlgHom χ) ∘ₗ Coalgebra.comul =
      Coalgebra.comul ∘ₗ (Decomposition.isInternal 𝒞).diagonalAlgHom χ := by
  refine Submodule.hom_ext_of_iSup_eq_top (Decomposition.isInternal 𝒞).submodule_iSup_eq_top
    fun n x hx => ?_
  -- In total degree `n` the tensor square of the rescaling is multiplication by `χ n`.
  have h := LinearMap.apply_comul_congr_of_mem hΔ
    (f := TensorProduct.map ((Decomposition.isInternal 𝒞).diagonalAlgHom χ)
      ((Decomposition.isInternal 𝒞).diagonalAlgHom χ)) (g := χ n • LinearMap.id) hx
    fun i j hij y hy z hz => by
      simp [IsInternal.diagonalAlgHom_apply_of_mem _ _ hy,
        IsInternal.diagonalAlgHom_apply_of_mem _ _ hz, ← hij, AddChar.map_add_eq_mul,
        TensorProduct.smul_tmul', smul_smul, mul_comm]
  simpa [IsInternal.diagonalAlgHom_apply_of_mem _ _ hx] using h

variable [Coalgebra R C]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
    ((InternalGrading.ofDecomposition 𝒞).tensorProduct (InternalGrading.ofDecomposition 𝒞)).piece 0)

include hΔ

/-- If addition of degrees is right cancellative, rescaling by an additive character of the degrees
preserves the counit of a graded coalgebra whose comultiplication preserves degree. -/
theorem counit_comp_diagonalAlgHom [IsRightCancelAdd ι] (χ : AddChar ι R) :
    Coalgebra.counit ∘ₗ (Decomposition.isInternal 𝒞).diagonalAlgHom χ =
      Coalgebra.counit (R := R) (A := C) := by
  refine Submodule.hom_ext_of_iSup_eq_top (Decomposition.isInternal 𝒞).submodule_iSup_eq_top
    fun i x hx => ?_
  rcases eq_or_ne i 0 with rfl | hi
  · simp [IsInternal.diagonalAlgHom_apply_of_mem _ _ hx]
  · simp [IsInternal.diagonalAlgHom_apply_of_mem _ _ hx,
      Coalgebra.counit_eq_zero_of_mem_of_ne_zero hΔ hi hx]

/-- Rescaling by an invertible additive character of the degrees preserves the counit of a graded
coalgebra whose comultiplication preserves degree. -/
theorem counit_comp_diagonalAlgHom_of_isUnit {χ : AddChar ι R} (hχ : IsUnit χ) :
    Coalgebra.counit ∘ₗ (Decomposition.isInternal 𝒞).diagonalAlgHom χ =
      Coalgebra.counit (R := R) (A := C) := by
  obtain ⟨ψ, hψ⟩ := hχ.exists_left_inv
  have hmul : (Decomposition.isInternal 𝒞).diagonalAlgHom ψ *
      (Decomposition.isInternal 𝒞).diagonalAlgHom χ = 1 := by
    rw [← map_mul, ← FunLike.coe_mul, hψ, FunLike.coe_one, map_one]
  exact LinearMap.counit_comp_eq_of_injective
    (Function.LeftInverse.injective (LinearMap.congr_fun hmul))
    (map_diagonalAlgHom_comp_comul hΔ χ)

end EpsilonEridani
