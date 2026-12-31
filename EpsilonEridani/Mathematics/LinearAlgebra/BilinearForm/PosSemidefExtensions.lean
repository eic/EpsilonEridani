/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
public import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# A positive semidefinite real form as a dot product

This file extends `TauCeti.LinearAlgebra.BilinearForm.PosSemidef`. A positive semidefinite bilinear
form `B` on a real vector space of finite dimension `d` is the pullback of the dot product of `ℝᵈ`
along a linear map `x`, `B v w = x v ⬝ᵥ x w`
(`LinearMap.BilinForm.IsPosSemidef.exists_linearMap_apply_eq_dotProduct`). The map `x` is
injective exactly when `B` is definite; in general its kernel is the radical of `B`. A statement
about finitely many vectors that involves only their pairings under `B` therefore reduces to one
about vectors of `ℝᵈ`, without passing to a quotient on which `B` is an inner product.

The map comes from TauCeti's Gram factorisation `M = Aᴴ * A` of a positive semidefinite matrix
(`Matrix.posSemidef_iff_eq_conjTranspose_mul_self`), applied to the matrix of `B` in a basis.
-/

public section

namespace LinearMap.BilinForm

open Module (finrank)
open Matrix (posSemidef_iff_eq_conjTranspose_mul_self star_dotProduct_conjTranspose_mul_mulVec)

/-- A positive semidefinite bilinear form on a finite-dimensional real vector space is the pullback
of the dot product along a linear map to `ℝᵈ`, with `d` the dimension of the space. -/
theorem IsPosSemidef.exists_linearMap_apply_eq_dotProduct {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsPosSemidef) :
    ∃ x : V →ₗ[ℝ] (Fin (finrank ℝ V) → ℝ), ∀ v w, B v w = x v ⬝ᵥ x w := by
  let b := Module.finBasis ℝ V
  have hM : (toMatrix b B).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_) fun c => ?_
    · simpa using hB.isSymm.eq (b j) (b i)
    · rw [star_trivial, dotProduct_toMatrix_mulVec]
      exact hB.isNonneg.nonneg _
  obtain ⟨A, hA⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hM
  refine ⟨A.mulVecLin ∘ₗ b.equivFun.toLinearMap, fun v w => ?_⟩
  rw [apply_eq_dotProduct_toMatrix_mulVec b, hA]
  simpa using star_dotProduct_conjTranspose_mul_mulVec A A (b.repr v) (b.repr w)

end LinearMap.BilinForm
