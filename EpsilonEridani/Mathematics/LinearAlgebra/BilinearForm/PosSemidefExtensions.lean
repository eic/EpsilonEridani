/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# A positive semidefinite real form as a dot product

This file extends `TauCeti.LinearAlgebra.BilinearForm.PosSemidef`. A positive semidefinite bilinear
form `B` of rank at most `d` on a finite-dimensional real vector space is the pullback of the dot
product of `ℝᵈ` along a linear map `x`, `B v w = x v ⬝ᵥ x w`
(`LinearMap.BilinForm.IsPosSemidef.exists_linearMap_apply_eq_dotProduct_of_finrank_range_le`). In
particular `d` can be the dimension of the space
(`LinearMap.BilinForm.IsPosSemidef.exists_linearMap_apply_eq_dotProduct`). The map `x` is
injective exactly when `B` is definite; in general its kernel is the radical of `B`. A statement
about finitely many vectors that involves only their pairings under `B` therefore reduces to one
about vectors of `ℝᵈ`, without passing to a quotient on which `B` is an inner product.

The map comes from TauCeti's Gram factorisation `M = Aᴴ * A` of a positive semidefinite matrix of
bounded rank (`Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le`), applied to the
matrix of `B` in a basis.
-/

public section

namespace LinearMap.BilinForm

open Module (finrank)
open Matrix (star_dotProduct_conjTranspose_mul_mulVec)
open scoped Matrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V}

/-- A positive semidefinite bilinear form of rank at most `d` on a finite-dimensional real vector
space is the pullback of the dot product along a linear map to `ℝᵈ`. -/
theorem IsPosSemidef.exists_linearMap_apply_eq_dotProduct_of_finrank_range_le
    (hB : B.IsPosSemidef) {d : ℕ} (hd : finrank ℝ (LinearMap.range B) ≤ d) :
    ∃ x : V →ₗ[ℝ] (Fin d → ℝ), ∀ v w, B v w = x v ⬝ᵥ x w := by
  let b := Module.finBasis ℝ V
  have hM : (toMatrix b B).PosSemidef :=
    (LinearMap.isPosSemidef_iff_posSemidef_toMatrix b).1 (isPosSemidef_iff.1 hB)
  have hr : (toMatrix b B).rank ≤ Fintype.card (Fin d) := by
    have h : LinearMap.toMatrix b b.dualBasis B = (toMatrix b B)ᵀ :=
      b.toMatrix_dualBasis_eq_transpose_toMatrix₂ b B
    rwa [Fintype.card_fin, ← Matrix.rank_transpose, ← h, LinearMap.rank_toMatrix]
  obtain ⟨A, hA⟩ := hM.exists_eq_conjTranspose_mul_self_of_rank_le hr
  refine ⟨A.mulVecLin ∘ₗ b.equivFun.toLinearMap, fun v w => ?_⟩
  have h := star_dotProduct_conjTranspose_mul_mulVec A A (b.repr v) (b.repr w)
  rw [star_trivial, star_trivial] at h
  rw [apply_eq_dotProduct_toMatrix_mulVec b, hA, h]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply,
    Module.Basis.equivFun_apply]

/-- A positive semidefinite bilinear form on a finite-dimensional real vector space is the pullback
of the dot product along a linear map to `ℝᵈ`, with `d` the dimension of the space. -/
theorem IsPosSemidef.exists_linearMap_apply_eq_dotProduct (hB : B.IsPosSemidef) :
    ∃ x : V →ₗ[ℝ] (Fin (finrank ℝ V) → ℝ), ∀ v w, B v w = x v ⬝ᵥ x w :=
  hB.exists_linearMap_apply_eq_dotProduct_of_finrank_range_le (LinearMap.finrank_range_le B)

end LinearMap.BilinForm
