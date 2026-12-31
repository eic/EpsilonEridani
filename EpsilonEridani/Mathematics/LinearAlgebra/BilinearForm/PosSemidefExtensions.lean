/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# A positive semidefinite real form as a dot product

This file extends `TauCeti.LinearAlgebra.BilinearForm.PosSemidef`. A positive semidefinite bilinear
form `B` on a real vector space of finite dimension `d` is the pullback of the dot product of `ℝᵈ`
along a linear map `x`, `B v w = x v ⬝ᵥ x w`
(`LinearMap.BilinForm.IsPosSemidef.exists_linearMap_apply_eq_dotProduct`). The map `x` is
injective exactly when `B` is definite; in general its kernel is the radical of `B`. A statement
about finitely many vectors that involves only their pairings under `B` therefore reduces to one
about vectors of `ℝᵈ`, without passing to a quotient on which `B` is an inner product.
-/

public section

namespace LinearMap.BilinForm

open Module (finrank)

/-- A positive semidefinite bilinear form on a finite-dimensional real vector space is the pullback
of the dot product along a linear map to `ℝᵈ`, with `d` the dimension of the space. -/
theorem IsPosSemidef.exists_linearMap_apply_eq_dotProduct {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsPosSemidef) :
    ∃ x : V →ₗ[ℝ] (Fin (finrank ℝ V) → ℝ), ∀ v w, B v w = x v ⬝ᵥ x w := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis (isSymm_iff.1 hB.isSymm)
  refine ⟨LinearMap.pi fun i => √(B (b i) (b i)) • b.coord i, fun v w => ?_⟩
  conv_lhs => rw [← b.sum_repr v, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := Real.mul_self_sqrt (hB.isNonneg.nonneg (b i))
  rw [map_smul, LinearMap.smul_apply, iIsOrtho.apply_basis_left hb i w]
  simp only [LinearMap.pi_apply, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
  linear_combination -(b.repr v i * b.repr w i) * hi

end LinearMap.BilinForm
