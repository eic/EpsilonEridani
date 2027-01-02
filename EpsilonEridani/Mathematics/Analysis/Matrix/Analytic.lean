/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices with analytic or meromorphic entries

TauCeti proves that analytic entries give analytic entries of products, determinants, adjugates
and inverses (`AnalyticAt.matrix_mul_apply`, `AnalyticAt.matrix_det`, `AnalyticAt.matrix_adjugate`,
`AnalyticAt.matrix_inv_apply`). This file adds diagonal matrices, and the determinant, the adjugate
and the inverse for meromorphic entries. The statements and proofs of `MeromorphicAt.matrix_det`,
`MeromorphicAt.matrix_adjugate` and `MeromorphicAt.matrix_inv_apply` below are adapted from
`AnalyticAt.matrix_det`, `AnalyticAt.matrix_adjugate` and `AnalyticAt.matrix_inv_apply` in
`TauCeti.Analysis.Calculus.ContDiff.Matrix`. A matrix with meromorphic entries has an inverse with
meromorphic entries also at the points where its determinant vanishes.

## Main results

* `AnalyticAt.matrix_diagonal_apply`: a diagonal matrix with analytic diagonal has analytic entries.
* `MeromorphicAt.matrix_det`, `MeromorphicAt.matrix_adjugate` and `MeromorphicAt.matrix_inv_apply`:
  the determinant, adjugate and inverse of a matrix with meromorphic entries.
-/

public section

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [DecidableEq ι]

/-- A diagonal matrix whose diagonal entries are analytic at a point has entries that are analytic
there. -/
theorem AnalyticAt.matrix_diagonal_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {d : ι → E → F} {x : E}
    (hd : ∀ i, AnalyticAt 𝕜 (d i) x) (i j : ι) :
    AnalyticAt 𝕜 (fun y ↦ Matrix.diagonal (fun k ↦ d k y) i j) x := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using hd i
  · simpa [Matrix.diagonal_apply_ne _ hij] using analyticAt_const

namespace MeromorphicAt

variable {𝕝 : Type*} [NontriviallyNormedField 𝕝] [NormedAlgebra 𝕜 𝕝] [Fintype ι]
  {M : 𝕜 → Matrix ι ι 𝕝} {x : 𝕜}

/-- A matrix-valued map whose entries are meromorphic at a point has a determinant that is
meromorphic there. -/
theorem matrix_det (hM : ∀ i j, MeromorphicAt (fun y ↦ M y i j) x) :
    MeromorphicAt (fun y ↦ (M y).det) x := by
  simp_rw [Matrix.det_apply']
  exact MeromorphicAt.fun_sum fun σ _ ↦
    (MeromorphicAt.const _ x).mul (MeromorphicAt.fun_prod fun i _ ↦ hM _ _)

/-- A matrix-valued map whose entries are meromorphic at a point has an adjugate whose entries are
meromorphic there. -/
theorem matrix_adjugate (hM : ∀ i j, MeromorphicAt (fun y ↦ M y i j) x) (i j : ι) :
    MeromorphicAt (fun y ↦ (M y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine matrix_det fun k l ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact MeromorphicAt.const _ x
  · exact hM k l

/-- The inverse of a matrix-valued map whose entries are meromorphic at a point has entries that are
meromorphic there. The determinant may vanish at the point. -/
theorem matrix_inv_apply (hM : ∀ i j, MeromorphicAt (fun y ↦ M y i j) x) (i j : ι) :
    MeromorphicAt (fun y ↦ (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (matrix_det hM).inv.mul (matrix_adjugate hM i j)

end MeromorphicAt
