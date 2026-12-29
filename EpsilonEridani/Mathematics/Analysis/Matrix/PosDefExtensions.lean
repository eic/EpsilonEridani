/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Positive semidefinite matrices from nonnegative sesquilinear forms

This file extends `Mathlib.Analysis.Matrix.PosDef`. A sesquilinear form `B` over `ℂ` with
`0 ≤ B x x` for every `x` has a positive semidefinite matrix `B (v i) (v j)` on every family of
vectors `v`. The family may be infinite and need not be linearly independent. Symmetry of `B` is
not assumed, because over `ℂ` it follows from nonnegativity.

## Main results

* `LinearMap.IsNonneg.posSemidef_toMatrix₂Aux`: the matrix of a nonnegative sesquilinear
  form on a family of vectors is positive semidefinite.
-/

public section

open scoped ComplexOrder

/-- The matrix `B (v i) (v j)` of a nonnegative sesquilinear form `B` over `ℂ` on any family of
vectors `v` is positive semidefinite. -/
theorem LinearMap.IsNonneg.posSemidef_toMatrix₂Aux {V ι : Type*} [AddCommMonoid V] [Module ℂ V]
    {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsNonneg) (v : ι → V) :
    (LinearMap.toMatrix₂Aux ℂ v v B).PosSemidef := by
  refine Matrix.posSemidef_iff_of_complex.2 fun x ↦ ?_
  -- The quadratic form at `x` is the value of `B` on the diagonal at `∑ x i • v i`.
  convert hB.nonneg (x.sum fun i z ↦ z • v i) using 1
  simp only [Finsupp.sum, LinearMap.toMatrix₂Aux_apply]
  rw [Finset.sum_comm]
  simp [LinearMap.sum_apply, Finset.mul_sum, mul_comm]
