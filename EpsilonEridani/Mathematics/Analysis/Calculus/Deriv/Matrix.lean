/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Derivatives of matrix paths

Applying a matrix to a fixed vector is linear and continuous in the matrix, so a differentiable
matrix path applied to a fixed vector is again differentiable, with derivative the derivative
matrix applied to the vector (`HasDerivAt.mulVec_const`). Composed with the derivative of the
matrix exponential, this turns a matrix differential equation into the differential equation
solved by its solution with a given initial vector.

Matrices carry no global norm instance, and `HasDerivAt` needs only a topological vector space
as codomain, so the statement is about the product topology on matrices. As in
`Mathlib.Analysis.Normed.Algebra.MatrixExponential`, the `L∞` operator norm
(`Matrix.Norms.Operator`) is installed locally inside the proof only; it induces the product
topology, and no matrix norm appears in the statement.

## Main results

- `HasDerivAt.mulVec_const`: a differentiable (possibly rectangular) matrix path `M` applied to
  a fixed vector `v` has derivative `M' *ᵥ v`.
-/

public section

open Matrix

variable {𝕜 𝔸 m : Type*} [NontriviallyNormedField 𝕜]

/-- A differentiable matrix path applied to a fixed vector: the derivative of `s ↦ M s *ᵥ v` at
`t` is `M' *ᵥ v`. -/
theorem HasDerivAt.mulVec_const {n : Type*} [Finite m] [Fintype n] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸]
    {M : 𝕜 → Matrix m n 𝔸} {M' : Matrix m n 𝔸} {t : 𝕜} (hM : HasDerivAt M M' t) (v : n → 𝔸) :
    HasDerivAt (fun s => M s *ᵥ v) (M' *ᵥ v) t := by
  have := Fintype.ofFinite m
  open scoped Norms.Operator in
  -- applying a matrix to `v` is a bounded linear map for the operator norm
  let L := LinearMap.mkContinuous ((mulVecBilin 𝕜 𝕜).flip v : Matrix m n 𝔸 →ₗ[𝕜] m → 𝔸) ‖v‖
    fun M => by
      rw [LinearMap.flip_apply, mulVecBilin_apply, mul_comm]
      exact linfty_opNorm_mulVec M v
  have hL (M : Matrix m n 𝔸) : L M = M *ᵥ v := by
    simp only [L, LinearMap.mkContinuous_apply, LinearMap.flip_apply, mulVecBilin_apply]
  have h := L.hasFDerivAt.comp_hasDerivAt t hM
  simpa only [Function.comp_def, hL] using h
