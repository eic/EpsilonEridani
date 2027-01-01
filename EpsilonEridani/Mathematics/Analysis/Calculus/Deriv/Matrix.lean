/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Derivatives of matrix paths

Applying a matrix to a fixed vector is linear and continuous in the matrix, so a differentiable
matrix path applied to a fixed vector is again differentiable, with derivative the derivative
matrix applied to the vector (`HasDerivAt.mulVec_const`, and `HasDerivWithinAt.mulVec_const` for
derivatives within a set). Composed with the derivative of the
matrix exponential, this turns a matrix differential equation into the differential equation
solved by its solution with a given initial vector.

Matrices carry no global norm instance, and `HasDerivAt` needs only a topological vector space
as codomain, so the statement is about the product topology on matrices. As in
`Mathlib.Analysis.Normed.Algebra.MatrixExponential`, the `L∞` operator norm
(`Matrix.Norms.Operator`) is installed locally inside the proof only; it induces the product
topology, and no matrix norm appears in the statement.

Derivatives of a matrix path can also be taken entry by entry, with entries in any normed
space `F` over `𝕜`. Antisymmetry is preserved: the entrywise derivatives of a family of
antisymmetric matrices form an antisymmetric matrix, as used for derivatives of tensors with two
antisymmetric lower indices, such as field strengths.

## Main results

- `HasDerivWithinAt.mulVec_const`, `HasDerivAt.mulVec_const`: a differentiable (possibly
  rectangular) matrix path `M` applied to a fixed vector `v` has derivative `M' *ᵥ v`.
- `Matrix.transpose_eq_neg_of_hasDerivAt`, `Matrix.transpose_eq_neg_of_hasLineDerivAt`: the
  entrywise derivatives of an antisymmetric family of matrices are antisymmetric.
-/

public section

open Matrix

variable {𝕜 𝔸 m : Type*} [NontriviallyNormedField 𝕜]

/-- A matrix path differentiable within a set, applied to a fixed vector: the derivative of
`s ↦ M s *ᵥ v` within `T` at `t` is `M' *ᵥ v`. -/
theorem HasDerivWithinAt.mulVec_const {n : Type*} [Finite m] [Fintype n] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸] {M : 𝕜 → Matrix m n 𝔸} {M' : Matrix m n 𝔸} {T : Set 𝕜} {t : 𝕜}
    (hM : HasDerivWithinAt M M' T t) (v : n → 𝔸) :
    HasDerivWithinAt (fun s => M s *ᵥ v) (M' *ᵥ v) T t := by
  have := Fintype.ofFinite m
  open scoped Norms.Operator in
  -- applying a matrix to `v` is a bounded linear map for the operator norm
  let L := LinearMap.mkContinuous ((mulVecBilin 𝕜 𝕜).flip v : Matrix m n 𝔸 →ₗ[𝕜] m → 𝔸) ‖v‖
    fun M => by
      rw [LinearMap.flip_apply, mulVecBilin_apply, mul_comm]
      exact linfty_opNorm_mulVec M v
  have hL (M : Matrix m n 𝔸) : L M = M *ᵥ v := by
    simp only [L, LinearMap.mkContinuous_apply, LinearMap.flip_apply, mulVecBilin_apply]
  have h := L.hasFDerivAt.comp_hasDerivWithinAt t hM
  simpa only [Function.comp_def, hL] using h

/-- A differentiable matrix path applied to a fixed vector: the derivative of `s ↦ M s *ᵥ v` at
`t` is `M' *ᵥ v`. -/
theorem HasDerivAt.mulVec_const {n : Type*} [Finite m] [Fintype n] [NormedRing 𝔸]
    [NormedAlgebra 𝕜 𝔸]
    {M : 𝕜 → Matrix m n 𝔸} {M' : Matrix m n 𝔸} {t : 𝕜} (hM : HasDerivAt M M' t) (v : n → 𝔸) :
    HasDerivAt (fun s => M s *ᵥ v) (M' *ᵥ v) t :=
  hasDerivWithinAt_univ.1 (hM.hasDerivWithinAt.mulVec_const v)

namespace Matrix

open Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The entrywise derivative of a differentiable family of matrices that are antisymmetric near
the point is antisymmetric. -/
theorem transpose_eq_neg_of_hasDerivAt {n : Type*} {c : 𝕜 → Matrix n n F} {t : 𝕜}
    (hc : ∀ᶠ s in 𝓝 t, (c s)ᵀ = -c s) {d : Matrix n n F}
    (h : ∀ i j, HasDerivAt (fun s => c s i j) (d i j) t) : dᵀ = -d := by
  ext i j
  have e : (fun s => c s j i) =ᶠ[𝓝 t] fun s => -c s i j :=
    hc.mono fun s hs => apply_eq_neg_of_transpose_eq_neg hs i j
  rw [transpose_apply, Matrix.neg_apply]
  exact (h j i).unique ((h i j).fun_neg.congr_of_eventuallyEq e)

/-- The entrywise line derivatives of a field of matrices that are antisymmetric along the line
near the point are antisymmetric. -/
theorem transpose_eq_neg_of_hasLineDerivAt {E n : Type*} [AddCommGroup E] [Module 𝕜 E]
    {X : E → Matrix n n F} {x v : E} (hX : ∀ᶠ s in 𝓝 (0 : 𝕜), (X (x + s • v))ᵀ = -X (x + s • v))
    {d : Matrix n n F} (h : ∀ i j, HasLineDerivAt 𝕜 (fun y => X y i j) (d i j) x v) : dᵀ = -d :=
  -- `HasLineDerivAt` is by definition `HasDerivAt` along the line `t ↦ x + t • v`.
  transpose_eq_neg_of_hasDerivAt hX fun i j => h i j

end Matrix
