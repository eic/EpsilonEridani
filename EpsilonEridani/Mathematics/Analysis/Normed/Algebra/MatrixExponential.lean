/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Analysis.Normed.Operator.Exponential
import EpsilonEridani.Mathematics.Data.Matrix.Basic
import EpsilonEridani.Mathematics.Data.Matrix.Mul
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.Exponential

/-!
# Matrix exponentials: operators, derivatives and closed forms

This file extends `Mathlib.Analysis.Normed.Algebra.MatrixExponential` with facts about the
exponential of a matrix `A`, including:

* its derivative along a scalar path, `u ↦ exp (u • A)`: this says that `exp (u • A)` solves
  the linear system `x' = A x` in matrix form;
* its agreement with the exponential of the continuous linear operator of multiplication by
  `A` on a finite coordinate space over `ℝ` or `ℂ`;
* its entries on a row `i` whose off-diagonal entries vanish: such a row of `exp A` is
  `exp (A i i)` on the diagonal and zero elsewhere. This is the closed form of a component of a
  linear system whose evolution receives no contribution from any other component, e.g. a
  non-singlet channel of DGLAP evolution in moment space, inside a system whose other components
  mix;
* its closed form when `A` has entries in `𝕂 = ℝ` or `ℂ` and is annihilated by a split quadratic
  polynomial, with distinct roots `a ≠ b` (`exp (t • A) = exp (t a) P_a + exp (t b) P_b` with
  the spectral projectors `P_a = (A - b) / (a - b)`, `P_b = (A - a) / (b - a)`) or with a double
  root `a` (`exp (t • A) = exp (t a) (1 + t (A - a))`). These are the matrix forms of
  `NormedSpace.exp_smul_eq_of_sub_mul_sub_eq_zero` and
  `NormedSpace.exp_smul_eq_of_sub_sq_eq_zero`; every `2 × 2` matrix over `ℂ` is in one of the
  two cases (`Matrix.sub_scalar_mul_sub_scalar_eq_zero_of_sq_eq_discr`).

Mathlib computes the derivative in a normed algebra (`hasDerivAt_exp_smul_const'`), and
matrices carry no global norm instance. `HasDerivAt` itself needs only a topological vector space
as codomain, so the statements below are about the product topology on `Matrix m m 𝔸`, the one
`NormedSpace.exp` uses on matrices. As in `Matrix.exp_add_of_commute`, the `L∞` operator norm
(`Matrix.Norms.Operator`) is installed locally inside the proofs only; it induces the product
topology, and no matrix norm appears in any statement.

Solving `x' = A x` for an initial vector also needs the derivative of a matrix path applied to
that vector; that generic matrix-calculus step is `HasDerivAt.mulVec_const` in
`EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.Matrix`.

## Main results

- `Matrix.hasDerivAt_exp_smul_const'`: `d/du exp (u • A) = A * exp (u • A)`.
- `EpsilonEridani.exp_mulVecLin_toContinuousLinearMap`: the operator of multiplication
  by `exp A` is the exponential of the operator of multiplication by `A`.
- `HasDerivAt.matrix_exp_smul_const'`: along a scalar path `f` with derivative `f'` at `t`,
  `d/ds exp (f s • A) = f' • (A * exp (f t • A))` at `t`.
- `Matrix.exp_apply_of_row_apply_eq_zero_of_ne`: if the off-diagonal entries of row `i` of `A`
  vanish, row `i` of `exp A` is `exp (A i i)` on the diagonal and zero elsewhere.
- `Matrix.exp_smul_eq_of_sub_mul_sub_eq_zero`: if `(A - a) (A - b) = 0` with `a ≠ b`, then
  `exp (t • A) = exp (t a) P_a + exp (t b) P_b`.
- `Matrix.exp_smul_eq_of_sub_sq_eq_zero`: if `(A - a)² = 0`, then
  `exp (t • A) = exp (t a) (1 + t (A - a))`.

## References

The entrywise comparison of exponential series in
`Matrix.exp_apply_of_row_apply_eq_zero_of_ne` follows the two steps
`Matrix.exp_series_hasSum_exp_apply` and `Matrix.exp_apply_eq_of_forall_pow_apply_eq` of
`TauCeti.Analysis.Normed.Algebra.MatrixExponential`: the exponential series is read off at a
single entry, and the resulting sums are compared through the entries of the powers. The
argument uses Mathlib's exponential-series API directly. The matrix-to-operator exponential
identity uses TauCeti's `ContinuousLinearMap.toMatrix_exp`.
-/

public section

/-! The two private helpers below take the `CompleteSpace` instance of a general normed algebra
as an explicit argument. Under the scoped operator norm, typeclass synthesis cannot match the
`CompleteSpace` instance of the product uniformity on `Matrix m m 𝔸` against the operator-norm
uniformity of the normed algebra structure: the two uniformities agree only beyond instance
transparency, so a local `letI : CompleteSpace (Matrix m m 𝔸)` is rejected for the same reason.
An explicit argument instead leaves the check to the elaborator's definitional equality. -/

/-- `_root_.hasDerivAt_exp_smul_const'` with the completeness of the algebra passed explicitly. -/
private theorem hasDerivAt_exp_smul_const_of_completeSpace {𝕂 A : Type*} [RCLike 𝕂]
    [NormedRing A] [NormedAlgebra 𝕂 A] (hA : CompleteSpace A) (x : A) (t : 𝕂) :
    HasDerivAt (fun u : 𝕂 => NormedSpace.exp (u • x)) (x * NormedSpace.exp (t • x)) t := by
  have := hA
  exact _root_.hasDerivAt_exp_smul_const' x t

/-- `NormedSpace.exp_series_hasSum_exp'` over `ℚ`, with the completeness of the algebra passed
explicitly. -/
private theorem exp_series_hasSum_exp_of_completeSpace {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ A] (hA : CompleteSpace A) (x : A) :
    HasSum (fun n => (n.factorial⁻¹ : ℚ) • x ^ n) (NormedSpace.exp x) := by
  have := hA
  exact NormedSpace.exp_series_hasSum_exp' x

variable {𝕜 𝕂 𝔸 m : Type*} [NontriviallyNormedField 𝕜]

namespace EpsilonEridani

/-- In the coordinate basis, the operator exponential of multiplication by a matrix agrees
with multiplication by the matrix exponential. -/
theorem exp_mulVecLin_toContinuousLinearMap [Fintype m] [DecidableEq m] [RCLike 𝕂]
    (A : Matrix m m 𝕂) :
    NormedSpace.exp A.mulVecLin.toContinuousLinearMap =
      (NormedSpace.exp A).mulVecLin.toContinuousLinearMap := by
  have h := ContinuousLinearMap.toMatrix_exp (Pi.basisFun 𝕂 m)
    A.mulVecLin.toContinuousLinearMap
  simp only [LinearMap.toMatrix_eq_toMatrix', LinearMap.coe_toContinuousLinearMap,
    Matrix.toMatrix'_mulVecLin] at h
  apply ContinuousLinearMap.coe_injective
  rw [LinearMap.coe_toContinuousLinearMap, ← h, LinearMap.mulVecLin_toMatrix']

end EpsilonEridani

section RCLike

variable [Fintype m] [DecidableEq m] [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
  [CompleteSpace 𝔸]

namespace Matrix

/-- The derivative of `u ↦ exp (u • A)` is `A * exp (u • A)`: the matrix version of
`_root_.hasDerivAt_exp_smul_const'`. -/
theorem hasDerivAt_exp_smul_const' (A : Matrix m m 𝔸) (t : 𝕂) :
    HasDerivAt (fun u : 𝕂 => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t :=
  open scoped Norms.Operator in
  hasDerivAt_exp_smul_const_of_completeSpace (inferInstance : CompleteSpace (Matrix m m 𝔸)) A t

end Matrix

variable [NormedAlgebra 𝕜 𝕂] [NormedSpace 𝕜 𝔸] [IsScalarTower 𝕜 𝕂 𝔸]

/-- The matrix exponential along a differentiable scalar path `f`: the derivative of
`s ↦ exp (f s • A)` at `t` is `f' • (A * exp (f t • A))`. -/
theorem HasDerivAt.matrix_exp_smul_const' {f : 𝕜 → 𝕂} {f' : 𝕂} {t : 𝕜}
    (hf : HasDerivAt f f' t) (A : Matrix m m 𝔸) :
    HasDerivAt (fun s => NormedSpace.exp (f s • A)) (f' • (A * NormedSpace.exp (f t • A))) t :=
  open scoped Matrix.Norms.Operator in
  HasDerivAt.scomp t (Matrix.hasDerivAt_exp_smul_const' A (f t)) hf

end RCLike

namespace Matrix

variable [Fintype m] [DecidableEq m] [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- **The exponential of an unmixed row.** If the off-diagonal entries of row `i` of `A` vanish,
row `i` of `exp A` is `exp (A i i)` on the diagonal and zero elsewhere. -/
theorem exp_apply_of_row_apply_eq_zero_of_ne {A : Matrix m m 𝔸} {i : m}
    (h : ∀ j, j ≠ i → A i j = 0) (j : m) :
    NormedSpace.exp A i j = if i = j then NormedSpace.exp (A i i) else 0 := by
  -- the exponential series of `A`, read off at entry `(i, j)`; the entry map is continuous for
  -- the operator-norm topology, which is the product topology
  have hs : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℚ) • (A ^ k) i j) (NormedSpace.exp A i j) := by
    open scoped Norms.Operator in
    have h := (exp_series_hasSum_exp_of_completeSpace
      (inferInstance : CompleteSpace (Matrix m m 𝔸)) A).map
        (entryAddMonoidHom 𝔸 i j) (continuous_id.matrix_elem i j)
    -- `simp only` reads the entrywise `•`; the final `exact` (not `simpa`) matches the topology
    -- of `𝔸` reached through the operator norm with that of the statement by unfolding
    simp only [Function.comp_def, entryAddMonoidHom_apply, Matrix.smul_apply] at h
    exact h
  -- row `i` of each power of `A` is that of the scalar diagonal matrix `A i i`
  simp only [pow_apply_of_row_apply_eq_zero_of_ne h, smul_ite, smul_zero] at hs
  refine hs.unique ?_
  split_ifs
  · exact NormedSpace.exp_series_hasSum_exp' _
  · exact hasSum_zero

end Matrix

section TwoEigenvalues

namespace Matrix

variable [Fintype m] [DecidableEq m] [RCLike 𝕂]

/-- **The exponential of a matrix with two distinct eigenvalues.** If `(A - a) (A - b) = 0` with
`a ≠ b`, then `exp (t • A) = exp (t a) P_a + exp (t b) P_b`, with the spectral projectors
`P_a = (a - b)⁻¹ (A - b)` and `P_b = (b - a)⁻¹ (A - a)`. -/
theorem exp_smul_eq_of_sub_mul_sub_eq_zero {A : Matrix m m 𝕂} {a b : 𝕂} (hab : a ≠ b)
    (h : (A - scalar m a) * (A - scalar m b) = 0) (t : 𝕂) :
    NormedSpace.exp (t • A) = NormedSpace.exp (t * a) • ((a - b)⁻¹ • (A - scalar m b)) +
      NormedSpace.exp (t * b) • ((b - a)⁻¹ • (A - scalar m a)) := by
  simp only [← algebraMap_self_eq_scalar] at h ⊢
  open scoped Norms.Operator in
  exact NormedSpace.exp_smul_eq_of_sub_mul_sub_eq_zero hab h t

/-- **The exponential of a matrix with a double eigenvalue.** If `(A - a)² = 0`, then
`exp (t • A) = exp (t a) (1 + t (A - a))`. -/
theorem exp_smul_eq_of_sub_sq_eq_zero {A : Matrix m m 𝕂} {a : 𝕂} (h : (A - scalar m a) ^ 2 = 0)
    (t : 𝕂) :
    NormedSpace.exp (t • A) = NormedSpace.exp (t * a) • (1 + t • (A - scalar m a)) := by
  simp only [← algebraMap_self_eq_scalar] at h ⊢
  open scoped Norms.Operator in
  exact NormedSpace.exp_smul_eq_of_sub_sq_eq_zero h t

end Matrix

end TwoEigenvalues
