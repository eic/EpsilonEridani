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
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Intertwining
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
* its action on coefficients restricted to a block receiving no contributions from outside the
  block, which agrees with the exponential of the corresponding principal submatrix;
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
- `Matrix.exp_mulVecLin_toContinuousLinearMap`: the operator of multiplication
  by `exp A` is the exponential of the operator of multiplication by `A`.
- `HasDerivAt.matrix_exp_smul_const'`: along a scalar path `f` with derivative `f'` at `t`,
  `d/ds exp (f s • A) = f' • (A * exp (f t • A))` at `t`.
- `Matrix.exp_apply_of_row_apply_eq_zero_of_ne`: if the off-diagonal entries of row `i` of `A`
  vanish, row `i` of `exp A` is `exp (A i i)` on the diagonal and zero elsewhere.
- `Matrix.exp_mulVec_comp_of_injective`: matrix exponential evolution commutes with
  restriction to a block receiving no contributions from outside the block.
- `Matrix.exp_smul_eq_of_sub_mul_sub_eq_zero`: if `(A - a) (A - b) = 0` with `a ≠ b`, then
  `exp (t • A) = exp (t a) P_a + exp (t b) P_b`.
- `Matrix.exp_smul_eq_of_sub_sq_eq_zero`: if `(A - a)² = 0`, then
  `exp (t • A) = exp (t a) (1 + t (A - a))`.

## References

The entrywise computation of `Matrix.exp_apply_of_row_apply_eq_zero_of_ne` and the
intertwining argument for block restriction follow `Matrix.exp_series_hasSum_exp_apply` and
`Matrix.exp_mul_eq_mul_exp_of_mul_eq_mul` in `TauCeti.Analysis.Normed.Algebra.MatrixExponential`.
The exponential-series steps use Mathlib's API and TauCeti's operator-norm completeness instance,
since the TauCeti matrix-exponential module and Physlib's Lie trace formula both define
`Matrix.det_exp`. The block argument uses TauCeti's `Matrix.submatrix_mul_of_injective` and
`Matrix.pow_mul_eq_mul_pow_of_mul_eq_mul`. The matrix-to-operator exponential identity uses
TauCeti's `ContinuousLinearMap.toMatrix_exp`.
-/

public section

variable {𝕜 𝕂 𝔸 m : Type*} [NontriviallyNormedField 𝕜]

namespace Matrix

/-- The continuous linear map associated with matrix multiplication acts by `mulVec`. -/
@[simp]
theorem mulVecLin_toContinuousLinearMap_apply {n : Type*} [Fintype n] [CompleteSpace 𝕜]
    (A : Matrix m n 𝕜) (v : n → 𝕜) : A.mulVecLin.toContinuousLinearMap v = A *ᵥ v := by
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]

/-- Scaling a matrix scales its continuous linear map of multiplication. -/
theorem smul_mulVecLin_toContinuousLinearMap {n : Type*} [Fintype n] [CompleteSpace 𝕜]
    (A : Matrix m n 𝕜) (t : 𝕜) :
    (t • A).mulVecLin.toContinuousLinearMap = t • A.mulVecLin.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  simp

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

end Matrix

section RCLike

variable [Fintype m] [DecidableEq m] [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
  [CompleteSpace 𝔸]

namespace Matrix

/-- The derivative of `u ↦ exp (u • A)` is `A * exp (u • A)`: the matrix version of
`_root_.hasDerivAt_exp_smul_const'`. -/
theorem hasDerivAt_exp_smul_const' (A : Matrix m m 𝔸) (t : 𝕂) :
    HasDerivAt (fun u : 𝕂 => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t :=
  open scoped Norms.Operator in
  _root_.hasDerivAt_exp_smul_const' A t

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
  have hs : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℚ) • (A ^ k) i j) (NormedSpace.exp A i j) := by
    open scoped Norms.Operator in
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) A).map
      (entryLinearMap ℚ 𝔸 i j).toAddMonoidHom (continuous_id.matrix_elem i j)
    simp only [Function.comp_def, LinearMap.toAddMonoidHom_coe, entryLinearMap_apply,
      Matrix.smul_apply] at hs
    exact hs
  -- row `i` of each power of `A` is that of the scalar diagonal matrix `A i i`
  simp only [pow_apply_of_row_apply_eq_zero_of_ne h, smul_ite, smul_zero] at hs
  refine hs.unique ?_
  split_ifs
  · exact NormedSpace.exp_series_hasSum_exp' _
  · exact hasSum_zero

/-- If the rows selected by `e` receive no contributions from columns outside its range,
exponential evolution of the selected coefficients agrees with evolution by the principal block. -/
theorem exp_mulVec_comp_of_injective {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m m 𝔸) (e : n → m) (he : Function.Injective e)
    (hA : ∀ i j, j ∉ Set.range e → A (e i) j = 0) (v : m → 𝔸) :
    (NormedSpace.exp A *ᵥ v) ∘ e = NormedSpace.exp (A.submatrix e e) *ᵥ (v ∘ e) := by
  let X := (1 : Matrix m m 𝔸).submatrix e (Equiv.refl m)
  have hX (w : m → 𝔸) : X *ᵥ w = w ∘ e := by
    change (1 : Matrix m m 𝔸).submatrix e (Equiv.refl m) *ᵥ w = w ∘ e
    rw [Matrix.submatrix_mulVec_equiv]
    simp
  have h : A.submatrix e e * X = X * A := by
    dsimp only [X]
    rw [Matrix.one_submatrix_mul, ← Matrix.submatrix_mul_of_injective A 1 e e _ he]
    · simp
    · exact fun i j hj => by_contra fun hn => hj (hA i j hn)
  have hexp : NormedSpace.exp (A.submatrix e e) * X = X * NormedSpace.exp A := by
    open scoped Norms.Operator in
    have hs₁ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (A.submatrix e e)).map
      (mulRightLinearMap n ℚ X).toAddMonoidHom (continuous_id.matrix_mul continuous_const)
    open scoped Norms.Operator in
    have hs₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) A).map
      (mulLeftLinearMap m ℚ X).toAddMonoidHom (continuous_const.matrix_mul continuous_id)
    refine hs₁.unique (hs₂.congr_fun fun k => ?_)
    simpa only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, mulRightLinearMap_apply,
      mulLeftLinearMap_apply, Matrix.smul_mul, Matrix.mul_smul] using
      congrArg ((k.factorial⁻¹ : ℚ) • ·) (Matrix.pow_mul_eq_mul_pow_of_mul_eq_mul h k)
  simpa only [← Matrix.mulVec_mulVec, hX] using
    congrArg (fun M : Matrix n m 𝔸 => M *ᵥ v) hexp.symm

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
