/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import EpsilonEridani.Mathematics.Topology.Algebra.Module.FiniteDimensionExtensions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Topology.Algebra.Module.Matrix
import EpsilonEridani.Mathematics.Data.Matrix.Basic
import EpsilonEridani.Mathematics.Data.Matrix.Mul
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.Exponential.Basic
import EpsilonEridani.Mathematics.Analysis.Normed.Operator.ExponentialExtensions

/-!
# Matrix exponentials: operators, derivatives and closed forms

This file extends `Mathlib.Analysis.Normed.Algebra.MatrixExponential` with facts about the
exponential of a matrix `A`, including:

* its derivative along a scalar path, `u ↦ exp (u • A)`: this says that `exp (u • A)` solves
  the linear system `x' = A x` in matrix form;
* its agreement with the exponential of the continuous linear operator of multiplication by
  `A` on a finite coordinate space over `ℝ` or `ℂ`;
* its action on selected rows when those rows of `A` vanish outside the corresponding principal
  block: the restricted vector evolves by the exponential of that block;
* its action on a left null vector of `A`, which it fixes: the corresponding linear functional is
  conserved by the linear system;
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
- `Matrix.exp_mulVecLin_toContinuousLinearMap`: the operator of multiplication
  by `exp A` is the exponential of the operator of multiplication by `A`.
- `Matrix.exp_mulVec_comp_of_injective`: restriction to a principal block with no contributions
  from omitted columns commutes with the action of the matrix exponential.
- `EpsilonEridani.vecMul_exp_smul_eq_self_of_vecMul_eq_zero`: if `w ᵥ* A = 0`, then
  `w ᵥ* exp (t • A) = w`.
- `HasDerivWithinAt.matrix_exp_smul_const'`, `HasDerivAt.matrix_exp_smul_const'`: along a scalar
  path `f` with derivative `f'` at `t`, `d/ds exp (f s • A) = f' • (A * exp (f t • A))` at `t`.
- `Matrix.exp_apply_of_row_apply_eq_zero_of_ne`: if the off-diagonal entries of row `i` of `A`
  vanish, row `i` of `exp A` is `exp (A i i)` on the diagonal and zero elsewhere.
- `Matrix.exp_smul_eq_of_sub_mul_sub_eq_zero`: if `(A - a) (A - b) = 0` with `a ≠ b`, then
  `exp (t • A) = exp (t a) P_a + exp (t b) P_b`.
- `Matrix.exp_smul_eq_of_sub_sq_eq_zero`: if `(A - a)² = 0`, then
  `exp (t • A) = exp (t a) (1 + t (A - a))`.

## References

The entrywise computation of `Matrix.exp_apply_of_row_apply_eq_zero_of_ne` follows
`Matrix.exp_series_hasSum_exp_apply` and `Matrix.exp_apply_eq_of_forall_pow_apply_eq` in
`TauCeti.Analysis.Normed.Algebra.MatrixExponential`.
The matrix-to-operator exponential identity uses TauCeti's `ContinuousLinearMap.toMatrix_exp`.
The principal-block restriction uses TauCeti's `ContinuousLinearMap.comp_exp_of_comp_eq`.
-/

public section

variable {𝕜 𝕂 𝔸 m : Type*} [NontriviallyNormedField 𝕜]

namespace Matrix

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

/-- If the selected rows of a matrix vanish outside the columns selected by an injection,
the restricted action of its exponential agrees with the action of the principal block
exponential. -/
theorem exp_mulVec_comp_of_injective {n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [RCLike 𝕂] (A : Matrix m m 𝕂) (e : n → m)
    (he : Function.Injective e) (hA : ∀ i j, j ∉ Set.range e → A (e i) j = 0)
    (v : m → 𝕂) :
    (NormedSpace.exp A *ᵥ v) ∘ e = NormedSpace.exp (A.submatrix e e) *ᵥ (v ∘ e) := by
  let restrict := (LinearMap.funLeft 𝕂 𝕂 e).toContinuousLinearMap
  have hrestrict (w : m → 𝕂) : restrict w = w ∘ e := by
    ext i
    simp [restrict]
  have hintertwine : restrict.comp A.mulVecLin.toContinuousLinearMap =
      (A.submatrix e e).mulVecLin.toContinuousLinearMap.comp restrict := by
    ext w i
    simp only [ContinuousLinearMap.comp_apply, hrestrict, mulVecLin_toContinuousLinearMap_apply]
    exact congrFun (mulVec_comp_of_injective A w e e he hA) i
  have h := ContinuousLinearMap.comp_exp_of_comp_eq restrict hintertwine
  rw [exp_mulVecLin_toContinuousLinearMap, exp_mulVecLin_toContinuousLinearMap] at h
  simpa only [ContinuousLinearMap.comp_apply, hrestrict, mulVecLin_toContinuousLinearMap_apply]
    using congr($(h) v)

end Matrix

open scoped Matrix in
/-- **Left null vectors are fixed by the exponential.** If `w ᵥ* A = 0` for a real or complex matrix
`A`, then `w` is fixed by `exp (t • A)` for every `t`.

TauCeti's `Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero` states this for more general entries.
It is not used because its module, `TauCeti.Analysis.Normed.Algebra.MatrixExponential`, and Physlib
both declare `Matrix.det_exp`, and it is the reason this lemma is not in the `Matrix` namespace. -/
theorem EpsilonEridani.vecMul_exp_smul_eq_self_of_vecMul_eq_zero [Fintype m] [DecidableEq m]
    [RCLike 𝕂] {A : Matrix m m 𝕂} {w : m → 𝕂} (hw : w ᵥ* A = 0) (t : 𝕂) :
    w ᵥ* NormedSpace.exp (t • A) = w := by
  -- The functional `w ⬝ᵥ ·` annihilates the image of `A`, so it is invariant under the exponential.
  have h (x : m → 𝕂) : TauCeti.dotProductCLM w ((t • A).mulVecLin.toContinuousLinearMap x) =
      0 * TauCeti.dotProductCLM w x := by
    rw [Matrix.mulVecLin_toContinuousLinearMap_apply, TauCeti.dotProductCLM_apply,
      Matrix.dotProduct_mulVec, Matrix.vecMul_smul, hw, smul_zero, zero_dotProduct, zero_mul]
  funext j
  simpa only [Matrix.exp_mulVecLin_toContinuousLinearMap,
    Matrix.mulVecLin_toContinuousLinearMap_apply, TauCeti.dotProductCLM_apply,
    Matrix.dotProduct_mulVec, dotProduct_single_one, NormedSpace.exp_zero, one_mul] using
    ContinuousLinearMap.apply_exp_apply_of_apply_eq_mul (TauCeti.dotProductCLM w) h (Pi.single j 1)

section RCLike

variable [Fintype m] [DecidableEq m] [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
  [CompleteSpace 𝔸]

namespace Matrix

/-- The derivative of `u ↦ exp (u • A)` is `A * exp (u • A)`: the matrix version of
`_root_.hasDerivAt_exp_smul_const'`. -/
theorem hasDerivAt_exp_smul_const' (A : Matrix m m 𝔸) (t : 𝕂) :
    HasDerivAt (fun u : 𝕂 => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t :=
  -- The scope supplies TauCeti's `Matrix.linftyOpCompleteSpace`, and
  -- `Matrix.linftyOpTopologicalSpace_eq` identifies the topology definitionally.
  open scoped Norms.Operator in
  _root_.hasDerivAt_exp_smul_const' A t

end Matrix

variable [NormedAlgebra 𝕜 𝕂] [NormedSpace 𝕜 𝔸] [IsScalarTower 𝕜 𝕂 𝔸]

/-- The matrix exponential along a scalar path `f` differentiable within a set `T`: the derivative
of `s ↦ exp (f s • A)` within `T` at `t` is `f' • (A * exp (f t • A))`. -/
theorem HasDerivWithinAt.matrix_exp_smul_const' {f : 𝕜 → 𝕂} {f' : 𝕂} {T : Set 𝕜} {t : 𝕜}
    (hf : HasDerivWithinAt f f' T t) (A : Matrix m m 𝔸) :
    HasDerivWithinAt (fun s => NormedSpace.exp (f s • A)) (f' • (A * NormedSpace.exp (f t • A)))
      T t :=
  open scoped Matrix.Norms.Operator in
  HasDerivAt.scomp_hasDerivWithinAt t (Matrix.hasDerivAt_exp_smul_const' A (f t)) hf

/-- The matrix exponential along a differentiable scalar path `f`: the derivative of
`s ↦ exp (f s • A)` at `t` is `f' • (A * exp (f t • A))`. -/
theorem HasDerivAt.matrix_exp_smul_const' {f : 𝕜 → 𝕂} {f' : 𝕂} {t : 𝕜}
    (hf : HasDerivAt f f' t) (A : Matrix m m 𝔸) :
    HasDerivAt (fun s => NormedSpace.exp (f s • A)) (f' • (A * NormedSpace.exp (f t • A))) t :=
  hasDerivWithinAt_univ.1 (hf.hasDerivWithinAt.matrix_exp_smul_const' A)

end RCLike

namespace Matrix

variable [Fintype m] [DecidableEq m] [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- **The exponential of an unmixed row.** If the off-diagonal entries of row `i` of `A` vanish,
row `i` of `exp A` is `exp (A i i)` on the diagonal and zero elsewhere. -/
theorem exp_apply_of_row_apply_eq_zero_of_ne {A : Matrix m m 𝔸} {i : m}
    (h : ∀ j, j ≠ i → A i j = 0) (j : m) :
    NormedSpace.exp A i j = if i = j then NormedSpace.exp (A i i) else 0 := by
  -- Use the series API directly: importing TauCeti's matrix-exponential module would clash
  -- with Physlib's declaration `Matrix.det_exp`.
  have hs : HasSum (fun k : ℕ => (k.factorial⁻¹ : ℚ) • (A ^ k) i j) (NormedSpace.exp A i j) := by
    -- TauCeti's `Matrix.linftyOpCompleteSpace` supplies completeness in this scope;
    -- `Matrix.linftyOpTopologicalSpace_eq` identifies its topology with the product topology.
    open scoped Norms.Operator in
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) A).map
      (entryLinearMap ℚ 𝔸 i j).toAddMonoidHom (continuous_id.matrix_elem i j)
    simp only [Function.comp_def, LinearMap.toAddMonoidHom_coe, entryLinearMap_apply,
      Matrix.smul_apply] at hs
    -- `exact` matches the entrywise topology with that of the statement by unfolding.
    exact hs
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
