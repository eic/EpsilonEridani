/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.AlgebraMapConj
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Trace

/-!
# Cubic QCD colour contractions

The two trace orientations preserve the order of the matrix entries, so the contractions apply
to operator-valued colour matrices. On complex matrices they recover the anticommutator and
commutator formulas of Beppu, Koike, Tanaka and Yoshida, Phys. Rev. D **82** (2010), 054005,
equations (1)–(2).
-/

public section

namespace EpsilonEridani.QFT.QCD

open Matrix GeneralLinearGroup

/-- The two cubic colour contractions of a three-gluon operator. -/
inductive ColorChannel
  /-- The sum of the forward and transposed trace orientations. -/
  | symmetric
  /-- The difference of the forward and transposed trace orientations. -/
  | antisymmetric
  deriving DecidableEq, Fintype

variable {ι A : Type*} [Fintype ι]

section Contract

variable [NonUnitalNonAssocRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]

/-- The trilinear colour contraction `2 (Tr(XYZ) ± Tr(XᵀYᵀZᵀ))` uses the plus sign in the
symmetric channel and the minus sign in the antisymmetric channel. The factor of 2 gives the
standard QCD weights `dᵃᵇᶜ` and `i fᵃᵇᶜ` in the defining representation, with generators
normalized by `Tr(Tᵃ Tᵇ) = δᵃᵇ / 2`. -/
def ColorChannel.contract (c : ColorChannel) :
    Matrix ι ι A →ₗ[ℂ] Matrix ι ι A →ₗ[ℂ] Matrix ι ι A →ₗ[ℂ] A :=
  let forward := LinearMap.traceTrilinearMap (ι := ι) (A := A) (R := ℂ)
    LinearMap.id LinearMap.id LinearMap.id
  let transposeMap := (Matrix.transposeLinearEquiv ι ι ℂ A).toLinearMap
  let transposed := LinearMap.traceTrilinearMap transposeMap transposeMap transposeMap
  match c with
  | .symmetric => (2 : ℂ) • (forward + transposed)
  | .antisymmetric => (2 : ℂ) • (forward + (-1 : ℂ) • transposed)

/-- The symmetric colour contraction in terms of its two trace orientations. -/
@[simp]
theorem ColorChannel.contract_symmetric (X Y Z : Matrix ι ι A) :
    ColorChannel.symmetric.contract X Y Z =
      (2 : ℂ) • ((X * Y * Z).trace + (Xᵀ * Yᵀ * Zᵀ).trace) := by
  simp [contract]

/-- The antisymmetric colour contraction in terms of its two trace orientations. -/
@[simp]
theorem ColorChannel.contract_antisymmetric (X Y Z : Matrix ι ι A) :
    ColorChannel.antisymmetric.contract X Y Z =
      (2 : ℂ) • ((X * Y * Z).trace - (Xᵀ * Yᵀ * Zᵀ).trace) := by
  simp [contract, sub_eq_add_neg]

-- Apply the transpose laws before simplifying the matrices or expanding the contraction.
/-- Transposing all three matrices preserves the symmetric colour contraction. -/
@[simp↓]
theorem ColorChannel.contract_symmetric_transpose (X Y Z : Matrix ι ι A) :
    ColorChannel.symmetric.contract Xᵀ Yᵀ Zᵀ = ColorChannel.symmetric.contract X Y Z := by
  simp only [contract_symmetric, transpose_transpose, add_comm]

/-- Transposing all three matrices negates the antisymmetric colour contraction. -/
@[simp↓]
theorem ColorChannel.contract_antisymmetric_transpose (X Y Z : Matrix ι ι A) :
    ColorChannel.antisymmetric.contract Xᵀ Yᵀ Zᵀ = -ColorChannel.antisymmetric.contract X Y Z := by
  simp only [contract_antisymmetric, transpose_transpose, ← smul_neg, neg_sub]

end Contract

section Star

variable [NonUnitalRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
  [StarRing A] [StarModule ℂ A]

/-- Taking the adjoint reverses the order of the three colour matrices in either contraction. -/
theorem ColorChannel.star_contract (c : ColorChannel) (X Y Z : Matrix ι ι A) :
    star (c.contract X Y Z) = c.contract Zᴴ Yᴴ Xᴴ := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric, star_smul, star_add,
    star_sub, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_transpose,
    transpose_conjTranspose, star_ofNat, Matrix.mul_assoc]

end Star

variable [Ring A] [Algebra ℂ A]

/-- On a product of complex-valued generator matrices and operator coefficients, the colour
weight multiplies the ordered product of the coefficients. -/
@[simp]
theorem ColorChannel.contract_map_smul (c : ColorChannel) (X Y Z : Matrix ι ι ℂ)
    (a b d : A) :
    c.contract (X.map (· • a)) (Y.map (· • b)) (Z.map (· • d)) =
      c.contract X Y Z • (a * b * d) := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric, ← Matrix.transpose_map,
    trace_map_smul_mul_map_smul_mul_map_smul, smul_eq_mul]
  · rw [← add_smul, ← mul_smul]
  · rw [← sub_smul, ← mul_smul]

private theorem trace_transpose_mul_mul (X Y Z : Matrix ι ι ℂ) :
    (Xᵀ * Yᵀ * Zᵀ).trace = (X * (Z * Y)).trace := by
  rw [Matrix.mul_assoc, ← transpose_mul Z Y, trace_transpose_mul]

/-- For complex-valued colour matrices the symmetric channel uses the anticommutator of the
last two colour matrices. -/
theorem ColorChannel.contract_symmetric_eq_two_mul_trace_mul_add (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.symmetric.contract X Y Z = 2 * (X * (Y * Z + Z * Y)).trace := by
  rw [contract_symmetric, trace_transpose_mul_mul]
  simp only [mul_add, trace_add, mul_assoc, smul_eq_mul]

/-- For complex-valued colour matrices the antisymmetric channel uses the commutator of the
last two colour matrices. -/
theorem ColorChannel.contract_antisymmetric_eq_two_mul_trace_mul_sub (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.antisymmetric.contract X Y Z = 2 * (X * (Y * Z - Z * Y)).trace := by
  rw [contract_antisymmetric, trace_transpose_mul_mul]
  simp only [mul_sub, trace_sub, mul_assoc, smul_eq_mul]

/-- Exchanging the last two complex colour matrices preserves the symmetric contraction. -/
theorem ColorChannel.contract_symmetric_swap (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.symmetric.contract X Z Y = ColorChannel.symmetric.contract X Y Z := by
  simp only [contract_symmetric_eq_two_mul_trace_mul_add, add_comm (Z * Y)]

/-- Exchanging the last two complex colour matrices negates the antisymmetric contraction. -/
theorem ColorChannel.contract_antisymmetric_swap (X Y Z : Matrix ι ι ℂ) :
    ColorChannel.antisymmetric.contract X Z Y = -ColorChannel.antisymmetric.contract X Y Z := by
  simp only [contract_antisymmetric_eq_two_mul_trace_mul_sub, ← mul_neg, ← trace_neg, neg_sub]

/-- Cyclically permuting three complex colour matrices preserves either contraction. -/
theorem ColorChannel.contract_cyclic (c : ColorChannel) (X Y Z : Matrix ι ι ℂ) :
    c.contract X Y Z = c.contract Y Z X := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric,
    trace_mul_cycle Y Z X, trace_mul_cycle Yᵀ Zᵀ Xᵀ]

variable [DecidableEq ι]

/-- Both contractions are invariant under simultaneous conjugation by an invertible complex
colour matrix. -/
@[simp↓]
theorem ColorChannel.contract_conjAlgAutOfAlgebraMap (c : ColorChannel) (U : GeneralLinearGroup ι ℂ)
    (X Y Z : Matrix ι ι A) :
    c.contract (U.conjAlgAutOfAlgebraMap ℂ X) (U.conjAlgAutOfAlgebraMap ℂ Y)
      (U.conjAlgAutOfAlgebraMap ℂ Z) = c.contract X Y Z := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric,
    transpose_conjAlgAutOfAlgebraMap, ← map_mul (U.conjAlgAutOfAlgebraMap ℂ),
    ← map_mul ((GeneralLinearGroup.inverseTranspose U).conjAlgAutOfAlgebraMap ℂ),
    trace_conjAlgAutOfAlgebraMap]

end EpsilonEridani.QFT.QCD
