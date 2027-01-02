/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraMapConj
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Trace
public import EpsilonEridani.QFT.QCD.SUNStructureConstants

/-!
# Cubic QCD colour contractions

The two trace orientations preserve the order of the matrix entries, so the contractions apply
to operator-valued colour matrices. On complex matrices their trace formulas recover the SU(3)
colour weights in the operator insertions of Beppu, Koike, Tanaka and Yoshida, Phys. Rev. D
**82** (2010), 054005, equations (1)–(2).
-/

public section

namespace EpsilonEridani.QFT.QCD

open Matrix GeneralLinearGroup RepresentationColor

/-- The two cubic colour contractions of a three-gluon operator. -/
inductive CubicColorChannel
  /-- Twice the sum of the forward and transposed trace orientations. -/
  | symmetric
  /-- Twice the difference of the forward and transposed trace orientations. -/
  | antisymmetric
  deriving DecidableEq, Fintype

variable {ι A : Type*} [Fintype ι]

section Contract

variable [NonUnitalNonAssocRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]

/-- The trilinear colour contraction `2 (Tr((XY)Z) ± Tr((XᵀYᵀ)Zᵀ))` uses the plus sign
in the symmetric channel and the minus sign in the antisymmetric channel. The factor of 2 gives the
standard QCD weights `dᵃᵇᶜ` and `i fᵃᵇᶜ` in the defining representation, with generators
normalized by `Tr(Tᵃ Tᵇ) = δᵃᵇ / 2`. -/
def CubicColorChannel.contract (c : CubicColorChannel) :
    Matrix ι ι A →ₗ[ℂ] Matrix ι ι A →ₗ[ℂ] Matrix ι ι A →ₗ[ℂ] A :=
  let forward := LinearMap.traceTrilinearMap (ι := ι) (κ := ι) (η := ι) (A := A) (R := ℂ)
    LinearMap.id LinearMap.id LinearMap.id
  let transposeMap := (Matrix.transposeLinearEquiv ι ι ℂ A).toLinearMap
  let transposed := LinearMap.traceTrilinearMap transposeMap transposeMap transposeMap
  match c with
  | .symmetric => (2 : ℂ) • (forward + transposed)
  | .antisymmetric => (2 : ℂ) • (forward + (-1 : ℂ) • transposed)

/-- The symmetric colour contraction in terms of its two trace orientations. -/
@[simp]
theorem CubicColorChannel.contract_symmetric (X Y Z : Matrix ι ι A) :
    CubicColorChannel.symmetric.contract X Y Z =
      (2 : ℂ) • ((X * Y * Z).trace + (Xᵀ * Yᵀ * Zᵀ).trace) := by
  simp [contract]

/-- The antisymmetric colour contraction in terms of its two trace orientations. -/
@[simp]
theorem CubicColorChannel.contract_antisymmetric (X Y Z : Matrix ι ι A) :
    CubicColorChannel.antisymmetric.contract X Y Z =
      (2 : ℂ) • ((X * Y * Z).trace - (Xᵀ * Yᵀ * Zᵀ).trace) := by
  simp [contract, sub_eq_add_neg]

-- Apply the transpose laws before simplifying the matrices or expanding the contraction.
/-- Transposing all three matrices preserves the symmetric colour contraction. -/
@[simp↓]
theorem CubicColorChannel.contract_symmetric_transpose (X Y Z : Matrix ι ι A) :
    CubicColorChannel.symmetric.contract Xᵀ Yᵀ Zᵀ = CubicColorChannel.symmetric.contract X Y Z := by
  simp only [contract_symmetric, transpose_transpose, add_comm]

/-- Transposing all three matrices negates the antisymmetric colour contraction. -/
@[simp↓]
theorem CubicColorChannel.contract_antisymmetric_transpose (X Y Z : Matrix ι ι A) :
    CubicColorChannel.antisymmetric.contract Xᵀ Yᵀ Zᵀ =
      -CubicColorChannel.antisymmetric.contract X Y Z := by
  simp only [contract_antisymmetric, transpose_transpose, ← smul_neg, neg_sub]

end Contract

section Star

variable [NonUnitalRing A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
  [StarRing A] [StarModule ℂ A]

/-- Taking the adjoint reverses the order of the three colour matrices in either contraction. -/
@[simp↓]
theorem CubicColorChannel.star_contract (c : CubicColorChannel) (X Y Z : Matrix ι ι A) :
    star (c.contract X Y Z) = c.contract Zᴴ Yᴴ Xᴴ := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric, star_smul, star_add,
    star_sub, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_transpose,
    transpose_conjTranspose, star_ofNat, Matrix.mul_assoc]

end Star

/-- On a product of complex-valued generator matrices and operator coefficients, the colour
weight multiplies the ordered product of the coefficients. -/
@[simp]
theorem CubicColorChannel.contract_map_smul [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] (c : CubicColorChannel) (X Y Z : Matrix ι ι ℂ)
    (a b d : A) :
    c.contract (X.map (· • a)) (Y.map (· • b)) (Z.map (· • d)) =
      c.contract X Y Z • (a * b * d) := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric, ← Matrix.transpose_map,
    trace_map_smul_mul_map_smul_mul_map_smul, smul_eq_mul]
  · rw [← add_smul, ← mul_smul]
  · rw [← sub_smul, ← mul_smul]

section CommRing

variable [CommRing A] [Algebra ℂ A]

/-- Over a commutative complex algebra the symmetric channel uses the anticommutator of the
last two colour matrices. -/
theorem CubicColorChannel.contract_symmetric_eq_two_mul_trace_mul_add (X Y Z : Matrix ι ι A) :
    CubicColorChannel.symmetric.contract X Y Z = 2 * (X * (Y * Z + Z * Y)).trace := by
  rw [contract_symmetric, trace_transpose_mul_mul]
  simp only [mul_add, trace_add, mul_assoc, Algebra.smul_def, map_ofNat]

/-- Over a commutative complex algebra the antisymmetric channel uses the commutator of the
last two colour matrices. -/
theorem CubicColorChannel.contract_antisymmetric_eq_two_mul_trace_mul_sub (X Y Z : Matrix ι ι A) :
    CubicColorChannel.antisymmetric.contract X Y Z = 2 * (X * (Y * Z - Z * Y)).trace := by
  rw [contract_antisymmetric, trace_transpose_mul_mul]
  simp only [mul_sub, trace_sub, mul_assoc, Algebra.smul_def, map_ofNat]

/-- Exchanging the last two colour matrices preserves the symmetric contraction over a
commutative complex algebra. -/
theorem CubicColorChannel.contract_symmetric_swap (X Y Z : Matrix ι ι A) :
    CubicColorChannel.symmetric.contract X Z Y = CubicColorChannel.symmetric.contract X Y Z := by
  simp only [contract_symmetric_eq_two_mul_trace_mul_add, add_comm (Z * Y)]

/-- Exchanging the last two colour matrices negates the antisymmetric contraction over a
commutative complex algebra. -/
theorem CubicColorChannel.contract_antisymmetric_swap (X Y Z : Matrix ι ι A) :
    CubicColorChannel.antisymmetric.contract X Z Y =
      -CubicColorChannel.antisymmetric.contract X Y Z := by
  simp only [contract_antisymmetric_eq_two_mul_trace_mul_sub, ← mul_neg, ← trace_neg, neg_sub]

/-- Cyclically permuting three colour matrices over a commutative complex algebra preserves
either contraction. -/
theorem CubicColorChannel.contract_cyclic (c : CubicColorChannel) (X Y Z : Matrix ι ι A) :
    c.contract X Y Z = c.contract Y Z X := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric,
    trace_mul_cycle Y Z X, trace_mul_cycle Yᵀ Zᵀ Xᵀ]

end CommRing

/-- On defining SU(N) generators the antisymmetric colour weight is `i fᵃᵇᶜ` in the
normalization of `SUNGen.suNStructConstC`. -/
theorem CubicColorChannel.contract_antisymmetric_genM (N : ℕ) (a b c : SUNGen.SUNIndex N) :
    CubicColorChannel.antisymmetric.contract (SUNGen.genM N a) (SUNGen.genM N b)
      (SUNGen.genM N c) = Complex.I * SUNGen.suNStructConstC N a b c := by
  rw [← contract_cyclic .antisymmetric (SUNGen.genM N c) (SUNGen.genM N a) (SUNGen.genM N b),
    contract_antisymmetric_eq_two_mul_trace_mul_sub, trace_mul_comm, SUNGen.suNStructConstC,
    SUNGen.genCommM, ← mul_assoc, mul_left_comm Complex.I (-2 : ℂ) Complex.I, Complex.I_mul_I]
  simp

variable [DecidableEq ι] [Ring A] [Algebra ℂ A]

/-- Both contractions are invariant under simultaneous conjugation by an invertible complex
colour matrix. -/
@[simp↓]
theorem CubicColorChannel.contract_conjAlgAutOfAlgebraMap (c : CubicColorChannel)
    (U : GeneralLinearGroup ι ℂ) (X Y Z : Matrix ι ι A) :
    c.contract (U.conjAlgAutOfAlgebraMap ℂ X) (U.conjAlgAutOfAlgebraMap ℂ Y)
      (U.conjAlgAutOfAlgebraMap ℂ Z) = c.contract X Y Z := by
  cases c <;> simp only [contract_symmetric, contract_antisymmetric,
    transpose_conjAlgAutOfAlgebraMap, ← map_mul (U.conjAlgAutOfAlgebraMap ℂ),
    ← map_mul ((GeneralLinearGroup.inverseTranspose U).conjAlgAutOfAlgebraMap ℂ),
    trace_conjAlgAutOfAlgebraMap]

end EpsilonEridani.QFT.QCD
