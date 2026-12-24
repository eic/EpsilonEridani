/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Pauli contractions of operator-valued vectors

The spatial Pauli matrices act on a spin-half index, while the entries of the vector being
contracted may themselves be operators in a noncommutative complex algebra. `vectorMatrixOp_sq`
extends the scalar-vector Pauli square identity (`PauliMatrix.vectorMatrix_sq`) to this setting.
Its commutator term gives the magnetic contribution when the vector consists of covariant
derivatives.
-/

public section

noncomputable section

open Matrix Complex

namespace EpsilonEridani

section Module

variable {A B : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B]

/-- The complex-linear contraction of the three spatial Pauli matrices with a module-valued
vector. In particular, the vector can consist of noncommuting operators. -/
def vectorMatrixOp : (Fin 3 → A) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) A where
  toFun D := Matrix.of fun a b => ∑ j : Fin 3, PauliMatrix.pauliMatrix (Sum.inr j) a b • D j
  map_add' D E := by
    ext a b
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c D := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

@[simp]
theorem vectorMatrixOp_apply (D : Fin 3 → A) (a b : Fin 2) :
    vectorMatrixOp D a b = ∑ j : Fin 3, PauliMatrix.pauliMatrix (Sum.inr j) a b • D j := (rfl)

/-- Linear maps of the coefficient module commute with the spin contraction. -/
@[simp]
theorem map_vectorMatrixOp {F : Type*} [FunLike F A B] [LinearMapClass F ℂ A B]
    (f : F) (D : Fin 3 → A) :
    (vectorMatrixOp D).map f = vectorMatrixOp (fun j => f (D j)) := by
  ext a b
  simp

end Module

/-- For real-vector coefficients, the operator-valued contraction recovers Physlib's Pauli
vector matrix. -/
theorem vectorMatrixOp_ofReal (a : Fin 3 → ℝ) :
    vectorMatrixOp (fun j => (a j : ℂ)) = PauliMatrix.vectorMatrix a := by
  ext i j
  simp [PauliMatrix.vectorMatrix, smul_eq_mul, mul_comm, Matrix.sum_apply]

variable {A : Type*}

/-- The component expression for the Pauli contraction. -/
theorem vectorMatrixOp_eq_matrix [AddCommGroup A] [Module ℂ A] (D : Fin 3 → A) :
    vectorMatrixOp D = !![D 2, D 0 - I • D 1; D 0 + I • D 1, -D 2] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [vectorMatrixOp_apply, Fin.sum_univ_three, PauliMatrix.pauliMatrix,
      sub_eq_add_neg, add_comm]

/-- Squaring the Pauli-contracted derivative yields the spin-independent covariant Laplacian
and a Pauli contraction of their cyclic commutators, without assuming commutativity. -/
theorem vectorMatrixOp_sq [Ring A] [Algebra ℂ A] (D : Fin 3 → A) :
    vectorMatrixOp D ^ 2 = Matrix.scalar (Fin 2) (∑ j, D j ^ 2) +
      vectorMatrixOp (fun j => I • ⁅D (j + 1), D (j + 2)⁆) := by
  rw [vectorMatrixOp_eq_matrix D, vectorMatrixOp_eq_matrix]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pow_two, Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, Fin.sum_univ_three,
      sub_mul, mul_sub, add_mul, mul_add, smul_sub, smul_smul, I_mul_I, Fin.add_def,
      Ring.lie_def] <;> module

end EpsilonEridani
