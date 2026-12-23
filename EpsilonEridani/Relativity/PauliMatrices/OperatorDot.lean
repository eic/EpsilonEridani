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
contracted may themselves be operators in a noncommutative complex algebra. `pauliDot_sq`
extends the scalar-vector Pauli square identity (`PauliMatrix.vectorMatrix_sq`) to this setting.
Its commutator term gives the magnetic contribution when the vector consists of covariant
derivatives.
-/

public section

noncomputable section

open Matrix Complex

namespace EpsilonEridani

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- The contraction of the three spatial Pauli matrices with a vector of possibly noncommuting
operators. The matrices act on spin indices and the entries are elements of the operator algebra. -/
def pauliDot (D : Fin 3 → A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun a b => ∑ j : Fin 3, PauliMatrix.pauliMatrix (Sum.inr j) a b • D j

@[simp]
theorem pauliDot_apply (D : Fin 3 → A) (a b : Fin 2) :
    pauliDot D a b = ∑ j : Fin 3, PauliMatrix.pauliMatrix (Sum.inr j) a b • D j := (rfl)

/-- The component expression for the Pauli contraction. -/
theorem pauliDot_eq_matrix (D : Fin 3 → A) :
    pauliDot D = !![D 2, D 0 - I • D 1; D 0 + I • D 1, -D 2] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliDot_apply, Fin.sum_univ_three, PauliMatrix.pauliMatrix, sub_eq_add_neg, add_comm]

/-- Operator-algebra maps commute with the spin contraction. -/
@[simp]
theorem map_pauliDot (f : A →ₐ[ℂ] B) (D : Fin 3 → A) :
    f.mapMatrix (pauliDot D) = pauliDot (fun j => f (D j)) := by
  ext a b
  simp

/-- Squaring the Pauli-contracted derivative yields the spin-independent covariant Laplacian
and a Pauli contraction of their cyclic commutators, without assuming commutativity. -/
theorem pauliDot_sq (D : Fin 3 → A) :
    pauliDot D ^ 2 = Matrix.scalar (Fin 2) (∑ j, D j ^ 2) +
      pauliDot (fun j => I • (D (j + 1) * D (j + 2) - D (j + 2) * D (j + 1))) := by
  rw [pauliDot_eq_matrix D, pauliDot_eq_matrix]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pow_two, Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, Fin.sum_univ_three,
      sub_mul, mul_sub, add_mul, mul_add, smul_sub, smul_smul, I_mul_I, Fin.add_def] <;> module

end EpsilonEridani
