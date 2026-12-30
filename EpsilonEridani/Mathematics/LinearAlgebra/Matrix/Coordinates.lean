/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Data.Matrix.Basic

/-!
# Coordinates of matrix families

A family of matrices has one coordinate for each label, row and column.
-/

public section

namespace EpsilonEridani

variable {ι m n : Type*}

/-- View a family of matrices as a function of its label, row and column indices. -/
def matrixFamilyCoordinates (R : Type*) [Semiring R] :
    (ι → Matrix m n R) ≃ₗ[R] (ι × m × n → R) :=
  ((LinearEquiv.curry R R ι (m × n)).trans
    (LinearEquiv.piCongrRight fun _ =>
      (LinearEquiv.curry R R m n).trans (Matrix.ofLinearEquiv R))).symm

/-- The forward coordinate equivalence reads the entry at the given indices. -/
@[simp]
theorem matrixFamilyCoordinates_apply {R : Type*} [Semiring R]
    (X : ι → Matrix m n R) (i : ι × m × n) :
    matrixFamilyCoordinates R X i = X i.1 i.2.1 i.2.2 := by
  simp [matrixFamilyCoordinates, Function.uncurry_def]

/-- The inverse coordinate equivalence assembles the entries into a matrix family. -/
@[simp]
theorem matrixFamilyCoordinates_symm_apply {R : Type*} [Semiring R]
    (f : ι × m × n → R) (i : ι) (a : m) (b : n) :
    (matrixFamilyCoordinates R).symm f i a b = f (i, a, b) := by
  simp [matrixFamilyCoordinates]

end EpsilonEridani
