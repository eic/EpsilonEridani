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

variable {ι m n M : Type*}

/-- View a family of matrices as a function of its label, row and column indices. -/
def matrixFamilyCoordinates (R : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    (ι → Matrix m n M) ≃ₗ[R] (ι × m × n → M) :=
  ((LinearEquiv.curry R M ι (m × n)).trans
    (LinearEquiv.piCongrRight fun _ =>
      (LinearEquiv.curry R M m n).trans (Matrix.ofLinearEquiv R))).symm

/-- The forward coordinate equivalence reads the entry at the given indices. -/
@[simp]
theorem matrixFamilyCoordinates_apply {R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (X : ι → Matrix m n M) (i : ι × m × n) :
    matrixFamilyCoordinates R X i = X i.1 i.2.1 i.2.2 := by
  simp [matrixFamilyCoordinates, Function.uncurry_def]

/-- The inverse coordinate equivalence assembles the entries into a matrix family. -/
@[simp]
theorem matrixFamilyCoordinates_symm_apply {R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : ι × m × n → M) (i : ι) (a : m) (b : n) :
    (matrixFamilyCoordinates R).symm f i a b = f (i, a, b) := by
  simp [matrixFamilyCoordinates]

end EpsilonEridani
