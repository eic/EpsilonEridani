/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Matrix multiplication on families

Left and right multiplication by fixed matrices acts pointwise on a family of matrices.
-/

public section

namespace EpsilonEridani

open Matrix

/-- Evaluate the pointwise linear action of left and right matrix multiplication on a family. -/
@[simp]
theorem compLeft_mulRightLinearMap_comp_mulLeftLinearMap_apply
    {ι m n p q R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [Fintype m] [Fintype n]
    (L : Matrix p m A) (M : Matrix n q A) (X : ι → Matrix m n A) :
    (((mulRightLinearMap p R M).comp (mulLeftLinearMap n R L)).compLeft ι) X =
      fun i => L * X i * M := by
  rfl

end EpsilonEridani
