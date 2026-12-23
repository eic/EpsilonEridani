/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Physlib.Relativity.MinkowskiMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverse of the Minkowski matrix

The Minkowski matrix is its own inverse, so the same matrix lowers and raises indices.
-/

public section

namespace minkowskiMatrix

/-- The inverse Minkowski matrix equals the Minkowski matrix in any dimension. -/
@[simp]
lemma inv_eq_self {d : ℕ} : (@minkowskiMatrix d)⁻¹ = minkowskiMatrix :=
  Matrix.inv_eq_left_inv minkowskiMatrix.sq

end minkowskiMatrix
