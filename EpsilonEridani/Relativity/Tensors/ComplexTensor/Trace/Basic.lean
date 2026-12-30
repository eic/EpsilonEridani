/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.MetricTrace
public import Mathlib.Basic.Complex.Basic
public import Physlib.Relativity.MinkowskiMatrix

/-!
# Trace projections for the complexified Minkowski metric

The complexified Minkowski metric lies entirely in the trace sector in any spacetime dimension.
-/

public section

noncomputable section

open Complex Matrix

namespace EpsilonEridani

/-- The trace projection fixes the complexified Minkowski matrix in any spacetime dimension. -/
@[simp]
theorem tracePart_minkowskiMatrix_map {d : ℕ} :
    tracePart ((minkowskiMatrix (d := d)).map ofRealHom) (minkowskiMatrix.map ofRealHom) =
      minkowskiMatrix.map ofRealHom := by
  rw [tracePart_map, tracePart_self (Matrix.det_ne_zero_of_left_inverse minkowskiMatrix.sq)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The complexified Minkowski matrix has zero traceless part in any spacetime dimension. -/
@[simp]
theorem tracelessPart_minkowskiMatrix_map {d : ℕ} :
    tracelessPart ((minkowskiMatrix (d := d)).map ofRealHom) (minkowskiMatrix.map ofRealHom) =
      0 := by
  rw [tracelessPart_apply, tracePart_minkowskiMatrix_map, sub_self]

end EpsilonEridani
