/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.MetricTrace
public import Physlib.Relativity.LorentzGroup.Basic
import PhyslibAlpha.Relativity.Tensors.ComplexTensor.Metrics.Pre

/-!
# Trace projections for the complexified Minkowski metric

The complexified Minkowski metric lies entirely in the trace sector in any spacetime dimension.
-/

public section

noncomputable section

open Complex Matrix MatrixGroups

namespace EpsilonEridani

/-- The trace projection fixes the complexified Minkowski matrix in any spacetime dimension. -/
@[simp]
theorem tracePart_minkowskiMatrix_map {d : ℕ} :
    tracePart ((minkowskiMatrix (d := d)).map ofRealHom) (minkowskiMatrix.map ofRealHom) =
      minkowskiMatrix.map ofRealHom :=
  tracePart_self (Matrix.det_ne_zero_of_left_inverse LorentzGroup.minkowskiMatrix_map_mul_self)
    (by
      simp only [Fintype.card_sum, Fintype.card_fin, Nat.one_add, Nat.cast_ne_zero]
      exact Nat.succ_ne_zero d)

/-- The complexified Minkowski matrix has zero traceless part in any spacetime dimension. -/
@[simp]
theorem tracelessPart_minkowskiMatrix_map {d : ℕ} :
    tracelessPart ((minkowskiMatrix (d := d)).map ofRealHom) (minkowskiMatrix.map ofRealHom) =
      0 := by
  simpa only [tracePart_minkowskiMatrix_map] using
    tracelessPart_tracePart (g := (minkowskiMatrix (d := d)).map ofRealHom)
      (minkowskiMatrix.map ofRealHom)

end EpsilonEridani
