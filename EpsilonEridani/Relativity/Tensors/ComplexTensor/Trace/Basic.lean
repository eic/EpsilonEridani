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
      minkowskiMatrix.map ofRealHom :=
  tracePart_self
    (by
      have hdet := ofRealHom.map_det (minkowskiMatrix (d := d))
      rw [RingHom.mapMatrix_apply, minkowskiMatrix.det_eq_neg_one_pow_d,
        map_pow, map_neg, map_one] at hdet
      rw [← hdet]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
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
