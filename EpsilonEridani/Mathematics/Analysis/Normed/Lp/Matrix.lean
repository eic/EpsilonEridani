/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Trace

/-!
# The trace of a matrix acting on `Lᵖ` spaces

Mathlib's `Matrix.toLpLin p q` lets a matrix `A` act on `WithLp p (n → R)`, and
`LinearMap.det_toLpLin` computes the determinant of the resulting endomorphism as `A.det`. This file
records the trace counterpart: the trace of `A.toLpLin p p` is `A.trace`. For `p = 2` this is the
trace of `Matrix.toEuclideanLin A` on `EuclideanSpace 𝕜 n`.

## Main results

* `LinearMap.trace_toLpLin`: `LinearMap.trace R _ (A.toLpLin p p) = A.trace`.
-/

public section

open scoped ENNReal

/-- The trace of a square matrix `A` acting on `WithLp p (ι → R)` is the trace of `A`. -/
@[simp]
theorem LinearMap.trace_toLpLin {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (p : ℝ≥0∞) (A : Matrix ι ι R) :
    LinearMap.trace R (WithLp p (ι → R)) (A.toLpLin p p) = A.trace := by
  simp [Matrix.toLpLin_eq_toLin]
