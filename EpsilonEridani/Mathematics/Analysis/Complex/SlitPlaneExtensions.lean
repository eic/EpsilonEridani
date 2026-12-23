/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Rotation of the complex slit plane

Multiplication by `-I` takes the complement of the closed negative imaginary axis into the
complex slit plane.
-/

public section

open Complex

namespace EpsilonEridani

/-- Multiplication by `-I` places `w` in the slit plane exactly when `w` lies off the closed
negative imaginary axis. -/
theorem neg_I_mul_mem_slitPlane_iff {w : ℂ} : -I * w ∈ slitPlane ↔
    0 < w.im ∨ w.re ≠ 0 := by
  simp [mem_slitPlane_iff]

end EpsilonEridani
