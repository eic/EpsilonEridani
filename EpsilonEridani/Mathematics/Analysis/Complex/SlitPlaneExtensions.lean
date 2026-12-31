/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Rotation and translation of the complex slit plane

A real number minus a non-real number lies in the slit plane. Multiplication by `-I` takes the
complement of the closed negative imaginary axis into the complex slit plane. Points off that axis
stay nonzero under nonnegative imaginary shifts.
-/

public section

open Complex

namespace EpsilonEridani

/-- A real number minus a non-real number lies in the slit plane. -/
theorem ofReal_sub_mem_slitPlane_of_im_ne_zero (a : ℝ) {s : ℂ} (hs : s.im ≠ 0) :
    (a : ℂ) - s ∈ slitPlane :=
  mem_slitPlane_iff.2 (.inr (by simpa using hs))

/-- Multiplication by `-I` places `w` in the slit plane exactly when `w` lies off the closed
negative imaginary axis. -/
theorem neg_I_mul_mem_slitPlane_iff {w : ℂ} : -I * w ∈ slitPlane ↔
    0 < w.im ∨ w.re ≠ 0 := by
  simp [mem_slitPlane_iff]

/-- A point off the closed negative imaginary axis stays nonzero after addition of a
nonnegative imaginary shift. -/
theorem add_ofReal_mul_I_ne_zero_of_neg_I_mul_mem_slitPlane {w : ℂ}
    (hw : -I * w ∈ slitPlane) {ε : ℝ} (hε : 0 ≤ ε) : w + (ε : ℂ) * I ≠ 0 := by
  intro he
  exact mem_slitPlane_iff_add_ofReal_ne_zero.mp hw ε hε (by
    linear_combination -I * he + (ε : ℂ) * I_sq)

end EpsilonEridani
