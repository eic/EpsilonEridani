/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Imaginary parts of factors of a positive real number

For two complex numbers with positive real product, the open half-plane containing a nonreal
factor determines the open half-plane containing the other.
-/

public section

namespace EpsilonEridani

open Complex

/-- If the product of two complex numbers is positive real, the first is in the open lower
half-plane exactly when the second is in the open upper half-plane. -/
theorem im_neg_iff_im_pos_of_mul_eq_pos_real {u v : ℂ} {r : ℝ}
    (hr : 0 < r) (hprod : u * v = (r : ℂ)) : u.im < 0 ↔ 0 < v.im := by
  have hne : u * v ≠ 0 := hprod ▸ ofReal_ne_zero.mpr hr.ne'
  have hu := (mul_ne_zero_iff.mp hne).1
  have hv := (eq_div_iff hu).2 ((mul_comm v u).trans hprod)
  rw [hv, div_eq_mul_inv, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, inv_im,
    mul_pos_iff_of_pos_left hr, div_pos_iff_of_pos_right (normSq_pos.mpr hu), neg_pos]

end EpsilonEridani
