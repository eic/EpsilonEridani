/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# Extensions of linearly ordered fields

A quotient `x / y` with `|x| < |y|` lies in `(-1, 1)` (`div_mem_Ioo_neg_one_one_of_abs_lt_abs`), the
domain on which `Real.artanh` inverts `Real.tanh`. In particular, the ratio of the difference of
two positive elements to their sum is less than one in absolute value
(`abs_sub_div_add_lt_one`), which bounds a skewness read off two positive plus-components.
-/

public section

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- If `|x| < |y|`, then `x / y ∈ (-1, 1)`. -/
theorem div_mem_Ioo_neg_one_one_of_abs_lt_abs {x y : α} (h : |x| < |y|) :
    x / y ∈ Set.Ioo (-1) 1 := by
  rw [Set.mem_Ioo, ← abs_lt, abs_div, div_lt_one ((abs_nonneg x).trans_lt h)]
  exact h

/-- The ratio of the difference of two positive elements to their sum is less than one in
absolute value. -/
theorem abs_sub_div_add_lt_one {a b : α} (ha : 0 < a) (hb : 0 < b) :
    |(a - b) / (a + b)| < 1 :=
  abs_lt.mpr (Set.mem_Ioo.mp (div_mem_Ioo_neg_one_one_of_abs_lt_abs
    (by rw [abs_of_pos (add_pos ha hb)]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩)))
