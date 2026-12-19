/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Field.Basic

/-!
# Extensions of division rings

Removing `c` times a part `b` of a whole `a` leaves the fraction `1 - c (b / a)` of the whole:
`a - c b = (1 - c (b / a)) a`, provided `b` vanishes whenever `a` does
(`sub_mul_eq_one_sub_mul_div_mul_of_imp`). The proviso covers the junk value `b / 0 = 0`. This is
how a fraction `ε = b / a` of negative weight cancels a fraction `2ε` of the total weight `a`.
-/

public section

variable {α : Type*} [DivisionRing α]

/-- `a - c b = (1 - c (b / a)) a`, provided `b = 0` whenever `a = 0`. -/
theorem sub_mul_eq_one_sub_mul_div_mul_of_imp {a b : α} (c : α) (h : a = 0 → b = 0) :
    a - c * b = (1 - c * (b / a)) * a := by
  rw [sub_mul, one_mul, mul_assoc, div_mul_cancel_of_imp h]
