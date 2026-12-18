/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Extensions of division rings

Removing `c` times a part `b` of a whole `a` leaves the fraction `1 - c (b / a)` of the whole:
`a - c b = (1 - c (b / a)) a`, provided `b` vanishes whenever `a` does
(`sub_mul_eq_one_sub_mul_div_mul_of_imp`). The proviso covers the junk value `b / 0 = 0`. This is
how a fraction `ε = b / a` of negative weight cancels a fraction `2ε` of the total weight `a`.

A signed quotient `(-1)ᵐ / x` inverts the signed factor `(-1)ᵐ x`
(`EpsilonEridani.neg_one_pow_div_mul_neg_one_pow_mul`), as the prefactor `(-1)ᵐ / m!` of a
polygamma function inverts the factor `(-1)ᵐ m!` of its recurrence.
-/

public section

variable {α : Type*} [DivisionRing α]

/-- `a - c b = (1 - c (b / a)) a`, provided `b = 0` whenever `a = 0`. -/
theorem sub_mul_eq_one_sub_mul_div_mul_of_imp {a b : α} (c : α) (h : a = 0 → b = 0) :
    a - c * b = (1 - c * (b / a)) * a := by
  rw [sub_mul, one_mul, mul_assoc, div_mul_cancel_of_imp h]

namespace EpsilonEridani

/-- A signed quotient inverts the signed factor: `(-1)ᵐ / x · ((-1)ᵐ x) = 1` for `x ≠ 0`. -/
theorem neg_one_pow_div_mul_neg_one_pow_mul (m : ℕ) {x : α} (hx : x ≠ 0) :
    (-1 : α) ^ m / x * ((-1) ^ m * x) = 1 := by
  rw [((Commute.neg_one_left x).pow_left m).eq, ← mul_assoc, div_mul_cancel₀ _ hx, ← pow_add,
    (Even.add_self m).neg_one_pow]

end EpsilonEridani
