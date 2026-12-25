/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Nat.Digits.Defs

/-!
# Characters of the printed digits of natural numbers and integers

Core's `Nat.toDigits b n` prints `n` in base `b` with the characters `0`–`9` when `b ≤ 10`
(`Nat.isDigit_of_mem_toDigits`), and core's `Int.repr` prints an integer as the decimal digits of
its absolute value, preceded by `-` when it is negative. This file states which characters can
occur in these printed forms:

* `Nat.notMem_toDigits_of_isDigit_eq_false`, and its base-ten case
  `Nat.notMem_toDigits_ten_of_isDigit_eq_false`: a character that is not a decimal digit, such as
  a sign, a decimal point or a blank, never occurs in the digits of a natural number.
* `Int.toList_repr_eq_ite`: the characters of `Int.repr` in terms of `Nat.toDigits`, and the
  consequences `Int.toList_repr_ne_nil` and `Int.notMem_toList_repr`.

These are the forms used to show that a printed number is one word of a line and can be split
off at a separator.
-/

public section

namespace Nat

/-- A character that is not a decimal digit does not occur in the digits of a natural number in
a base at most ten. -/
theorem notMem_toDigits_of_isDigit_eq_false {b : ℕ} (hb₁ : 0 < b) (hb₂ : b ≤ 10) {c : Char}
    (hc : c.isDigit = false) (n : ℕ) : c ∉ Nat.toDigits b n :=
  fun h => absurd (Nat.isDigit_of_mem_toDigits hb₁ hb₂ h) (by simp [hc])

/-- A character that is not a decimal digit does not occur in the decimal digits of a natural
number. -/
theorem notMem_toDigits_ten_of_isDigit_eq_false {c : Char} (hc : c.isDigit = false) (n : ℕ) :
    c ∉ Nat.toDigits 10 n :=
  notMem_toDigits_of_isDigit_eq_false (by decide) (by decide) hc n

end Nat

namespace Int

/-- The characters of the printed form of an integer: the decimal digits of a nonnegative
integer, and `-` followed by the decimal digits of the absolute value of a negative one. -/
theorem toList_repr_eq_ite (z : ℤ) : z.repr.toList =
    if 0 ≤ z then Nat.toDigits 10 z.toNat else '-' :: Nat.toDigits 10 (-z).toNat := by
  rw [Int.repr_eq_ite]
  split_ifs <;> simp [Nat.toList_repr]

/-- Every integer prints to a nonempty string. -/
theorem toList_repr_ne_nil (z : ℤ) : z.repr.toList ≠ [] := by
  rw [toList_repr_eq_ite]
  split_ifs <;> simp [Nat.toDigits_ne_nil]

/-- A character that is neither a decimal digit nor `-` does not occur in the printed form of an
integer. -/
theorem notMem_toList_repr {c : Char} (hc : c.isDigit = false) (hc' : c ≠ '-') (z : ℤ) :
    c ∉ z.repr.toList := by
  rw [toList_repr_eq_ite]
  split_ifs <;> simp [Nat.notMem_toDigits_ten_of_isDigit_eq_false hc, hc']

end Int
