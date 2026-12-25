/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Nat.Digits.Defs

/-!
# Characters that do not occur in `Nat.toDigits`

Core's `Nat.toDigits b n` prints `n` in base `b` with the characters `0`–`9` when `b ≤ 10`
(`Nat.isDigit_of_mem_toDigits`). This file states the contrapositive: a character that is not a
decimal digit, such as a sign, a decimal point or a blank, never occurs in it
(`Nat.notMem_toDigits_of_isDigit_eq_false`). It is the form used to show that a printed number is
one word of a line and can be split off at a separator.
-/

public section

namespace Nat

/-- A character that is not a decimal digit does not occur in the digits of a natural number in
a base at most ten. -/
theorem notMem_toDigits_of_isDigit_eq_false {b : ℕ} (hb₁ : 0 < b) (hb₂ : b ≤ 10) {c : Char}
    (hc : c.isDigit = false) (n : ℕ) : c ∉ Nat.toDigits b n :=
  fun h => absurd (Nat.isDigit_of_mem_toDigits hb₁ hb₂ h) (by simp [hc])

end Nat
