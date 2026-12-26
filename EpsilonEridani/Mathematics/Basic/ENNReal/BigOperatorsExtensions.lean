/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Sums of multisets of extended non-negative real numbers

The multiset form of Mathlib's `ENNReal.ofReal_sum_of_nonneg`.
-/

public section

namespace ENNReal

/-- `ENNReal.ofReal` commutes with the sum of a multiset of nonnegative real numbers. -/
theorem ofReal_multiset_sum_of_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) :
    ENNReal.ofReal s.sum = (s.map ENNReal.ofReal).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs' : ∀ x ∈ s, 0 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ← ih hs',
      ENNReal.ofReal_add (hs a (Multiset.mem_cons_self a s)) (Multiset.sum_nonneg hs')]

end ENNReal
