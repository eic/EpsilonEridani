/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Signs of products in ordered rings

The four intervals delimited by three ordered roots have alternating signs under the
product of the corresponding linear factors with a positive coefficient.
-/

public section

namespace EpsilonEridani

/-- A cubic with positive leading coefficient and three ordered roots has successive
signs negative, positive, negative, and positive on the four open regions. The four cases
generalize the proof of `NuclearPdf.exists_shadowing_antishadowing_emcDepletion_fermiRise`. -/
theorem mul_sub_mul_sub_mul_sub_signs {α : Type*} [Ring α] [PartialOrder α]
    [IsStrictOrderedRing α] {k a b c : α} (hk : 0 < k) (hab : a < b) (hbc : b < c) :
    let f := fun x => k * (x - a) * (x - b) * (x - c)
    (∀ x < a, f x < 0) ∧ (∀ x ∈ Set.Ioo a b, 0 < f x) ∧
      (∀ x ∈ Set.Ioo b c, f x < 0) ∧ (∀ x > c, 0 < f x) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk (sub_neg.2 hx))
        (sub_neg.2 (hx.trans hab))) (sub_neg.2 (hx.trans (hab.trans hbc)))
  · exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos hk (sub_pos.2 hx.1)) (sub_neg.2 hx.2))
      (sub_neg.2 (hx.2.trans hbc))
  · exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hk (sub_pos.2 (hab.trans hx.1))) (sub_pos.2 hx.1)) (sub_neg.2 hx.2)
  · exact mul_pos (mul_pos (mul_pos hk (sub_pos.2 (hab.trans (hbc.trans hx))))
      (sub_pos.2 (hbc.trans hx))) (sub_pos.2 hx)

end EpsilonEridani
