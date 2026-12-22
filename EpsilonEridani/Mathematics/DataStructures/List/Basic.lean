/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Folds and counts over lists

Two structure-free facts about lists, used to reason about executable algorithms that scan an
array by index.

* `List.foldl_of_mem`: a property kept by every step of a left fold holds of the result once the
  step at some member of the list establishes it, whatever the value it starts from. This is the
  form needed when the initial value of the fold does not have the property, such as a search
  that starts from `none`.
* `List.countP_range_ne_and_ne`: the indices below `n` other than two distinct indices
  `i, j < n` number `n - 2`. This is the length of an array after removing two entries.
-/

public section

namespace List

/-- A left fold reaches a property kept by every step once the step at some member of the list
establishes it from any value. -/
theorem foldl_of_mem {α β : Type*} {Q : β → Prop} {f : β → α → β} {l : List α} {x : α}
    (hx : x ∈ l) (hfx : ∀ b, Q (f b x)) (hf : ∀ b a, Q b → Q (f b a)) (b : β) :
    Q (l.foldl f b) := by
  induction l generalizing b with
  | nil => simp at hx
  | cons a l ih =>
    rw [foldl_cons]
    rcases mem_cons.1 hx with rfl | hx
    · exact foldlRecOn (motive := Q) _ _ (hfx b) fun b hb a _ => hf b a hb
    · exact ih hx _

/-- The indices below `n` other than two distinct indices `i, j < n` number `n - 2`. -/
theorem countP_range_ne_and_ne {i j n : Nat} (hij : i ≠ j) (hi : i < n) (hj : j < n) :
    (range n).countP (fun k => k ≠ i ∧ k ≠ j) = n - 2 := by
  -- the indices below `m` other than `i` and `j`, with those of `i` and `j` added back
  have key (m : Nat) : (range m).countP (fun k => k ≠ i ∧ k ≠ j) +
      (if i < m then 1 else 0) + (if j < m then 1 else 0) = m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [range_succ, countP_append, countP_singleton]
      by_cases hmi : m = i <;> by_cases hmj : m = j <;> grind
  have := key n
  simp only [hi, hj, ite_true] at this
  omega

end List
