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
* `List.Nodup.countP_ne_and_ne`: in a list without duplicates, the entries other than two
  distinct members number two fewer than the list. For `List.range n` this is the length of an
  array after removing two entries.
-/

public section

namespace List

/-- A left fold reaches a property kept by every step at a member of the list once the step at
some member of the list establishes it from any value. -/
theorem foldl_of_mem {α β : Type*} {Q : β → Prop} {f : β → α → β} {l : List α} {x : α}
    (hx : x ∈ l) (hfx : ∀ b, Q (f b x)) (hf : ∀ b, Q b → ∀ a ∈ l, Q (f b a)) (b : β) :
    Q (l.foldl f b) := by
  induction l generalizing b with
  | nil => simp at hx
  | cons a l ih =>
    rw [foldl_cons]
    rcases mem_cons.1 hx with rfl | hx
    · exact foldlRecOn (motive := Q) _ _ (hfx b) fun b hb a ha => hf b hb a (mem_cons_of_mem _ ha)
    · exact ih hx (fun b hb a ha => hf b hb a (mem_cons_of_mem _ ha)) _

/-- In a list without duplicates, the entries other than two distinct members `i` and `j` number
two fewer than the list. -/
theorem Nodup.countP_ne_and_ne {α : Type*} [DecidableEq α] {l : List α} {i j : α}
    (hl : l.Nodup) (hij : i ≠ j) (hi : i ∈ l) (hj : j ∈ l) :
    l.countP (fun k => k ≠ i ∧ k ≠ j) = l.length - 2 := by
  -- the entries other than `i` and `j`, with `i` and `j` added back if they occur
  have key : l.countP (fun k => k ≠ i ∧ k ≠ j) + (if i ∈ l then 1 else 0) +
      (if j ∈ l then 1 else 0) = l.length := by
    clear hi hj
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [nodup_cons] at hl
      have := ih hl.2
      by_cases hai : a = i <;> by_cases haj : a = j <;> grind
  simp only [hi, hj, ite_true] at key
  omega

end List
