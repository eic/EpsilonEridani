/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.List.Basic

import Mathlib.Data.List.TakeWhile

/-!
# Folds, counts, splitting and prefixes over lists

Facts about lists for reasoning about indexed scans, initial segments and fixed-column text
parsing.

* `List.foldl_of_mem`: a property kept by every step of a left fold holds of the result once the
  step at some member of the list establishes it, whatever the value it starts from. This is the
  form needed when the initial value of the fold does not have the property, such as a search
  that starts from `none`.
* `List.Nodup.countP_ne_and_ne`: in a list without duplicates, the entries other than two
  distinct members number two fewer than the list. For `List.range n` this is the length of an
  array after removing two entries.
* `List.dropWhile_replicate_append`, `List.splitOn_replicate_append`, `List.notMem_intercalate`:
  leading copies of a separator are dropped or split off as empty pieces, and an element absent
  from a separator and from the pieces is absent from their join.
* `EpsilonEridani.length_le_length_takeWhile_iff` tests whether a prefix fits within `takeWhile`.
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

/-- Dropping the leading copies of `a` from copies of `a` followed by a list not beginning with
`a` leaves that list. -/
theorem dropWhile_replicate_append {α : Type*} [BEq α] [LawfulBEq α] {a : α} {s : List α}
    (hs : s.head? ≠ some a) (k : ℕ) : (replicate k a ++ s).dropWhile (· == a) = s := by
  rw [dropWhile_append_of_pos fun x hx => by simp [eq_of_mem_replicate hx]]
  cases s with
  | nil => rfl
  | cons c s => exact dropWhile_cons_of_neg (by simpa using fun h => hs (by simp [h]))

/-- Splitting copies of `a` followed by a list without `a` at `a` gives one empty piece per
copy, then that list. -/
theorem splitOn_replicate_append {α : Type*} [BEq α] [LawfulBEq α] {a : α} {s : List α}
    (hs : a ∉ s) (k : ℕ) : (replicate k a ++ s).splitOn a = replicate k [] ++ [s] := by
  induction k with
  | zero => simpa using splitOn_eq_singleton hs
  | succ k ih =>
    -- Present the leading `a` as `[] ++ a :: _`, the shape `splitOn_append_cons_self_of_not_mem`
    -- splits, with an empty first piece.
    rw [replicate_succ, cons_append, ← nil_append (a :: _),
      splitOn_append_cons_self_of_not_mem not_mem_nil, ih, replicate_succ, cons_append]

/-- An element that occurs neither in the separator nor in any of the pieces does not occur in
the pieces joined by the separator. -/
theorem notMem_intercalate {α : Type*} {a : α} {sep : List α} (hsep : a ∉ sep) :
    ∀ {ls : List (List α)}, (∀ l ∈ ls, a ∉ l) → a ∉ sep.intercalate ls
  | [], _ => by simp
  | [l], h => by simpa using h l (by simp)
  | l :: l' :: ls, h => by
    rw [intercalate_cons_cons]
    simp only [mem_append, not_or]
    exact ⟨⟨h l (by simp), hsep⟩, notMem_intercalate hsep fun x hx => h x (by simp [hx])⟩

end List

namespace EpsilonEridani

/-- A prefix fits within `takeWhile p` exactly when all its entries satisfy `p`. -/
theorem length_le_length_takeWhile_iff {α : Type*} {l₁ l₂ : List α} {p : α → Bool}
    (h : l₁ <+: l₂) : l₁.length ≤ (l₂.takeWhile p).length ↔ ∀ x ∈ l₁, p x := by
  calc
    _ ↔ l₁ <+: l₂.takeWhile p := by
      conv_rhs => rw [List.prefix_iff_eq_take.1 (List.takeWhile_prefix p)]
      simp [List.prefix_take_iff, h]
    _ ↔ _ := by
      rw [List.prefix_iff_eq_take, List.take_takeWhile, ← List.prefix_iff_eq_take.1 h]
      simpa only [List.takeWhile_eq_self_iff] using
        (eq_comm : l₁ = l₁.takeWhile p ↔ l₁.takeWhile p = l₁)

end EpsilonEridani
