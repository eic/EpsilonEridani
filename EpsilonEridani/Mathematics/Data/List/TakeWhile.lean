/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.List.TakeWhile

/-!
# Prefix properties of `List.takeWhile`

The longest initial segment of a list whose members satisfy a predicate depends only on the
values of the predicate at the members of the list (`List.takeWhile_congr`), as
`List.filter_congr` states for `List.filter`. A prefix lies within this segment exactly when all
of its elements satisfy the predicate.
-/

public section

namespace List

/-- Two predicates that agree on the members of a list have the same longest initial segment of
the list on which they hold. -/
theorem takeWhile_congr {α : Type*} {p q : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = q x) :
    l.takeWhile p = l.takeWhile q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [takeWhile_cons, takeWhile_cons, h a mem_cons_self,
      ih fun x hx => h x (mem_cons_of_mem a hx)]

end List

namespace EpsilonEridani

/-- The first `n` elements of a list satisfy `p` exactly when they fit in its longest
initial segment satisfying `p`. -/
theorem length_take_le_length_takeWhile_iff {α : Type*} {l : List α} {p : α → Bool} {n : ℕ} :
    (l.take n).length ≤ (l.takeWhile p).length ↔ ∀ x ∈ l.take n, p x := by
  have htake := List.take_prefix n l
  refine ⟨fun h x hx => List.mem_takeWhile_imp
    ((List.prefix_of_prefix_length_le htake (List.takeWhile_prefix p) h).mem hx), ?_⟩
  intro hp
  obtain ⟨r, hr⟩ := htake
  have hsplit := List.takeWhile_append_of_pos (l₂ := r) hp
  rw [hr] at hsplit
  exact List.IsPrefix.length_le ⟨r.takeWhile p, hsplit.symm⟩

end EpsilonEridani
