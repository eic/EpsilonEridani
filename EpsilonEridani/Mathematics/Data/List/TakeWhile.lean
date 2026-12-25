/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.List.TakeWhile

/-!
# Congruence for `List.takeWhile`

The longest initial segment of a list whose members satisfy a predicate depends only on the
values of the predicate at the members of the list (`List.takeWhile_congr`), as
`List.filter_congr` states for `List.filter`.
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
