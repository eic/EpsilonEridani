/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.List.DropRight
public import EpsilonEridani.Mathematics.DataStructures.List.Basic

/-!
# Dropping trailing copies of an element

`List.rdropWhile_append_replicate`: dropping the trailing copies of `a` from a list not ending
with `a` followed by copies of `a` leaves that list. It is the right-hand counterpart of
`List.dropWhile_replicate_append`, and is used to trim the trailing blanks of a fixed-column text
field.
-/

public section

namespace List

/-- Dropping the trailing copies of `a` from a list not ending with `a` followed by copies of `a`
leaves that list. -/
theorem rdropWhile_append_replicate {α : Type*} [BEq α] [LawfulBEq α] {a : α} {s : List α}
    (hs : s.getLast? ≠ some a) (k : ℕ) : (s ++ replicate k a).rdropWhile (· == a) = s := by
  simp [rdropWhile, dropWhile_replicate_append (s := s.reverse) (by rwa [head?_reverse]) k]

end List
