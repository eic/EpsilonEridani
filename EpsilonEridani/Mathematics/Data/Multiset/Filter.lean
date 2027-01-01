/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Multiset.Filter

/-!
# Partitions of filtered multisets

A filtered multiset splits according to a second predicate. When every element failing
that predicate passes the filter, that part needs only the negated predicate.
-/

public section

namespace EpsilonEridani.Multiset

/-- A filter splits into its parts satisfying and failing a second predicate, if every element
failing the second predicate passes the filter. -/
theorem filter_and_add_filter_not {α : Type*} {m : Multiset α} (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a ∈ m, ¬p a → q a) :
    m.filter (fun a => p a ∧ q a) + m.filter (fun a => ¬p a) = m.filter q := by
  rw [← Multiset.filter_filter]
  have hq : (m.filter (fun a => ¬p a)).filter q = m.filter (fun a => ¬p a) :=
    Multiset.filter_eq_self.mpr fun a ha =>
      h a (Multiset.mem_filter.mp ha).1 (Multiset.mem_filter.mp ha).2
  rw [← hq, Multiset.filter_comm q, Multiset.filter_add_not]

end EpsilonEridani.Multiset
