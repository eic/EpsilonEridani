/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Sym.Sym2

/-!
# Nonempty differences of multisets, and pairs at distinct positions

A multiset `s` that differs from a multiset `t` of at most its cardinality contains an element,
counted with multiplicity, that `t` lacks: `s - t` is nonempty
(`Multiset.exists_mem_sub_of_card_le_of_ne`). Applied in both directions to two different
multisets of the same cardinality, this is the form in which an exchange argument compares two
sub-multisets of a fixed size.

A pair `a`, `b` at two distinct positions of a multiset `s`, phrased as a decomposition
`a ::ₘ b ::ₘ r = s`, is the sub-multiset `a ::ₘ {b} ≤ s` (`Multiset.exists_cons_cons_eq_iff`);
in a multiset without repetitions the two are distinct (`Multiset.ne_of_nodup_cons_cons`), and in
a two-element multiset they are its two elements in either order
(`Multiset.cons_cons_eq_cons_singleton_iff`).
-/

public section

namespace Multiset

variable {α : Type*}

/-- The elements `a`, `b` sit at two distinct positions of `s`, that is `s` decomposes as
`a ::ₘ b ::ₘ r`, exactly when `a ::ₘ {b}` is a sub-multiset of `s`. -/
theorem exists_cons_cons_eq_iff {a b : α} {s : Multiset α} :
    (∃ r, a ::ₘ b ::ₘ r = s) ↔ a ::ₘ {b} ≤ s := by
  simp [le_iff_exists_add, eq_comm]

/-- Two members at distinct positions of a multiset without repetitions are distinct. -/
theorem ne_of_nodup_cons_cons {a b : α} {r : Multiset α} (h : (a ::ₘ b ::ₘ r).Nodup) : a ≠ b :=
  fun hab => (nodup_cons.1 h).1 (hab ▸ mem_cons_self b r)

/-- The pairs at two distinct positions of the two-element multiset `a ::ₘ {b}` are `a` and `b`,
in either order, with nothing left over. -/
theorem cons_cons_eq_cons_singleton_iff {a b c d : α} {r : Multiset α} :
    c ::ₘ d ::ₘ r = a ::ₘ {b} ↔ r = 0 ∧ s(c, d) = s(a, b) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hr : r = 0 := card_eq_zero.1 (by simpa using congrArg card h)
    subst hr
    simp only [cons_zero, cons_eq_cons, singleton_inj, singleton_eq_cons_iff,
      exists_eq_right_right, and_true] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, Sym2.eq_swap⟩
  · rintro ⟨rfl, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simpa using cons_swap c d 0

variable [DecidableEq α]

/-- A multiset `s` different from a multiset `t` of at most its cardinality has an element,
counted with multiplicity, that `t` lacks. -/
theorem exists_mem_sub_of_card_le_of_ne {s t : Multiset α} (h : card t ≤ card s) (hne : s ≠ t) :
    ∃ a, a ∈ s - t :=
  exists_mem_of_ne_zero fun h₀ => hne <|
    eq_of_le_of_card_le (by simpa [h₀] using Multiset.le_sub_add (s := s) (t := t)) h

end Multiset
