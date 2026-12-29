/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Sym.Sym2

/-!
# Unordered pairs and two-element multisets

A pair `c`, `d` at two distinct positions of a multiset, phrased as a decomposition
`c ::ₘ d ::ₘ r`, of the two-element multiset `a ::ₘ {b}` is the unordered pair `s(a, b)`, with
nothing left over (`Multiset.cons_cons_eq_cons_singleton_iff`).
`Sym2.toMultiset_map` states that mapping the entries of an unordered pair commutes with conversion
to a multiset.
-/

public section

namespace Multiset

variable {α : Type*}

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

end Multiset

namespace Sym2

/-- Converting an unordered pair to a multiset commutes with mapping its entries. -/
@[simp]
theorem toMultiset_map {α β : Type*} (f : α → β) (z : Sym2 α) :
    (z.map f).toMultiset = z.toMultiset.map f := by
  induction z
  simp [Sym2.toMultiset]

end Sym2

namespace EpsilonEridani

/-- Mapping the tag and entries of an unordered pair commutes with conversion to a multiset. -/
theorem map_tagged_sym2_toMultiset {A B C D : Type*} (e : Sym2 A)
    (tag : C) (source : C → D) (label : A → B) :
    (e.toMultiset.map fun p => (tag, p)).map (Prod.map source label) =
      ((e.map label).toMultiset.map fun p => (source tag, p)) := by
  simp only [_root_.Sym2.toMultiset_map, Multiset.map_map, Function.comp_def, Prod.map_apply']

end EpsilonEridani
