/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Image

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

namespace EpsilonEridani.Sym2

/-- Mapping the tags and entries of a finset-indexed family of unordered pairs agrees with
mapping the family along the index embedding when both maps agree at each index. -/
theorem map_taggedEndpoints {A B C D P Q : Type*} (s : Finset A) (i : A ↪ B)
    (ends : A → Sym2 P) (ends' : B → Sym2 Q) (tag : A → C) (tag' : B → D)
    (source : C → D) (label : P → Q)
    (ht : ∀ a ∈ s, source (tag a) = tag' (i a))
    (he : ∀ a ∈ s, (ends a).map label = ends' (i a)) :
    (s.val.bind fun a => (ends a).toMultiset.map fun p => (tag a, p)).map
        (Prod.map source label) =
      (s.map i).val.bind fun b => (ends' b).toMultiset.map fun p => (tag' b, p) := by
  rw [Finset.map_val, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a ha => ?_
  rw [← he a ha, _root_.Sym2.toMultiset_map]
  simp only [Multiset.map_map, Function.comp_def, Prod.map_apply', ht a ha]

end EpsilonEridani.Sym2
