/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Sym.Sym2
import EpsilonEridani.Mathematics.Data.Multiset.OffDiag

/-!
# Unordered pairs and two-element multisets

A pair `c`, `d` at two distinct positions of a multiset, phrased as a decomposition
`c ::ₘ d ::ₘ r`, of the two-element multiset `a ::ₘ {b}` is the unordered pair `s(a, b)`, with
nothing left over (`Multiset.cons_cons_eq_cons_singleton_iff`).
In particular, a multiset of cardinality at most two admits at most one unordered pair
at distinct positions (`EpsilonEridani.sym2_eq_of_cons_cons_eq_of_card_le_two`).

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

/-- Removing the same unordered pair from two decompositions leaves the same remainder. -/
theorem eq_remainder_of_cons_cons_eq_of_sym2_eq {a b c d : α} {r r' : Multiset α}
    (hr : a ::ₘ b ::ₘ r = c ::ₘ d ::ₘ r') (hp : s(a, b) = s(c, d)) : r = r' := by
  rcases Sym2.eq_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (cons_inj_right _).1 ((cons_inj_right _).1 hr)
  · rw [cons_swap] at hr
    exact (cons_inj_right _).1 ((cons_inj_right _).1 hr)

/-- If neither mapped endpoint occurs in the mapped remainder, any pair at distinct
positions with the same unordered image is the original unordered pair. -/
theorem sym2_eq_of_cons_cons_eq_of_map_eq {α β : Type*} {f : α → β}
    {a b c d : α} {r r' : Multiset α} (hr : c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r)
    (ha : f a ∉ r.map f) (hb : f b ∉ r.map f)
    (heq : s(f a, f b) = s(f c, f d)) : s(a, b) = s(c, d) := by
  classical
  let p (x : α) := f x ∈ s(f a, f b)
  have hfilter : r.filter p = 0 := by
    refine filter_eq_nil.2 fun x hx hpx => ?_
    have hfx := mem_map_of_mem f hx
    rcases Sym2.mem_iff.1 hpx with h | h
    · exact ha (h ▸ hfx)
    · exact hb (h ▸ hfx)
  have hc : p c := by simpa only [p, heq] using Sym2.mem_mk_left (f c) (f d)
  have hd : p d := by simpa only [p, heq] using Sym2.mem_mk_right (f c) (f d)
  have ha' : p a := by simpa only [p] using Sym2.mem_mk_left (f a) (f b)
  have hb' : p b := by simpa only [p] using Sym2.mem_mk_right (f a) (f b)
  have h := congrArg (Multiset.filter p) hr
  rw [filter_cons_of_pos _ hc, filter_cons_of_pos _ hd,
    filter_cons_of_pos _ ha', filter_cons_of_pos _ hb', hfilter,
    cons_zero] at h
  exact (cons_cons_eq_cons_singleton_iff.1 h).2.symm

end Multiset

namespace EpsilonEridani

/-- A pair at distinct positions of `x ::ₘ s` either pairs the added entry with an entry of
`s` or already occurs at distinct positions of `s`. -/
theorem exists_sym2_eq_or_exists_cons_cons_eq_of_cons_eq {α : Type*}
    {a b x : α} {r s : Multiset α} (h : a ::ₘ b ::ₘ r = x ::ₘ s) :
    (∃ p t, p ::ₘ t = s ∧ s(a, b) = s(x, p)) ∨ ∃ t, a ::ₘ b ::ₘ t = s := by
  classical
  have hp : (a, b) ∈ (x ::ₘ s).offDiagFinset := Multiset.mem_offDiagFinset.2 ⟨r, h⟩
  rw [Multiset.offDiagFinset_cons, Finset.mem_union, Finset.mem_union] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨p, hp, he⟩ := Finset.mem_image.1 hp
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.1 hp)
    cases he
    exact Or.inl ⟨_, t, ht.symm, rfl⟩
  · obtain ⟨p, hp, he⟩ := Finset.mem_image.1 hp
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.1 hp)
    cases he
    exact Or.inl ⟨_, t, ht.symm, Sym2.eq_swap⟩
  · exact Or.inr (Multiset.mem_offDiagFinset.1 hp)

/-- Any two pairs at distinct positions in a multiset of cardinality at most two are equal
as unordered pairs. -/
theorem sym2_eq_of_cons_cons_eq_of_card_le_two {α : Type*} {P r r' : Multiset α}
    {a b c d : α} (hP : P.card ≤ 2) (hr : a ::ₘ b ::ₘ r = P) (hr' : c ::ₘ d ::ₘ r' = P) :
    s(a, b) = s(c, d) := by
  have hr0 : r = 0 := Multiset.card_eq_zero.1 <| by
    have hcard := congrArg Multiset.card hr
    simp only [Multiset.card_cons] at hcard
    omega
  subst r
  exact (Multiset.cons_cons_eq_cons_singleton_iff.1 (hr'.trans hr.symm)).2.symm

end EpsilonEridani

namespace Sym2

/-- Converting an unordered pair to a multiset commutes with mapping its entries. -/
@[simp]
theorem toMultiset_map {α β : Type*} (f : α → β) (z : Sym2 α) :
    (z.map f).toMultiset = z.toMultiset.map f := by
  induction z
  simp [Sym2.toMultiset]

end Sym2
