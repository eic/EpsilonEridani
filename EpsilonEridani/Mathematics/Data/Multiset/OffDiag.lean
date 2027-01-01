/-
Copyright (c) 2027 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Finset.Prod
import EpsilonEridani.Mathematics.Data.Multiset.AddSub

/-!
# Off-diagonal pairs in a multiset

`multisetOffDiagFinset` lists ordered pairs at distinct positions. Equal entries appear
as a pair exactly when they occur at least twice.
-/

public section

namespace EpsilonEridani

variable {α β : Type*} [DecidableEq α]

/-- The ordered pairs at two distinct positions of a multiset, with each pair listed once.
Equal entries can form a pair if they occur at least twice. -/
def multisetOffDiagFinset (s : Multiset α) : Finset (α × α) :=
  (s.toFinset ×ˢ s.toFinset).filter fun p => p.1 ::ₘ {p.2} ≤ s

/-- Membership in the off-diagonal finset is equivalent to being able to remove both entries. -/
@[simp, grind =]
theorem mem_multisetOffDiagFinset {s : Multiset α} {p : α × α} :
    p ∈ multisetOffDiagFinset s ↔ ∃ r, p.1 ::ₘ p.2 ::ₘ r = s := by
  refine ⟨fun h => Multiset.exists_cons_cons_eq_iff.2 (Finset.mem_filter.1 h).2, ?_⟩
  rintro ⟨r, rfl⟩
  simp [multisetOffDiagFinset]

/-- A multiset has an off-diagonal pair exactly when it has at least two entries. -/
@[simp]
theorem multisetOffDiagFinset_nonempty {s : Multiset α} :
    (multisetOffDiagFinset s).Nonempty ↔ 2 ≤ s.card := by
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨r, rfl⟩ := mem_multisetOffDiagFinset.1 hab
    simp
  · intro hs
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < s.card)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    have ht : 0 < t.card := by
      simp only [Multiset.card_cons] at hs
      omega
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 ht
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hb
    exact ⟨(a, b), mem_multisetOffDiagFinset.2 ⟨r, rfl⟩⟩

/-- Mapping an off-diagonal pair maps its entries and preserves their distinct positions. -/
theorem multisetOffDiagFinset_map [DecidableEq β] (f : α → β) (s : Multiset α) :
    multisetOffDiagFinset (s.map f) = (multisetOffDiagFinset s).image (Prod.map f f) := by
  ext ⟨c, d⟩
  rw [mem_multisetOffDiagFinset, Finset.mem_image]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨a, b, t, hs, rfl, rfl, -⟩ := Multiset.exists_cons_cons_eq_of_cons_cons_eq_map hr
    exact ⟨(a, b), mem_multisetOffDiagFinset.2 ⟨t, hs⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, hab, h⟩
    cases h
    obtain ⟨r, rfl⟩ := mem_multisetOffDiagFinset.1 hab
    exact ⟨r.map f, by simp only [Multiset.map_cons]⟩

end EpsilonEridani
