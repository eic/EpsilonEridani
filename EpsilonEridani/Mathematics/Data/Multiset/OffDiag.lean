/-
Copyright (c) 2027 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Finset.Prod
import EpsilonEridani.Mathematics.Data.Multiset.AddSub
import EpsilonEridani.Mathematics.Data.Nat.BasicExtensions

/-!
# Off-diagonal pairs in a multiset

`Multiset.offDiag` counts ordered pairs at distinct positions with their multiplicities.
Its support `Multiset.offDiagFinset` indexes pairwise minima and lets us combine eventual
properties over all pairs. Equal entries appear as a pair exactly when they occur at least twice.
-/

public section

namespace Multiset

variable {α : Type*}

/-- The multiset of ordered pairs at distinct positions, with one entry per pair of positions. -/
def offDiag (s : Multiset α) : Multiset (α × α) :=
  Quotient.liftOn s (fun l : List α => (l.offDiag : Multiset (α × α)))
    (fun _ _ h => Quotient.sound h.offDiag)

/-- The ordered pairs at two distinct positions of a multiset, with each pair listed once.
Equal entries can form a pair if they occur at least twice. -/
def offDiagFinset [DecidableEq α] (s : Multiset α) : Finset (α × α) :=
  s.offDiag.toFinset

/-- The off-diagonal finset is the support of the multiset of ordered position pairs. -/
theorem offDiagFinset_def [DecidableEq α] (s : Multiset α) :
    s.offDiagFinset = s.offDiag.toFinset := by
  unfold offDiagFinset
  rfl

end Multiset

/-- Off-diagonal pairs of a list representative with their positional multiplicities. -/
@[simp]
theorem List.offDiag_coe {α : Type*} (l : List α) :
    (l : Multiset α).offDiag = (l.offDiag : Multiset (α × α)) := by
  unfold Multiset.offDiag
  rfl

/-- On a list representative, the support consists of the pairs in `List.offDiag`. -/
@[simp]
theorem List.offDiagFinset_coe {α : Type*} [DecidableEq α] (l : List α) :
    (l : Multiset α).offDiagFinset = l.offDiag.toFinset := by
  rw [Multiset.offDiagFinset_def, List.offDiag_coe, List.toFinset_coe]

namespace Multiset

variable {α β : Type*} [DecidableEq α]

/-- Membership in the off-diagonal multiset is equivalent to being able to remove both entries. -/
theorem mem_offDiag {γ : Type*} {s : Multiset γ} {p : γ × γ} :
    p ∈ s.offDiag ↔ ∃ r, p.1 ::ₘ p.2 ::ₘ r = s := by
  classical
  obtain ⟨a, b⟩ := p
  induction s using Quotient.inductionOn with
  | _ l =>
    simp only [quot_mk_to_coe, List.offDiag_coe, mem_coe, ← List.count_pos_iff,
      List.count_offDiag_eq_mul_sub_ite, exists_cons_cons_eq_iff]
    by_cases hab : a = b
    · subst b
      have hcount := Nat.mul_sub_one_pos_iff (l.count a)
      simp only [Nat.mul_sub, Nat.mul_one] at hcount
      rw [ite_eq_left rfl, hcount, ← coe_count]
      simp only [le_count_iff_replicate_le, replicate_succ, replicate_zero, cons_zero]
    · simp only [ite_eq_right hab, Nat.sub_zero, Nat.pos_iff_ne_zero, ne_eq, Nat.mul_eq_zero,
        not_or, List.count_eq_zero, not_not,
        cons_le_of_notMem (show a ∉ ({b} : Multiset γ) from by simpa using hab),
        singleton_le, mem_coe]

/-- A pair belongs to the off-diagonal multiset when its two entries form a submultiset. -/
@[simp, grind =]
theorem mem_offDiag_iff_le {γ : Type*} {s : Multiset γ} {p : γ × γ} :
    p ∈ s.offDiag ↔ p.1 ::ₘ {p.2} ≤ s :=
  mem_offDiag.trans exists_cons_cons_eq_iff

/-- Count a pair by choosing an occurrence of each entry, excluding equal positions. -/
theorem count_offDiag (s : Multiset α) (a b : α) :
    s.offDiag.count (a, b) = s.count a * s.count b - if a = b then s.count a else 0 := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simpa only [quot_mk_to_coe, List.offDiag_coe, coe_count] using
      l.count_offDiag_eq_mul_sub_ite a b

/-- Adding an entry adds the pairings with each remaining position in both orders. -/
theorem offDiag_cons {γ : Type*} (a : γ) (s : Multiset γ) :
    (a ::ₘ s).offDiag = s.map (a, ·) + s.map (·, a) + s.offDiag := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simpa only [quot_mk_to_coe, cons_coe, List.offDiag_coe, map_coe, coe_add] using
      (coe_eq_coe.2 (List.offDiag_cons_perm a l))

/-- Mapping entries maps both components of each ordered position pair. -/
theorem offDiag_map {γ δ : Type*} (f : γ → δ) (s : Multiset γ) :
    (s.map f).offDiag = s.offDiag.map (Prod.map f f) := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simp only [quot_mk_to_coe, map_coe, List.offDiag_coe, List.map_prodMap_offDiag]

/-- The empty multiset has no ordered position pairs. -/
@[simp]
theorem offDiag_zero {γ : Type*} : (0 : Multiset γ).offDiag = 0 := by
  simpa only [coe_nil, List.offDiag_nil] using ([] : List γ).offDiag_coe

/-- A singleton has no ordered position pairs. -/
@[simp]
theorem offDiag_singleton {γ : Type*} (a : γ) : ({a} : Multiset γ).offDiag = 0 := by
  simpa only [coe_singleton, List.offDiag_singleton, coe_nil] using [a].offDiag_coe

/-- Membership in the off-diagonal finset is equivalent to being able to remove both entries. -/
theorem mem_offDiagFinset {s : Multiset α} {p : α × α} :
    p ∈ s.offDiagFinset ↔ ∃ r, p.1 ::ₘ p.2 ::ₘ r = s :=
  mem_toFinset.trans mem_offDiag

/-- A pair belongs to the off-diagonal finset when its two entries form a submultiset. -/
@[simp, grind =]
theorem mem_offDiagFinset_iff_le {s : Multiset α} {p : α × α} :
    p ∈ s.offDiagFinset ↔ p.1 ::ₘ {p.2} ≤ s :=
  mem_offDiagFinset.trans exists_cons_cons_eq_iff

/-- Enlarging a multiset preserves all of its off-diagonal pairs. -/
theorem offDiagFinset_mono {s t : Multiset α} (h : s ≤ t) :
    s.offDiagFinset ⊆ t.offDiagFinset := by
  intro p hp
  rw [mem_offDiagFinset_iff_le] at hp ⊢
  exact hp.trans h

/-- On a duplicate-free multiset, the off-diagonal pairs are those of its underlying finset. -/
theorem Nodup.offDiagFinset_eq_offDiag_toFinset {s : Multiset α} (hs : s.Nodup) :
    s.offDiagFinset = s.toFinset.offDiag := by
  induction s using Quotient.inductionOn with
  | _ l =>
    have hl := coe_nodup.1 hs
    ext p
    simp only [quot_mk_to_coe, List.offDiagFinset_coe, List.toFinset_coe, Finset.mem_offDiag,
      List.mem_toFinset, hl.mem_offDiag]

/-- Adding an entry adds the two ordered pairings of that entry with each entry of the tail. -/
theorem offDiagFinset_cons (a : α) (s : Multiset α) :
    (a ::ₘ s).offDiagFinset =
      s.toFinset.image (a, ·) ∪ s.toFinset.image (·, a) ∪ s.offDiagFinset := by
  simp only [offDiagFinset_def, offDiag_cons, toFinset_add, toFinset_map]

/-- The empty multiset has no off-diagonal pairs. -/
@[simp]
theorem offDiagFinset_zero : (0 : Multiset α).offDiagFinset = ∅ := by
  simp [offDiagFinset_def]

/-- A singleton has no off-diagonal pairs. -/
@[simp]
theorem offDiagFinset_singleton (a : α) : ({a} : Multiset α).offDiagFinset = ∅ := by
  simp [offDiagFinset_def]

/-- The off-diagonal multiset counts all ordered pairs at distinct positions. -/
@[simp]
theorem card_offDiag {γ : Type*} (s : Multiset γ) :
    s.offDiag.card = s.card * (s.card - 1) := by
  induction s using Quotient.inductionOn with
  | _ l => simpa only [quot_mk_to_coe, List.offDiag_coe, coe_card] using l.length_offDiag'

/-- The off-diagonal multiset is nonzero exactly when there are at least two entries. -/
@[simp]
theorem offDiag_ne_zero {γ : Type*} {s : Multiset γ} :
    s.offDiag ≠ 0 ↔ 2 ≤ s.card := by
  rw [← card_pos, card_offDiag, Nat.mul_sub_one_pos_iff]

/-- A multiset has an off-diagonal pair exactly when it has at least two entries. -/
@[simp, grind =]
theorem offDiagFinset_nonempty {s : Multiset α} :
    s.offDiagFinset.Nonempty ↔ 2 ≤ s.card :=
  toFinset_nonempty.trans offDiag_ne_zero

/-- The off-diagonal finset is empty exactly when the multiset has fewer than two entries. -/
@[simp, grind =]
theorem offDiagFinset_eq_empty {s : Multiset α} :
    s.offDiagFinset = ∅ ↔ s.card < 2 := by
  rw [← Finset.not_nonempty_iff_eq_empty, offDiagFinset_nonempty, not_le]

/-- Mapping an off-diagonal pair maps its entries and preserves their distinct positions. -/
theorem offDiagFinset_map [DecidableEq β] (f : α → β) (s : Multiset α) :
    (s.map f).offDiagFinset = s.offDiagFinset.image (Prod.map f f) := by
  rw [offDiagFinset_def, offDiag_map, toFinset_map, offDiagFinset_def]

end Multiset

/-- The off-diagonal finset of a finset's underlying multiset is its usual off-diagonal. -/
@[simp]
theorem Finset.val_offDiagFinset {α : Type*} [DecidableEq α] (s : Finset α) :
    s.val.offDiagFinset = s.offDiag := by
  rw [s.nodup.offDiagFinset_eq_offDiag_toFinset, Finset.val_toFinset]
