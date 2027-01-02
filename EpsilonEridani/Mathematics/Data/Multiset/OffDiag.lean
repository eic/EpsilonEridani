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

`Multiset.offDiagFinset` lists ordered pairs at distinct positions. Equal entries appear
as a pair exactly when they occur at least twice. The finset indexes pairwise minima and
lets us combine eventual properties over all pairs.
-/

public section

namespace Multiset

variable {α β : Type*} [DecidableEq α]

/-- The ordered pairs at two distinct positions of a multiset, with each pair listed once.
Equal entries can form a pair if they occur at least twice. -/
def offDiagFinset (s : Multiset α) : Finset (α × α) :=
  Quotient.liftOn s (fun l => l.offDiag.toFinset)
    (fun l l' h => List.toFinset_eq_of_perm l.offDiag l'.offDiag h.offDiag)

end Multiset

/-- On a list representative, the multiset construction uses `List.offDiag`. -/
@[simp]
theorem List.offDiagFinset_coe {α : Type*} [DecidableEq α] (l : List α) :
    (l : Multiset α).offDiagFinset = l.offDiag.toFinset := by
  unfold Multiset.offDiagFinset
  rfl

namespace Multiset

variable {α β : Type*} [DecidableEq α]

private theorem pair_count_pos (n : ℕ) : 0 < n * (n - 1) ↔ 2 ≤ n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Nat.mul_eq_zero, not_or]
  omega

/-- Membership in the off-diagonal finset is equivalent to being able to remove both entries. -/
@[grind =]
theorem mem_offDiagFinset {s : Multiset α} {p : α × α} :
    p ∈ s.offDiagFinset ↔ ∃ r, p.1 ::ₘ p.2 ::ₘ r = s := by
  obtain ⟨a, b⟩ := p
  induction s using Quotient.inductionOn with
  | _ l =>
    simp only [quot_mk_to_coe, List.offDiagFinset_coe, List.mem_toFinset, ← List.count_pos_iff,
      List.count_offDiag_eq_mul_sub_ite, exists_cons_cons_eq_iff]
    by_cases hab : a = b
    · subst b
      have hcount := pair_count_pos (l.count a)
      simp only [Nat.mul_sub, Nat.mul_one] at hcount
      rw [ite_eq_left rfl, hcount, ← coe_count, le_count_iff_replicate_le]
      simp only [replicate_succ, replicate_zero, cons_zero]
    · simp only [ite_eq_right hab, Nat.sub_zero, Nat.pos_iff_ne_zero, ne_eq, Nat.mul_eq_zero,
        not_or, List.count_eq_zero, not_not]
      rw [cons_le_of_notMem (by simpa using hab), singleton_le, mem_coe, mem_coe]

/-- A pair belongs to the off-diagonal finset when its two entries form a submultiset. -/
@[simp]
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
  induction s using Quotient.inductionOn with
  | _ l =>
    simp only [quot_mk_to_coe, cons_coe, List.offDiagFinset_coe, List.toFinset_coe]
    rw [List.toFinset_eq_of_perm _ _ (List.offDiag_cons_perm a l)]
    simp only [List.toFinset_append, List.toFinset_map]

/-- The empty multiset has no off-diagonal pairs. -/
@[simp]
theorem offDiagFinset_zero : (0 : Multiset α).offDiagFinset = ∅ := by
  simpa only [Multiset.coe_nil, List.offDiag_nil, List.toFinset_nil] using
    ([] : List α).offDiagFinset_coe

/-- A singleton has no off-diagonal pairs. -/
@[simp]
theorem offDiagFinset_singleton (a : α) : ({a} : Multiset α).offDiagFinset = ∅ := by
  simpa only [Multiset.coe_singleton, List.offDiag_singleton, List.toFinset_nil] using
    [a].offDiagFinset_coe

/-- A multiset has an off-diagonal pair exactly when it has at least two entries. -/
@[simp]
theorem offDiagFinset_nonempty {s : Multiset α} :
    s.offDiagFinset.Nonempty ↔ 2 ≤ s.card := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simp only [quot_mk_to_coe, List.offDiagFinset_coe, List.toFinset_nonempty_iff, coe_card]
    rw [← List.length_pos_iff_ne_nil, List.length_offDiag', pair_count_pos]

/-- The off-diagonal finset is empty exactly when the multiset has fewer than two entries. -/
@[simp]
theorem offDiagFinset_eq_empty {s : Multiset α} :
    s.offDiagFinset = ∅ ↔ s.card < 2 := by
  rw [← Finset.not_nonempty_iff_eq_empty, offDiagFinset_nonempty, not_le]

/-- Mapping an off-diagonal pair maps its entries and preserves their distinct positions. -/
theorem offDiagFinset_map [DecidableEq β] (f : α → β) (s : Multiset α) :
    (s.map f).offDiagFinset = s.offDiagFinset.image (Prod.map f f) := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simp only [quot_mk_to_coe, map_coe, List.offDiagFinset_coe, ← List.map_prodMap_offDiag,
      List.toFinset_map]

end Multiset

/-- The off-diagonal finset of a finset's underlying multiset is its usual off-diagonal. -/
@[simp]
theorem Finset.val_offDiagFinset {α : Type*} [DecidableEq α] (s : Finset α) :
    s.val.offDiagFinset = s.offDiag := by
  rw [s.nodup.offDiagFinset_eq_offDiag_toFinset, Finset.val_toFinset]
