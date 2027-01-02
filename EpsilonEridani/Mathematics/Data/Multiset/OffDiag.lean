/-
Copyright (c) 2027 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.OffDiag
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

/-- On a list representative, the multiset construction uses `List.offDiag`. -/
@[simp]
theorem offDiagFinset_coe (l : List α) :
    (l : Multiset α).offDiagFinset = l.offDiag.toFinset := by
  unfold offDiagFinset
  rfl

/-- Membership in the off-diagonal finset is equivalent to being able to remove both entries. -/
@[simp, grind =]
theorem mem_offDiagFinset {s : Multiset α} {p : α × α} :
    p ∈ s.offDiagFinset ↔ ∃ r, p.1 ::ₘ p.2 ::ₘ r = s := by
  obtain ⟨a, b⟩ := p
  induction s using Quotient.inductionOn with
  | _ l =>
    simp only [quot_mk_to_coe, offDiagFinset_coe, List.mem_toFinset, ← List.count_pos_iff,
      List.count_offDiag_eq_mul_sub_ite, exists_cons_cons_eq_iff]
    by_cases hab : a = b
    · subst b
      have hcount : 0 < l.count a * l.count a - l.count a ↔ 2 ≤ l.count a := by
        cases h : l.count a with
        | zero => simp
        | succ n =>
          simp [Nat.succ_mul, Nat.pos_iff_ne_zero, Nat.mul_eq_zero, Nat.one_le_iff_ne_zero]
      rw [ite_eq_left rfl, hcount, ← coe_count, le_count_iff_replicate_le]
      simp only [replicate_succ, replicate_zero, cons_zero]
    · simp only [ite_eq_right hab, Nat.sub_zero, Nat.pos_iff_ne_zero, ne_eq, Nat.mul_eq_zero,
        not_or, List.count_eq_zero, not_not]
      rw [cons_le_of_notMem (by simpa using hab), singleton_le, mem_coe, mem_coe]

/-- On a duplicate-free multiset, the off-diagonal pairs are those of its underlying finset. -/
theorem offDiagFinset_eq_offDiag_toFinset {s : Multiset α} (hs : s.Nodup) :
    s.offDiagFinset = s.toFinset.offDiag := by
  ext ⟨a, b⟩
  rw [mem_offDiagFinset, Finset.mem_offDiag]
  simp only [mem_toFinset]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨mem_cons_self _ _, mem_cons_of_mem (mem_cons_self _ _),
      ne_of_nodup_cons_cons hs⟩
  · rintro ⟨ha, hb, hab⟩
    exact exists_cons_cons_eq_iff.2 ((cons_le_of_notMem (by simpa using hab)).2
      ⟨ha, singleton_le.2 hb⟩)

/-- The off-diagonal finset of a finset's underlying multiset is its usual off-diagonal. -/
@[simp]
theorem offDiagFinset_finset_val (s : Finset α) : s.val.offDiagFinset = s.offDiag := by
  rw [offDiagFinset_eq_offDiag_toFinset s.nodup, Finset.val_toFinset]

/-- Adding an entry adds the two ordered pairings of that entry with each entry of the tail. -/
theorem offDiagFinset_cons (a : α) (s : Multiset α) :
    (a ::ₘ s).offDiagFinset =
      s.toFinset.image (a, ·) ∪ s.toFinset.image (·, a) ∪ s.offDiagFinset := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simp only [quot_mk_to_coe, cons_coe, offDiagFinset_coe, List.toFinset_coe]
    rw [List.toFinset_eq_of_perm _ _ (List.offDiag_cons_perm a l)]
    simp only [List.toFinset_append, List.toFinset_map]

/-- The empty multiset has no off-diagonal pairs. -/
@[simp]
theorem offDiagFinset_zero : (0 : Multiset α).offDiagFinset = ∅ := by
  exact offDiagFinset_coe ([] : List α)

/-- A singleton has no off-diagonal pairs. -/
@[simp]
theorem offDiagFinset_singleton (a : α) : ({a} : Multiset α).offDiagFinset = ∅ := by
  exact offDiagFinset_coe [a]

/-- A multiset has an off-diagonal pair exactly when it has at least two entries. -/
@[simp]
theorem offDiagFinset_nonempty {s : Multiset α} :
    s.offDiagFinset.Nonempty ↔ 2 ≤ s.card := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simp only [quot_mk_to_coe, offDiagFinset_coe, List.toFinset_nonempty_iff, coe_card]
    rw [← List.length_pos_iff_ne_nil, List.length_offDiag', Nat.pos_iff_ne_zero,
      ne_eq, Nat.mul_eq_zero, not_or]
    omega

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
    simp only [quot_mk_to_coe, map_coe, offDiagFinset_coe, ← List.map_prodMap_offDiag,
      List.toFinset_map]

end Multiset
