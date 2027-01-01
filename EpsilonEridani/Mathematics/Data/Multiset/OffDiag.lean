/-
Copyright (c) 2027 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.OffDiag
import EpsilonEridani.Mathematics.Data.Multiset.AddSub

/-!
# Off-diagonal pairs in a multiset

`multisetOffDiagFinset` lists ordered pairs at distinct positions. Equal entries appear
as a pair exactly when they occur at least twice. The finset indexes pairwise minima and
lets us combine eventual properties over all pairs.
-/

public section

namespace EpsilonEridani

variable {α β : Type*} [DecidableEq α]

/-- The ordered pairs at two distinct positions of a multiset, with each pair listed once.
Equal entries can form a pair if they occur at least twice. -/
def multisetOffDiagFinset (s : Multiset α) : Finset (α × α) :=
  Quotient.liftOn s (fun l => l.offDiag.toFinset)
    (fun l l' h => List.toFinset_eq_of_perm l.offDiag l'.offDiag h.offDiag)

/-- Membership in the off-diagonal finset is equivalent to being able to remove both entries. -/
@[simp, grind =]
theorem mem_multisetOffDiagFinset {s : Multiset α} {p : α × α} :
    p ∈ multisetOffDiagFinset s ↔ ∃ r, p.1 ::ₘ p.2 ::ₘ r = s := by
  obtain ⟨a, b⟩ := p
  constructor
  · induction s using Quotient.inductionOn with
    | _ l =>
      change (a, b) ∈ l.offDiag.toFinset → _
      rw [List.mem_toFinset]
      induction l with
      | nil => simp
      | cons c l ih =>
        rw [(List.offDiag_cons_perm c l).mem_iff]
        simp only [List.mem_append, List.mem_map, Prod.mk.injEq]
        rintro ((⟨d, hd, rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩) | hp)
        · obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem (Multiset.mem_coe.2 hd)
          exact ⟨r, congrArg (c ::ₘ ·) hr.symm⟩
        · obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem (Multiset.mem_coe.2 hd)
          exact ⟨r, (Multiset.cons_swap _ _ _).trans (congrArg (c ::ₘ ·) hr.symm)⟩
        · obtain ⟨r, hr⟩ := ih hp
          change a ::ₘ b ::ₘ r = (l : Multiset α) at hr
          exact ⟨c ::ₘ r, by
            change a ::ₘ b ::ₘ c ::ₘ r = c ::ₘ (l : Multiset α)
            rw [← hr, Multiset.cons_swap b c, Multiset.cons_swap a c]⟩
  · rintro ⟨r, rfl⟩
    induction r using Quotient.inductionOn with
    | _ l =>
      change (a, b) ∈ (a :: b :: l).offDiag.toFinset
      rw [List.mem_toFinset, (List.offDiag_cons_perm a (b :: l)).mem_iff]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self))

/-- A multiset has an off-diagonal pair exactly when it has at least two entries. -/
@[simp]
theorem multisetOffDiagFinset_nonempty {s : Multiset α} :
    (multisetOffDiagFinset s).Nonempty ↔ 2 ≤ s.card := by
  induction s using Quotient.inductionOn with
  | _ l =>
    change l.offDiag.toFinset.Nonempty ↔ 2 ≤ l.length
    have hne : l.offDiag.toFinset.Nonempty ↔ l.offDiag ≠ [] := by
      simp only [← Finset.ne_empty_iff_nonempty, ne_eq, List.toFinset_eq_empty_iff]
    rw [hne, ← List.length_pos_iff, List.length_offDiag', Nat.pos_iff_ne_zero,
      ne_eq, Nat.mul_eq_zero, not_or]
    omega

/-- The off-diagonal finset is empty exactly when the multiset has fewer than two entries. -/
@[simp]
theorem multisetOffDiagFinset_eq_empty {s : Multiset α} :
    multisetOffDiagFinset s = ∅ ↔ s.card < 2 := by
  rw [← Finset.not_nonempty_iff_eq_empty, multisetOffDiagFinset_nonempty, not_le]

/-- Mapping an off-diagonal pair maps its entries and preserves their distinct positions. -/
theorem multisetOffDiagFinset_map [DecidableEq β] (f : α → β) (s : Multiset α) :
    multisetOffDiagFinset (s.map f) = (multisetOffDiagFinset s).image (Prod.map f f) := by
  induction s using Quotient.inductionOn with
  | _ l =>
    change (l.map f).offDiag.toFinset = l.offDiag.toFinset.image (Prod.map f f)
    rw [← List.map_prodMap_offDiag, List.toFinset_map]

end EpsilonEridani
