/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.MapFold

/-!
# Nonempty differences of multisets, and pairs at distinct positions

A multiset `s` that differs from a multiset `t` of at most its cardinality contains an element,
counted with multiplicity, that `t` lacks: `s - t` is nonempty
(`Multiset.exists_mem_sub_of_card_le_of_ne`). Applied in both directions to two different
multisets of the same cardinality, this is the form in which an exchange argument compares two
sub-multisets of a fixed size.

A pair `a`, `b` at two distinct positions of a multiset `s`, phrased as a decomposition
`a ::ₘ b ::ₘ r = s`, is the sub-multiset `a ::ₘ {b} ≤ s` (`Multiset.exists_cons_cons_eq_iff`);
in a multiset without repetitions the two are distinct (`Multiset.ne_of_nodup_cons_cons`). A
property of every such pair of `t` holds of every such pair of any `s ≤ t`
(`Multiset.forall_cons_cons_eq_of_le`). Two distinct positions of an image `s.map f` come from two
distinct positions of `s` (`Multiset.exists_cons_cons_eq_of_cons_cons_eq_map`), so a property of the
images of every pair of `s` holds of every pair of `s.map f` (`Multiset.forall_cons_cons_eq_map`),
and an image with a repetition comes from two positions with equal images
(`Multiset.exists_cons_cons_eq_of_not_nodup_map`).
-/

public section

namespace Multiset

variable {α β : Type*}

/-- The elements `a`, `b` sit at two distinct positions of `s`, that is `s` decomposes as
`a ::ₘ b ::ₘ r`, exactly when `a ::ₘ {b}` is a sub-multiset of `s`. -/
theorem exists_cons_cons_eq_iff {a b : α} {s : Multiset α} :
    (∃ r, a ::ₘ b ::ₘ r = s) ↔ a ::ₘ {b} ≤ s := by
  simp [le_iff_exists_add, eq_comm]

/-- Two members at distinct positions of a multiset without repetitions are distinct. -/
theorem ne_of_nodup_cons_cons {a b : α} {r : Multiset α} (h : (a ::ₘ b ::ₘ r).Nodup) : a ≠ b :=
  fun hab => (nodup_cons.1 h).1 (hab ▸ mem_cons_self b r)

/-- A property of every pair at two distinct positions of `t` holds of every pair at two distinct
positions of any sub-multiset `s ≤ t`. -/
theorem forall_cons_cons_eq_of_le {P : α → α → Prop} {s t : Multiset α} (hst : s ≤ t)
    (h : ∀ c d r, c ::ₘ d ::ₘ r = t → P c d) :
    ∀ c d r, c ::ₘ d ::ₘ r = s → P c d := fun c d r hr =>
  (exists_cons_cons_eq_iff.2 ((exists_cons_cons_eq_iff.1 ⟨r, hr⟩).trans hst)).elim (h c d)

/-- Two distinct positions of the image `s.map f` come from two distinct positions of `s`. -/
theorem exists_cons_cons_eq_of_cons_cons_eq_map {f : α → β} {s : Multiset α} {c d : β}
    {r : Multiset β} (h : c ::ₘ d ::ₘ r = s.map f) :
    ∃ a b t, a ::ₘ b ::ₘ t = s ∧ f a = c ∧ f b = d ∧ t.map f = r := by
  classical
  obtain ⟨a, ha, hac, h₁⟩ := (map_eq_cons _ _ _ _).2 h.symm
  obtain ⟨b, hb, hbd, h₂⟩ := (map_eq_cons _ _ _ _).2 h₁
  exact ⟨a, b, _, by rw [cons_erase hb, cons_erase ha], hac, hbd, h₂⟩

/-- A property of the images of every pair at two distinct positions of `s` holds of every pair at
two distinct positions of `s.map f`. -/
theorem forall_cons_cons_eq_map {f : α → β} {s : Multiset α} {P : β → β → Prop}
    (h : ∀ a b r, a ::ₘ b ::ₘ r = s → P (f a) (f b)) :
    ∀ c d r, c ::ₘ d ::ₘ r = s.map f → P c d := by
  intro c d r hr
  obtain ⟨a, b, t, hs, rfl, rfl, -⟩ := exists_cons_cons_eq_of_cons_cons_eq_map hr
  exact h a b t hs

/-- If the image `s.map f` has a repetition, then `s` has two distinct positions whose members have
the same image. -/
theorem exists_cons_cons_eq_of_not_nodup_map {f : α → β} {s : Multiset α}
    (h : ¬ (s.map f).Nodup) : ∃ a b r, a ::ₘ b ::ₘ r = s ∧ f a = f b := by
  rw [nodup_iff_ne_cons_cons] at h
  push Not at h
  obtain ⟨i, r, hr⟩ := h
  obtain ⟨a, b, t, hs, ha, hb, -⟩ := exists_cons_cons_eq_of_cons_cons_eq_map hr.symm
  exact ⟨a, b, t, hs, ha.trans hb.symm⟩

variable [DecidableEq α]

/-- A multiset `s` different from a multiset `t` of at most its cardinality has an element,
counted with multiplicity, that `t` lacks. -/
theorem exists_mem_sub_of_card_le_of_ne {s t : Multiset α} (h : card t ≤ card s) (hne : s ≠ t) :
    ∃ a, a ∈ s - t :=
  exists_mem_of_ne_zero fun h₀ => hne <|
    eq_of_le_of_card_le (by simpa [h₀] using Multiset.le_sub_add (s := s) (t := t)) h

end Multiset
