/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Order.Filter.Finite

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
images of every pair of `s` holds of every pair of `s.map f` (`Multiset.forall_cons_cons_eq_map`).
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

/-- The ordered pairs at two distinct positions of a multiset, with each pair listed once. -/
noncomputable def pairs (s : Multiset α) : Finset (α × α) := by
  classical
  exact (s.toFinset ×ˢ s.toFinset).filter fun p => p.1 ::ₘ {p.2} ≤ s

/-- Membership in the pair finset is equivalent to being able to remove the two entries. -/
@[simp]
theorem mem_pairs {s : Multiset α} {a b : α} :
    (a, b) ∈ s.pairs ↔ ∃ r, a ::ₘ b ::ₘ r = s := by
  classical
  refine ⟨fun h => exists_cons_cons_eq_iff.2 (Finset.mem_filter.1 h).2, ?_⟩
  rintro ⟨r, rfl⟩
  simp [pairs]

open Filter in
/-- Eventual statements about each pair of a finite multiset hold eventually for all its pairs
at once. -/
@[simp]
theorem eventually_forall_pairs {X : Type*} {l : Filter X} {s : Multiset α}
    {q : X → α → α → Prop} :
    (∀ᶠ x in l, ∀ a b r, a ::ₘ b ::ₘ r = s → q x a b) ↔
      ∀ a b r, a ::ₘ b ::ₘ r = s → ∀ᶠ x in l, q x a b := by
  classical
  refine ⟨fun h a b r hr => h.mono fun x hx => hx a b r hr, fun h => ?_⟩
  have hp := (Filter.eventually_all_finset s.pairs
    (p := fun p x => q x p.1 p.2)).2 fun (a, b) hp =>
      (mem_pairs.1 hp).elim (h a b)
  exact hp.mono fun x hx a b r hr => hx (a, b) (mem_pairs.2 ⟨r, hr⟩)

variable [DecidableEq α]

/-- A multiset `s` different from a multiset `t` of at most its cardinality has an element,
counted with multiplicity, that `t` lacks. -/
theorem exists_mem_sub_of_card_le_of_ne {s t : Multiset α} (h : card t ≤ card s) (hne : s ≠ t) :
    ∃ a, a ∈ s - t :=
  exists_mem_of_ne_zero fun h₀ => hne <|
    eq_of_le_of_card_le (by simpa [h₀] using Multiset.le_sub_add (s := s) (t := t)) h

end Multiset
