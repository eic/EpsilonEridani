/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Data.Sym.Sym2
public import Mathlib.Basic.Real.Basic

/-!
# Unique minimizing pairs in a multiset

`IsMinPairUnique` identifies pairs up to exchange of their entries. `IsMinPairSeparated`
additionally ensures that removing the minimizing pair leaves neither endpoint in the remainder.
-/

public section

namespace EpsilonEridani

variable {V : Type*}

/-- Pairs attaining the minimum distance are equal as unordered pairs. Distances above the
minimum may tie. -/
def IsMinPairUnique (d : V → V → ℝ) (P : Multiset V) : Prop :=
  ∀ a b r, a ::ₘ b ::ₘ r = P →
    (∀ c e r', c ::ₘ e ::ₘ r' = P → d a b ≤ d c e) →
    ∀ c e r', c ::ₘ e ::ₘ r' = P → d a b = d c e → s(a, b) = s(c, e)

/-- Uniqueness means that a minimizing pair agrees as an unordered pair with every pair at the
same distance. -/
theorem isMinPairUnique_def {d : V → V → ℝ} {P : Multiset V} :
    IsMinPairUnique d P ↔
      ∀ a b r, a ::ₘ b ::ₘ r = P →
        (∀ c e r', c ::ₘ e ::ₘ r' = P → d a b ≤ d c e) →
        ∀ c e r', c ::ₘ e ::ₘ r' = P → d a b = d c e → s(a, b) = s(c, e) :=
  Iff.rfl

/-- A unique minimizing pair is strictly closer than every other unordered pair. -/
theorem IsMinPairUnique.lt_of_ne {d : V → V → ℝ} {P : Multiset V} (h : IsMinPairUnique d P)
    {a b c e : V} {r r' : Multiset V} (hr : a ::ₘ b ::ₘ r = P) (hr' : c ::ₘ e ::ₘ r' = P)
    (hmin : ∀ f j t, f ::ₘ j ::ₘ t = P → d a b ≤ d f j) (hne : s(a, b) ≠ s(c, e)) :
    d a b < d c e :=
  lt_of_le_of_ne (hmin c e r' hr') fun heq =>
    hne (isMinPairUnique_def.1 h a b r hr hmin c e r' hr' heq)

/-- Strict comparison against every different unordered pair suffices for uniqueness of the
minimizing pair. -/
theorem isMinPairUnique_of_lt_of_ne {d : V → V → ℝ} {P : Multiset V}
    {a b : V} {r : Multiset V} (hr : a ::ₘ b ::ₘ r = P)
    (hlt : ∀ c e r', c ::ₘ e ::ₘ r' = P → s(a, b) ≠ s(c, e) → d a b < d c e) :
    IsMinPairUnique d P := by
  intro c e r' hr' hmin f j t ht heq
  have he : s(a, b) = s(c, e) :=
    not_not.1 fun hne => (hlt c e r' hr' hne).not_ge (hmin a b r hr)
  have hj : s(a, b) = s(f, j) :=
    not_not.1 fun hne => (hlt f j t ht hne).not_ge (heq ▸ hmin a b r hr)
  exact he.symm.trans hj

/-- A multiset with at most two entries has at most one unordered pair at distinct positions. -/
theorem isMinPairUnique_of_card_le_two {d : V → V → ℝ} {P : Multiset V} (hP : P.card ≤ 2) :
    IsMinPairUnique d P :=
  fun _ _ _ hr _ _ _ _ hr' _ => sym2_eq_of_cons_cons_eq_of_card_le_two hP hr hr'

/-- When neither minimizing endpoint occurs in the mapped remainder, the minimizing pair in
the image is strictly closer than the image of every other unordered pair of source entries. -/
theorem IsMinPairUnique.lt_of_ne_map {A : Type*} {f : A → V} {dist : V → V → ℝ}
    {a b : A} {r : Multiset A} {P : Multiset V}
    (huniq : IsMinPairUnique dist P) (hP : (a ::ₘ b ::ₘ r).map f = P)
    (ha : f a ∉ r.map f) (hb : f b ∉ r.map f)
    (hmin : ∀ c d r', c ::ₘ d ::ₘ r' = P → dist (f a) (f b) ≤ dist c d)
    {c d : A} {r' : Multiset A} (hr : c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r)
    (hne : s(a, b) ≠ s(c, d)) : dist (f a) (f b) < dist (f c) (f d) := by
  classical
  have hcd : f c ::ₘ f d ::ₘ r'.map f = P := by
    simpa only [Multiset.map_cons] using (congrArg (Multiset.map f) hr).trans hP
  refine huniq.lt_of_ne (by simpa only [Multiset.map_cons] using hP) hcd hmin fun heq => hne ?_
  let p (x : A) := f x ∈ s(f a, f b)
  have hfilter : r.filter p = 0 := by
    refine Multiset.filter_eq_nil.2 fun x hx hpx => ?_
    have hfx := Multiset.mem_map_of_mem f hx
    rcases Sym2.mem_iff.1 hpx with h | h
    · exact ha (h ▸ hfx)
    · exact hb (h ▸ hfx)
  have hc : p c := by simpa only [p, heq] using Sym2.mem_mk_left (f c) (f d)
  have hd : p d := by simpa only [p, heq] using Sym2.mem_mk_right (f c) (f d)
  have ha' : p a := by simpa only [p] using Sym2.mem_mk_left (f a) (f b)
  have hb' : p b := by simpa only [p] using Sym2.mem_mk_right (f a) (f b)
  have h := congrArg (Multiset.filter p) hr
  rw [Multiset.filter_cons_of_pos _ hc, Multiset.filter_cons_of_pos _ hd,
    Multiset.filter_cons_of_pos _ ha', Multiset.filter_cons_of_pos _ hb', hfilter,
    Multiset.cons_zero] at h
  exact (Multiset.cons_cons_eq_cons_singleton_iff.1 h).2.symm

/-- The minimizing unordered pair is unique, and neither of its endpoints occurs in the
remainder after removing the two entries. -/
structure IsMinPairSeparated (d : V → V → ℝ) (P : Multiset V) : Prop where
  /-- All minimizing pairs agree as unordered pairs. -/
  unique : IsMinPairUnique d P
  /-- The endpoints of each minimizing pair are absent from its remainder. -/
  notMem_remainder : ∀ a b r, a ::ₘ b ::ₘ r = P →
    (∀ c e r', c ::ₘ e ::ₘ r' = P → d a b ≤ d c e) → a ∉ r ∧ b ∉ r

end EpsilonEridani
