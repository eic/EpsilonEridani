/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Data.Multiset.AddSub
public import EpsilonEridani.Mathematics.Data.Multiset.Sort
public import Mathlib.Algebra.Order.Monoid.Multiset

/-!
# The most energetic particles of a final state

The `k` most energetic particles `leadingParticles E k s` of a final state `s : Multiset V`, as
measured by an energy function `E : V → β` with values in a linear order `β` such as `ℝ`, are the
first `k` of its particles sorted by decreasing energy (`Multiset.sortOn` with values in the order
dual `βᵒᵈ`). Particles of equal energy at the
boundary of the leading set are chosen in an unspecified way, so the leading set is characterised
only up to such ties:

* it is a sub-multiset of `s` (`leadingParticles_le`) of `min k (card s)` particles
  (`card_leadingParticles`), so a final state of at most `k` particles is its own leading set
  (`leadingParticles_of_card_le`), and it is empty for `k = 0` or `s = 0`
  (`leadingParticles_zero_left`, `leadingParticles_zero_right`), while it is nonempty for `k ≠ 0`
  and `s ≠ 0` (`leadingParticles_ne_zero`), a single particle for `k = 1`
  (`exists_leadingParticles_one_eq_singleton`);
* every leading particle is at least as energetic as every particle outside it
  (`le_of_mem_leadingParticles_of_mem_sub`), or, without decidable equality on `V`, as every
  particle of `s` that is not itself leading
  (`le_or_mem_leadingParticles_of_mem_leadingParticles_of_mem`); in particular the most energetic
  particle is at least as energetic as every particle of `s`
  (`le_of_mem_leadingParticles_one_of_mem`);
* it is determined uniquely when the energies separate it strictly from the rest: the leading
  set of `t + u` is `t` when `t` has `k` particles, each strictly more energetic than every
  particle of `u` (`leadingParticles_add_of_lt`).

Observables built from the leading particles, such as the invariant mass of the two leading
particles, are the subject of `EpsilonEridani.QFT.Jets.Observable.Counterexamples`.
-/

public section

namespace EpsilonEridani.QFT.Jets

variable {V β : Type*} [LinearOrder β]

/-- The `k` most energetic particles of a final state, as measured by an energy function `E`: the
first `k` of its particles sorted by decreasing energy. A final state of at most `k` particles is
its own leading set (`leadingParticles_of_card_le`); between particles of equal energy at the
boundary of the leading set the choice is unspecified, and it is determined whenever the energies
separate the leading particles strictly from the rest (`leadingParticles_add_of_lt`). -/
noncomputable def leadingParticles (E : V → β) (k : ℕ) (s : Multiset V) : Multiset V :=
  ((s.sortOn fun p => OrderDual.toDual (E p)).take k : List V)

private theorem leadingParticles_def (E : V → β) (k : ℕ) (s : Multiset V) :
    leadingParticles E k s = ((s.sortOn fun p => OrderDual.toDual (E p)).take k : List V) :=
  (rfl)

/-- The leading particles of a final state are a sub-multiset of it. -/
theorem leadingParticles_le (E : V → β) (k : ℕ) (s : Multiset V) :
    leadingParticles E k s ≤ s := by
  conv_rhs => rw [← Multiset.sortOn_eq (fun p => OrderDual.toDual (E p)) s]
  exact Multiset.coe_le.2 (List.take_sublist k _).subperm

/-- There are `k` leading particles, or all of them if the final state has fewer than `k`. -/
@[simp]
theorem card_leadingParticles (E : V → β) (k : ℕ) (s : Multiset V) :
    Multiset.card (leadingParticles E k s) = min k (Multiset.card s) := by
  simp [leadingParticles_def]

/-- A final state of at most `k` particles is its own set of `k` leading particles. -/
theorem leadingParticles_of_card_le {E : V → β} {k : ℕ} {s : Multiset V}
    (h : Multiset.card s ≤ k) : leadingParticles E k s = s :=
  Multiset.eq_of_le_of_card_le (leadingParticles_le E k s) (by simp [h])

/-- The empty final state has no leading particles. -/
@[simp]
theorem leadingParticles_zero_right (E : V → β) (k : ℕ) : leadingParticles E k 0 = 0 :=
  leadingParticles_of_card_le (by simp)

/-- No particle is among the `0` most energetic ones. -/
@[simp]
theorem leadingParticles_zero_left (E : V → β) (s : Multiset V) : leadingParticles E 0 s = 0 :=
  Multiset.card_eq_zero.1 (by simp)

/-- A nonempty final state has leading particles, as soon as at least one is asked for. -/
theorem leadingParticles_ne_zero {E : V → β} {k : ℕ} {s : Multiset V} (hk : k ≠ 0) (hs : s ≠ 0) :
    leadingParticles E k s ≠ 0 := by
  have := Multiset.card_pos.2 hs
  rw [← Multiset.card_pos, card_leadingParticles]
  omega

/-- The `1` leading particles of a nonempty final state are a single particle. -/
theorem exists_leadingParticles_one_eq_singleton {E : V → β} {s : Multiset V} (hs : s ≠ 0) :
    ∃ a, leadingParticles E 1 s = {a} := by
  have := Multiset.card_pos.2 hs
  exact Multiset.card_eq_one.1 (by rw [card_leadingParticles]; omega)

section DecidableEq

variable [DecidableEq V]

/-- The particles outside the leading set are the remaining particles in order of decreasing
energy. -/
private theorem sub_leadingParticles (E : V → β) (k : ℕ) (s : Multiset V) :
    s - leadingParticles E k s = ((s.sortOn fun p => OrderDual.toDual (E p)).drop k : List V) := by
  have h := congrArg ((↑) : List V → Multiset V)
    (List.take_append_drop k (s.sortOn fun p => OrderDual.toDual (E p)))
  rw [← Multiset.coe_add, Multiset.sortOn_eq] at h
  rw [leadingParticles_def]
  conv_lhs => arg 1; rw [← h]
  exact add_tsub_cancel_left _ _

/-- Every leading particle is at least as energetic as every particle outside the leading set. -/
theorem le_of_mem_leadingParticles_of_mem_sub {E : V → β} {k : ℕ} {s : Multiset V} {a b : V}
    (ha : a ∈ leadingParticles E k s) (hb : b ∈ s - leadingParticles E k s) : E b ≤ E a := by
  rw [sub_leadingParticles, Multiset.mem_coe] at hb
  rw [leadingParticles_def, Multiset.mem_coe] at ha
  have := Multiset.pairwise_sortOn (fun p => OrderDual.toDual (E p)) s
  rw [← List.take_append_drop k (s.sortOn _), List.pairwise_append] at this
  exact OrderDual.toDual_le_toDual.1 (this.2.2 a ha b hb)

end DecidableEq

/-- Every leading particle is at least as energetic as every particle of the final state that is
not itself leading. -/
theorem le_or_mem_leadingParticles_of_mem_leadingParticles_of_mem {E : V → β} {k : ℕ}
    {s : Multiset V} {a b : V} (ha : a ∈ leadingParticles E k s) (hb : b ∈ s) :
    E b ≤ E a ∨ b ∈ leadingParticles E k s := by
  classical
  rcases Multiset.mem_add.1 (Multiset.mem_of_le Multiset.le_sub_add hb) with hb | hb
  · exact .inl (le_of_mem_leadingParticles_of_mem_sub ha hb)
  · exact .inr hb

/-- The most energetic particle is at least as energetic as every particle of the final state. -/
theorem le_of_mem_leadingParticles_one_of_mem {E : V → β} {s : Multiset V} {a b : V}
    (ha : a ∈ leadingParticles E 1 s) (hb : b ∈ s) : E b ≤ E a := by
  refine (le_or_mem_leadingParticles_of_mem_leadingParticles_of_mem ha hb).elim id fun hb' => ?_
  -- Both `a` and `b` lie in the single-particle leading set, so they coincide.
  obtain ⟨x, hx⟩ := exists_leadingParticles_one_eq_singleton (E := E) (s := s)
    (by rintro rfl; simp at hb)
  rw [hx, Multiset.mem_singleton] at ha hb'
  rw [ha, hb']

/-- The leading particles are determined when the energies separate them strictly: in a final state
`t + u` in which the `k` particles of `t` are each strictly more energetic than every particle of
`u`, the `k` leading particles are those of `t`. -/
theorem leadingParticles_add_of_lt {E : V → β} {k : ℕ} {t u : Multiset V}
    (hk : Multiset.card t = k) (hlt : ∀ a ∈ t, ∀ b ∈ u, E b < E a) :
    leadingParticles E k (t + u) = t := by
  classical
  set L := leadingParticles E k (t + u) with hL
  have hcard : Multiset.card L = Multiset.card t := by
    rw [hL, card_leadingParticles, ← hk, min_eq_left (by simp)]
  by_contra hne
  -- Each of `L` and `t` has a member the other lacks.
  obtain ⟨a, ha⟩ := Multiset.exists_mem_sub_of_card_le_of_ne hcard.ge hne
  obtain ⟨b, hb⟩ := Multiset.exists_mem_sub_of_card_le_of_ne hcard.le (Ne.symm hne)
  -- `a` is leading and `b` is not, so `E b ≤ E a`; `b ∈ t` and `a ∈ u`, so `E a < E b`.
  have hba : E b ≤ E a :=
    le_of_mem_leadingParticles_of_mem_sub (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
      (Multiset.mem_of_le (tsub_le_tsub_right (le_add_right le_rfl) L) hb)
  have hau : a ∈ u := by
    have := Multiset.mem_of_le (tsub_le_tsub_right (leadingParticles_le E k (t + u)) t) ha
    rwa [add_tsub_cancel_left] at this
  exact (hlt b (Multiset.mem_of_le (Multiset.sub_le_self _ _) hb) a hau).not_ge hba

end EpsilonEridani.QFT.Jets
