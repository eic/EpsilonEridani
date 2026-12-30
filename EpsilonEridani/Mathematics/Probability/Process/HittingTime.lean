/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Dynamics.HittingTime
public import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# First-entrance times and path shifts

A finite first entrance is a visit with no earlier visits from the starting time onward.
For a path indexed by natural numbers, skipping a missed starting time reduces the
first-entrance time by one on the shifted path.
-/

public section

open Set TauCeti.Probability

namespace EpsilonEridani

/-- A finite first entrance occurs at a visit at or after the starting time, with no
earlier visits from the starting time onward. -/
theorem hittingAfter_eq_coe_iff {ι α : Type*} [ConditionallyCompleteLinearOrder ι]
    [WellFoundedLT ι] {f : ι → α} {A : Set α} {m n : ι} :
    Function.hittingAfter f A m = (n : WithTop ι) ↔
      m ≤ n ∧ (∀ k ∈ Ico m n, f k ∉ A) ∧ f n ∈ A := by
  constructor
  · intro h
    have hmem := Function.hittingAfter_mem_of_ne_top
      (f := f) (A := A) (t₀ := m) (h.trans_ne WithTop.coe_ne_top)
    refine ⟨WithTop.coe_le_coe.mp (h ▸ Function.start_le_hittingAfter f A m), ?_, ?_⟩
    · exact fun k hk => Function.notMem_of_lt_hittingAfter hk.1
        (h.symm ▸ WithTop.coe_lt_coe.mpr hk.2)
    · simpa only [h, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
        using hmem
  · rintro ⟨hmn, hmiss, hmem⟩
    refine le_antisymm (Function.hittingAfter_le_of_mem hmn hmem) ?_
    exact Function.le_hittingAfter fun k hk hA =>
      WithTop.coe_le_coe.mpr (le_of_not_gt fun h => hmiss k ⟨hk, h⟩ hA)

/-- The first entrance is at the starting time exactly when the path is already in the target. -/
@[simp] theorem hittingAfter_eq_start_iff {ι α : Type*} [ConditionallyCompleteLinearOrder ι]
    [WellFoundedLT ι] {f : ι → α} {A : Set α} {m : ι} :
    Function.hittingAfter f A m = (m : WithTop ι) ↔ f m ∈ A := by
  simp [hittingAfter_eq_coe_iff]

/-- If the start is at or before step `n`, first entrance at step `n + 1` is equivalent to
a miss at the starting step and first entrance at step `n` on the path shifted by one. -/
theorem hittingAfter_eq_succ_iff {α : Type*} {ω : ℕ → α} {A : Set α} {m n : ℕ}
    (hmn : m ≤ n) :
    Function.hittingAfter ω A m = ↑(n + 1) ↔
      ω m ∉ A ∧ Function.hittingAfter (shift α ω) A m = ↑n := by
  have hstep (hm : ω m ∉ A) : Function.hittingAfter ω A m =
      Function.hittingAfter (shift α ω) A m + ↑(1 : ℕ) :=
    (MeasureTheory.hittingAfter_succ_of_notMem (u := fun j (w : ℕ → α) => w j) hm).symm.trans
      (hittingAfter_coord_succ A m ω)
  constructor
  · intro ht
    have hmiss : ω m ∉ A := Function.notMem_of_lt_hittingAfter le_rfl
      (ht.symm ▸ WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hmn))
    rw [hstep hmiss, Nat.cast_add] at ht
    exact ⟨hmiss, (WithTop.add_right_inj (WithTop.coe_ne_top (a := (1 : ℕ)))).mp ht⟩
  · rintro ⟨hm, ht⟩
    rw [hstep hm, ht, Nat.cast_add n 1]

end EpsilonEridani
