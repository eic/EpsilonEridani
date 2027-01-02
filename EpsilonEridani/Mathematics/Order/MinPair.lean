/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Bounds.Defs
import EpsilonEridani.Mathematics.Data.Multiset.OffDiag
import Mathlib.Data.Finset.Max

/-!
# Minimizing pairs in a multiset

The minimizing pair models the closest pair selected by a clustering step.
A multiset with at least two entries has a minimum pair cost among its distinct positions.
-/

public section

namespace EpsilonEridani

variable {V C : Type*}

/-- A multiset with at least two entries has a pair of least cost at distinct positions. -/
theorem exists_min_pair [LinearOrder C] (d : V → V → C) {P : Multiset V} (hP : 2 ≤ P.card) :
    ∃ a b r, a ::ₘ b ::ₘ r = P ∧
      ∀ c e r', c ::ₘ e ::ₘ r' = P → d a b ≤ d c e := by
  obtain ⟨⟨a, b⟩, hab, hmin⟩ :=
    Multiset.exists_min_image (s := P.offDiag) (fun p => d p.1 p.2) (Multiset.offDiag_ne_zero.2 hP)
  obtain ⟨r, hr⟩ := Multiset.mem_offDiag.1 hab
  exact ⟨a, b, r, hr, fun c e r' hr' => hmin (c, e) (Multiset.mem_offDiag.2 ⟨r', hr'⟩)⟩

/-- The cost of a minimizing pair is the least value among the costs of all pairs at
distinct positions of the multiset. -/
theorem isLeast_pairCost_of_min [LE C] {d : V → V → C} {P : Multiset V}
    {a b : V} {r : Multiset V} (hr : a ::ₘ b ::ₘ r = P)
    (hmin : ∀ c e r', c ::ₘ e ::ₘ r' = P → d a b ≤ d c e) :
    IsLeast {y | ∃ (c e : V) (r' : Multiset V), c ::ₘ e ::ₘ r' = P ∧ y = d c e} (d a b) := by
  refine ⟨⟨a, b, r, hr, rfl⟩, ?_⟩
  rintro y ⟨c, e, r', hce, rfl⟩
  exact hmin c e r' hce

end EpsilonEridani
