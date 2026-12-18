/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Topology.Instances.Sign
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Extensions for the sign of a continuous function on a preconnected set

Mathlib proves that a continuous function that does not vanish on a preconnected set has the
same sign at any two points of the set (`IsPreconnected.sign_eq_of_continuousOn`). This file
restates this in a linearly ordered field as the positivity of a ratio:

* `IsPreconnected.div_pos_of_continuousOn`: the ratio `f x / f y` of the values of such a function
  at two points of the set is positive.

This is the form in which the ratio of a solution of a differential equation at two times is
turned into the base of a real power.
-/

public section

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [TopologicalSpace α]
  [OrderTopology α]

/-- A continuous function that does not vanish on a preconnected set has the same sign at any two
points `x` and `y` of the set, so the ratio `f x / f y` is positive. -/
theorem IsPreconnected.div_pos_of_continuousOn {X : Type*} [TopologicalSpace X] {f : X → α}
    {s : Set X} (hs : IsPreconnected s) (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : 0 < f x / f y := by
  have hsign := hs.sign_eq_of_continuousOn hf h0 hx hy
  rcases (h0 y hy).lt_or_gt with hlt | hgt
  · rw [sign_neg hlt, sign_eq_neg_one_iff] at hsign
    exact div_pos_of_neg_of_neg hsign hlt
  · rw [sign_pos hgt, sign_eq_one_iff] at hsign
    exact div_pos hsign hgt
