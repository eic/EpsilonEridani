/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Finset.Dedup

/-!
# Sums over the fibres of a map on a multiset

A map `f : α → ι` divides a multiset `s` in an additive commutative monoid into its fibres
`s.filter (f · = i)`, one for each value `i` in `(s.map f).toFinset`. If `f` takes no value twice on
`s`, every fibre is a single element and the sums of the fibres are the elements of `s`
(`Multiset.map_sum_filter_eq_self_of_nodup_map`).
-/

public section

namespace Multiset

variable {α ι : Type*} [AddCommMonoid α] [DecidableEq ι]

/-- If `f` takes no value twice on `s`, then the sums of the fibres of `f` on `s` are the elements
of `s`. -/
theorem map_sum_filter_eq_self_of_nodup_map {f : α → ι} {s : Multiset α} (h : (s.map f).Nodup) :
    ((s.map f).toFinset.val.map fun i => (s.filter (f · = i)).sum) = s := by
  rw [toFinset_val, h.dedup, map_map]
  conv_rhs => rw [← map_id s]
  refine map_congr rfl fun x hx => ?_
  obtain ⟨r, rfl⟩ := exists_cons_of_mem hx
  rw [map_cons, nodup_cons] at h
  have hr : r.filter (f · = f x) = 0 :=
    filter_eq_nil.2 fun y hy hyx => h.1 (hyx ▸ mem_map_of_mem f hy)
  simp [hr]

end Multiset
