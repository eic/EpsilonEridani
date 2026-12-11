/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Units near `1` in a normed ring, perturbed additively

In a normed ring with summable geometric series, Mathlib's `isUnit_one_sub_of_norm_lt_one` makes
`1 - x` a unit whenever `‖x‖ < 1`. This file records the same fact for `1 + x`, the form in which
a small perturbation of the identity usually appears.

## Main statements

* `isUnit_one_add_of_norm_lt_one`: if `‖x‖ < 1`, then `1 + x` is a unit.
-/

public section

variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R]

/-- In a normed ring with summable geometric series, `1 + x` is a unit whenever `‖x‖ < 1`. This
is `isUnit_one_sub_of_norm_lt_one` applied to `-x`. -/
theorem isUnit_one_add_of_norm_lt_one {x : R} (h : ‖x‖ < 1) : IsUnit (1 + x) := by
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (x := -x) (by rwa [norm_neg])
