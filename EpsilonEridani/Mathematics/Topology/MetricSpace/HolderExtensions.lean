/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder

/-!
# The difference quotient of a Hölder function

A function `(C, r)`-Hölder on a set `s` has difference quotients bounded by
`C * dist x y ^ (r - 1)` on `s`. For `r < 1` the bound blows up on the diagonal, but on the real
line `|x - y| ^ (r - 1)` is still locally integrable when `0 < r`, so the difference `f x - f y` is
integrable against a kernel `1 / |x - y|`.

## Main statements

* `HolderOnWith.dist_div_dist_le`: `dist (f x) (f y) / dist x y ≤ C * dist x y ^ (r - 1)` for
  `x, y ∈ s`.
-/

public section

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {C r : NNReal} {f : X → Y}
  {s : Set X} {x y : X}

namespace HolderOnWith

/-- The difference quotient of a `(C, r)`-Hölder function on `s` is bounded by
`C * dist x y ^ (r - 1)` on `s`. No hypothesis `dist x y ≠ 0` is needed: there the quotient is
`0`. -/
theorem dist_div_dist_le (hf : HolderOnWith C r f s) (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) / dist x y ≤ C * dist x y ^ ((r : ℝ) - 1) := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h | h
  · rw [← h, div_zero]
    positivity
  · rw [Real.rpow_sub_one h.ne', mul_div_assoc', div_le_div_iff_of_pos_right h]
    exact hf.dist_le hx hy

end HolderOnWith
