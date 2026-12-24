/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Inversion away from zero in a normed division ring

On the set of elements of norm at least `a > 0` of a normed division ring, inversion is Lipschitz
with constant `1 / a²`. This is Mathlib's `dist_inv_inv₀`,
`dist z⁻¹ w⁻¹ = dist z w / (‖z‖ * ‖w‖)`, with the denominator bounded below. It controls the
differences of rational functions such as `1 / N` and `1 / (N + 1)` of a complex spin or Mellin
variable on a region kept away from their poles, for instance a closed right half-plane
`a ≤ Re N`, where `a ≤ ‖N‖` by `Complex.re_le_norm`.

## Main statements

* `EpsilonEridani.norm_inv_sub_inv_le_of_le_norm`: `‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ / a²` when
  `a ≤ ‖z‖` and `a ≤ ‖w‖`.
-/

public section

namespace EpsilonEridani

variable {α : Type*} [NormedDivisionRing α]

/-- Inversion is Lipschitz with constant `1 / a²` on the elements of norm at least `a > 0`. -/
theorem norm_inv_sub_inv_le_of_le_norm {a : ℝ} (ha : 0 < a) {z w : α} (hz : a ≤ ‖z‖)
    (hw : a ≤ ‖w‖) : ‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ / a ^ 2 := by
  rw [← dist_eq_norm, ← dist_eq_norm,
    dist_inv_inv₀ (norm_pos_iff.1 (ha.trans_le hz)) (norm_pos_iff.1 (ha.trans_le hw)), sq]
  gcongr

end EpsilonEridani
