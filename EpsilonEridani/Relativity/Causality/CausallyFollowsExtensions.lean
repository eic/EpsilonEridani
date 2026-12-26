/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Causality.CausallyFollows

/-!
# Extensions of the causal future of the origin

A vector in the causal future of the origin with positive Minkowski square has positive time
component (`timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos`):
`causallyFollows_zero_iff` gives `0 ≤ y⁰`, and a time-like vector has `y⁰ ≠ 0`
(`time_component_ne_zero_of_timelike`). It is what keeps the energy of an on-shell momentum of
positive mass positive under an orthochronous Lorentz transformation.

The Minkowski product of two vectors in the causal future of the origin is non-negative
(`minkowskiProduct_nonneg_of_causallyFollows`), by the reverse Cauchy-Schwarz inequality. In
particular the light-cone component of a physical momentum along a future-directed light-like
direction is non-negative. Conversely, a vector of non-negative Minkowski square with a positive
product with such a vector is itself in the causal future of the origin
(`causallyFollows_zero_of_minkowskiProduct_pos`).
-/

public section

namespace Lorentz
namespace Vector

open scoped Lorentz.Vector

/-- A vector in the causal future of the origin with positive Minkowski square, `0 < ⟪y, y⟫ₘ`,
has positive time component. -/
lemma timeComponent_pos_of_causallyFollows_zero_of_minkowskiProduct_self_pos {d : ℕ} {y : Vector d}
    (h : causallyFollows 0 y) (hy : 0 < ⟪y, y⟫ₘ) : 0 < y.timeComponent :=
  (causallyFollows_zero_iff.mp h).2.lt_of_ne'
    (time_component_ne_zero_of_timelike ((timeLike_iff_norm_sq_pos y).mpr hy))

/-- The Minkowski product of two vectors in the causal future of the origin is non-negative. -/
lemma minkowskiProduct_nonneg_of_causallyFollows {d : ℕ} {u v : Vector d}
    (hu : causallyFollows 0 u) (hv : causallyFollows 0 v) : 0 ≤ ⟪u, v⟫ₘ :=
  (by positivity : (0 : ℝ) ≤ √⟪u, u⟫ₘ * √⟪v, v⟫ₘ).trans
    (sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows hu hv)

/-- A vector of non-negative Minkowski square that has a positive Minkowski product with a vector in
the causal future of the origin is itself in the causal future of the origin. -/
lemma causallyFollows_zero_of_minkowskiProduct_pos {d : ℕ} {u v : Vector d}
    (hv : causallyFollows 0 v) (hu : 0 ≤ ⟪u, u⟫ₘ) (huv : 0 < ⟪u, v⟫ₘ) : causallyFollows 0 u := by
  refine causallyFollows_zero_iff.2 ⟨hu, ?_⟩
  by_contra! hneg
  have h : causallyFollows 0 (-u) := causallyFollows_zero_iff.2
    ⟨by simpa using hu, by simpa [timeComponent] using hneg.le⟩
  have := minkowskiProduct_nonneg_of_causallyFollows h hv
  rw [map_neg, _root_.neg_apply] at this
  linarith

end Vector
end Lorentz
