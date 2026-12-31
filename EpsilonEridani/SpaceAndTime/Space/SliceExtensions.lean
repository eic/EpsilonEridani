/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Physlib.SpaceAndTime.Space.Slice

/-!
# Inner products and chords of balls along a coordinate line

Extensions to `Physlib.SpaceAndTime.Space.Slice`. The inner product of `Space d.succ` is the product
of the coordinates split off by the slice plus the inner product of the rest.

The line through a point `b` of `Space d` along the `i`-th coordinate axis of `Space d.succ` meets
the closed ball of radius `R` about the origin in the chord `|z| ≤ √(R² - ‖b‖²)`, provided
`‖b‖ ≤ R`.

## Main statements

* `Space.inner_slice_symm`: `⟪(slice i).symm (r, x), (slice i).symm (s, y)⟫ = r * s + ⟪x, y⟫`.
* `Space.norm_slice_symm_le_iff`: `‖(slice i).symm (z, b)‖ ≤ R` if and only if
  `z ∈ [-√(R² - ‖b‖²), √(R² - ‖b‖²)]`, for `‖b‖ ≤ R`.
* `Space.indicator_closedBall_slice_symm`: along that line, the indicator of the ball is the
  indicator of the chord.
* `Space.slice_symm_notMem_closedBall`: the line misses the ball if `R < ‖b‖`.
-/

public section

open Real Set
open scoped InnerProductSpace

namespace Space

/-- The inner product in the coordinates split off by the `i`-th coordinate slice. -/
@[simp]
lemma inner_slice_symm {d : ℕ} (i : Fin d.succ) (r s : ℝ) (x y : Space d) :
    ⟪(slice i).symm (r, x), (slice i).symm (s, y)⟫_ℝ = r * s + ⟪x, y⟫_ℝ := by
  simp [Space.inner_eq_sum, Fin.sum_univ_succAbove _ i]

/-- The line through `b` along the `i`-th coordinate axis meets the closed ball of radius
`R ≥ ‖b‖` about the origin in the chord `z ∈ [-√(R² - ‖b‖²), √(R² - ‖b‖²)]`. -/
lemma norm_slice_symm_le_iff {d : ℕ} (i : Fin d.succ) {R : ℝ} {b : Space d} (hb : ‖b‖ ≤ R)
    (z : ℝ) :
    ‖(slice i).symm (z, b)‖ ≤ R ↔ z ∈ Icc (-√(R ^ 2 - ‖b‖ ^ 2)) √(R ^ 2 - ‖b‖ ^ 2) := by
  have hR : 0 ≤ R := (norm_nonneg b).trans hb
  have hsq : 0 ≤ R ^ 2 - ‖b‖ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg b) hb 2)
  -- `√(z² + ‖b‖²) ≤ R ↔ z² + ‖b‖² ≤ R² ↔ z² ≤ R² - ‖b‖² ↔ |z| ≤ √(R² - ‖b‖²)`.
  rw [norm_slice_symm_eq, sqrt_le_left hR, mem_Icc, ← Real.sq_le hsq]
  simp only [Real.norm_eq_abs, sq_abs]
  constructor <;> intro <;> linarith

/-- Along the line through `b` parallel to the `i`-th coordinate axis, for `‖b‖ ≤ R`, the
indicator of the closed ball of radius `R` about the origin is the indicator of the chord
`z ∈ [-√(R² - ‖b‖²), √(R² - ‖b‖²)]`. -/
lemma indicator_closedBall_slice_symm {M : Type*} [Zero M] {d : ℕ} (i : Fin d.succ) {R : ℝ}
    {b : Space d} (hb : ‖b‖ ≤ R) (f : Space d.succ → M) :
    (fun z => (Metric.closedBall 0 R).indicator f ((slice i).symm (z, b))) =
      (Icc (-√(R ^ 2 - ‖b‖ ^ 2)) √(R ^ 2 - ‖b‖ ^ 2)).indicator
        fun z => f ((slice i).symm (z, b)) := by
  have h : (fun z => (slice i).symm (z, b)) ⁻¹' Metric.closedBall 0 R =
      Icc (-√(R ^ 2 - ‖b‖ ^ 2)) √(R ^ 2 - ‖b‖ ^ 2) := by
    ext z
    exact mem_closedBall_zero_iff.trans (norm_slice_symm_le_iff i hb z)
  ext z
  rw [← h]
  exact (indicator_comp_right _).symm

/-- The coordinate line through `b` misses the closed ball of radius `R` about the origin
when `R < ‖b‖`. -/
@[simp↓]
lemma slice_symm_notMem_closedBall {d : ℕ} (i : Fin d.succ) {R : ℝ} {b : Space d}
    (hb : R < ‖b‖) (z : ℝ) : (slice i).symm (z, b) ∉ Metric.closedBall 0 R :=
  fun hz => (hb.trans_le (norm_left_le_norm_slice_symm i z b)).not_ge
    (mem_closedBall_zero_iff.mp hz)

end Space
