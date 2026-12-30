/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Physlib.SpaceAndTime.Space.Slice
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The chord of a ball along a coordinate line

Extensions to `Physlib.SpaceAndTime.Space.Slice`. The line through a point `b` of `Space d`
along the `i`-th coordinate axis of `Space d.succ` meets the closed ball of radius `R` about the
origin in the chord `|z| ≤ √(R² - ‖b‖²)`, provided `‖b‖ ≤ R`.

## Main statements

* `Space.norm_slice_symm_le_iff`: `‖(slice i).symm (z, b)‖ ≤ R` if and only if
  `z ∈ [-√(R² - ‖b‖²), √(R² - ‖b‖²)]`, for `‖b‖ ≤ R`.
* `Space.indicator_closedBall_slice_symm`: along that line, the indicator of the ball is the
  indicator of the chord.
* `Space.slice_symm_notMem_closedBall`: the line misses the ball if `R < ‖b‖`.
* `Space.integrable_indicator_closedBall_slice_symm`: a constant restricted to the chord is
  integrable.
* `Space.integral_indicator_closedBall_slice_symm`: integrates a constant along the chord.
-/

public section

open MeasureTheory Real Set

namespace Space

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
lemma slice_symm_notMem_closedBall {d : ℕ} (i : Fin d.succ) {R : ℝ} {b : Space d}
    (hb : R < ‖b‖) (z : ℝ) : (slice i).symm (z, b) ∉ Metric.closedBall 0 R :=
  fun hz => (hb.trans_le (norm_left_le_norm_slice_symm i z b)).not_ge
    (mem_closedBall_zero_iff.mp hz)

/-- A constant restricted to the part of a coordinate line inside a closed ball is integrable. -/
@[fun_prop]
lemma integrable_indicator_closedBall_slice_symm {E : Type*} [NormedAddCommGroup E]
    {d : ℕ} (i : Fin d.succ) (R : ℝ) (b : Space d) (c : E) :
    Integrable (fun z : ℝ => (Metric.closedBall 0 R).indicator (fun _ => c)
      ((slice i).symm (z, b))) := by
  rcases le_or_gt ‖b‖ R with hb | hb
  · rw [indicator_closedBall_slice_symm i hb]
    exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
      measurableSet_Icc
  · simp [slice_symm_notMem_closedBall i hb]

/-- The integral of a constant on the part of a coordinate line inside a closed ball is the
constant scaled by the chord length. For a line that misses the ball, the integral is zero. -/
lemma integral_indicator_closedBall_slice_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {d : ℕ} (i : Fin d.succ) {R : ℝ}
    (hR : 0 ≤ R) (b : Space d) (c : E) :
    (∫ z : ℝ, (Metric.closedBall 0 R).indicator (fun _ => c) ((slice i).symm (z, b))) =
      (2 * √(R ^ 2 - ‖b‖ ^ 2)) • c := by
  rcases le_or_gt ‖b‖ R with hb | hb
  · have hs : -√(R ^ 2 - ‖b‖ ^ 2) ≤ √(R ^ 2 - ‖b‖ ^ 2) := by
      linarith [sqrt_nonneg (R ^ 2 - ‖b‖ ^ 2)]
    rw [indicator_closedBall_slice_symm i hb, integral_indicator_const _ measurableSet_Icc,
      volume_real_Icc_of_le hs, sub_neg_eq_add, ← two_mul]
  · have hneg : R ^ 2 - ‖b‖ ^ 2 ≤ 0 := by nlinarith
    simp [slice_symm_notMem_closedBall i hb, sqrt_eq_zero'.2 hneg]

end Space
