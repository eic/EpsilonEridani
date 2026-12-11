/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Physlib.SpaceAndTime.Space.Slice

/-!
# The chord of a ball along a coordinate line

Extensions to `Physlib.SpaceAndTime.Space.Slice`. The line through a point `b` of `Space d`
along the `i`-th coordinate axis of `Space d.succ` meets the closed ball of radius `R` about the
origin in the chord `|z| ≤ √(R² - ‖b‖²)`, provided `‖b‖ ≤ R`.

## Main statements

* `Space.norm_slice_symm_le_iff`: `‖(slice i).symm (z, b)‖ ≤ R` if and only if
  `z ∈ [-√(R² - ‖b‖²), √(R² - ‖b‖²)]`, for `‖b‖ ≤ R`.
-/

public section

open Real Set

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

end Space
