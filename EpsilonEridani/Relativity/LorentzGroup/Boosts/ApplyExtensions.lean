/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Apply
public import EpsilonEridani.Relativity.LorentzGroup.Boosts.BasicExtensions

/-!
# The sign of a boosted component and the light cone along the boost axis

Physlib computes the components of a boosted four-vector: the boost with speed `β` along the
spatial axis `i` sends `pⁱ` to `γ β (pⁱ - β p⁰)` (`Lorentz.Vector.boost_inr_self_eq`). Since the
Lorentz factor is positive, the boosted component is positive exactly when `β p⁰ < pⁱ`. This is
what decides whether a boost along an axis can reverse the direction of a vector along that axis:
it cannot when `|p⁰| ≤ |pⁱ|`, for instance for a spacelike or lightlike vector along the axis.

Conversely, the boost leaves `(p⁰)² - (pⁱ)²` invariant, so a vector lies inside the light cone
along the axis, `|pⁱ| < |p⁰|`, exactly when its boost does; in particular the boosted time
component of such a vector does not vanish. This is what keeps the rapidity `artanh (pⁱ / p⁰)` along
the axis well defined after such a boost.

## Main statements

* `Lorentz.Vector.boost_inr_self_pos_iff`: `0 < (Λ p)ⁱ ↔ β p⁰ < pⁱ` for the boost `Λ` with speed
  `β` along the axis `i`.
* `Lorentz.Vector.boost_inr_self_pos_iff_of_abs_le_abs`: if `|p⁰| ≤ |pⁱ|`, the boost along the axis
  `i` does not change the sign of `pⁱ`.
* `Lorentz.Vector.boost_time_sq_sub_boost_inr_self_sq`: a boost along the axis `i` preserves
  `(p⁰)² - (pⁱ)²`.
* `Lorentz.Vector.abs_boost_inr_self_lt_abs_boost_time_iff`: a boost along the axis `i` preserves
  the light cone along that axis, `|pⁱ| < |p⁰|`.
* `Lorentz.Vector.boost_time_ne_zero_of_abs_lt_abs`: in particular the boosted time component of
  such a vector does not vanish.
-/

public section

namespace Lorentz.Vector

open LorentzGroup

variable {d : ℕ}

/-- The component of a boosted four-vector along the boost axis is positive exactly when
`β p⁰ < pⁱ`. -/
lemma boost_inr_self_pos_iff (i : Fin d) {β : ℝ} (hβ : |β| < 1) (p : Vector d) :
    0 < (boost i β hβ • p) (Sum.inr i) ↔ β * p (Sum.inl 0) < p (Sum.inr i) := by
  rw [boost_inr_self_eq, mul_pos_iff_of_pos_left (γ_pos hβ), sub_pos]

/-- A boost along the axis `i` does not reverse the direction of a four-vector with
`|p⁰| ≤ |pⁱ|`, such as a spacelike or lightlike vector along that axis. -/
lemma boost_inr_self_pos_iff_of_abs_le_abs (i : Fin d) {β : ℝ} (hβ : |β| < 1) {p : Vector d}
    (hp : |p (Sum.inl 0)| ≤ |p (Sum.inr i)|) :
    0 < (boost i β hβ • p) (Sum.inr i) ↔ 0 < p (Sum.inr i) := by
  rw [boost_inr_self_pos_iff]
  -- `|β p⁰| ≤ |β| |pⁱ|`, so `β p⁰ < pⁱ` exactly when `0 < pⁱ`.
  have h : |β * p (Sum.inl 0)| ≤ |β| * |p (Sum.inr i)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg β)
  constructor
  · intro hlt
    refine lt_of_not_ge fun hle => ?_
    rw [abs_of_nonpos hle] at h
    nlinarith [neg_abs_le (β * p (Sum.inl 0)), abs_nonneg β]
  · intro hpos
    rw [abs_of_pos hpos] at h
    exact (le_abs_self _).trans_lt (h.trans_lt (mul_lt_of_lt_one_left hpos hβ))

/-- **A boost along an axis preserves `(p⁰)² - (pⁱ)²`.** The boost with speed `β`, `|β| < 1`,
along the axis `i` mixes only the time component and the component along that axis, and leaves
the two-dimensional Minkowski square `(p⁰)² - (pⁱ)²` of this pair unchanged, since
`γ² (1 - β²) = 1` (`LorentzGroup.γ_sq`). -/
lemma boost_time_sq_sub_boost_inr_self_sq (i : Fin d) {β : ℝ} (hβ : |β| < 1) (p : Vector d) :
    (boost i β hβ • p) (Sum.inl 0) ^ 2 - (boost i β hβ • p) (Sum.inr i) ^ 2 =
      p (Sum.inl 0) ^ 2 - p (Sum.inr i) ^ 2 := by
  rw [boost_time_eq, boost_inr_self_eq]
  have hγ : γ β ^ 2 * (1 - β ^ 2) = 1 := by
    rw [γ_sq β hβ, one_div, inv_mul_cancel₀ (γ_det_not_zero β hβ)]
  linear_combination (p (Sum.inl 0) ^ 2 - p (Sum.inr i) ^ 2) * hγ

/-- **A boost along an axis preserves the light cone along that axis.** The boost with speed `β`,
`|β| < 1`, along the axis `i` sends `p` inside the light cone along that axis,
`|(Λ p)ⁱ| < |(Λ p)⁰|`, exactly when `|pⁱ| < |p⁰|`: both say that `(p⁰)² - (pⁱ)²`, which the boost
preserves (`Lorentz.Vector.boost_time_sq_sub_boost_inr_self_sq`), is positive. -/
lemma abs_boost_inr_self_lt_abs_boost_time_iff (i : Fin d) {β : ℝ} (hβ : |β| < 1)
    (p : Vector d) :
    |(boost i β hβ • p) (Sum.inr i)| < |(boost i β hβ • p) (Sum.inl 0)| ↔
      |p (Sum.inr i)| < |p (Sum.inl 0)| := by
  rw [← sq_lt_sq, ← sq_lt_sq, ← sub_pos, boost_time_sq_sub_boost_inr_self_sq, sub_pos]

/-- A boost along the axis `i` does not make the time component of a vector inside the light cone
along that axis, `|pⁱ| < |p⁰|`, vanish. -/
lemma boost_time_ne_zero_of_abs_lt_abs (i : Fin d) {β : ℝ} (hβ : |β| < 1) {p : Vector d}
    (hp : |p (Sum.inr i)| < |p (Sum.inl 0)|) : (boost i β hβ • p) (Sum.inl 0) ≠ 0 :=
  abs_pos.1 ((abs_nonneg _).trans_lt ((abs_boost_inr_self_lt_abs_boost_time_iff i hβ p).2 hp))

end Lorentz.Vector
