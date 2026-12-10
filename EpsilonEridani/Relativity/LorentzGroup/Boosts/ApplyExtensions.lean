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

Conversely, a vector inside the light cone along the axis, `|pⁱ| < |p⁰|`, stays inside it under a
boost along that axis, since `(p⁰)² - (pⁱ)²` is invariant under the boost; in particular its
boosted time component does not vanish. This is what keeps the rapidity `artanh (pⁱ / p⁰)` along
the axis well defined after such a boost.

## Main statements

* `Lorentz.Vector.boost_inr_self_pos_iff`: `0 < (Λ p)ⁱ ↔ β p⁰ < pⁱ` for the boost `Λ` with speed
  `β` along the axis `i`.
* `Lorentz.Vector.boost_inr_self_pos_iff_of_abs_le_abs`: if `|p⁰| ≤ |pⁱ|`, the boost along the axis
  `i` does not change the sign of `pⁱ`.
* `Lorentz.Vector.abs_boost_inr_self_lt_abs_boost_time`: a boost along the axis `i` keeps a vector
  inside the light cone along that axis, `|pⁱ| < |p⁰|`.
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

/-- **A boost along an axis preserves the light cone along that axis.** If `|pⁱ| < |p⁰|`, then
the boost with speed `β`, `|β| < 1`, along the axis `i` sends `p` to a vector with
`|(Λ p)ⁱ| < |(Λ p)⁰|`: the difference `(p⁰)² - (pⁱ)²` is invariant under the boost. -/
lemma abs_boost_inr_self_lt_abs_boost_time (i : Fin d) {β : ℝ} (hβ : |β| < 1) {p : Vector d}
    (hp : |p (Sum.inr i)| < |p (Sum.inl 0)|) :
    |(boost i β hβ • p) (Sum.inr i)| < |(boost i β hβ • p) (Sum.inl 0)| := by
  rw [boost_inr_self_eq, boost_time_eq, abs_mul, abs_mul]
  refine mul_lt_mul_of_pos_left ?_ (abs_pos.2 (γ_pos hβ).ne')
  rw [← sq_lt_sq] at hp ⊢
  have hβ2 : β ^ 2 < 1 := sq_lt_one_iff_abs_lt_one β |>.2 hβ
  nlinarith [mul_pos (sub_pos.2 hβ2) (sub_pos.2 hp)]

/-- A boost along the axis `i` does not make the time component of a vector inside the light cone
along that axis, `|pⁱ| < |p⁰|`, vanish. -/
lemma boost_time_ne_zero_of_abs_lt_abs (i : Fin d) {β : ℝ} (hβ : |β| < 1) {p : Vector d}
    (hp : |p (Sum.inr i)| < |p (Sum.inl 0)|) : (boost i β hβ • p) (Sum.inl 0) ≠ 0 :=
  abs_pos.1 ((abs_nonneg _).trans_lt (abs_boost_inr_self_lt_abs_boost_time i hβ hp))

end Lorentz.Vector
