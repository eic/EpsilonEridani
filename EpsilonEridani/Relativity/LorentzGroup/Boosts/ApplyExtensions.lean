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
* `LorentzGroup.exists_boost_mul_toVector_spatialPart_apply_eq_zero`: a coordinate boost
  can cancel one spatial component of the first column of an orthochronous transformation,
  preserving the other spatial components.
* `EpsilonEridani.inv_boost_timeAxis_apply`: the inverse boost sends the rest time
  basis vector to the four-velocity with signed speed `β` along the boost axis.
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
  linear_combination
    (p (Sum.inl 0) ^ 2 - p (Sum.inr i) ^ 2) * EpsilonEridani.γ_sq_mul_one_sub_sq hβ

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

namespace LorentzGroup

open Lorentz.Vector

/-- Given an orthochronous Lorentz transformation, a coordinate boost can cancel the `i`-th
spatial component of its first column, leaving all other spatial components unchanged. -/
theorem exists_boost_mul_toVector_spatialPart_apply_eq_zero {d : ℕ} {Λ : LorentzGroup d}
    (hΛ : IsOrthochronous Λ) (i : Fin d) :
    ∃ (β : ℝ) (hβ : |β| < 1), (toVector (boost i β hβ * Λ)).spatialPart i = 0 ∧
      ∀ j ≠ i, (toVector (boost i β hβ * Λ)).spatialPart j = (toVector Λ).spatialPart j := by
  have hs := toVector_minkowskiProduct_self Λ
  rw [minkowskiProduct_self_eq_sq_sub] at hs
  have hE : 0 < (toVector Λ).timeComponent := by
    rw [toVector_timeComponent]
    exact zero_lt_one.trans_le ((isOrthochronous_iff_ge_one Λ).mp hΛ)
  have hnorm : ‖(toVector Λ).spatialPart‖ < (toVector Λ).timeComponent := by
    nlinarith [norm_nonneg (toVector Λ).spatialPart]
  let β := (toVector Λ).spatialPart i / (toVector Λ).timeComponent
  have hβ : |β| < 1 := by
    dsimp only [β]
    rw [abs_div, abs_of_pos hE, div_lt_one hE]
    have hpi : |(toVector Λ).spatialPart i| ≤ ‖(toVector Λ).spatialPart‖ := by
      simpa using PiLp.norm_apply_le (toVector Λ).spatialPart i
    exact hpi.trans_lt hnorm
  refine ⟨β, hβ, ?_, ?_⟩
  · rw [toVector_mul, spatialPart_apply_eq_toCoord, boost_inr_self_eq]
    dsimp only [β]
    rw [div_mul_cancel₀ _ hE.ne', sub_self, mul_zero]
  · intro j hji
    rw [toVector_mul, spatialPart_apply_eq_toCoord, boost_inr_other_eq _ _ hji,
      spatialPart_apply_eq_toCoord]

end LorentzGroup

namespace EpsilonEridani

open _root_.Lorentz.Vector _root_.LorentzGroup

/-- The inverse boost of the rest time basis vector has time component `γ β` and spatial
component `γ β * β` along axis `i`, with all other components zero. -/
theorem inv_boost_timeAxis_apply {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1)
    (μ : Fin 1 ⊕ Fin d) :
    ((boost i β hβ)⁻¹ • basis (Sum.inl 0)) μ =
      μ.elim (fun _ ↦ γ β) (fun j ↦ if j = i then γ β * β else 0) := by
  rw [boost_inverse]
  cases μ with
  | inl j =>
    rw [Fin.eq_zero j, boost_time_eq]
    simp [γ_neg]
  | inr j =>
    by_cases hj : j = i
    · subst j
      rw [boost_inr_self_eq]
      simp [γ_neg]
    · rw [boost_inr_other_eq i j hj]
      simp [hj]

end EpsilonEridani
