/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Basic
public import Physlib.Relativity.LorentzGroup.Orthochronous.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Positivity of the Lorentz factor and the Doppler factors of a boost

Physlib's `LorentzGroup.γ β = 1 / √(1 - β²)` is the Lorentz factor of a boost with speed `β`.
This module records that it is strictly positive for every subluminal speed `|β| < 1`
(`γ_pos`). The time-time entry of a boost is `γ β`, so positivity of `γ` makes a boost
orthochronous (`isOrthochronous_boost`), keeping the energy of an on-shell momentum
non-negative.

The boost with speed `β` along an axis rescales the two light-cone components along that axis
by the Doppler factors `γ β (1 ∓ β)`. In terms of the rapidity `artanh β` of the boost these are
`e^{∓ artanh β}` (`γ_mul_one_sub_eq_exp_neg_artanh`, `γ_mul_one_add_eq_exp_artanh`), which is the
form in which a longitudinal boost acts on light-cone components. The proofs use TauCeti's
`Real.one_sub_tanh` and `Real.one_add_tanh`, `1 ∓ tanh ψ = e^{∓ψ} / cosh ψ`.
-/

public section

namespace EpsilonEridani

open LorentzGroup

/-- The square of the Lorentz factor cancels `1 - β²` at subluminal speed. -/
theorem γ_sq_mul_one_sub_sq {β : ℝ} (hβ : |β| < 1) :
    γ β ^ 2 * (1 - β ^ 2) = 1 := by
  rw [γ_sq β hβ, one_div_mul_cancel (γ_det_not_zero β hβ)]

end EpsilonEridani

namespace LorentzGroup

/-- The Lorentz factor of a subluminal speed is strictly positive. -/
theorem γ_pos {β : ℝ} (hβ : |β| < 1) : 0 < γ β := by
  have : 0 < 1 - β ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one β).2 hβ)
  unfold γ
  positivity

/-- A boost along a coordinate axis is orthochronous. -/
theorem isOrthochronous_boost {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    IsOrthochronous (boost i β hβ) := by
  rw [IsOrthochronous, boost_inl_0_inl_0]
  exact (γ_pos hβ).le

/-- The Doppler factor `γ β (1 - β) = e^{-artanh β}` of a boost with speed `|β| < 1`. -/
theorem γ_mul_one_sub_eq_exp_neg_artanh {β : ℝ} (hβ : |β| < 1) :
    γ β * (1 - β) = Real.exp (-Real.artanh β) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Real.tanh ψ = β := ⟨_, Real.tanh_artanh (abs_lt.1 hβ)⟩
  rw [γ_tanh, Real.artanh_tanh, Real.one_sub_tanh, mul_div_cancel₀ _ (Real.cosh_pos ψ).ne']

/-- The Doppler factor `γ β (1 + β) = e^{artanh β}` of a boost with speed `|β| < 1`. -/
theorem γ_mul_one_add_eq_exp_artanh {β : ℝ} (hβ : |β| < 1) :
    γ β * (1 + β) = Real.exp (Real.artanh β) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Real.tanh ψ = β := ⟨_, Real.tanh_artanh (abs_lt.1 hβ)⟩
  rw [γ_tanh, Real.artanh_tanh, Real.one_add_tanh, mul_div_cancel₀ _ (Real.cosh_pos ψ).ne']

end LorentzGroup
