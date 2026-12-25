/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Catalogue.Measured.Basic
public import Mathlib.Analysis.Real.Pi.Irrational
public import Physlib.Units.WithDim.Energy
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Units and lifetimes of catalogue entries

A particle catalogue records every mass and width as a rational number of GeV, in natural units
with `ℏ = c = 1`. This file holds the two places where such a number meets the units of the
International System.

* **Energy.** `energyOfGeV x` is the energy of `x` GeV as a dimensionful energy of Physlib: `x`
  times `10⁹` electron volts, built on `DimEnergy.electronVolt`. It is injective, so no two
  rational numbers of GeV name the same energy.
* **Lifetime.** A state of width `Γ` GeV has mean lifetime `ℏ / Γ` seconds, where `ℏ` is the
  reduced Planck constant in GeV seconds. The International System fixes the Planck constant `h`
  and the elementary charge `e` exactly, so `h` in GeV seconds, `h / (10⁹ e)`, is the rational
  number `planckConstantGeVSecond`; but `ℏ = h / (2π)` is irrational. Hence a nonzero rational
  width never has a rational lifetime: a table of exact rational widths and a table of exact
  rational lifetimes cannot describe the same states, and a catalogue stores the width and derives
  the lifetime as a real number.

The lifetime is strictly antitone in the width, and it maps the real interval of a measured width
whose lower endpoint is positive onto the interval between the lifetimes of the two endpoints, in
the opposite order.

Physlib's `Constants.h` is defined as `2π` times a rounded value of `ℏ` in joule seconds, so it is
not the exact value the International System assigns to `h`; it is not used here.

## Main definitions

* `energyOfGeV`: a rational number of GeV as a `DimEnergy`.
* `planckConstantGeVSecond`: the Planck constant in GeV seconds, an exact rational.
* `reducedPlanckGeVSecond`: the reduced Planck constant `ℏ` in GeV seconds, a real number.
* `lifetime`: the mean lifetime `ℏ / Γ`, in seconds, of a state of width `Γ` GeV.

## Main statements

* `energyOfGeV_apply`, `energyOfGeV_injective`: in every choice of units, `energyOfGeV x` is `x`
  times `10⁹` electron volts, and distinct rationals give distinct energies.
* `irrational_reducedPlanckGeVSecond`: `ℏ` in GeV seconds is irrational.
* `strictAntiOn_lifetime`, `image_lifetime_Icc`, `Measured.image_lifetime_realInterval`: the
  lifetime is strictly antitone in a positive width and maps width intervals onto lifetime
  intervals with the endpoints exchanged.
* `irrational_lifetime_ratCast`: a nonzero rational width has an irrational lifetime.

## References

* Bureau International des Poids et Mesures, *The International System of Units (SI)*, 9th
  edition (2019): the exact values of `h` and `e`.
* Particle Data Group, *Review of Particle Physics* (2026), "Physical constants".
-/

public section

open Real Set CarriesDimension LTMCTUnitChoices

namespace EpsilonEridani.Particles.Catalogue

/-! ### Energies in GeV -/

/-- The energy of `x` GeV as a dimensionful energy: `x · 10⁹` electron volts, read off in the
International System and carried to every other choice of units by Physlib's scaling. -/
noncomputable def energyOfGeV (x : ℚ) : DimEnergy :=
  toDimensionful SI (((x : ℝ) * 10 ^ 9) • DimEnergy.electronVolt SI)

/-- In every choice of units, `energyOfGeV x` is `x · 10⁹` times the electron volt. -/
theorem energyOfGeV_apply (x : ℚ) (u : LTMCTUnitChoices) :
    energyOfGeV x u = ((x : ℝ) * 10 ^ 9) • DimEnergy.electronVolt u := by
  ext
  simp [energyOfGeV, DimEnergy.electronVolt, NNReal.smul_def]
  ring

/-- The value of `energyOfGeV x` in joules: `x · 10⁹ · 1.602176634 × 10⁻¹⁹`. -/
@[simp]
theorem val_energyOfGeV_SI (x : ℚ) :
    (energyOfGeV x SI).val = (x : ℝ) * 10 ^ 9 * 1.602176634e-19 := by
  simp [energyOfGeV, DimEnergy.electronVolt]

/-- Distinct rational numbers of GeV are distinct energies. -/
theorem energyOfGeV_injective : Function.Injective energyOfGeV := fun x y h => by
  have h' := congrArg (fun E : DimEnergy => (E SI).val) h
  simp only [val_energyOfGeV_SI] at h'
  exact_mod_cast mul_right_cancel₀ (by norm_num) (mul_right_cancel₀ (by norm_num) h')

/-- Two rational numbers of GeV give the same energy exactly when they are equal. -/
@[simp]
theorem energyOfGeV_inj {x y : ℚ} : energyOfGeV x = energyOfGeV y ↔ x = y :=
  energyOfGeV_injective.eq_iff

/-! ### The Planck constant in GeV seconds -/

/-- The Planck constant in GeV seconds, `h / (10⁹ e)`, from the exact values
`h = 6.62607015 × 10⁻³⁴ J s` and `e = 1.602176634 × 10⁻¹⁹ C` of the International System. It is
an exact rational number, approximately `4.135667697 × 10⁻²⁴`. -/
def planckConstantGeVSecond : ℚ := 662607015 / 10 ^ 42 / (10 ^ 9 * (1602176634 / 10 ^ 28))

theorem planckConstantGeVSecond_def :
    planckConstantGeVSecond = 662607015 / 10 ^ 42 / (10 ^ 9 * (1602176634 / 10 ^ 28)) := (rfl)

/-- Converted back to joule seconds through `energyOfGeV`, `planckConstantGeVSecond` is the exact
value `6.62607015 × 10⁻³⁴ J s` of the Planck constant. -/
theorem planckConstantGeVSecond_mul_val_energyOfGeV_one_SI :
    (planckConstantGeVSecond : ℝ) * (energyOfGeV 1 SI).val = 6.62607015e-34 := by
  simp only [val_energyOfGeV_SI, planckConstantGeVSecond]
  norm_num

theorem planckConstantGeVSecond_pos : 0 < planckConstantGeVSecond := by
  norm_num [planckConstantGeVSecond]

/-- The reduced Planck constant `ℏ = h / (2π)` in GeV seconds. -/
noncomputable def reducedPlanckGeVSecond : ℝ := planckConstantGeVSecond / (2 * π)

theorem reducedPlanckGeVSecond_def :
    reducedPlanckGeVSecond = planckConstantGeVSecond / (2 * π) := (rfl)

theorem reducedPlanckGeVSecond_pos : 0 < reducedPlanckGeVSecond := by
  rw [reducedPlanckGeVSecond_def]
  have := planckConstantGeVSecond_pos
  positivity

/-- The reduced Planck constant is `6.5821… × 10⁻²⁵` GeV seconds. -/
theorem reducedPlanckGeVSecond_mem_Ioo :
    reducedPlanckGeVSecond ∈ Ioo 6.5821e-25 6.5822e-25 := by
  have h₁ := pi_gt_d6
  have h₂ := pi_lt_d6
  rw [reducedPlanckGeVSecond_def, mem_Ioo, lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  norm_num [planckConstantGeVSecond]
  constructor <;> nlinarith

/-- The reduced Planck constant in GeV seconds is irrational, because `π` is. -/
theorem irrational_reducedPlanckGeVSecond : Irrational reducedPlanckGeVSecond := by
  have h : reducedPlanckGeVSecond = ((planckConstantGeVSecond / 2 : ℚ) : ℝ) / π := by
    rw [reducedPlanckGeVSecond_def]
    push_cast
    ring
  rw [h]
  exact irrational_pi.ratCast_div (by norm_num [planckConstantGeVSecond])

/-! ### Lifetimes -/

/-- The mean lifetime, in seconds, of a state of width `Γ` GeV: `ℏ / Γ`. Only a positive width
has a lifetime; at `Γ = 0` the expression takes the value `0` by the convention `ℏ / 0 = 0`. -/
noncomputable def lifetime (Γ : ℝ) : ℝ := reducedPlanckGeVSecond / Γ

theorem lifetime_def (Γ : ℝ) : lifetime Γ = reducedPlanckGeVSecond / Γ := (rfl)

theorem lifetime_pos {Γ : ℝ} (hΓ : 0 < Γ) : 0 < lifetime Γ :=
  div_pos reducedPlanckGeVSecond_pos hΓ

/-- The product of a nonzero width and its lifetime is `ℏ`. -/
theorem mul_lifetime {Γ : ℝ} (hΓ : Γ ≠ 0) : Γ * lifetime Γ = reducedPlanckGeVSecond :=
  mul_div_cancel₀ _ hΓ

/-- Of two positive widths, the narrower state lives longer. -/
theorem lifetime_lt_lifetime_iff {Γ₁ Γ₂ : ℝ} (h₁ : 0 < Γ₁) (h₂ : 0 < Γ₂) :
    lifetime Γ₁ < lifetime Γ₂ ↔ Γ₂ < Γ₁ :=
  div_lt_div_iff_of_pos_left reducedPlanckGeVSecond_pos h₁ h₂

/-- The lifetime is strictly antitone in a positive width. -/
theorem strictAntiOn_lifetime : StrictAntiOn lifetime (Ioi 0) := fun _ h₁ _ h₂ h =>
  (lifetime_lt_lifetime_iff h₂ h₁).2 h

/-- The lifetimes of the widths in `[a, b]`, for `0 < a ≤ b`, fill the interval between the
lifetimes of the endpoints, taken in the opposite order. -/
theorem image_lifetime_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    lifetime '' Icc a b = Icc (lifetime b) (lifetime a) :=
  ContinuousOn.image_Icc_of_antitoneOn hab
    (continuousOn_const.div continuousOn_id fun _ ht => (ha.trans_le ht.1).ne')
    (strictAntiOn_lifetime.antitoneOn.mono fun _ ht => ha.trans_le ht.1)

/-- A nonzero rational width has an irrational lifetime: no exact rational table of widths is also
an exact rational table of lifetimes. -/
theorem irrational_lifetime_ratCast {Γ : ℚ} (hΓ : Γ ≠ 0) : Irrational (lifetime Γ) :=
  irrational_reducedPlanckGeVSecond.div_ratCast hΓ

namespace Measured

variable (x : Measured) (k : ℚ≥0)

/-- If the interval of a measured width at multiplier `k` lies in the positive reals, the
lifetimes it allows are exactly the interval from the lifetime of its upper endpoint to the
lifetime of its lower endpoint. -/
theorem image_lifetime_realInterval (h : 0 < x.lower k) :
    lifetime '' x.realInterval k = Icc (lifetime (x.upper k)) (lifetime (x.lower k)) := by
  rw [realInterval_def]
  exact image_lifetime_Icc (by exact_mod_cast h) (by exact_mod_cast x.lower_le_upper k)

end Measured

end EpsilonEridani.Particles.Catalogue
