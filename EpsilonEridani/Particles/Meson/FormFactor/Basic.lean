/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Meson.Basic
public import EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.Basic

/-!
# The charge radius of the single-pole model at the positive pion's charge

The elastic electromagnetic form factor of a spin-zero hadron and its charge normalisation are
developed in `EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.SpinZero`; the quantity
`6 dF/dt (0)` (the squared charge radius `⟨r²⟩` of a form factor normalised to unit charge) and
the single-pole form factor `F(t) = e Λ² / (Λ² - t)` in
`EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.Basic`. This file instantiates the
single-pole form factor at the charge `1` of the positive pion, so that `6 dF/dt (0)` is its
squared charge radius, `6 / Λ²` (`FormFactor.chargeRadiusSq_singlePole_piPlus`). That the pion's
form factor is the single pole is a model, as in the NA7 fit, not a result: nothing here ties the
pion's form factor, or the pole parameter `Λ²`, to the single-pole function.

## References

* S. R. Amendolia et al. (NA7), *A measurement of the space-like pion electromagnetic form
  factor*, Nucl. Phys. B 277 (1986) 168: the charge radius as `6 dF/dt (0)` and the single-pole
  fit.
-/

public section

namespace EpsilonEridani.Particles.Meson.FormFactor

open EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor (chargeRadiusSq singlePole
  chargeRadiusSq_singlePole)

/-- The single-pole *model* form factor normalised to the positive pion's charge `1` has
`6 dF/dt (0) = 6 / Λ²`, so that, modelling the pion's form factor by the single pole, its squared
charge radius is six times the reciprocal of the pole parameter `Λ²`. -/
theorem chargeRadiusSq_singlePole_piPlus {Λsq : ℝ} (hΛ : Λsq ≠ 0) :
    chargeRadiusSq (singlePole piPlus.charge Λsq) = 6 / Λsq := by
  rw [chargeRadiusSq_singlePole _ hΛ, piPlus_charge, mul_one]

end EpsilonEridani.Particles.Meson.FormFactor
