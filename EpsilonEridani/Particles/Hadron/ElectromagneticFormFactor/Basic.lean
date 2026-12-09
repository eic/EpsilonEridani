/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The charge radius and the single-pole electromagnetic form factor

The elastic electromagnetic form factor of a hadron is a real function `F` of the invariant
momentum transfer `t`, physical in the spacelike region `t ≤ 0`; for a spin-zero hadron it is the
`F` of `EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.SpinZero.HasFormFactor`. This
file defines the charge radius of such a function and works out the single-pole form factor.

For a form factor normalised to unit charge, `F(0) = 1`, the squared charge radius is
`⟨r²⟩ = 6 dF/dt (0)` (`ElectromagneticFormFactor.chargeRadiusSq`), the slope at zero read within
the physical region `t ≤ 0` — the only side on which a family with a form factor determines `F` —
with the sign fixed by `t` rather than `Q² = -t`. For charge `e ≠ 0` the same quantity is
`e ⟨r²⟩`, while for a neutral state, where dividing by the charge is undefined, `6 dF/dt (0)`
itself is by convention the squared charge radius. The single-pole form factor
`F(t) = e Λ² / (Λ² - t)` (`ElectromagneticFormFactor.singlePole`) has `F(0) = e` and
`6 dF/dt (0) = 6 e / Λ²` (`ElectromagneticFormFactor.chargeRadiusSq_singlePole`), so for `e ≠ 0`,
divided by the charge, the squared charge radius is `6 / Λ²`, while for `e = 0` it is
`6 dF/dt (0) = 0`; and `t F(t) → -e Λ²` as `t → -∞`
(`ElectromagneticFormFactor.tendsto_mul_singlePole_atBot`): the single-pole form factor falls
like `1/t` at large spacelike momentum transfer.

## References

* S. R. Amendolia et al. (NA7), *A measurement of the space-like pion electromagnetic form
  factor*, Nucl. Phys. B 277 (1986) 168: the charge radius as `6 dF/dt (0)` and the single-pole
  fit.
-/

public section

namespace EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor

open Filter Topology

/-! ### The charge radius -/

/-- Six times the slope at zero of a form factor `F` of the invariant momentum transfer `t`,
read within the physical region `t ≤ 0` (`Set.Iic 0`): `6 dF/dt (0)` from the spacelike side, the
only side on which the elastic form factor is defined. A two-sided `deriv` would read values of
`F` at `t > 0`, which no family with a form factor determines, so the charge radius of a
family's form factor does not depend on how `F` is extended beyond the physical region. For a
form factor normalised to unit charge, `F 0 = 1`, this is the squared charge radius `⟨r²⟩`. For
a form factor of charge `F 0 = e ≠ 0` the normalised squared radius is `chargeRadiusSq F / e`.
For a neutral state, `F 0 = 0`, that quotient is undefined, and the convention names
`6 dF/dt (0)` itself the squared charge radius (negative for the neutral kaon); this is why the
definition does not divide by the charge. The dictionary to the `Q² = -t` variable in which the
gravitational form factors are written reads this slope as minus the `Q²`-slope at the origin
(`Particles.Hadron.GravitationalFormFactors.derivWithin_ofLiteratureT_toNNReal`). For a form
factor with no slope at zero within the physical region this is `0` by the convention of
`derivWithin`; the statements below carry the slope as a hypothesis. -/
noncomputable def chargeRadiusSq (F : ℝ → ℝ) : ℝ := 6 * derivWithin F (Set.Iic 0) 0

/-- `chargeRadiusSq F` unfolds to `6 * derivWithin F (Set.Iic 0) 0`. -/
theorem chargeRadiusSq_def (F : ℝ → ℝ) :
    chargeRadiusSq F = 6 * derivWithin F (Set.Iic 0) 0 := (rfl)

/-- `chargeRadiusSq F = 6 F'` for a form factor whose slope at zero within the physical region
`t ≤ 0` is `F'`; it is the squared charge radius when `F 0 = 1`. A two-sided slope
`HasDerivAt F F' 0` gives one, via `HasDerivAt.hasDerivWithinAt`. -/
theorem chargeRadiusSq_eq {F : ℝ → ℝ} {F' : ℝ}
    (h : HasDerivWithinAt F F' (Set.Iic 0) 0) : chargeRadiusSq F = 6 * F' := by
  rw [chargeRadiusSq_def, h.derivWithin (uniqueDiffWithinAt_Iic 0)]

/-! ### The single-pole form factor -/

/-- The single-pole form factor `F(t) = e Λ² / (Λ² - t)` of charge `e` and pole position
`t = Λ²`. -/
noncomputable def singlePole (e Λsq t : ℝ) : ℝ := e * Λsq / (Λsq - t)

/-- `singlePole e Λsq t` unfolds to `e * Λsq / (Λsq - t)`. -/
theorem singlePole_def (e Λsq t : ℝ) : singlePole e Λsq t = e * Λsq / (Λsq - t) := (rfl)

/-- The single-pole form factor is normalised to its charge. -/
@[simp]
theorem singlePole_zero (e : ℝ) {Λsq : ℝ} (hΛ : Λsq ≠ 0) : singlePole e Λsq 0 = e := by
  rw [singlePole_def, sub_zero, mul_div_cancel_right₀ _ hΛ]

/-- The derivative of the single-pole form factor away from the pole. -/
theorem hasDerivAt_singlePole (e : ℝ) {Λsq t : ℝ} (ht : t ≠ Λsq) :
    HasDerivAt (singlePole e Λsq) (e * Λsq / (Λsq - t) ^ 2) t := by
  have hne : Λsq - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [funext (singlePole_def e Λsq)]
  refine ((hasDerivAt_const t (e * Λsq)).div ((hasDerivAt_id' t).const_sub Λsq) hne).congr_deriv
    ?_
  ring

/-- **`chargeRadiusSq` of the single-pole form factor.** Six times the slope at zero of the
single-pole form factor of charge `e` is `6 e / Λ²`. For `e ≠ 0`, divided by the charge, the
squared charge radius is `6 / Λ²`; for `e = 0` it is, by the neutral-state convention of
`chargeRadiusSq`, `0`. -/
theorem chargeRadiusSq_singlePole (e : ℝ) {Λsq : ℝ} (hΛ : Λsq ≠ 0) :
    chargeRadiusSq (singlePole e Λsq) = 6 * e / Λsq := by
  rw [chargeRadiusSq_eq ((hasDerivAt_singlePole e hΛ.symm).hasDerivWithinAt), sub_zero]
  field_simp

/-- At large spacelike momentum transfer the single-pole form factor falls like `1 / t`:
`t F(t) → -e Λ²` as `t → -∞`. -/
theorem tendsto_mul_singlePole_atBot (e Λsq : ℝ) :
    Tendsto (fun t => t * singlePole e Λsq t) atBot (𝓝 (-(e * Λsq))) := by
  have hden : Tendsto (fun t : ℝ => Λsq - t) atBot atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop
  -- Partial fractions: `t F(t) = -e Λ² + e Λ² · Λ² / (Λ² - t)`, and the last term tends to `0`.
  have hlim : Tendsto (fun t : ℝ => -(e * Λsq) + e * Λsq * (Λsq / (Λsq - t))) atBot
      (𝓝 (-(e * Λsq))) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := Λsq)).div_atTop hden).const_mul (e * Λsq) |>.const_add
        (-(e * Λsq))
  refine hlim.congr' ?_
  filter_upwards [hden.eventually_gt_atTop 0] with t ht
  have hne : Λsq - t ≠ 0 := ht.ne'
  rw [singlePole_def]
  field_simp
  ring

end EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor
