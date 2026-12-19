/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Electromagnetism.PointParticle.Coulomb.Boosted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transverse Coulomb pulse for photoproduction

The transverse electric field of a uniformly moving charge is radial in the plane orthogonal
to the velocity. Its time profile at fixed transverse position determines the equivalent-photon
spectrum. The theorem below gives the pulse at a lab position in the plane through the origin
perpendicular to the particle velocity.

## References

* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §§11.10 and 15.1.
-/

public section

noncomputable section

open LorentzGroup

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.Electromagnetism

/-- At lab position `s` in the plane through the origin perpendicular to the beam, the
transverse electric field has time profile `q γ s / (‖s‖² + (γ(β) β t)²)^(3/2)`. -/
theorem boostedCoulombTransverseElectricField_at_plane (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (t : Time) (s : Space 3) (hs : s 0 = 0) :
    boostedCoulombTransverseElectricField q hβ ((SpaceTime.toTimeAndSpace 1).symm (t, s)) =
      (q * γ β / (Real.sqrt (‖s‖ ^ 2 + (γ β * β * (t : ℝ)) ^ 2)) ^ 3) •
        WithLp.toLp 2 ![0, s 1, s 2] := by
  rw [boostedCoulombTransverseElectricField_eq, coulombRestRadius_def, Space.norm_sq_eq]
  simp [Fin.sum_univ_three, hs, add_comm, add_assoc, mul_assoc]

/-- Each component of the transverse pulse is a rescaled negative power of a quadratic
in time, at nonzero transverse distance. -/
theorem boostedCoulombTransverseElectricField_component_at_plane (q : ℝ) {β : ℝ}
    (hβ : |β| < 1) (s : Space 3) (hs : s 0 = 0) (hb : 0 < ‖s‖)
    (t : ℝ) (i : Fin 3) :
    boostedCoulombTransverseElectricField q hβ
      ((SpaceTime.toTimeAndSpace 1).symm (⟨t⟩, s)) i =
      q * γ β * s i * (‖s‖ ^ 2 + (γ β * |β| * t) ^ 2) ^ (-(3 / 2) : ℝ) := by
  have hvec : WithLp.toLp 2 ![0, s 1, s 2] = WithLp.toLp 2 s.val := by
    ext j
    fin_cases j <;> simp [hs]
  rw [boostedCoulombTransverseElectricField_at_plane q hβ ⟨t⟩ s hs, hvec]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hr : 0 < ‖s‖ ^ 2 + (γ β * |β| * t) ^ 2 := by positivity
  have hp : (‖s‖ ^ 2 + (γ β * |β| * t) ^ 2) ^ (-(3 / 2) : ℝ) =
      (Real.sqrt (‖s‖ ^ 2 + (γ β * |β| * t) ^ 2) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow]
    norm_num [← Real.rpow_mul_natCast hr.le]
  have hsq : (γ β * β * t) ^ 2 = (γ β * |β| * t) ^ 2 := by simp [mul_pow, sq_abs]
  rw [hsq, hp]
  ring

end EpsilonEridani.QFT.Scattering.Photoproduction
