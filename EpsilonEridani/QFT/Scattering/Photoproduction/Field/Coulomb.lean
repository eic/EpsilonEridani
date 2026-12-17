/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Electromagnetism.PointParticle.Coulomb.Boosted

/-!
# Transverse Coulomb pulse for photoproduction

The transverse electric field of a uniformly moving charge is radial in the plane orthogonal
to the velocity. Its time profile at fixed transverse position determines the equivalent-photon
spectrum. The magnetic field is perpendicular to it, and the inverse squared Lorentz factor
controls the difference in their magnitudes.

## References

* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §§11.10 and 15.1.
-/

public section

noncomputable section

open LorentzGroup
open scoped InnerProductSpace

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.Electromagnetism

/-- The transverse projection of the electric field, embedded in lab space with its beam-axis
component set to zero. -/
def boostedCoulombTransverseElectricField (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    EuclideanSpace ℝ (Fin 3) :=
  FieldStrength.transverseElectricField (boostedCoulombFieldStrength q hβ x)

/-- In beam coordinates, the transverse field keeps exactly the last two electric components. -/
@[simp]
theorem boostedCoulombTransverseElectricField_def (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (x : SpaceTime) :
    boostedCoulombTransverseElectricField q hβ x =
      WithLp.toLp 2 ![0, boostedCoulombElectricField q hβ x 1,
        boostedCoulombElectricField q hβ x 2] := by
  rw [boostedCoulombTransverseElectricField, FieldStrength.transverseElectricField_eq,
    boostedCoulombElectricField_def]

/-- The transverse electric field points radially in the transverse plane and is scaled
by the inverse cube of the rest-frame distance. -/
theorem boostedCoulombTransverseElectricField_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    boostedCoulombTransverseElectricField q hβ x = (q * γ β / coulombRestRadius β x ^ 3) •
      WithLp.toLp 2 ![0, x (Sum.inr 1), x (Sum.inr 2)] := by
  rw [boostedCoulombTransverseElectricField_def, boostedCoulombElectricField_eq]
  ext i
  fin_cases i <;> simp [PiLp.smul_apply]

/-- At lab position `s` in the plane through the origin perpendicular to the beam, the
transverse electric field has time profile `q γ s / (‖s‖² + (γ(β) β t)²)^(3/2)`. -/
theorem boostedCoulombTransverseElectricField_at_plane (q : ℝ) {β : ℝ} (hβ : |β| < 1)
    (t : Time) (s : Space 3) (hs : s 0 = 0) :
    boostedCoulombTransverseElectricField q hβ ((SpaceTime.toTimeAndSpace 1).symm (t, s)) =
      (q * γ β / (Real.sqrt (‖s‖ ^ 2 + (γ β * β * (t : ℝ)) ^ 2)) ^ 3) •
        WithLp.toLp 2 ![0, s 1, s 2] := by
  rw [boostedCoulombTransverseElectricField_eq, coulombRestRadius_def, Space.norm_sq_eq]
  simp [Fin.sum_univ_three, hs, add_comm, add_assoc, mul_assoc]

/-- The transverse electric field and the magnetic field are exactly orthogonal. -/
theorem inner_boostedCoulombTransverseElectricField_boostedCoulombMagneticField (q : ℝ) {β : ℝ}
    (hβ : |β| < 1) (x : SpaceTime) :
    ⟪boostedCoulombTransverseElectricField q hβ x, boostedCoulombMagneticField q hβ x⟫_ℝ = 0 := by
  rw [boostedCoulombTransverseElectricField, boostedCoulombMagneticField_def,
    boostedCoulombFieldStrength_def]
  exact FieldStrength.inner_transverseElectricField_magneticField_inv_x_boost hβ _
    (coulombFieldStrength_eval_inr_inr q _) (coulombFieldStrength_eval_inr_inl q _)

/-- The magnetic field magnitude is `|β|` times that of the transverse electric field. -/
theorem norm_boostedCoulombMagneticField_eq (q : ℝ) {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    ‖boostedCoulombMagneticField q hβ x‖ =
      |β| * ‖boostedCoulombTransverseElectricField q hβ x‖ := by
  rw [boostedCoulombTransverseElectricField, boostedCoulombMagneticField_def,
    boostedCoulombFieldStrength_def]
  exact FieldStrength.norm_magneticField_inv_x_boost_eq hβ _
    (coulombFieldStrength_eval_inr_inr q _) (coulombFieldStrength_eval_inr_inl q _)

/-- The magnitude mismatch is the transverse electric magnitude divided by
`γ² (1 + |β|)`. -/
theorem norm_boostedCoulombTransverseElectricField_sub_norm_boostedCoulombMagneticField (q : ℝ)
    {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    ‖boostedCoulombTransverseElectricField q hβ x‖ - ‖boostedCoulombMagneticField q hβ x‖ =
      ‖boostedCoulombTransverseElectricField q hβ x‖ / γ β ^ 2 / (1 + |β|) := by
  rw [boostedCoulombTransverseElectricField, boostedCoulombMagneticField_def,
    boostedCoulombFieldStrength_def]
  exact FieldStrength.norm_transverseElectricField_sub_norm_magneticField_inv_x_boost hβ _
    (coulombFieldStrength_eval_inr_inr q _) (coulombFieldStrength_eval_inr_inl q _)

/-- Relative to the transverse electric field magnitude, the difference between the electric and
magnetic magnitudes is at most `1 / γ²`. This form also holds at points where both fields vanish. -/
theorem norm_boostedCoulombTransverseElectricField_sub_norm_boostedCoulombMagneticField_le (q : ℝ)
    {β : ℝ} (hβ : |β| < 1) (x : SpaceTime) :
    ‖boostedCoulombTransverseElectricField q hβ x‖ - ‖boostedCoulombMagneticField q hβ x‖ ≤
      ‖boostedCoulombTransverseElectricField q hβ x‖ / γ β ^ 2 := by
  rw [boostedCoulombTransverseElectricField, boostedCoulombMagneticField_def,
    boostedCoulombFieldStrength_def]
  exact FieldStrength.norm_transverseElectricField_sub_norm_magneticField_inv_x_boost_le hβ _
    (coulombFieldStrength_eval_inr_inr q _) (coulombFieldStrength_eval_inr_inl q _)

end EpsilonEridani.QFT.Scattering.Photoproduction
