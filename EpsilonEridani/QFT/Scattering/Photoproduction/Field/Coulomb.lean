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

end EpsilonEridani.QFT.Scattering.Photoproduction
