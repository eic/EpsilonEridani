/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.PhotonPair
public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.Basic

/-!
# Two-photon luminosity in invariant mass and rapidity

The luminosity per unit invariant mass and rapidity includes the factor `W / 2`
from the photon-pair Jacobian. The change of variables also transports integrability and
the integral of the luminosity against a subprocess cross section.
-/

public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics (ChargedSource)

/-- The two-photon luminosity per unit invariant mass and rapidity, with the Jacobian included. -/
def twoPhotonLuminosityMassRapidity (s t : ChargedSource) (α R₁ R₂ : ℝ) (P : Space 2 → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  p.1 / 2 * twoPhotonLuminosity s t α R₁ R₂ P (photonPairEnergies p).1 (photonPairEnergies p).2

/-- The mass–rapidity luminosity is the energy luminosity times the Jacobian `W / 2`. -/
theorem twoPhotonLuminosityMassRapidity_def (s t : ChargedSource) (α R₁ R₂ : ℝ)
    (P : Space 2 → ℝ) (p : ℝ × ℝ) :
    twoPhotonLuminosityMassRapidity s t α R₁ R₂ P p =
      p.1 / 2 * twoPhotonLuminosity s t α R₁ R₂ P (photonPairEnergies p).1
        (photonPairEnergies p).2 := (rfl)

variable {s t : ChargedSource} {α R₁ R₂ : ℝ} {P Q : Space 2 → ℝ}

/-- The mass–rapidity luminosity is nonnegative at nonnegative invariant mass
for an almost everywhere nonnegative separation weight. -/
theorem twoPhotonLuminosityMassRapidity_nonneg {p : ℝ × ℝ} (hW : 0 ≤ p.1)
    (hα : 0 ≤ α) (hP : ∀ᵐ b, 0 ≤ P b) :
    0 ≤ twoPhotonLuminosityMassRapidity s t α R₁ R₂ P p := by
  rw [twoPhotonLuminosityMassRapidity_def]
  refine mul_nonneg (by positivity) (twoPhotonLuminosity_nonneg hα ?_ ?_ hP) <;>
    rw [photonPairEnergies_def] <;> positivity

/-- The luminosity is jointly measurable in mass and rapidity. -/
@[fun_prop]
theorem measurable_twoPhotonLuminosityMassRapidity (hP : AEStronglyMeasurable P) :
    Measurable (twoPhotonLuminosityMassRapidity s t α R₁ R₂ P) :=
  (measurable_fst.div_const 2).mul
    ((measurable_twoPhotonLuminosity hP).comp measurable_photonPairEnergies)

/-- Exchanging the beams and their radial cuts reverses both the rapidity and the oriented
separation in the weight. -/
theorem twoPhotonLuminosityMassRapidity_swap (W y : ℝ) :
    twoPhotonLuminosityMassRapidity t s α R₂ R₁ Q (W, -y) =
      twoPhotonLuminosityMassRapidity s t α R₁ R₂ (fun b ↦ Q (-b)) (W, y) := by
  rw [twoPhotonLuminosityMassRapidity_def, twoPhotonLuminosityMassRapidity_def,
    photonPairEnergies_neg_rapidity, Prod.fst_swap, Prod.snd_swap, twoPhotonLuminosity_swap]

/-- The luminosity times a subprocess cross section is integrable in energy coordinates
if and only if its Jacobian-weighted counterpart is integrable in mass–rapidity coordinates. -/
theorem integrableOn_twoPhotonLuminosity_mul_iff (s t : ChargedSource) (α R₁ R₂ : ℝ)
    (P : Space 2 → ℝ) (σ : ℝ × ℝ → ℝ) :
    IntegrableOn (fun k : ℝ × ℝ ↦ twoPhotonLuminosity s t α R₁ R₂ P k.1 k.2 * σ k)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↔
      IntegrableOn (fun p ↦
        twoPhotonLuminosityMassRapidity s t α R₁ R₂ P p * σ (photonPairEnergies p))
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  simpa only [smul_eq_mul, twoPhotonLuminosityMassRapidity_def, mul_assoc] using
    integrableOn_photonPairEnergies_iff
      (fun k ↦ twoPhotonLuminosity s t α R₁ R₂ P k.1 k.2 * σ k)

/-- Integrating the luminosity against a subprocess cross section gives the same result
in energy coordinates and in mass–rapidity coordinates. The equality uses Mathlib's Bochner
integral convention, which gives zero for a nonintegrable integrand. -/
theorem integral_twoPhotonLuminosity_mul (s t : ChargedSource) (α R₁ R₂ : ℝ)
    (P : Space 2 → ℝ) (σ : ℝ × ℝ → ℝ) :
    ∫ k in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), twoPhotonLuminosity s t α R₁ R₂ P k.1 k.2 * σ k =
      ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        twoPhotonLuminosityMassRapidity s t α R₁ R₂ P p * σ (photonPairEnergies p) := by
  simpa only [smul_eq_mul, twoPhotonLuminosityMassRapidity_def, mul_assoc] using
    (integral_comp_photonPairEnergies
      (fun k ↦ twoPhotonLuminosity s t α R₁ R₂ P k.1 k.2 * σ k)).symm

end EpsilonEridani.QFT.Scattering.Photoproduction
