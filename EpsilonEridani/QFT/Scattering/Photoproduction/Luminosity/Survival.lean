/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Luminosity.MassRapidity
public import EpsilonEridani.QFT.Scattering.Photoproduction.Survival

/-!
# Two-photon luminosity with optical-limit survival

The optical-limit hadronic survival probability gives strictly positive luminosity for charged
sources at positive coupling and energies. Exchanging the beams, radial cuts and density
profiles exchanges the energies, or equivalently reverses the rapidity at fixed invariant mass.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics (ChargedSource)

variable {s t : ChargedSource} {α R₁ R₂ k₁ k₂ : ℝ}

open Particles.Nuclei in
/-- The luminosity weighted by the optical-limit hadronic survival probability is strictly
positive for charged sources, positive coupling and positive photon energies. -/
theorem twoPhotonLuminosity_survivalFactor_pos {nucA nucB : Nucleus} {σNN : ℝ}
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB)
    (hσ : 0 ≤ σNN) (hs : 0 < s.gamma) (ht : 0 < t.gamma)
    (hZ₁ : s.charge ≠ 0) (hZ₂ : t.charge ≠ 0) (hα : 0 < α)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < twoPhotonLuminosity s t α R₁ R₂ (survivalFactor σNN ρA ρB) k₁ k₂ := by
  rw [twoPhotonLuminosity_pos_iff hs ht hZ₁ hZ₂ hα hR₁ hR₂ hk₁ hk₂
    (aestronglyMeasurable_survivalFactor ρA ρB)
    (Filter.Eventually.of_forall fun b ↦ (survivalFactor_pos ρA ρB b).le)
    (Filter.Eventually.of_forall (survivalFactor_le_one ρA ρB hσ))]
  simp only [survivalFactor_pos ρA ρB, ofPred_true, univ_inter]
  obtain ⟨b₁, hb₁⟩ := NormedSpace.exists_lt_norm ℝ (Space 2) R₁
  obtain ⟨b₂, hb₂⟩ := NormedSpace.exists_lt_norm ℝ (Space 2) R₂
  exact ((isOpen_lt continuous_const continuous_norm).prod
    (isOpen_lt continuous_const continuous_norm)).measure_pos volume ⟨(b₁, b₂), hb₁, hb₂⟩

open Particles.Nuclei in
/-- The optical-limit luminosity is invariant under swapping the beams, their radial cuts and
their photon energies together. For identical sources and densities with equal radial cuts,
this gives symmetry in the two energies. -/
theorem twoPhotonLuminosity_survivalFactor_swap {nucA nucB : Nucleus} (σNN : ℝ)
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB) :
    twoPhotonLuminosity t s α R₂ R₁ (survivalFactor σNN ρB ρA) k₂ k₁ =
      twoPhotonLuminosity s t α R₁ R₂ (survivalFactor σNN ρA ρB) k₁ k₂ := by
  rw [twoPhotonLuminosity_swap]
  simp only [survivalFactor_swap_neg]

open Particles.Nuclei in
/-- Swapping the beams, radial cuts and density profiles and negating rapidity preserves
the optical-limit luminosity. -/
theorem twoPhotonLuminosityMassRapidity_survivalFactor_swap {nucA nucB : Nucleus} (σNN : ℝ)
    (ρA : Nucleus.DensityProfile nucA) (ρB : Nucleus.DensityProfile nucB) (W y : ℝ) :
    twoPhotonLuminosityMassRapidity t s α R₂ R₁ (survivalFactor σNN ρB ρA) (W, -y) =
      twoPhotonLuminosityMassRapidity s t α R₁ R₂ (survivalFactor σNN ρA ρB) (W, y) := by
  rw [twoPhotonLuminosityMassRapidity_swap]
  simp only [survivalFactor_swap_neg]

end EpsilonEridani.QFT.Scattering.Photoproduction
