/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Integrability in the photon region

Kinematic bounds control the virtuality moment of a finite photon spectrum at a fixed energy.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource

open MeasureTheory EpsilonEridani.QFT.Scattering.Kinematics

/-- A finite spectrum supported in the physical photon region of a source of nonnegative mass
has a finite first moment in virtuality. -/
theorem integrable_virtuality_of_mem_photonRegion
    (s : ChargedSource) (n : FiniteMeasure ℝ) (hm : 0 ≤ s.mass) (k θmax : ℝ)
    (hregion : ∀ᵐ q ∂(n : Measure ℝ), (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax) :
    Integrable (fun q : ℝ ↦ q) (n : Measure ℝ) := by
  refine (integrable_const (s.photonVirtuality (k / s.energy) θmax)).mono'
    measurable_id.aestronglyMeasurable ?_
  filter_upwards [hregion] with q hq
  have hmin : 0 ≤ s.photonVirtualityMin ((⟨k, q⟩ : PhotonKinematics).energyFraction s) := by
    rw [photonVirtualityMin_def, photonVirtuality_def]
    apply emissionVirtuality_zero_nonneg <;> rw [abs_of_nonneg hm]
    · exact (mass_lt_energy_of_mem_photonRegion hq).le
    · exact (mass_lt_one_sub_energyFraction_mul_energy_of_mem_photonRegion hq).le
  have hnonneg : 0 ≤ q := hmin.trans (mem_photonRegion_iff.mp hq).2.2.1
  have hmax := (mem_photonRegion_iff.mp hq).2.2.2
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  simpa only [PhotonKinematics.energyFraction_def] using hmax

end EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource
