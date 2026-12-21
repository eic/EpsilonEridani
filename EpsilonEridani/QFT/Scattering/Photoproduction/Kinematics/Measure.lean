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

open MeasureTheory

/-- A finite spectrum supported in the photon region has a finite first moment in virtuality. -/
theorem integrable_virtuality_of_mem_photonRegion
    (s : ChargedSource) (n : FiniteMeasure ℝ) (k θmax : ℝ)
    (hregion : ∀ᵐ q ∂(n : Measure ℝ), (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax) :
    Integrable (fun q : ℝ ↦ q) (n : Measure ℝ) := by
  refine Integrable.of_mem_Icc (s.photonVirtualityMin (k / s.energy))
    (s.photonVirtuality (k / s.energy) θmax) measurable_id.aemeasurable ?_
  filter_upwards [hregion] with q hq
  simpa only [Set.mem_Icc, PhotonKinematics.energyFraction_def] using
    (mem_photonRegion_iff.mp hq).2.2

end EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics.ChargedSource
