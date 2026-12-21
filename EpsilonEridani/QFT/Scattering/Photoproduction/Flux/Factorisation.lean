/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Error in the equivalent-photon approximation

At each photon energy `k`, the transverse and longitudinal virtual-photon spectra are
finite measures in the variable `Q²`. Their masses count photons per unit energy. This
allows a spectrum with a density in virtuality as well as a spectrum concentrated at
individual virtualities. The target absorption cross sections take `PhotonKinematics`
as input, including at the real-photon point.

The spectator-source hypothesis identifies the actual energy-differential cross
section with the two virtual-photon absorption integrals. The equivalent-photon
approximation replaces the transverse response at the emitted virtuality by its
value at zero virtuality and drops longitudinal absorption.
The estimates below separate the variation of the transverse response, the longitudinal
contribution and any discrepancy between the chosen number spectrum
and the transverse spectral mass. The point-source energy spectrum is the existing
`ChargedSource.photonFlux`; identification of its value with the transverse spectral
mass is an explicit calibration hypothesis. The time spectrum of the classical field
alone does not determine a distribution in virtuality.

Linear suppression of longitudinal absorption in `Q²` bounds its contribution by
the first virtuality moment of the longitudinal spectrum. There is no optimality claim
for this bound. A target with a large longitudinal response coefficient can have a
large longitudinal correction.

## References

* V. M. Budnev, I. F. Ginzburg, G. V. Meledin and V. S. Serbo,
  *The two-photon particle production mechanism. Physical problems. Applications.
  Equivalent photon approximation*, Phys. Rep. **15** (1975) 181, sections 2 and 4.
* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley (1999), section 15.4.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.Photoproduction

open MeasureTheory Set
open EpsilonEridani.QFT.Scattering.Photoproduction.Kinematics

/-- The energy-differential cross section of a spectator source at photon energy `k`:
the transverse and longitudinal target absorption cross sections integrated against
their respective number spectra per unit energy in photon virtuality. -/
def virtualPhotonCrossSectionDensity (nT nL : FiniteMeasure ℝ)
    (σT σL : PhotonKinematics → ℝ) (k : ℝ) : ℝ :=
  (∫ q, σT ⟨k, q⟩ ∂(nT : Measure ℝ)) + ∫ q, σL ⟨k, q⟩ ∂(nL : Measure ℝ)

/-- The polarisation-resolved expression for the energy-differential cross section. -/
theorem virtualPhotonCrossSectionDensity_def (nT nL : FiniteMeasure ℝ)
    (σT σL : PhotonKinematics → ℝ) (k : ℝ) :
    virtualPhotonCrossSectionDensity nT nL σT σL k =
      (∫ q, σT ⟨k, q⟩ ∂(nT : Measure ℝ)) + ∫ q, σL ⟨k, q⟩ ∂(nL : Measure ℝ) := (rfl)

/-- The error at fixed energy is the sum of the transverse variation, longitudinal
absorption and the difference in flux normalisation times the real-photon response. -/
theorem virtualPhotonCrossSectionDensity_sub_eq (nT nL : FiniteMeasure ℝ)
    (σT σL : PhotonKinematics → ℝ) (k n : ℝ)
    (hT : Integrable (fun q ↦ σT ⟨k, q⟩) (nT : Measure ℝ)) :
    virtualPhotonCrossSectionDensity nT nL σT σL k - n * σT ⟨k, 0⟩ =
      (∫ q, (σT ⟨k, q⟩ - σT ⟨k, 0⟩) ∂(nT : Measure ℝ)) +
        (∫ q, σL ⟨k, q⟩ ∂(nL : Measure ℝ)) +
        ((nT : Measure ℝ).real univ - n) * σT ⟨k, 0⟩ := by
  rw [virtualPhotonCrossSectionDensity_def, integral_sub hT (integrable_const _),
    integral_const, smul_eq_mul]
  ring

/-- A finite spectrum supported in the physical photon region of a massive source has a
finite first moment in virtuality. -/
theorem Kinematics.ChargedSource.integrable_virtuality_of_mem_photonRegion
    (s : ChargedSource) (n : FiniteMeasure ℝ) (hm : 0 < s.mass) (k θmax : ℝ)
    (hregion : ∀ᵐ q ∂(n : Measure ℝ), (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax) :
    Integrable (fun q : ℝ ↦ q) (n : Measure ℝ) := by
  refine (integrable_const (s.photonVirtuality (k / s.energy) θmax)).mono'
    measurable_id.aestronglyMeasurable ?_
  filter_upwards [hregion] with q hq
  have hpos := s.virtuality_pos_of_mem_photonRegion hm hq
  have hmax := (ChargedSource.mem_photonRegion_iff.mp hq).2.2.2
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  simpa only [PhotonKinematics.energyFraction_def] using hmax

/-- If the transverse response varies by at most `δ` and the longitudinal response is
bounded in magnitude by `C Q²` on their respective virtuality spectra, the error is at
most the transverse flux times `δ`, the longitudinal first moment times `C`, and the
absolute flux calibration error times the real-photon response in magnitude. -/
theorem abs_virtualPhotonCrossSectionDensity_sub_le (nT nL : FiniteMeasure ℝ)
    (σT σL : PhotonKinematics → ℝ) (k n δ C : ℝ)
    (hT : AEStronglyMeasurable (fun q ↦ σT ⟨k, q⟩) (nT : Measure ℝ))
    (hL : AEStronglyMeasurable (fun q ↦ σL ⟨k, q⟩) (nL : Measure ℝ))
    (hvariation : ∀ᵐ q ∂(nT : Measure ℝ), |σT ⟨k, q⟩ - σT ⟨k, 0⟩| ≤ δ)
    (hsuppression : ∀ᵐ q ∂(nL : Measure ℝ), |σL ⟨k, q⟩| ≤ C * q)
    (hmoment : Integrable (fun q : ℝ ↦ q) (nL : Measure ℝ)) :
    |virtualPhotonCrossSectionDensity nT nL σT σL k - n * σT ⟨k, 0⟩| ≤
      (nT : Measure ℝ).real univ * δ + C * (∫ q, q ∂(nL : Measure ℝ)) +
        |(nT : Measure ℝ).real univ - n| * |σT ⟨k, 0⟩| := by
  have hdiff : Integrable (fun q ↦ σT ⟨k, q⟩ - σT ⟨k, 0⟩) (nT : Measure ℝ) :=
    (integrable_const δ).mono' (hT.sub aestronglyMeasurable_const)
      (by simpa only [Real.norm_eq_abs] using hvariation)
  have ht : Integrable (fun q ↦ σT ⟨k, q⟩) (nT : Measure ℝ) :=
    integrable_add_const_iff.1 (by simpa only [sub_eq_add_neg] using hdiff :
      Integrable (fun q ↦ σT ⟨k, q⟩ + -σT ⟨k, 0⟩) (nT : Measure ℝ))
  have hl : Integrable (fun q ↦ σL ⟨k, q⟩) (nL : Measure ℝ) :=
    (hmoment.const_mul C).mono' hL (by simpa only [Real.norm_eq_abs] using hsuppression)
  have htrans :
      |∫ q, (σT ⟨k, q⟩ - σT ⟨k, 0⟩) ∂(nT : Measure ℝ)| ≤
        (nT : Measure ℝ).real univ * δ := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← smul_eq_mul, ← integral_const]
    exact integral_mono_ae hdiff.abs (integrable_const _) hvariation
  have hlong :
      |∫ q, σL ⟨k, q⟩ ∂(nL : Measure ℝ)| ≤ C * (∫ q, q ∂(nL : Measure ℝ)) := by
    rw [← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono_ae hl.abs (hmoment.const_mul C) hsuppression)
  rw [virtualPhotonCrossSectionDensity_sub_eq nT nL σT σL k n ht]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact add_le_add_left ((abs_add_le ..).trans (add_le_add htrans hlong)) _

namespace Kinematics.ChargedSource

/-- The equivalent-photon cross section integrated over the accepted photon energies.
The energy measure can, for example, be Lebesgue measure restricted to an energy window.
The number spectrum is that of a point source with minimum separation `bMin`, and the
target absorption cross section is evaluated at zero virtuality. -/
def equivalentPhotonCrossSection (s : ChargedSource) (α bMin : ℝ)
    (σT : PhotonKinematics → ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ k, s.photonFlux α bMin k * σT ⟨k, 0⟩ ∂μ

/-- The integrated equivalent-photon cross section in terms of the point-source flux. -/
theorem equivalentPhotonCrossSection_def (s : ChargedSource) (α bMin : ℝ)
    (σT : PhotonKinematics → ℝ) (μ : Measure ℝ) :
    s.equivalentPhotonCrossSection α bMin σT μ =
      ∫ k, s.photonFlux α bMin k * σT ⟨k, 0⟩ ∂μ := (rfl)

/-- **Equivalent-photon factorisation with flux calibration error.** Under the spectator-source
hypothesis `hspectator`, the actual cross section is integrated from the virtual-photon
response. Both spectra are supported in the kinematic photon region. Variation of the transverse
response and linear suppression of longitudinal absorption give two separately integrated
error terms. The third term controls the error due to using the classical point-source
flux in place of the actual transverse spectral mass. -/
theorem abs_integral_sub_equivalentPhotonCrossSection_le_add_calibration
    (s : ChargedSource) (α bMin θmax : ℝ) (hm : 0 < s.mass)
    (nT nL : ℝ → FiniteMeasure ℝ) (σT σL : PhotonKinematics → ℝ)
    (dSigma δ C : ℝ → ℝ) {μ : Measure ℝ}
    (hspectator : ∀ᵐ k ∂μ, dSigma k = virtualPhotonCrossSectionDensity (nT k) (nL k) σT σL k)
    (hregionT : ∀ᵐ k ∂μ, ∀ᵐ q ∂(nT k : Measure ℝ),
      (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax)
    (hregionL : ∀ᵐ k ∂μ, ∀ᵐ q ∂(nL k : Measure ℝ),
      (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax)
    (hT : ∀ᵐ k ∂μ, AEStronglyMeasurable (fun q ↦ σT ⟨k, q⟩) (nT k : Measure ℝ))
    (hL : ∀ᵐ k ∂μ, AEStronglyMeasurable (fun q ↦ σL ⟨k, q⟩) (nL k : Measure ℝ))
    (hvariation : ∀ᵐ k ∂μ, ∀ q, (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax →
      |σT ⟨k, q⟩ - σT ⟨k, 0⟩| ≤ δ k)
    (hsuppression : ∀ᵐ k ∂μ, ∀ q, (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax →
      |σL ⟨k, q⟩| ≤ C k * q)
    (hactual : Integrable dSigma μ)
    (hepa : Integrable (fun k ↦ s.photonFlux α bMin k * σT ⟨k, 0⟩) μ)
    (htrans : Integrable (fun k ↦ (nT k : Measure ℝ).real univ * δ k) μ)
    (hlong : Integrable (fun k ↦ C k * ∫ q, q ∂(nL k : Measure ℝ)) μ)
    (hcalibration : Integrable (fun k ↦
      |(nT k : Measure ℝ).real univ - s.photonFlux α bMin k| * |σT ⟨k, 0⟩|) μ) :
    |(∫ k, dSigma k ∂μ) - s.equivalentPhotonCrossSection α bMin σT μ| ≤
      (∫ k, (nT k : Measure ℝ).real univ * δ k ∂μ) +
        (∫ k, C k * (∫ q, q ∂(nL k : Measure ℝ)) ∂μ) +
        ∫ k, |(nT k : Measure ℝ).real univ - s.photonFlux α bMin k| * |σT ⟨k, 0⟩| ∂μ := by
  rw [equivalentPhotonCrossSection_def, ← integral_sub hactual hepa,
    ← integral_add htrans hlong, ← integral_add (htrans.fun_add hlong) hcalibration]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hactual.sub' hepa).abs ((htrans.fun_add hlong).fun_add hcalibration) ?_)
  filter_upwards [hspectator, hregionT, hregionL, hT, hL, hvariation, hsuppression]
    with k hspec hregT hregL ht hl hvar hsup
  have hbound := abs_virtualPhotonCrossSectionDensity_sub_le (nT k) (nL k) σT σL k
    (s.photonFlux α bMin k) (δ k) (C k) ht hl (hregT.mono hvar) (hregL.mono hsup)
    (s.integrable_virtuality_of_mem_photonRegion (nL k) hm k θmax hregL)
  simpa only [hspec] using hbound

/-- **Equivalent-photon factorisation with an error bound.** Under the spectator-source
hypothesis `hspectator`, the actual cross section is integrated from the virtual-photon
response. Both spectra are supported in the kinematic photon region, and `hcalibration`
identifies the transverse spectral mass with the point-source number spectrum.
A bound `δ k` on the transverse variation and a bound `C k * Q²` on longitudinal
absorption then give two separately integrated error terms. In particular, even if
the transverse variation is zero, the longitudinal contribution still has to be controlled. -/
theorem abs_integral_sub_equivalentPhotonCrossSection_le
    (s : ChargedSource) (α bMin θmax : ℝ) (hm : 0 < s.mass)
    (nT nL : ℝ → FiniteMeasure ℝ) (σT σL : PhotonKinematics → ℝ)
    (dSigma δ C : ℝ → ℝ) {μ : Measure ℝ}
    (hspectator : ∀ᵐ k ∂μ, dSigma k = virtualPhotonCrossSectionDensity (nT k) (nL k) σT σL k)
    (hcalibration : ∀ᵐ k ∂μ, (nT k : Measure ℝ).real univ = s.photonFlux α bMin k)
    (hregionT : ∀ᵐ k ∂μ, ∀ᵐ q ∂(nT k : Measure ℝ),
      (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax)
    (hregionL : ∀ᵐ k ∂μ, ∀ᵐ q ∂(nL k : Measure ℝ),
      (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax)
    (hT : ∀ᵐ k ∂μ, AEStronglyMeasurable (fun q ↦ σT ⟨k, q⟩) (nT k : Measure ℝ))
    (hL : ∀ᵐ k ∂μ, AEStronglyMeasurable (fun q ↦ σL ⟨k, q⟩) (nL k : Measure ℝ))
    (hvariation : ∀ᵐ k ∂μ, ∀ q, (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax →
      |σT ⟨k, q⟩ - σT ⟨k, 0⟩| ≤ δ k)
    (hsuppression : ∀ᵐ k ∂μ, ∀ q, (⟨k, q⟩ : PhotonKinematics) ∈ s.photonRegion θmax →
      |σL ⟨k, q⟩| ≤ C k * q)
    (hactual : Integrable dSigma μ)
    (hepa : Integrable (fun k ↦ s.photonFlux α bMin k * σT ⟨k, 0⟩) μ)
    (htrans : Integrable (fun k ↦ s.photonFlux α bMin k * δ k) μ)
    (hlong : Integrable (fun k ↦ C k * ∫ q, q ∂(nL k : Measure ℝ)) μ) :
    |(∫ k, dSigma k ∂μ) - s.equivalentPhotonCrossSection α bMin σT μ| ≤
      (∫ k, s.photonFlux α bMin k * δ k ∂μ) +
        ∫ k, C k * (∫ q, q ∂(nL k : Measure ℝ)) ∂μ := by
  have htrans' : (fun k ↦ (nT k : Measure ℝ).real univ * δ k) =ᵐ[μ]
      (fun k ↦ s.photonFlux α bMin k * δ k) :=
    hcalibration.mono fun k hk ↦ by simp only [hk]
  have hcalibration' : (fun k ↦
      |(nT k : Measure ℝ).real univ - s.photonFlux α bMin k| * |σT ⟨k, 0⟩|) =ᵐ[μ]
        (fun _ ↦ 0) := hcalibration.mono fun k hk ↦ by simp [hk]
  have hbound := abs_integral_sub_equivalentPhotonCrossSection_le_add_calibration
    s α bMin θmax hm nT nL σT σL dSigma δ C hspectator hregionT hregionL hT hL hvariation
    hsuppression hactual hepa (htrans.congr htrans'.symm) hlong
    ((integrable_fun_zero ℝ ℝ μ).congr hcalibration'.symm)
  rw [integral_congr_ae htrans', integral_congr_ae hcalibration', integral_zero, add_zero]
    at hbound
  exact hbound

end Kinematics.ChargedSource

end EpsilonEridani.QFT.Scattering.Photoproduction
