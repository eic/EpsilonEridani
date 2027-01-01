/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.Factorization
public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.ImpactParameter
public import EpsilonEridani.QFT.Scattering.Photoproduction.Survival
import EpsilonEridani.Mathematics.MeasureTheory.Function.L1Space.IntegrableExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Bochner.SetExtensions

/-!
# The ultra-peripheral cross section and its black-disk approximation

In an ultra-peripheral collision of two nuclei, a photon of energy `k` emitted by one nucleus is
absorbed by the other while the nuclei do not interact hadronically. The probability of the latter
depends on the separation `b` of the two centres, so it multiplies the photon flux inside the
impact-parameter integral,

  `n_P(k) = ∫_{b_min < ‖b‖} N(b, k) P(b) d²b`,  `σ = ∫ n_P(k) σ_γ(k) dk`,

where `N` is the impact-parameter flux `ChargedSource.photonFluxImpact` of the emitting nucleus,
`σ_γ` the real-photon cross section of the other, and `P` the weight of the separation. This module
defines the weighted flux `n_P` (`ChargedSource.weightedPhotonFlux`) and the cross section `σ`
(`ChargedSource.ultraPeripheralCrossSection`) for an arbitrary weight, and compares two choices of
it:

* the survival factor `survivalFactor`, the probability `exp(-σ_NN T_AB(b))` that no inelastic
  nucleon–nucleon collision occurs;
* the black disk `blackDiskSurvival R`, the indicator of `R < ‖b‖`. For it the weighted flux is
  the integrated flux `ChargedSource.photonFlux` with minimum separation `R`, and the cross section
  is `ChargedSource.equivalentPhotonCrossSection`. The common practice of cutting the point-source
  flux off at the sum of the two nuclear radii is thus the black-disk approximation.

With unit weight both reduce to the point-source flux and the equivalent-photon cross section at
`b_min` (`ChargedSource.weightedPhotonFlux_one`, `ChargedSource.ultraPeripheralCrossSection_one`),
and a weight with values in `[0, 1]` can only lower them
(`ChargedSource.weightedPhotonFlux_le_photonFlux`,
`ChargedSource.ultraPeripheralCrossSection_le_equivalentPhotonCrossSection`).

The minimum separation `b_min` belongs to the point-source flux, not to the hadronic interaction.
At small separation `N(b, k)` grows as `1 / b²`, which is not integrable over the plane at `b = 0`,
and the survival factor, being positive there, does not cure this. In use `b_min` is the radius
of the emitting nucleus, below which its field is not that of a point charge, and it lies inside
the black disk.

The error of the black-disk approximation has two sources with opposite signs
(`ChargedSource.weightedPhotonFlux_sub_photonFlux`): the disk discards the collisions at
separations in `(b_min, R]` that survive, and keeps those beyond `R` that do not. If the overlap is
at least `τ` on the disk, the first is at most `exp(-σ_NN τ)` times the flux between `b_min` and
`R`; the second is at most `σ_NN N(R, k)` times the overlap integral beyond `R`. These bounds are
proved for the flux at each photon energy
(`ChargedSource.abs_weightedPhotonFlux_survivalFactor_sub_photonFlux_le`) and for the cross section
(`ChargedSource.abs_ultraPeripheralCrossSection_sub_equivalentPhotonCrossSection_le`). For radially
decreasing densities, `τ` may be taken to be the overlap at separation `R`, by
`Nucleus.DensityProfile.overlap_le_of_norm_le`.

## References

* A. J. Baltz et al., *The physics of ultraperipheral collisions at the LHC*, Phys. Rep. **458**
  (2008) 1, section 2.
* S. R. Klein and J. Nystrand, *Exclusive vector meson production in relativistic heavy ion
  collisions*, Phys. Rev. C **60** (1999) 014903, where the flux is weighted by the probability
  of no hadronic interaction.
-/

public section

noncomputable section

open Real MeasureTheory Set
open EpsilonEridani.Particles.Nuclei EpsilonEridani.Particles.Nuclei.Nucleus

namespace EpsilonEridani.QFT.Scattering.Photoproduction

namespace Kinematics.ChargedSource

/-- The equivalent-photon flux `n_P(k) = ∫_{b_min < ‖b‖} N(b, k) P(b) d²b` of a point source at
photon energy `k`: the impact-parameter flux `N` integrated over the transverse separations beyond
`bMin` with weight `P`. With `P` the probability that the source and the target do not interact
hadronically at separation `b`, it is the flux available to ultra-peripheral collisions. -/
def weightedPhotonFlux (s : ChargedSource) (α bMin : ℝ) (P : Space 2 → ℝ) (k : ℝ) : ℝ :=
  ∫ b in {b : Space 2 | bMin < ‖b‖}, s.photonFluxImpact α ‖b‖ k * P b

/-- Defining expression for `ChargedSource.weightedPhotonFlux`. -/
theorem weightedPhotonFlux_def (s : ChargedSource) (α bMin : ℝ) (P : Space 2 → ℝ) (k : ℝ) :
    s.weightedPhotonFlux α bMin P k =
      ∫ b in {b : Space 2 | bMin < ‖b‖}, s.photonFluxImpact α ‖b‖ k * P b := (rfl)

variable {s : ChargedSource} {α bMin R k : ℝ} {P Q : Space 2 → ℝ}

/-- The impact-parameter flux with an essentially bounded weight is integrable over the
separations beyond a positive minimum separation. -/
theorem integrableOn_photonFluxImpact_norm_mul (hγ : 0 < s.gamma) (hb : 0 < bMin) (hk : 0 < k)
    (hP : AEStronglyMeasurable P) {C : ℝ} (hC : ∀ᵐ b, |P b| ≤ C) :
    IntegrableOn (fun b : Space 2 ↦ s.photonFluxImpact α ‖b‖ k * P b) {b | bMin < ‖b‖} :=
  (integrableOn_photonFluxImpact_norm hγ hb hk).mul_bdd hP.restrict
    (ae_restrict_of_ae hC)

/-- With unit weight the weighted flux is the integrated point-source flux. -/
theorem weightedPhotonFlux_one (hγ : 0 < s.gamma) (hb : 0 < bMin) (hk : 0 < k) (α : ℝ) :
    s.weightedPhotonFlux α bMin 1 k = s.photonFlux α bMin k := by
  simp only [weightedPhotonFlux_def, Pi.one_apply, mul_one]
  exact (photonFlux_eq_integral_photonFluxImpact_norm hγ hb hk α).symm

/-- The weighted flux is additive in the weight. -/
theorem weightedPhotonFlux_add
    (hP : IntegrableOn (fun b ↦ s.photonFluxImpact α ‖b‖ k * P b) {b | bMin < ‖b‖})
    (hQ : IntegrableOn (fun b ↦ s.photonFluxImpact α ‖b‖ k * Q b) {b | bMin < ‖b‖}) :
    s.weightedPhotonFlux α bMin (P + Q) k =
      s.weightedPhotonFlux α bMin P k + s.weightedPhotonFlux α bMin Q k := by
  simp only [weightedPhotonFlux_def, Pi.add_apply, mul_add]
  exact integral_add hP hQ

/-- **The black disk is a cut on the separation.** Weighted by the black-disk approximation of
radius `R ≥ b_min`, the flux is the integrated point-source flux with minimum separation `R`. -/
theorem weightedPhotonFlux_blackDiskSurvival (hγ : 0 < s.gamma) (hR : 0 < R) (hbR : bMin ≤ R)
    (hk : 0 < k) (α : ℝ) :
    s.weightedPhotonFlux α bMin (blackDiskSurvival R) k = s.photonFlux α R k := by
  have hind : (fun b : Space 2 ↦ s.photonFluxImpact α ‖b‖ k * blackDiskSurvival R b) =
      {b : Space 2 | R < ‖b‖}.indicator fun b ↦ s.photonFluxImpact α ‖b‖ k := by
    ext b
    simp [blackDiskSurvival_def, indicator_apply]
  have hinter : {b : Space 2 | bMin < ‖b‖} ∩ {b | R < ‖b‖} = {b | R < ‖b‖} :=
    inter_eq_right.2 fun _ hb ↦ hbR.trans_lt hb
  rw [photonFlux_eq_integral_photonFluxImpact_norm hγ hR hk, weightedPhotonFlux_def, hind,
    setIntegral_indicator (measurableSet_lt measurable_const measurable_norm), hinter]

/-- The weighted flux is nonnegative for a nonnegative weight. -/
theorem weightedPhotonFlux_nonneg (hα : 0 ≤ α) (hk : 0 ≤ k) (hP : ∀ᵐ b, 0 ≤ P b) :
    0 ≤ s.weightedPhotonFlux α bMin P k := by
  rw [weightedPhotonFlux_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_of_ae hP] with b hb
  exact mul_nonneg (photonFluxImpact_nonneg hα hk) hb

/-- The weighted flux is monotone in a nonnegative weight. -/
theorem weightedPhotonFlux_mono (hα : 0 ≤ α) (hk : 0 ≤ k) (hP : ∀ᵐ b, 0 ≤ P b)
    (hPQ : ∀ᵐ b, P b ≤ Q b)
    (hQ : IntegrableOn (fun b ↦ s.photonFluxImpact α ‖b‖ k * Q b) {b | bMin < ‖b‖}) :
    s.weightedPhotonFlux α bMin P k ≤ s.weightedPhotonFlux α bMin Q k := by
  rw [weightedPhotonFlux_def, weightedPhotonFlux_def]
  refine integral_mono_of_nonneg ?_ hQ ?_
  · filter_upwards [ae_restrict_of_ae hP] with b hb
    exact mul_nonneg (photonFluxImpact_nonneg hα hk) hb
  · filter_upwards [ae_restrict_of_ae hPQ] with b hb
    exact mul_le_mul_of_nonneg_left hb (photonFluxImpact_nonneg hα hk)

/-- Weighting by a probability does not increase the flux. -/
theorem weightedPhotonFlux_le_photonFlux (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hk : 0 < k) (hP : ∀ᵐ b, 0 ≤ P b) (hP₁ : ∀ᵐ b, P b ≤ 1) :
    s.weightedPhotonFlux α bMin P k ≤ s.photonFlux α bMin k := by
  rw [← weightedPhotonFlux_one hγ hb hk]
  exact weightedPhotonFlux_mono hα hk.le hP hP₁
    (by simpa using integrableOn_photonFluxImpact_norm hγ hb hk)

/-- A weight bounded by `C` almost everywhere gives a flux of magnitude at most `C` times the
integrated point-source flux. -/
theorem abs_weightedPhotonFlux_le (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hb : 0 < bMin) (hk : 0 < k)
    {C : ℝ} (hC : ∀ᵐ b, |P b| ≤ C) :
    |s.weightedPhotonFlux α bMin P k| ≤ C * s.photonFlux α bMin k := by
  rw [weightedPhotonFlux_def, photonFlux_eq_integral_photonFluxImpact_norm hγ hb hk,
    ← integral_const_mul, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_photonFluxImpact_norm hγ hb hk).const_mul C) ?_
  filter_upwards [ae_restrict_of_ae hC] with b hb'
  rw [norm_mul, norm_of_nonneg (photonFluxImpact_nonneg hα hk.le), mul_comm, norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hb' (photonFluxImpact_nonneg hα hk.le)

/-- **The two errors of a sharp cut.** The flux with a bounded weight `P` exceeds the flux cut off
at separation `R` by the weighted flux between `b_min` and `R`, which the cut discards, less the
flux beyond `R` with the complementary weight `1 - P`, which the cut keeps. -/
theorem weightedPhotonFlux_sub_photonFlux (hγ : 0 < s.gamma) (hb : 0 < bMin) (hbR : bMin ≤ R)
    (hk : 0 < k) (hP : AEStronglyMeasurable P) {C : ℝ} (hC : ∀ᵐ b, |P b| ≤ C) (α : ℝ) :
    s.weightedPhotonFlux α bMin P k - s.photonFlux α R k =
      (∫ b in {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R}, s.photonFluxImpact α ‖b‖ k * P b) -
        ∫ b in {b : Space 2 | R < ‖b‖}, s.photonFluxImpact α ‖b‖ k * (1 - P b) := by
  have hR := hb.trans_le hbR
  have hint := integrableOn_photonFluxImpact_norm_mul (α := α) hγ hR hk hP hC
  simp only [mul_sub, mul_one]
  rw [integral_sub (integrableOn_photonFluxImpact_norm hγ hR hk) hint,
    ← setIntegral_lt_norm_sub_setIntegral_lt_norm hbR
      (integrableOn_photonFluxImpact_norm_mul hγ hb hk hP hC),
    photonFlux_eq_integral_photonFluxImpact_norm hγ hR hk, weightedPhotonFlux_def]
  ring

section Survival

variable {nucA nucB : Nucleus} {σNN τ : ℝ} (ρA : DensityProfile nucA) (ρB : DensityProfile nucB)

/-- **The black-disk error of the flux.** At photon energy `k`, the flux weighted by the survival
factor differs from the flux cut off at the black-disk radius `R` by at most

  `exp(-σ_NN τ) (n(b_min) - n(R)) + σ_NN N(R, k) ∫_{R < ‖b‖} T_AB(b) d²b`,

where `n(b)` is the integrated flux with minimum separation `b`, `N` the impact-parameter flux, and
`τ` a lower bound for the nuclear overlap `T_AB` on the disk. -/
theorem abs_weightedPhotonFlux_survivalFactor_sub_photonFlux_le (hα : 0 ≤ α) (hγ : 0 < s.gamma)
    (hb : 0 < bMin) (hbR : bMin ≤ R) (hk : 0 < k) (hσ : 0 ≤ σNN)
    (hτ : ∀ b : Space 2, ‖b‖ ≤ R → τ ≤ ρA.overlap ρB b) :
    |s.weightedPhotonFlux α bMin (survivalFactor σNN ρA ρB) k - s.photonFlux α R k| ≤
      exp (-(σNN * τ)) * (s.photonFlux α bMin k - s.photonFlux α R k) +
        σNN * s.photonFluxImpact α R k * ∫ b in {b | R < ‖b‖}, ρA.overlap ρB b := by
  have hR := hb.trans_le hbR
  have hN (b : Space 2) : 0 ≤ s.photonFluxImpact α ‖b‖ k := photonFluxImpact_nonneg hα hk.le
  have hsub : {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R} ⊆ {b | bMin < ‖b‖} := fun _ h ↦ h.1
  have hmeas : MeasurableSet {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  -- Within the disk, the discarded survivals.
  have hin₀ : 0 ≤ ∫ b in {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R},
      s.photonFluxImpact α ‖b‖ k * survivalFactor σNN ρA ρB b :=
    integral_nonneg fun b ↦ mul_nonneg (hN b) (survivalFactor_pos ρA ρB b).le
  have hin : ∫ b in {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R},
      s.photonFluxImpact α ‖b‖ k * survivalFactor σNN ρA ρB b ≤
        exp (-(σNN * τ)) * (s.photonFlux α bMin k - s.photonFlux α R k) := by
    rw [photonFlux_sub_photonFlux_eq_setIntegral hγ hb hbR hk, mul_comm, ← integral_mul_const]
    refine setIntegral_mono_on ((integrableOn_photonFluxImpact_norm_mul hγ hb hk
      (aestronglyMeasurable_survivalFactor ρA ρB)
      (.of_forall (abs_survivalFactor_le_one ρA ρB hσ))).mono_set hsub)
      (((integrableOn_photonFluxImpact_norm hγ hb hk).mono_set hsub).mul_const _) hmeas
      fun b hb' ↦ ?_
    exact mul_le_mul_of_nonneg_left (survivalFactor_le_exp_neg ρA ρB hσ (hτ b hb'.2)) (hN b)
  -- Beyond the disk, the retained hadronic interactions.
  have hout₀ : 0 ≤ ∫ b in {b : Space 2 | R < ‖b‖},
      s.photonFluxImpact α ‖b‖ k * (1 - survivalFactor σNN ρA ρB b) :=
    integral_nonneg fun b ↦ mul_nonneg (hN b) (sub_nonneg.2 (survivalFactor_le_one ρA ρB hσ b))
  have hout : ∫ b in {b : Space 2 | R < ‖b‖},
      s.photonFluxImpact α ‖b‖ k * (1 - survivalFactor σNN ρA ρB b) ≤
        σNN * s.photonFluxImpact α R k * ∫ b in {b | R < ‖b‖}, ρA.overlap ρB b := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg
      (.of_forall fun b ↦ mul_nonneg (hN b) (sub_nonneg.2 (survivalFactor_le_one ρA ρB hσ b)))
      ((ρA.integrable_overlap ρB).integrableOn.const_mul _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with b hb'
    calc s.photonFluxImpact α ‖b‖ k * (1 - survivalFactor σNN ρA ρB b)
        ≤ s.photonFluxImpact α R k * (σNN * ρA.overlap ρB b) :=
          mul_le_mul (antitoneOn_photonFluxImpact hα hγ hk hR (hR.trans hb') (le_of_lt hb'))
            (one_sub_survivalFactor_le ρA ρB b)
            (sub_nonneg.2 (survivalFactor_le_one ρA ρB hσ b)) (photonFluxImpact_nonneg hα hk.le)
      _ = σNN * s.photonFluxImpact α R k * ρA.overlap ρB b := by ring
  rw [weightedPhotonFlux_sub_photonFlux hγ hb hbR hk (aestronglyMeasurable_survivalFactor ρA ρB)
    (.of_forall (abs_survivalFactor_le_one ρA ρB hσ)), abs_le]
  constructor <;> linarith

end Survival

/-! ### The cross section -/

/-- The ultra-peripheral cross section for photons emitted by the source `s`: the flux weighted by
`P` in the separation, times the cross section `σT` of the target for real photons, integrated over
the accepted photon energies with the measure `μ`. With `P` the survival factor it is the cross
section for photon-induced reactions without hadronic interaction of the two nuclei. In a
collision of two nuclei each can be the source, and the two contributions are separate instances
of this definition. -/
def ultraPeripheralCrossSection (s : ChargedSource) (α bMin : ℝ) (P : Space 2 → ℝ)
    (σT : PhotonKinematics → ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ k, s.weightedPhotonFlux α bMin P k * σT ⟨k, 0⟩ ∂μ

/-- Defining expression for `ChargedSource.ultraPeripheralCrossSection`. -/
theorem ultraPeripheralCrossSection_def (s : ChargedSource) (α bMin : ℝ) (P : Space 2 → ℝ)
    (σT : PhotonKinematics → ℝ) (μ : Measure ℝ) :
    s.ultraPeripheralCrossSection α bMin P σT μ =
      ∫ k, s.weightedPhotonFlux α bMin P k * σT ⟨k, 0⟩ ∂μ := (rfl)

variable {σT : PhotonKinematics → ℝ} {μ : Measure ℝ}

/-- With unit weight the ultra-peripheral cross section is the equivalent-photon cross section with
the same minimum separation. -/
theorem ultraPeripheralCrossSection_one (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hμ : ∀ᵐ k ∂μ, 0 < k) (α : ℝ) (σT : PhotonKinematics → ℝ) :
    s.ultraPeripheralCrossSection α bMin 1 σT μ = s.equivalentPhotonCrossSection α bMin σT μ := by
  rw [ultraPeripheralCrossSection_def, equivalentPhotonCrossSection_def]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with k hk
  rw [weightedPhotonFlux_one hγ hb hk]

/-- The ultra-peripheral cross section is nonnegative for a nonnegative weight and a nonnegative
real-photon cross section. -/
theorem ultraPeripheralCrossSection_nonneg (hα : 0 ≤ α) (hμ : ∀ᵐ k ∂μ, 0 ≤ k)
    (hP : ∀ᵐ b, 0 ≤ P b) (hσT : ∀ᵐ k ∂μ, 0 ≤ σT ⟨k, 0⟩) :
    0 ≤ s.ultraPeripheralCrossSection α bMin P σT μ := by
  rw [ultraPeripheralCrossSection_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hμ, hσT] with k hk hσ
  exact mul_nonneg (weightedPhotonFlux_nonneg hα hk hP) hσ

/-- Weighting by a probability does not increase the cross section: the ultra-peripheral cross
section is at most the equivalent-photon cross section with the same minimum separation. -/
theorem ultraPeripheralCrossSection_le_equivalentPhotonCrossSection (hα : 0 ≤ α)
    (hγ : 0 < s.gamma) (hb : 0 < bMin) (hμ : ∀ᵐ k ∂μ, 0 < k) (hP : ∀ᵐ b, 0 ≤ P b)
    (hP₁ : ∀ᵐ b, P b ≤ 1) (hσT : ∀ᵐ k ∂μ, 0 ≤ σT ⟨k, 0⟩)
    (hint : Integrable (fun k ↦ s.photonFlux α bMin k * σT ⟨k, 0⟩) μ) :
    s.ultraPeripheralCrossSection α bMin P σT μ ≤ s.equivalentPhotonCrossSection α bMin σT μ := by
  rw [ultraPeripheralCrossSection_def, equivalentPhotonCrossSection_def]
  refine integral_mono_of_nonneg ?_ hint ?_
  · filter_upwards [hμ, hσT] with k hk hσ
    exact mul_nonneg (weightedPhotonFlux_nonneg hα hk.le hP) hσ
  · filter_upwards [hμ, hσT] with k hk hσ
    exact mul_le_mul_of_nonneg_right (weightedPhotonFlux_le_photonFlux hα hγ hb hk hP hP₁) hσ

/-- The ultra-peripheral cross section in the black-disk approximation of radius `R ≥ b_min` is the
equivalent-photon cross section with minimum separation `R`. -/
theorem ultraPeripheralCrossSection_blackDiskSurvival (hγ : 0 < s.gamma) (hR : 0 < R)
    (hbR : bMin ≤ R) (hμ : ∀ᵐ k ∂μ, 0 < k) (α : ℝ) (σT : PhotonKinematics → ℝ) :
    s.ultraPeripheralCrossSection α bMin (blackDiskSurvival R) σT μ =
      s.equivalentPhotonCrossSection α R σT μ := by
  rw [ultraPeripheralCrossSection_def, equivalentPhotonCrossSection_def]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with k hk
  rw [weightedPhotonFlux_blackDiskSurvival hγ hR hbR hk]

/-- The weighted flux is measurable in the photon energy. -/
theorem aestronglyMeasurable_weightedPhotonFlux (hP : AEStronglyMeasurable P) :
    AEStronglyMeasurable (s.weightedPhotonFlux α bMin P) μ := by
  have hN : Measurable fun x : ℝ × Space 2 ↦ s.photonFluxImpact α ‖x.2‖ x.1 :=
    measurable_photonFluxImpact.comp (measurable_snd.norm.prodMk measurable_fst)
  rw [show s.weightedPhotonFlux α bMin P = _ from funext (s.weightedPhotonFlux_def α bMin P)]
  exact (hN.aestronglyMeasurable.mul hP.restrict.comp_snd).integral_prod_right'

/-- The integrand of the ultra-peripheral cross section for an essentially bounded weight `P`, such
as a probability, is integrable as soon as that of the equivalent-photon cross section with the same
minimum separation is. -/
theorem integrable_weightedPhotonFlux_mul (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hμ : ∀ᵐ k ∂μ, 0 < k) (hP : AEStronglyMeasurable P) {C : ℝ} (hC : ∀ᵐ b, |P b| ≤ C)
    (hint : Integrable (fun k ↦ s.photonFlux α bMin k * σT ⟨k, 0⟩) μ) :
    Integrable (fun k ↦ s.weightedPhotonFlux α bMin P k * σT ⟨k, 0⟩) μ := by
  refine hint.mul_of_norm_le_mul_norm (C := C) (aestronglyMeasurable_weightedPhotonFlux hP)
    (measurable_photonFlux.comp measurable_prodMk_left).aestronglyMeasurable ?_
  filter_upwards [hμ] with k hk
  rw [norm_eq_abs, norm_of_nonneg (photonFlux_nonneg hα hk.le)]
  exact abs_weightedPhotonFlux_le hα hγ hb hk hC

/-- **The black-disk error of the ultra-peripheral cross section.** The cross section with the
survival factor differs from the equivalent-photon cross section with minimum separation `R`, its
black-disk approximation (`ultraPeripheralCrossSection_blackDiskSurvival`), by at most

  `exp(-σ_NN τ) ∫ (n(b_min, k) - n(R, k)) |σ_γ(k)| dk`
  `+ σ_NN (∫_{R < ‖b‖} T_AB(b) d²b) ∫ N(R, k) |σ_γ(k)| dk`,

with `τ` a lower bound for the nuclear overlap `T_AB` on the disk, `n` the integrated flux, `N` the
impact-parameter flux and `σ_γ` the real-photon cross section of the target. -/
theorem abs_ultraPeripheralCrossSection_sub_equivalentPhotonCrossSection_le {nucA nucB : Nucleus}
    {σNN τ : ℝ} (ρA : DensityProfile nucA) (ρB : DensityProfile nucB) (hα : 0 ≤ α)
    (hγ : 0 < s.gamma) (hb : 0 < bMin) (hbR : bMin < R) (hμ : ∀ᵐ k ∂μ, 0 < k) (hσ : 0 ≤ σNN)
    (hτ : ∀ b : Space 2, ‖b‖ ≤ R → τ ≤ ρA.overlap ρB b)
    (hint : Integrable (fun k ↦ s.photonFlux α bMin k * σT ⟨k, 0⟩) μ) :
    |s.ultraPeripheralCrossSection α bMin (survivalFactor σNN ρA ρB) σT μ -
        s.equivalentPhotonCrossSection α R σT μ| ≤
      exp (-(σNN * τ)) *
          ∫ k, (s.photonFlux α bMin k - s.photonFlux α R k) * |σT ⟨k, 0⟩| ∂μ +
        (σNN * ∫ b in {b | R < ‖b‖}, ρA.overlap ρB b) *
          ∫ k, s.photonFluxImpact α R k * |σT ⟨k, 0⟩| ∂μ := by
  have hR := hb.trans hbR
  have hsurv := integrable_weightedPhotonFlux_mul hα hγ hb hμ
    (aestronglyMeasurable_survivalFactor (σNN := σNN) ρA ρB)
    (.of_forall (abs_survivalFactor_le_one ρA ρB hσ)) hint
  have hcut : Integrable (fun k ↦ s.photonFlux α R k * σT ⟨k, 0⟩) μ :=
    integrable_photonFlux_mul_of_le hα hγ hb hbR.le hμ hint
  have hedge : Integrable (fun k ↦ s.photonFluxImpact α R k * σT ⟨k, 0⟩) μ :=
    integrable_photonFluxImpact_mul hα hγ hb hbR hμ hint
  have h₁ : Integrable (fun k ↦ (s.photonFlux α bMin k - s.photonFlux α R k) * |σT ⟨k, 0⟩|) μ := by
    refine (hint.sub hcut).norm.congr ?_
    filter_upwards [hμ] with k hk
    rw [Pi.sub_apply, ← sub_mul, norm_mul, norm_eq_abs, norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (antitoneOn_photonFlux hα hγ hk hb hR hbR.le))]
  have h₂ : Integrable (fun k ↦ s.photonFluxImpact α R k * |σT ⟨k, 0⟩|) μ := by
    refine hedge.norm.congr ?_
    filter_upwards [hμ] with k hk
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (photonFluxImpact_nonneg hα hk.le)]
  rw [ultraPeripheralCrossSection_def, equivalentPhotonCrossSection_def,
    ← integral_sub hsurv hcut, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₁.const_mul _) (h₂.const_mul _), ← norm_eq_abs]
  refine norm_integral_le_of_norm_le ((h₁.const_mul _).add (h₂.const_mul _)) ?_
  filter_upwards [hμ] with k hk
  rw [← sub_mul, norm_mul, norm_eq_abs, norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (abs_weightedPhotonFlux_survivalFactor_sub_photonFlux_le ρA ρB
    hα hγ hb hbR.le hk hσ hτ) (abs_nonneg _)).trans_eq ?_
  ring

end Kinematics.ChargedSource

end EpsilonEridani.QFT.Scattering.Photoproduction
