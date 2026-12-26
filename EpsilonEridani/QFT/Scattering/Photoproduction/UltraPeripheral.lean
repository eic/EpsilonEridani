/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.Factorization
public import EpsilonEridani.QFT.Scattering.Photoproduction.Flux.ImpactParameter
public import EpsilonEridani.QFT.Scattering.Photoproduction.Survival
import EpsilonEridani.Mathematics.MeasureTheory.Constructions.HaarToSphereExtensions
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions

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

open Real MeasureTheory Set Metric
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

variable {s : ChargedSource} {α bMin R k : ℝ} {P : Space 2 → ℝ}

private theorem measurableSet_lt_norm (R : ℝ) : MeasurableSet {b : Space 2 | R < ‖b‖} :=
  measurableSet_lt measurable_const measurable_norm

private theorem integrableOn_photonFluxImpact_norm_space (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hk : 0 < k) :
    IntegrableOn (fun b : Space 2 ↦ s.photonFluxImpact α ‖b‖ k) {b | bMin < ‖b‖} :=
  (integrableOn_lt_norm_fun_norm_addHaar volume (f := fun r ↦ s.photonFluxImpact α r k) hb.le).2
    (by simpa [Space.finrank_eq_dim] using
      integrableOn_mul_photonFluxImpact_Ioi (α := α) hγ hb hk)

/-- The impact-parameter flux with an essentially bounded weight is integrable over the
separations beyond a positive minimum separation. -/
theorem integrableOn_photonFluxImpact_norm_mul (hγ : 0 < s.gamma) (hb : 0 < bMin) (hk : 0 < k)
    (hP : AEStronglyMeasurable P) {C : ℝ} (hC : ∀ᵐ b, |P b| ≤ C) :
    IntegrableOn (fun b : Space 2 ↦ s.photonFluxImpact α ‖b‖ k * P b) {b | bMin < ‖b‖} :=
  (integrableOn_photonFluxImpact_norm_space hγ hb hk).mul_bdd hP.restrict
    (ae_restrict_of_ae hC)

/-- With unit weight the weighted flux is the integrated point-source flux. -/
theorem weightedPhotonFlux_one (hγ : 0 < s.gamma) (hb : 0 < bMin) (hk : 0 < k) (α : ℝ) :
    s.weightedPhotonFlux α bMin 1 k = s.photonFlux α bMin k := by
  simp only [weightedPhotonFlux_def, Pi.one_apply, mul_one]
  rw [setIntegral_lt_norm_fun_norm_addHaar volume (fun r ↦ s.photonFluxImpact α r k) hb.le,
    photonFlux_eq_two_pi_mul_integral_photonFluxImpact hγ hb hk]
  simp [Space.finrank_eq_dim, Space.volume_metricBall_two_real, mul_assoc]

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
  rw [← weightedPhotonFlux_one hγ hR hk, weightedPhotonFlux_def, weightedPhotonFlux_def, hind,
    setIntegral_indicator (measurableSet_lt_norm R), hinter]
  simp

/-- The weighted flux is nonnegative for a nonnegative weight. -/
theorem weightedPhotonFlux_nonneg (hα : 0 ≤ α) (hk : 0 ≤ k) (hP : ∀ b, 0 ≤ P b) :
    0 ≤ s.weightedPhotonFlux α bMin P k := by
  rw [weightedPhotonFlux_def]
  exact integral_nonneg fun b ↦ mul_nonneg (photonFluxImpact_nonneg hα hk) (hP b)

/-- Weighting by a probability does not increase the flux. -/
theorem weightedPhotonFlux_le_photonFlux (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hk : 0 < k) (hP : ∀ b, 0 ≤ P b) (hP₁ : ∀ b, P b ≤ 1) :
    s.weightedPhotonFlux α bMin P k ≤ s.photonFlux α bMin k := by
  rw [← weightedPhotonFlux_one hγ hb hk, weightedPhotonFlux_def, weightedPhotonFlux_def]
  simp only [Pi.one_apply, mul_one]
  exact integral_mono_of_nonneg
    (.of_forall fun b ↦ mul_nonneg (photonFluxImpact_nonneg hα hk.le) (hP b))
    (integrableOn_photonFluxImpact_norm_space hγ hb hk)
    (.of_forall fun b ↦ mul_le_of_le_one_right (photonFluxImpact_nonneg hα hk.le) (hP₁ b))

/-- The separations beyond `b_min` split into those up to `R` and those beyond `R`. -/
private theorem setIntegral_lt_norm_eq_add {f : Space 2 → ℝ} (hbR : bMin ≤ R)
    (hf : IntegrableOn f {b | bMin < ‖b‖}) :
    ∫ b in {b | bMin < ‖b‖}, f b =
      (∫ b in {b | bMin < ‖b‖ ∧ ‖b‖ ≤ R}, f b) + ∫ b in {b | R < ‖b‖}, f b := by
  have hset : {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R} = {b | bMin < ‖b‖} \ {b | R < ‖b‖} := by
    ext b
    simp
  rw [hset, setIntegral_sdiff (measurableSet_lt_norm R) hf fun _ hb ↦ hbR.trans_lt hb]
  ring

/-- The flux carried by the separations between `b_min` and `R`. -/
theorem photonFlux_sub_photonFlux_eq_setIntegral (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hbR : bMin ≤ R) (hk : 0 < k) (α : ℝ) :
    s.photonFlux α bMin k - s.photonFlux α R k =
      ∫ b in {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R}, s.photonFluxImpact α ‖b‖ k := by
  rw [← weightedPhotonFlux_one hγ hb hk, ← weightedPhotonFlux_one hγ (hb.trans_le hbR) hk,
    weightedPhotonFlux_def, weightedPhotonFlux_def]
  simp only [Pi.one_apply, mul_one]
  rw [setIntegral_lt_norm_eq_add hbR (integrableOn_photonFluxImpact_norm_space hγ hb hk),
    add_sub_cancel_right]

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
  rw [weightedPhotonFlux_def,
    setIntegral_lt_norm_eq_add hbR (integrableOn_photonFluxImpact_norm_mul hγ hb hk hP hC),
    integral_sub (integrableOn_photonFluxImpact_norm_space hγ hR hk) hint,
    ← weightedPhotonFlux_one hγ hR hk, weightedPhotonFlux_def]
  simp only [Pi.one_apply, mul_one]
  ring

/-- The flux carried by the separations between `b_min` and `R` is at least the area of that annulus
times the impact-parameter flux at its outer edge. -/
theorem mul_photonFluxImpact_le_photonFlux_sub_photonFlux (hα : 0 ≤ α) (hγ : 0 < s.gamma)
    (hb : 0 < bMin) (hbR : bMin ≤ R) (hk : 0 < k) :
    π * (R ^ 2 - bMin ^ 2) * s.photonFluxImpact α R k ≤
      s.photonFlux α bMin k - s.photonFlux α R k := by
  have hR := hb.trans_le hbR
  have hset : {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R} = closedBall 0 R \ closedBall 0 bMin := by
    ext b
    simp [and_comm]
  have hvol : volume.real {b : Space 2 | bMin < ‖b‖ ∧ ‖b‖ ≤ R} = π * (R ^ 2 - bMin ^ 2) := by
    rw [hset, measureReal_sdiff (closedBall_subset_closedBall hbR) measurableSet_closedBall
      measure_closedBall_lt_top.ne, Space.volume_real_closedBall_two _ hR.le,
      Space.volume_real_closedBall_two _ hb.le]
    ring
  rw [photonFlux_sub_photonFlux_eq_setIntegral hγ hb hbR hk, ← hvol, mul_comm]
  refine setIntegral_ge_of_const_le_real ?_ ?_ (fun b h ↦ ?_)
    ((integrableOn_photonFluxImpact_norm_space hγ hb hk).mono_set fun _ h ↦ h.1)
  · exact hset ▸ measurableSet_closedBall.diff measurableSet_closedBall
  · exact hset ▸ (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top |>.ne
  · exact antitoneOn_photonFluxImpact hα hγ hk (hb.trans h.1) hR h.2

section Survival

variable {nucA nucB : Nucleus} {σNN τ : ℝ} (ρA : DensityProfile nucA) (ρB : DensityProfile nucB)

/-- The survival factor is bounded by one in absolute value. -/
private theorem abs_survivalFactor_le_one (hσ : 0 ≤ σNN) (b : Space 2) :
    |survivalFactor σNN ρA ρB b| ≤ 1 := by
  rw [abs_of_pos (survivalFactor_pos ρA ρB b)]
  exact survivalFactor_le_one ρA ρB hσ b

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
    (measurableSet_lt_norm bMin).inter (measurableSet_le measurable_norm measurable_const)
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
      (((integrableOn_photonFluxImpact_norm_space hγ hb hk).mono_set hsub).mul_const _) hmeas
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
    filter_upwards [ae_restrict_mem (measurableSet_lt_norm R)] with b hb'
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

/-- A flux bounded by the integrated point-source flux has an integrable product with the
real-photon cross section whenever the point-source flux does. -/
private theorem integrable_mul_of_abs_le_photonFlux {n : ℝ → ℝ} (hσT :
    AEStronglyMeasurable (fun k ↦ σT ⟨k, 0⟩) μ) (hn : AEStronglyMeasurable n μ)
    (hint : Integrable (fun k ↦ s.photonFlux α bMin k * σT ⟨k, 0⟩) μ)
    (hle : ∀ᵐ k ∂μ, |n k| ≤ s.photonFlux α bMin k) :
    Integrable (fun k ↦ n k * σT ⟨k, 0⟩) μ := by
  refine hint.mono (hn.mul hσT) ?_
  filter_upwards [hle] with k hk
  rw [norm_mul, norm_mul, norm_eq_abs (n k)]
  gcongr
  exact hk.trans (le_abs_self _)

/-- The integrand of the ultra-peripheral cross section for a probability `P` is integrable as soon
as that of the equivalent-photon cross section with the same minimum separation is. -/
theorem integrable_weightedPhotonFlux_mul (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hμ : ∀ᵐ k ∂μ, 0 < k) (hP : AEStronglyMeasurable P) (hP₀ : ∀ b, 0 ≤ P b)
    (hP₁ : ∀ b, P b ≤ 1) (hσT : AEStronglyMeasurable (fun k ↦ σT ⟨k, 0⟩) μ)
    (hint : Integrable (fun k ↦ s.photonFlux α bMin k * σT ⟨k, 0⟩) μ) :
    Integrable (fun k ↦ s.weightedPhotonFlux α bMin P k * σT ⟨k, 0⟩) μ := by
  refine integrable_mul_of_abs_le_photonFlux hσT (aestronglyMeasurable_weightedPhotonFlux hP)
    hint ?_
  filter_upwards [hμ] with k hk
  rw [abs_of_nonneg (weightedPhotonFlux_nonneg hα hk.le hP₀)]
  exact weightedPhotonFlux_le_photonFlux hα hγ hb hk hP₀ hP₁

/-- The impact-parameter flux at a separation `R > b_min` has an integrable product with the
real-photon cross section whenever the integrated flux with minimum separation `b_min` does. -/
theorem integrable_photonFluxImpact_mul (hα : 0 ≤ α) (hγ : 0 < s.gamma) (hb : 0 < bMin)
    (hbR : bMin < R) (hμ : ∀ᵐ k ∂μ, 0 < k) (hσT : AEStronglyMeasurable (fun k ↦ σT ⟨k, 0⟩) μ)
    (hint : Integrable (fun k ↦ s.photonFlux α bMin k * σT ⟨k, 0⟩) μ) :
    Integrable (fun k ↦ s.photonFluxImpact α R k * σT ⟨k, 0⟩) μ := by
  have hA : 0 < π * (R ^ 2 - bMin ^ 2) := mul_pos pi_pos (by nlinarith)
  have hN : AEStronglyMeasurable (fun k ↦ s.photonFluxImpact α R k) μ :=
    (measurable_photonFluxImpact.comp measurable_prodMk_left).aestronglyMeasurable
  -- The annulus between `b_min` and `R` has positive area `A`, and `A N(R, k) ≤ n(b_min, k)`.
  have hle : ∀ᵐ k ∂μ, |π * (R ^ 2 - bMin ^ 2) * s.photonFluxImpact α R k| ≤
      s.photonFlux α bMin k := by
    filter_upwards [hμ] with k hk
    rw [abs_of_nonneg (mul_nonneg hA.le (photonFluxImpact_nonneg hα hk.le))]
    have hn : 0 ≤ s.photonFlux α R k := by
      rw [← weightedPhotonFlux_one hγ (hb.trans hbR) hk]
      exact weightedPhotonFlux_nonneg hα hk.le fun _ ↦ zero_le_one
    linarith [mul_photonFluxImpact_le_photonFlux_sub_photonFlux hα hγ hb hbR.le hk]
  refine ((integrable_mul_of_abs_le_photonFlux hσT (hN.const_mul _) hint hle).const_mul
    (π * (R ^ 2 - bMin ^ 2))⁻¹).congr (.of_forall fun k ↦ ?_)
  simp only [mul_assoc]
  rw [← mul_assoc π, inv_mul_cancel_left₀ hA.ne']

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
    (hσT : AEStronglyMeasurable (fun k ↦ σT ⟨k, 0⟩) μ)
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
    (fun b ↦ (survivalFactor_pos ρA ρB b).le) (survivalFactor_le_one ρA ρB hσ) hσT hint
  -- The cut flux is the black-disk weighted flux, so it is integrable against `σT` as well.
  have hcut : Integrable (fun k ↦ s.photonFlux α R k * σT ⟨k, 0⟩) μ := by
    refine (integrable_weightedPhotonFlux_mul hα hγ hb hμ
      (measurable_blackDiskSurvival R).aestronglyMeasurable (fun _ ↦ blackDiskSurvival_nonneg)
      (fun _ ↦ blackDiskSurvival_le_one) hσT hint).congr ?_
    filter_upwards [hμ] with k hk
    rw [weightedPhotonFlux_blackDiskSurvival hγ hR hbR.le hk]
  have hedge : Integrable (fun k ↦ s.photonFluxImpact α R k * σT ⟨k, 0⟩) μ :=
    integrable_photonFluxImpact_mul hα hγ hb hbR hμ hσT hint
  have h₁ : Integrable (fun k ↦ (s.photonFlux α bMin k - s.photonFlux α R k) * |σT ⟨k, 0⟩|) μ := by
    refine (hint.sub hcut).norm.congr ?_
    filter_upwards [hμ] with k hk
    have hπ : 0 ≤ π * (R ^ 2 - bMin ^ 2) * s.photonFluxImpact α R k :=
      mul_nonneg (mul_nonneg pi_pos.le (by nlinarith)) (photonFluxImpact_nonneg hα hk.le)
    rw [Pi.sub_apply, ← sub_mul, norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg
      (hπ.trans (mul_photonFluxImpact_le_photonFlux_sub_photonFlux hα hγ hb hbR.le hk))]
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
