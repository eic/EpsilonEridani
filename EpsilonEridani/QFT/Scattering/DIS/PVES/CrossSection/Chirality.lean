/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.PartonModel

/-!
# Chiral channels of the neutral-current DIS cross section

In the massless leading-order parton model on an unpolarised target, the photon and `Z`
exchange amplitudes in a fixed lepton/quark chiral channel add coherently. Relative to the
photon propagator the coupling factor is `q eᵢ + η c_ℓ cᵢ`, where `q` and `eᵢ` are the electric
charges and each `c` is the appropriate `2 g_L` or `2 g_R`. The unpolarised quark density is
shared equally by the two chiralities. At zero target mass, the kinematic weights for quarks
are `1` for equal chiralities and `(1-y)²` for opposite chiralities. Antiquarks have the
opposite helicity for the same field chirality, hence their weights are interchanged.

`neutralCurrentChiralTermLO` allows the same target-mass kinematic term as the inclusive
cross-section bracket. This gives an algebraic identity also when that term is retained with
Callan–Gross structure functions. The weighted sum of the quark and antiquark densities of one
flavour is `chiralWeightedDensityLO`, with the weights `Inclusive.partonAngularWeight`. No
dynamical target-mass correction to the parton densities is included.

The sum over quark chiralities at fixed beam helicity reproduces the three-exchange
structure-function formula evaluated using `neutralCurrentStructureFunctionsLO`.

For a beam without electric charge only `Z` exchange contributes to the channels
(`neutralCurrentChiralTermLO_charge_zero_zPhotonRatio`). The neutrino and antineutrino cross
sections built from them are in `CrossSection.Neutrino.PartonModel`.

## References

* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford (2004), chapter 3.
* Particle Data Group, *Electroweak model and constraints on new physics*.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Inclusive
open Particles.Parton (Species)
open Particles.Parton.Species (quark antiquark)
open Particles.Parton.PDF (Pdf quarkAddAntiquark quarkAddAntiquark_apply)

/-- The coefficient of the massless lepton-quark scattering amplitude relative to the photon
propagator, in the channel with lepton helicity `h` and quark chirality `r`. The latter refers
to the quark field, including when it creates an antiquark. -/
def chiralNeutralCurrentAmplitudeFactor (q e η : ℝ) (ℓ c : VectorAxialCouplings)
    (h r : Bool) : ℝ :=
  q * e + η * ℓ.helicityCoupling h * c.helicityCoupling r

/-- The chiral amplitude factor in terms of the two exchange couplings. -/
lemma chiralNeutralCurrentAmplitudeFactor_def (q e η : ℝ) (ℓ c : VectorAxialCouplings)
    (h r : Bool) :
    chiralNeutralCurrentAmplitudeFactor q e η ℓ c h r =
      q * e + η * ℓ.helicityCoupling h * c.helicityCoupling r := (rfl)

/-- Without `Z` exchange, the chiral amplitude factor reduces to the photon coupling. -/
@[simp]
lemma chiralNeutralCurrentAmplitudeFactor_eta_zero (q e : ℝ) (ℓ c : VectorAxialCouplings)
    (h r : Bool) : chiralNeutralCurrentAmplitudeFactor q e 0 ℓ c h r = q * e := by
  simp [chiralNeutralCurrentAmplitudeFactor_def]

/-- At zero beam charge, the chiral amplitude factor reduces to the `Z` coupling. -/
@[simp]
lemma chiralNeutralCurrentAmplitudeFactor_charge_zero (e η : ℝ) (ℓ c : VectorAxialCouplings)
    (h r : Bool) : chiralNeutralCurrentAmplitudeFactor 0 e η ℓ c h r =
      η * ℓ.helicityCoupling h * c.helicityCoupling r := by
  simp [chiralNeutralCurrentAmplitudeFactor_def]

/-- The quark and antiquark densities of flavour `i`, each multiplied by its kinematic weight, for
beam helicity `h` and quark field chirality `r`. The weight is `Inclusive.partonAngularWeight`. The
helicity of a quark is its chirality `r`, and that of an antiquark is the opposite one. -/
def chiralWeightedDensityLO {Flavor : Type} (M x Q2 y : ℝ) (f : Pdf (Species Flavor)) (h r : Bool)
    (i : Flavor) : ℝ :=
  partonAngularWeight M x Q2 y (h == r) * f (quark i) x Q2 +
    partonAngularWeight M x Q2 y (h != r) * f (antiquark i) x Q2

/-- The weighted quark and antiquark densities unfolded. -/
lemma chiralWeightedDensityLO_def {Flavor : Type} (M x Q2 y : ℝ) (f : Pdf (Species Flavor))
    (h r : Bool) (i : Flavor) :
    chiralWeightedDensityLO M x Q2 y f h r i =
      partonAngularWeight M x Q2 y (h == r) * f (quark i) x Q2 +
        partonAngularWeight M x Q2 y (h != r) * f (antiquark i) x Q2 :=
  (rfl)

/-- The kinematic weights are unchanged when the beam helicity and the quark chirality are both
reversed. -/
@[simp]
lemma chiralWeightedDensityLO_not_not {Flavor : Type} (M x Q2 y : ℝ) (f : Pdf (Species Flavor))
    (h r : Bool) (i : Flavor) :
    chiralWeightedDensityLO M x Q2 y f (!h) (!r) i = chiralWeightedDensityLO M x Q2 y f h r i := by
  cases h <;> cases r <;> simp [chiralWeightedDensityLO_def]

variable {Flavor : Type} [Fintype Flavor]

/-- The contribution to `d²σ/dx dQ²` from beam helicity `h` and quark field chirality `r`
in the leading-order parton model. The same coefficient multiplies quarks and antiquarks,
with interchanged kinematic weights. The unpolarised target spin average cancels the factor
of two in the fixed-channel angular bracket. -/
def neutralCurrentChiralTermLO (K M x Q2 y q η : ℝ) (ℓ : VectorAxialCouplings)
    (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor))
    (h r : Bool) : ℝ :=
  K / (x * Q2) * (x * ∑ i, (chiralNeutralCurrentAmplitudeFactor q (e i) η ℓ (c i) h r) ^ 2 *
    chiralWeightedDensityLO M x Q2 y f h r i)

/-- The angular-weighted flavour sum defining the chiral channel. -/
lemma neutralCurrentChiralTermLO_def (K M x Q2 y q η : ℝ) (ℓ : VectorAxialCouplings)
    (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor))
    (h r : Bool) :
    neutralCurrentChiralTermLO K M x Q2 y q η ℓ e c f h r =
      K / (x * Q2) * (x * ∑ i, (chiralNeutralCurrentAmplitudeFactor q (e i) η ℓ (c i) h r) ^ 2 *
        chiralWeightedDensityLO M x Q2 y f h r i) := (rfl)

/-- Summing the two quark field chiralities at fixed beam helicity recovers the neutral-current
cross section evaluated on the leading-order parton-model structure functions. -/
theorem neutralCurrent_eq_sum_chiralTermLO (K M x Q2 y q η : ℝ)
    (ℓ : VectorAxialCouplings) (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (h : Bool) :
    neutralCurrent K M x Q2 y q η ℓ (neutralCurrentStructureFunctionsLO e c f x Q2) h =
      ∑ r : Bool, neutralCurrentChiralTermLO K M x Q2 y q η ℓ e c f h r := by
  rw [neutralCurrent_def, dSigmaDxDQ2_def, crossSectionBracket_def, Fintype.sum_bool]
  simp only [neutralCurrentChiralTermLO_def, ← mul_add]
  congr 1
  -- Use the weighted odd structure functions directly, including at the totalised value x = 0.
  rw [mul_add x, mul_left_comm x (q * (η * ℓ.helicityCoupling h)),
    mul_left_comm x ((η * ℓ.helicityCoupling h) ^ 2),
    x_mul_neutralCurrentStructureFunctionsLO_gammaZF3,
    x_mul_neutralCurrentStructureFunctionsLO_zBosonF3]
  -- Collect the three exchange terms into a single flavour sum before comparing channels.
  simp only [neutralCurrentStructureFunctionsLO_photonF1,
    neutralCurrentStructureFunctionsLO_photonF2,
    neutralCurrentStructureFunctionsLO_gammaZF1_eq, neutralCurrentStructureFunctionsLO_gammaZF2_eq,
    neutralCurrentStructureFunctionsLO_zBosonF1_eq, neutralCurrentStructureFunctionsLO_zBosonF2_eq,
    chiralNeutralCurrentAmplitudeFactor_def, chiralWeightedDensityLO_def, f1LO_def, f2LO_def,
    xf3NCLO_def, quarkAddAntiquark_apply]
  simp only [div_eq_mul_inv, mul_add, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  -- At each flavour the two squares give the even coupling sum and odd coupling difference.
  cases h <;>
    simp [partonAngularWeight_def, VectorAxialCouplings.helicityCoupling_def, Yminus_def] <;> ring

section

variable (K M x Q2 y q η : ℝ) (ℓ : VectorAxialCouplings)
    (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor))

/-- The neutral-current cross section averaged over beam helicities is the sum of all four
lepton/quark chiral channels with the incident-lepton spin average `1/2`. -/
theorem neutralCurrent_true_add_false_div_two_eq_sum_chiralTermLO :
    let H := neutralCurrentStructureFunctionsLO e c f x Q2
    (neutralCurrent K M x Q2 y q η ℓ H true + neutralCurrent K M x Q2 y q η ℓ H false) / 2 =
      (∑ h : Bool, ∑ r : Bool, neutralCurrentChiralTermLO K M x Q2 y q η ℓ e c f h r) / 2 := by
  simp only [neutralCurrent_eq_sum_chiralTermLO, Fintype.sum_bool]

/-- The difference of the right- and left-handed lepton channels receives exactly the
helicity differences of the photon-`Z` interference and pure-`Z` terms. The pure-photon
term cancels, including its target-mass kinematic factor. -/
theorem sum_chiralTermLO_true_sub_false :
    let H := neutralCurrentStructureFunctionsLO e c f x Q2
    (∑ r : Bool, neutralCurrentChiralTermLO K M x Q2 y q η ℓ e c f true r) -
      (∑ r : Bool, neutralCurrentChiralTermLO K M x Q2 y q η ℓ e c f false r) =
      (gammaZTerm K M x Q2 y q η ℓ true H.gammaZF1 H.gammaZF2 H.gammaZF3 -
        gammaZTerm K M x Q2 y q η ℓ false H.gammaZF1 H.gammaZF2 H.gammaZF3) +
      (zBosonTerm K M x Q2 y η ℓ true H.zBosonF1 H.zBosonF2 H.zBosonF3 -
        zBosonTerm K M x Q2 y η ℓ false H.zBosonF1 H.zBosonF2 H.zBosonF3) := by
  dsimp only
  rw [← neutralCurrent_eq_sum_chiralTermLO, ← neutralCurrent_eq_sum_chiralTermLO,
    neutralCurrent_true_sub_false]

end

/-!
## Beams without electric charge
-/

section NeutralBeam

variable (α GF mZ M x Q2 y : ℝ) (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings)
  (f : Pdf (Species Flavor))

/-- **A chiral channel of a neutral beam.** At zero beam charge, the photon flux factor `2π α² / Q²`
and the tree-level ratio `Electroweak.zPhotonRatio`, with `α`, `x` and `Q²` nonzero, the
fine-structure constant and the quark charges `e` drop out of a chiral channel. -/
theorem neutralCurrentChiralTermLO_charge_zero_zPhotonRatio (ℓ : VectorAxialCouplings) (h r : Bool)
    (hα : α ≠ 0) (hx : x ≠ 0) (hQ : Q2 ≠ 0) :
    neutralCurrentChiralTermLO (2 * Real.pi * α ^ 2 / Q2) M x Q2 y 0 (zPhotonRatio α GF mZ Q2)
        ℓ e c f h r =
      GF ^ 2 / (4 * Real.pi) * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 * ℓ.helicityCoupling h ^ 2 *
        ∑ i, (c i).helicityCoupling r ^ 2 * chiralWeightedDensityLO M x Q2 y f h r i := by
  have hflux : 2 * Real.pi * α ^ 2 / Q2 / (x * Q2) * x = 2 * Real.pi * α ^ 2 / Q2 ^ 2 := by
    field_simp
  rw [neutralCurrentChiralTermLO_def, ← mul_assoc, hflux,
    ← two_mul_pi_mul_sq_div_sq_mul_zPhotonRatio_sq α GF mZ Q2 hα hQ]
  simp only [chiralNeutralCurrentAmplitudeFactor_charge_zero, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end NeutralBeam


end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
