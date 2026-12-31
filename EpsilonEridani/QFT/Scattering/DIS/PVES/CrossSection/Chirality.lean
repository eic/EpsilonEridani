/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.LeptonBeam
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
flavour is `chiralWeightedDensityLO`. No dynamical target-mass correction to the parton densities
is included.

The sum over quark chiralities at fixed beam helicity reproduces the three-exchange
structure-function formula evaluated using `neutralCurrentStructureFunctionsLO`.

A neutrino has no electric charge, so only `Z` exchange contributes to its channels. When `α`, `x`
and `Q²` are nonzero, the cross section of a left-handed neutrino is
`G_F²/π (M_Z²/(M_Z²+Q²))² Σᵢ (g_{L,i}² (w qᵢ + w' qbarᵢ) + g_{R,i}² (w' qᵢ + w qbarᵢ))`, with
`w = 1 - μ`, `w' = (1-y)² - μ` and the target-mass term `μ = M² x² y² / Q²`
(`leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false`). For a right-handed
antineutrino `w` and `w'` are exchanged
(`antileptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_true`). The opposite helicities
have no neutral-current cross section.

## References

* R. Gandhi, C. Quigg, M. H. Reno and I. Sarcevic, *Neutrino interactions at ultrahigh energies*,
  Phys. Rev. D **58** (1998) 093009, arXiv:hep-ph/9807264, for the neutrino cross sections.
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
beam helicity `h` and quark field chirality `r`. With `μ = M² x² y² / Q²`, the quark density has the
weight `1 - μ` for `h = r` and `(1-y)² - μ` for `h ≠ r`, and the antiquark density has the other
weight. -/
def chiralWeightedDensityLO {Flavor : Type} (M x Q2 y : ℝ) (f : Pdf (Species Flavor)) (h r : Bool)
    (i : Flavor) : ℝ :=
  ((if h = r then 1 else (1 - y) ^ 2) - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (quark i) x Q2 +
    ((if h = r then (1 - y) ^ 2 else 1) - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (antiquark i) x Q2

/-- The weighted quark and antiquark densities unfolded. -/
lemma chiralWeightedDensityLO_def {Flavor : Type} (M x Q2 y : ℝ) (f : Pdf (Species Flavor))
    (h r : Bool) (i : Flavor) :
    chiralWeightedDensityLO M x Q2 y f h r i =
      ((if h = r then 1 else (1 - y) ^ 2) - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (quark i) x Q2 +
        ((if h = r then (1 - y) ^ 2 else 1) - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (antiquark i) x Q2 :=
  (rfl)

/-- The kinematic weights are unchanged when the beam helicity and the quark chirality are both
reversed. -/
@[simp]
lemma chiralWeightedDensityLO_not_not {Flavor : Type} (M x Q2 y : ℝ) (f : Pdf (Species Flavor))
    (h r : Bool) (i : Flavor) :
    chiralWeightedDensityLO M x Q2 y f (!h) (!r) i = chiralWeightedDensityLO M x Q2 y f h r i := by
  simp only [chiralWeightedDensityLO_def, Bool.not_inj_iff]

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
  cases h <;> simp [VectorAxialCouplings.helicityCoupling_def, Yminus_def] <;> ring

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
## Neutrino and antineutrino beams
-/

section Neutrino

variable (α GF mZ s2 M x Q2 y : ℝ) (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings)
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

/-- **The leading-order neutrino cross section.** On the leading-order structure functions of a
target with parton densities `f` and quark couplings `c`, for nonzero `α`, `x` and `Q²`, a
left-handed neutrino has the neutral-current cross section
`G_F²/π (M_Z²/(M_Z²+Q²))² Σᵢ (g_{L,i}² (w qᵢ + w' qbarᵢ) + g_{R,i}² (w' qᵢ + w qbarᵢ))`, with
`w = 1 - μ`, `w' = (1-y)² - μ` and `μ = M² x² y² / Q²`. The two weighted sums of densities are
`chiralWeightedDensityLO` at the quark chiralities `L` and `R`. The quark charges `e` do not
enter. -/
theorem leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false (hα : α ≠ 0)
    (hx : x ≠ 0) (hQ : Q2 ≠ 0) :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y (neutralCurrentStructureFunctionsLO e c f x Q2)
        false 0 =
      GF ^ 2 / Real.pi * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        ∑ i, ((c i).gL ^ 2 * chiralWeightedDensityLO M x Q2 y f false false i +
          (c i).gR ^ 2 * chiralWeightedDensityLO M x Q2 y f false true i) := by
  rw [leptonNeutralCurrent_zero_eq_neutralCurrent, neutralCurrent_eq_sum_chiralTermLO]
  simp only [Fintype.sum_bool,
    neutralCurrentChiralTermLO_charge_zero_zPhotonRatio (hα := hα) (hx := hx) (hQ := hQ),
    VectorAxialCouplings.helicityCoupling_true, VectorAxialCouplings.helicityCoupling_false,
    VectorAxialCouplings.gL_def { gV := 1 / 2, gA := 1 / 2 }, ← mul_add,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The leading-order antineutrino cross section.** For a right-handed antineutrino, under the
same hypotheses, the weights `w = 1 - μ` and `w' = (1-y)² - μ` of
`leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false` are exchanged. -/
theorem antileptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_true (hα : α ≠ 0)
    (hx : x ≠ 0) (hQ : Q2 ≠ 0) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y (neutralCurrentStructureFunctionsLO e c f x Q2)
        true 0 =
      GF ^ 2 / Real.pi * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        ∑ i, ((c i).gL ^ 2 * chiralWeightedDensityLO M x Q2 y f true false i +
          (c i).gR ^ 2 * chiralWeightedDensityLO M x Q2 y f true true i) := by
  -- This is the neutrino formula at the parity-conjugate quark couplings, which exchange `g_L`
  -- and `g_R`.
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not, Bool.not_true,
    neutralCurrentStructureFunctionsLO_parityConj,
    leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false (hα := hα)
      (hx := hx) (hQ := hQ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [VectorAxialCouplings.parityConj_gL, VectorAxialCouplings.parityConj_gR, add_comm,
    ← chiralWeightedDensityLO_not_not M x Q2 y f false true,
    ← chiralWeightedDensityLO_not_not M x Q2 y f false false,
    Bool.not_true, Bool.not_false]

end Neutrino

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
