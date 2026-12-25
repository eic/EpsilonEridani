/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.DoubleSpin
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.Chirality
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.PartonModel

/-!
# Leading-order spin-dependent neutral-current DIS

In the massless quark-parton model, the three exchanges in
`PolarizedNeutralCurrentStructureFunctions` have C-even helicity sums in `g₁` and C-odd helicity
differences in `g₅`. The `g₅` fields use minus half the `neutralCurrentStructureFunctionsLO`
`F₃` weights, reversing the sign of the `g₅` formula in PDG eq. (18.18). The flavour sums
give the same formula at every `x`, including zero. With the `-g₅` and `-g₄` slots of
`neutralCurrentSpinDifference`, this sign gives the angular weights of the spin-averaged
chiral channels, with opposite helicity signs for quarks and antiquarks of the same field chirality.
The Dicus relation `g₄ = 2 x g₅` eliminates the longitudinal contribution to the target-helicity
difference. In the resulting difference, the photon and Z combine into effective vector and
axial quark couplings for each fixed beam helicity.

## References

* S. Navas et al. (Particle Data Group), *Review of Particle Physics* (2024),
  ["Structure functions"](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-structure-functions.pdf),
  eq. (18.18) for the helicity-density weights and eq. (18.17) for the longitudinal combination.
* D. A. Dicus, [Phys. Rev. D **5** (1972) 1367](https://doi.org/10.1103/PhysRevD.5.1367),
  for the relation `g₄ = 2 x g₅`.
-/

public section

noncomputable section

open scoped BigOperators

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Inclusive
open Particles.Parton (Species)
open Particles.Parton.Species (quark antiquark)
open Particles.Parton.PDF (Pdf chargeConj quarkAddAntiquark quarkSubAntiquark
  quarkAddAntiquark_apply quarkSubAntiquark_apply weight weight_apply)
open Tensors.Longitudinal (IsCallanGross isCallanGross_iff)

variable {Flavor : Type} [Fintype Flavor]
variable (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings)
  (Δ : Pdf (Species Flavor)) (x Q2 : ℝ)

/-- The leading-order longitudinally polarized neutral-current input at `(x, Q2)`. The density
`Δ` is the signed helicity PDF of each species. Each `g₁` uses the corresponding `F₁` weights
on `Δq + Δqbar`. The two `g₅` fields use the negative vector–axial weights on `Δq - Δqbar`
in the convention of `neutralCurrentSpinDifference`. The two `g₄` fields are `2 x g₅`. -/
def polarizedNeutralCurrentStructureFunctionsLO : PolarizedNeutralCurrentStructureFunctions :=
  let H := neutralCurrentStructureFunctionsLO e c Δ x Q2
  let gammaZG5 := -(∑ i, e i * (c i).gA * quarkSubAntiquark Δ i x Q2)
  let zBosonG5 := -(∑ i, (c i).gV * (c i).gA * quarkSubAntiquark Δ i x Q2)
  { photonG1 := (Polarized.partonModel e Δ).g1 x Q2
    gammaZG1 := H.gammaZF1
    gammaZG4 := 2 * x * gammaZG5
    gammaZG5 := gammaZG5
    zBosonG1 := H.zBosonF1
    zBosonG4 := 2 * x * zBosonG5
    zBosonG5 := zBosonG5 }

/-- The electromagnetic `g₁` agrees with the existing polarized parton model. -/
theorem polarizedNeutralCurrentStructureFunctionsLO_photonG1_eq_partonModel :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).photonG1 =
      (Polarized.partonModel e Δ).g1 x Q2 :=
  (rfl)

/-- The electromagnetic `g₁` is the charge-square weighted helicity sum divided by two. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_photonG1 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).photonG1 =
      (∑ i, e i ^ 2 * quarkAddAntiquark Δ i x Q2) / 2 := by
  simp only [polarizedNeutralCurrentStructureFunctionsLO_photonG1_eq_partonModel,
    Polarized.g1_partonModel, quarkAddAntiquark_apply]
  ring

/-- The photon–Z interference `g₁` has flavour weight `eᵢ g_Vᵢ`. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_gammaZG1 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG1 =
      ∑ i, e i * (c i).gV * quarkAddAntiquark Δ i x Q2 :=
  neutralCurrentStructureFunctionsLO_gammaZF1_eq e c Δ x Q2

/-- The interference `g₅` weights helicity differences by `-eᵢ g_Aᵢ`. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_gammaZG5 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG5 =
      -(∑ i, e i * (c i).gA * quarkSubAntiquark Δ i x Q2) :=
  (rfl)

/-- The Dicus relation in the photon–Z interference channel. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_gammaZG4 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG4 =
      2 * x * (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG5 :=
  (rfl)

/-- The pure-Z `g₁` has flavour weight `(g_Vᵢ² + g_Aᵢ²)/2`. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_zBosonG1 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG1 =
      ∑ i, ((c i).gV ^ 2 + (c i).gA ^ 2) / 2 * quarkAddAntiquark Δ i x Q2 :=
  neutralCurrentStructureFunctionsLO_zBosonF1_eq e c Δ x Q2

/-- The pure-Z `g₅` weights helicity differences by `-g_Vᵢ g_Aᵢ`. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_zBosonG5 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG5 =
      -(∑ i, (c i).gV * (c i).gA * quarkSubAntiquark Δ i x Q2) :=
  (rfl)

/-- The Dicus relation in the pure-Z channel. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_zBosonG4 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG4 =
      2 * x * (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG5 :=
  (rfl)

/-- The interference `g₅, g₄` pair has vanishing longitudinal structure function. -/
theorem isCallanGross_polarizedNeutralCurrentStructureFunctionsLO_gammaZ :
    IsCallanGross x (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG5
      (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG4 :=
  (isCallanGross_iff _ _ _).mpr (polarizedNeutralCurrentStructureFunctionsLO_gammaZG4 e c Δ x Q2)

/-- The pure-Z `g₅, g₄` pair has vanishing longitudinal structure function. -/
theorem isCallanGross_polarizedNeutralCurrentStructureFunctionsLO_zBoson :
    IsCallanGross x (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG5
      (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG4 :=
  (isCallanGross_iff _ _ _).mpr (polarizedNeutralCurrentStructureFunctionsLO_zBosonG4 e c Δ x Q2)

/-- The interference `g₄` is minus the helicity-weighted `x F₃`, including at `x = 0`. -/
theorem polarizedNeutralCurrentStructureFunctionsLO_gammaZG4_eq_neg_xf3NCLO :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG4 =
      -xf3NCLO e (fun i => (c i).gA) Δ x Q2 := by
  simp only [polarizedNeutralCurrentStructureFunctionsLO_gammaZG4,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG5, xf3NCLO_def,
    quarkSubAntiquark_apply, mul_neg, neg_inj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The pure-Z `g₄` is minus the helicity-weighted `x F₃`, including at `x = 0`. -/
theorem polarizedNeutralCurrentStructureFunctionsLO_zBosonG4_eq_neg_xf3NCLO :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG4 =
      -xf3NCLO (fun i => (c i).gV) (fun i => (c i).gA) Δ x Q2 := by
  simp only [polarizedNeutralCurrentStructureFunctionsLO_zBosonG4,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG5, xf3NCLO_def,
    quarkSubAntiquark_apply, mul_neg, neg_inj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- At nonzero `x`, the interference `g₅` is minus half the interference `F₃`
evaluated on the helicity PDFs. -/
theorem polarizedNeutralCurrentStructureFunctionsLO_gammaZG5_eq_neg_gammaZF3_div_two
    (hx : x ≠ 0) :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG5 =
      -(neutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZF3 / 2 := by
  apply mul_left_cancel₀ hx
  rw [← mul_div_assoc, mul_neg, x_mul_neutralCurrentStructureFunctionsLO_gammaZF3,
    ← polarizedNeutralCurrentStructureFunctionsLO_gammaZG4_eq_neg_xf3NCLO,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG4]
  ring

/-- At nonzero `x`, the pure-Z `g₅` is minus half the pure-Z `F₃`
evaluated on the helicity PDFs. -/
theorem polarizedNeutralCurrentStructureFunctionsLO_zBosonG5_eq_neg_zBosonF3_div_two
    (hx : x ≠ 0) :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG5 =
      -(neutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonF3 / 2 := by
  apply mul_left_cancel₀ hx
  rw [← mul_div_assoc, mul_neg, x_mul_neutralCurrentStructureFunctionsLO_zBosonF3,
    ← polarizedNeutralCurrentStructureFunctionsLO_zBosonG4_eq_neg_xf3NCLO,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG4]
  ring

/-- Exchanging the quark and antiquark helicity PDFs fixes the three `g₁` fields and negates
the `g₄` and `g₅` fields. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_chargeConj :
    polarizedNeutralCurrentStructureFunctionsLO e c (chargeConj Δ) x Q2 =
      (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).parityConj := by
  ext <;> simp [-quarkAddAntiquark_apply, -quarkSubAntiquark_apply, Finset.sum_neg_distrib]

/-- The target-helicity difference at fixed beam helicity in the leading-order parton model.
For `κ = η (g_V^ℓ - λ g_A^ℓ)`, the effective quark couplings are
`vᵢ = q eᵢ + κ g_Vᵢ` and `aᵢ = κ g_Aᵢ`. Inside the common factor `-2 (K / (x Q²)) x`,
the `λ Y₋` term weights the helicity sum by `vᵢ² + aᵢ²` and the `Y₊` term weights the
helicity difference by `-2 vᵢ aᵢ`. -/
theorem neutralCurrentSpinDifference_polarizedNeutralCurrentStructureFunctionsLO
    (K y q η : ℝ) (ℓ : VectorAxialCouplings) (h : Bool) :
    let κ := η * ℓ.helicityCoupling h
    neutralCurrentSpinDifference K x Q2 y q η ℓ
        (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2) h =
      -2 * (K / (x * Q2)) * x *
        (helicitySign h * Yminus y * (∑ i, ((q * e i + κ * (c i).gV) ^ 2 +
            (κ * (c i).gA) ^ 2) * quarkAddAntiquark Δ i x Q2)
          - Yplus y * (∑ i, 2 * (q * e i + κ * (c i).gV) * (κ * (c i).gA) *
            quarkSubAntiquark Δ i x Q2)) := by
  dsimp only
  rw [neutralCurrentSpinDifference_of_isCallanGross K x Q2 y q η ℓ _ h
    (isCallanGross_polarizedNeutralCurrentStructureFunctionsLO_gammaZ e c Δ x Q2)
    (isCallanGross_polarizedNeutralCurrentStructureFunctionsLO_zBoson e c Δ x Q2)]
  simp only [polarizedNeutralCurrentStructureFunctionsLO_photonG1,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG1,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG1,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG4_eq_neg_xf3NCLO,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG4_eq_neg_xf3NCLO, xf3NCLO_def,
    quarkSubAntiquark_apply, ← Finset.sum_neg_distrib,
    Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- At fixed beam helicity, the target-helicity difference is `-2` times the sum of the
chiral terms weighted by the quark helicity sign. Each antiquark density is negated because
the antiquark created by the same quark field has opposite helicity. -/
theorem neutralCurrentSpinDifference_eq_sum_chiralTermLO
    (K y q η : ℝ) (ℓ : VectorAxialCouplings) (h : Bool) :
    let signedDensity := weight (fun | antiquark _ => -1 | _ => 1) Δ
    neutralCurrentSpinDifference K x Q2 y q η ℓ
        (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2) h =
      -2 * ∑ r : Bool, helicitySign r *
        neutralCurrentChiralTermLO K 0 x Q2 y q η ℓ e c signedDensity h r := by
  dsimp only
  rw [neutralCurrentSpinDifference_polarizedNeutralCurrentStructureFunctionsLO, Fintype.sum_bool]
  simp only [neutralCurrentChiralTermLO_def, chiralNeutralCurrentAmplitudeFactor_def,
    weight_apply, quarkAddAntiquark_apply, quarkSubAntiquark_apply, one_mul, neg_one_mul,
    zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, sub_zero, mul_add, mul_sub,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  -- Compare the two chiral squares at a single flavour for each beam helicity.
  cases h <;> simp [VectorAxialCouplings.helicityCoupling_def, Yplus_def, Yminus_def] <;> ring

/-- If the opposite-chirality amplitude factors and the antiquark helicity densities vanish,
the target-helicity difference is `-2 λ` times the spin-averaged cross section evaluated on the
same signed densities. -/
theorem neutralCurrentSpinDifference_eq_mul_neutralCurrent_of_chiralAmplitudeFactor_eq_zero
    (K y q η : ℝ) (ℓ : VectorAxialCouplings) (h : Bool)
    (hOpposite : ∀ i, chiralNeutralCurrentAmplitudeFactor q (e i) η ℓ (c i) h (!h) = 0)
    (hAntiquark : ∀ i, Δ (antiquark i) x Q2 = 0) :
    neutralCurrentSpinDifference K x Q2 y q η ℓ
        (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2) h =
      -2 * helicitySign h * neutralCurrent K 0 x Q2 y q η ℓ
        (neutralCurrentStructureFunctionsLO e c Δ x Q2) h := by
  rw [neutralCurrentSpinDifference_eq_sum_chiralTermLO, neutralCurrent_eq_sum_chiralTermLO,
    Fintype.sum_bool, Fintype.sum_bool]
  cases h <;> simp_all [neutralCurrentChiralTermLO_def]

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
