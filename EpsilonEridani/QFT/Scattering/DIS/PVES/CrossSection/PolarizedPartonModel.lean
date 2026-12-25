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
`F₃` weights, reversing the sign of the `g₅` formula in PDG eq. (18.18). At `x = 0` the weights
are evaluated directly because the spin-averaged implementation divides `x F₃` by `x`.
With the `-g₅` and `-g₄` slots of `neutralCurrentSpinDifference`, this sign gives the same
inelasticity dependence as the spin-averaged cross section in the matched-chirality quark channel.
The Dicus relation `g₄ = 2 x g₅` eliminates the longitudinal contribution to the target-helicity
difference. In the resulting difference, the photon and Z combine into effective vector and
axial quark couplings for each fixed beam helicity.

## References

* S. Navas et al. (Particle Data Group), *Review of Particle Physics* (2024),
  ["Structure functions"](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-structure-functions.pdf),
  eq. (18.18) for the helicity-density weights and eq. (18.17) for the longitudinal combination.
-/

public section

noncomputable section

open scoped BigOperators

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Inclusive
open Particles.Parton (Species)
open Particles.Parton.Species (antiquark)
open Particles.Parton.PDF (Pdf chargeConj quarkAddAntiquark quarkSubAntiquark
  quarkAddAntiquark_apply quarkSubAntiquark_apply quarkAddAntiquark_chargeConj
  quarkSubAntiquark_chargeConj)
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
  let gammaZG5 := if x = 0 then -(∑ i, e i * (c i).gA * quarkSubAntiquark Δ i x Q2)
    else -H.gammaZF3 / 2
  let zBosonG5 := if x = 0 then -(∑ i, (c i).gV * (c i).gA * quarkSubAntiquark Δ i x Q2)
    else -H.zBosonF3 / 2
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

/-- The interference `g₅` reuses `F₃` away from zero and evaluates the helicity weights at zero. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_gammaZG5 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG5 =
      if x = 0 then -(∑ i, e i * (c i).gA * quarkSubAntiquark Δ i x Q2)
      else -(neutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZF3 / 2 :=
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

/-- The pure-Z `g₅` reuses `F₃` away from zero and evaluates the helicity weights at zero. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_zBosonG5 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG5 =
      if x = 0 then -(∑ i, (c i).gV * (c i).gA * quarkSubAntiquark Δ i x Q2)
      else -(neutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonF3 / 2 :=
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
  rw [polarizedNeutralCurrentStructureFunctionsLO_gammaZG4,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG5,
    ← x_mul_neutralCurrentStructureFunctionsLO_gammaZF3 e c Δ x Q2]
  by_cases hx : x = 0
  · simp only [hx, mul_zero, zero_mul, neg_zero]
  · rw [ite_eq_right hx]
    ring

/-- The pure-Z `g₄` is minus the helicity-weighted `x F₃`, including at `x = 0`. -/
theorem polarizedNeutralCurrentStructureFunctionsLO_zBosonG4_eq_neg_xf3NCLO :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG4 =
      -xf3NCLO (fun i => (c i).gV) (fun i => (c i).gA) Δ x Q2 := by
  rw [polarizedNeutralCurrentStructureFunctionsLO_zBosonG4,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG5,
    ← x_mul_neutralCurrentStructureFunctionsLO_zBosonF3 e c Δ x Q2]
  by_cases hx : x = 0
  · simp only [hx, mul_zero, zero_mul, neg_zero]
  · rw [ite_eq_right hx]
    ring

/-- Exchanging the quark and antiquark helicity PDFs fixes the three `g₁` fields and negates
the `g₄` and `g₅` fields. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_chargeConj :
    polarizedNeutralCurrentStructureFunctionsLO e c (chargeConj Δ) x Q2 =
      (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).parityConj := by
  ext <;> simp only [PolarizedNeutralCurrentStructureFunctions.parityConj_photonG1,
    PolarizedNeutralCurrentStructureFunctions.parityConj_gammaZG1,
    PolarizedNeutralCurrentStructureFunctions.parityConj_gammaZG4,
    PolarizedNeutralCurrentStructureFunctions.parityConj_gammaZG5,
    PolarizedNeutralCurrentStructureFunctions.parityConj_zBosonG1,
    PolarizedNeutralCurrentStructureFunctions.parityConj_zBosonG4,
    PolarizedNeutralCurrentStructureFunctions.parityConj_zBosonG5,
    polarizedNeutralCurrentStructureFunctionsLO_photonG1,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG1,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG4_eq_neg_xf3NCLO,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG5,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG1,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG4_eq_neg_xf3NCLO,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG5,
    quarkAddAntiquark_chargeConj, quarkSubAntiquark_chargeConj, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib, neg_ite, neutralCurrentStructureFunctionsLO_gammaZF3,
    neutralCurrentStructureFunctionsLO_zBosonF3, xf3NCLO_chargeConj, neg_div, neg_neg]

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

/-- When only the quark channel matching the beam helicity couples, and the antiquark helicity
densities vanish, the target-helicity difference is `-2 λ` times the spin-averaged cross section
evaluated on the same signed densities. The surviving channel is independent of `y`. -/
theorem neutralCurrentSpinDifference_of_matchedChiral_of_antiquark_eq_zero
    (K y q η : ℝ) (ℓ : VectorAxialCouplings) (h : Bool)
    (hMatched : ∀ i, q * e i + (η * ℓ.helicityCoupling h) * (c i).gV =
      -helicitySign h * ((η * ℓ.helicityCoupling h) * (c i).gA))
    (hAntiquark : ∀ i, Δ (antiquark i) x Q2 = 0) :
    neutralCurrentSpinDifference K x Q2 y q η ℓ
        (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2) h =
      -2 * helicitySign h * neutralCurrent K 0 x Q2 y q η ℓ
        (neutralCurrentStructureFunctionsLO e c Δ x Q2) h := by
  have hOpposite i :
      chiralNeutralCurrentAmplitudeFactor q (e i) η ℓ (c i) h (!h) = 0 := by
    rw [chiralNeutralCurrentAmplitudeFactor_def, (c i).helicityCoupling_def, helicitySign_not]
    linear_combination hMatched i
  have hCoupled i :
      chiralNeutralCurrentAmplitudeFactor q (e i) η ℓ (c i) h h =
        -2 * helicitySign h * ((η * ℓ.helicityCoupling h) * (c i).gA) := by
    rw [chiralNeutralCurrentAmplitudeFactor_def, (c i).helicityCoupling_def]
    linear_combination hMatched i
  rw [neutralCurrentSpinDifference_polarizedNeutralCurrentStructureFunctionsLO,
    neutralCurrent_eq_sum_chiralTermLO, Finset.sum_eq_single h]
  · simp only [neutralCurrentChiralTermLO_def, hCoupled, hMatched,
      mul_pow, neg_sq, helicitySign_sq, mul_one, one_mul, quarkAddAntiquark_apply,
      quarkSubAntiquark_apply, hAntiquark, add_zero, sub_zero, mul_zero, zero_mul,
      zero_pow (by decide : 2 ≠ 0), zero_div, ite_true,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Yplus_def, Yminus_def]
    ring
  · intro r _ hr
    simp [Bool.eq_not_of_ne hr, neutralCurrentChiralTermLO_def, hOpposite]
  · simp

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
