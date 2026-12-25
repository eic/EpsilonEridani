/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.DoubleSpin
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.PartonModel
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.PartonModel

/-!
# Leading-order spin-dependent neutral-current DIS

In the massless quark-parton model, the three exchanges in
`PolarizedNeutralCurrentStructureFunctions` have C-even helicity sums in `g₁` and C-odd helicity
differences in `g₅`. Their weights use the same squares and vector–axial interference products
as the spin-averaged `F₁` and `F₃`, with `g₅` using half the `F₃` weights.
The Dicus relation `g₄ = 2 x g₅` eliminates the longitudinal contribution to the target-helicity
difference. In the resulting difference, the photon and Z combine into effective vector and
axial quark couplings for each fixed beam helicity.

## References

* S. Navas et al. (Particle Data Group), *Review of Particle Physics* (2024), "Structure
  functions", §18.2.1, eq. (18.18) for the helicity-density weights and eq. (18.17) for the
  longitudinal combination.
-/

public section

noncomputable section

open scoped BigOperators

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Inclusive
open Particles.Parton (Species)
open Particles.Parton.PDF (Pdf chargeConj quarkAddAntiquark quarkSubAntiquark
  quarkAddAntiquark_chargeConj quarkSubAntiquark_chargeConj)
open Tensors.Longitudinal (FL_def)

variable {Flavor : Type} [Fintype Flavor]
variable (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings)
  (Δ : Pdf (Species Flavor)) (x Q2 : ℝ)

/-- The leading-order longitudinally polarized neutral-current input at `(x, Q2)`. The density
`Δ` is the signed helicity PDF of each species. Each `g₁` uses the corresponding `F₁` weights
on `Δq + Δqbar`. The two `g₅` fields use the vector–axial weights on `Δq - Δqbar` and the
two `g₄` fields use those same sums times `2 x`. -/
def polarizedNeutralCurrentStructureFunctionsLO : PolarizedNeutralCurrentStructureFunctions :=
  let gammaZG5 := ∑ i, e i * (c i).gA * quarkSubAntiquark Δ i x Q2
  let zBosonG5 := ∑ i, (c i).gV * (c i).gA * quarkSubAntiquark Δ i x Q2
  let H := neutralCurrentStructureFunctionsLO e c Δ x Q2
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
    Polarized.g1_partonModel, Particles.Parton.PDF.quarkAddAntiquark_apply]
  ring

/-- The photon–Z interference `g₁` has flavour weight `eᵢ g_Vᵢ`. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_gammaZG1 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG1 =
      ∑ i, e i * (c i).gV * quarkAddAntiquark Δ i x Q2 :=
  neutralCurrentStructureFunctionsLO_gammaZF1_eq e c Δ x Q2

/-- The photon–Z interference `g₅` has flavour weight `eᵢ g_Aᵢ` on the helicity differences. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_gammaZG5 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).gammaZG5 =
      ∑ i, e i * (c i).gA * quarkSubAntiquark Δ i x Q2 :=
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

/-- The pure-Z `g₅` has flavour weight `g_Vᵢ g_Aᵢ` on the helicity differences. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_zBosonG5 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG5 =
      ∑ i, (c i).gV * (c i).gA * quarkSubAntiquark Δ i x Q2 :=
  (rfl)

/-- The Dicus relation in the pure-Z channel. -/
@[simp]
theorem polarizedNeutralCurrentStructureFunctionsLO_zBosonG4 :
    (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG4 =
      2 * x * (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2).zBosonG5 :=
  (rfl)

/-- Exchanging the quark and antiquark helicity PDFs fixes the three `g₁` fields and negates
the `g₄` and `g₅` fields. -/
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
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG4,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG5,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG1,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG4,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG5,
    quarkAddAntiquark_chargeConj, quarkSubAntiquark_chargeConj, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

/-- The target-helicity difference at fixed beam helicity in the leading-order parton model.
For `κ = η (g_V^ℓ - λ g_A^ℓ)`, the effective quark couplings are
`vᵢ = q eᵢ + κ g_Vᵢ` and `aᵢ = κ g_Aᵢ`. The `Y₊` term weights the helicity difference
by `2 vᵢ aᵢ` and the `λ Y₋` term weights the helicity sum by `vᵢ² + aᵢ²`. -/
theorem neutralCurrentSpinDifference_polarizedNeutralCurrentStructureFunctionsLO
    (K y q η : ℝ) (ℓ : VectorAxialCouplings) (h : Bool) :
    let κ := η * ℓ.helicityCoupling h
    neutralCurrentSpinDifference K x Q2 y q η ℓ
        (polarizedNeutralCurrentStructureFunctionsLO e c Δ x Q2) h =
      -2 * (K / (x * Q2)) * x *
        (Yplus y * (∑ i, 2 * (q * e i + κ * (c i).gV) * (κ * (c i).gA) *
            quarkSubAntiquark Δ i x Q2)
          + helicitySign h * Yminus y * (∑ i, ((q * e i + κ * (c i).gV) ^ 2 +
            (κ * (c i).gA) ^ 2) * quarkAddAntiquark Δ i x Q2)) := by
  dsimp only
  rw [neutralCurrentSpinDifference_eq_FL, FL_def]
  simp only [polarizedNeutralCurrentStructureFunctionsLO_gammaZG4,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG4]
  -- Dicus cancels the longitudinal term before the remaining two weights are combined.
  have hgL (a b g g' : ℝ) :
      a * (2 * x * g) + b * (2 * x * g') - 2 * x * (a * g + b * g') = 0 := by ring
  rw [hgL, mul_zero, add_zero]
  simp only [polarizedNeutralCurrentStructureFunctionsLO_photonG1,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG1,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG1,
    polarizedNeutralCurrentStructureFunctionsLO_gammaZG5,
    polarizedNeutralCurrentStructureFunctionsLO_zBosonG5, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
