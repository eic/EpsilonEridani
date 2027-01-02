/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.NeutralCurrent
public import EpsilonEridani.QFT.Scattering.DIS.NeutralCurrent

/-!
# Leading-order neutral-current DIS structure functions

The unpolarised quark-parton model supplies the photon, photon-`Z` interference and pure-`Z`
structure functions of `NeutralCurrentStructureFunctions` from the existing `DIS.f1LO`,
`DIS.f2LO` and `DIS.xf3NCLO`. The even interference weights include both orderings of the
currents, and the odd functions use the valence-density formula for `xF₃`.
The interference pair, like the photon pair, obeys the Callan-Gross relation
(`isCallanGross_neutralCurrentStructureFunctionsLO_gammaZ`), so on these structure functions the
parity-even brackets of the photon and interference terms are `x P` times flavour sums of the
densities, with `P = Y₊ - 2 M² x² y² / Q²`
(`crossSectionBracket_neutralCurrentStructureFunctionsLO_photon`,
`crossSectionBracket_neutralCurrentStructureFunctionsLO_gammaZ`).
Parity conjugation of the structure functions is parity conjugation of the quark couplings
(`neutralCurrentStructureFunctionsLO_parityConj`), and it negates both odd functions
(`neutralCurrentStructureFunctionsLO_gammaZF3_parityConj`,
`neutralCurrentStructureFunctionsLO_zBosonF3_parityConj`).

## References

* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford (2004), chapter 3.
* Particle Data Group, *Electroweak model and constraints on new physics*.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Inclusive Electroweak
open Tensors.Longitudinal (IsCallanGross isCallanGross_iff)
open Particles.Parton (Species)
open Particles.Parton.PDF (Pdf quarkAddAntiquark)

variable {Flavor : Type} [Fintype Flavor]

/-- The leading-order neutral-current structure functions on an unpolarised target with parton
densities `f`, quark electric charges `e` and vector/axial couplings `c`. The even interference
weights are obtained by polarising the squared-charge formula. The odd functions are the
existing `xF₃` divided by `x`, for use at nonzero Bjorken `x`. -/
def neutralCurrentStructureFunctionsLO (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    NeutralCurrentStructureFunctions where
  photonF1 := f1LO e (quarkAddAntiquark f) x Q2
  photonF2 := f2LO e (quarkAddAntiquark f) x Q2
  gammaZF1 := f1LO (fun i => e i + (c i).gV) (quarkAddAntiquark f) x Q2 -
    f1LO e (quarkAddAntiquark f) x Q2 - f1LO (fun i => (c i).gV) (quarkAddAntiquark f) x Q2
  gammaZF2 := f2LO (fun i => e i + (c i).gV) (quarkAddAntiquark f) x Q2 -
    f2LO e (quarkAddAntiquark f) x Q2 - f2LO (fun i => (c i).gV) (quarkAddAntiquark f) x Q2
  gammaZF3 := xf3NCLO e (fun i => (c i).gA) f x Q2 / x
  zBosonF1 := f1LO (fun i => (c i).gV) (quarkAddAntiquark f) x Q2 +
    f1LO (fun i => (c i).gA) (quarkAddAntiquark f) x Q2
  zBosonF2 := f2LO (fun i => (c i).gV) (quarkAddAntiquark f) x Q2 +
    f2LO (fun i => (c i).gA) (quarkAddAntiquark f) x Q2
  zBosonF3 := xf3NCLO (fun i => (c i).gV) (fun i => (c i).gA) f x Q2 / x

/-- The pure-photon transverse structure function. -/
@[simp]
lemma neutralCurrentStructureFunctionsLO_photonF1 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).photonF1 =
      f1LO e (quarkAddAntiquark f) x Q2 := (rfl)

/-- The pure-photon `F₂` structure function. -/
@[simp]
lemma neutralCurrentStructureFunctionsLO_photonF2 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).photonF2 =
      f2LO e (quarkAddAntiquark f) x Q2 := (rfl)

/-- The even interference `F₁`, obtained by polarisation. -/
lemma neutralCurrentStructureFunctionsLO_gammaZF1 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF1 =
      f1LO (fun i => e i + (c i).gV) (quarkAddAntiquark f) x Q2 -
        f1LO e (quarkAddAntiquark f) x Q2 -
        f1LO (fun i => (c i).gV) (quarkAddAntiquark f) x Q2 := (rfl)

/-- The even interference `F₂`, obtained by polarisation. -/
lemma neutralCurrentStructureFunctionsLO_gammaZF2 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF2 =
      f2LO (fun i => e i + (c i).gV) (quarkAddAntiquark f) x Q2 -
        f2LO e (quarkAddAntiquark f) x Q2 -
        f2LO (fun i => (c i).gV) (quarkAddAntiquark f) x Q2 := (rfl)

/-- The odd interference structure function, with both orderings of the currents. -/
@[simp]
lemma neutralCurrentStructureFunctionsLO_gammaZF3 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF3 =
      xf3NCLO e (fun i => (c i).gA) f x Q2 / x := (rfl)

/-- The pure-`Z` transverse structure function is the sum of the vector and axial terms. -/
lemma neutralCurrentStructureFunctionsLO_zBosonF1 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF1 =
      f1LO (fun i => (c i).gV) (quarkAddAntiquark f) x Q2 +
        f1LO (fun i => (c i).gA) (quarkAddAntiquark f) x Q2 := (rfl)

/-- The pure-`Z` `F₂` is the sum of the vector and axial terms. -/
lemma neutralCurrentStructureFunctionsLO_zBosonF2 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF2 =
      f2LO (fun i => (c i).gV) (quarkAddAntiquark f) x Q2 +
        f2LO (fun i => (c i).gA) (quarkAddAntiquark f) x Q2 := (rfl)

/-- The pure-`Z` odd structure function is the vector/axial interference. -/
@[simp]
lemma neutralCurrentStructureFunctionsLO_zBosonF3 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF3 =
      xf3NCLO (fun i => (c i).gV) (fun i => (c i).gA) f x Q2 / x := (rfl)

/-- The leading-order interference `F₁` has flavour weight `eᵢ g_Vᵢ`. -/
@[simp]
theorem neutralCurrentStructureFunctionsLO_gammaZF1_eq (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF1 =
      ∑ i, e i * (c i).gV * quarkAddAntiquark f i x Q2 := by
  rw [neutralCurrentStructureFunctionsLO_gammaZF1]
  simp only [f1LO_def, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- In the parton model the even interference structure function has weight `2 eᵢ g_Vᵢ`.
This factor counts both photon/`Z` orderings in the squared amplitude. -/
@[simp]
theorem neutralCurrentStructureFunctionsLO_gammaZF2_eq (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF2 =
      x * ∑ i, 2 * e i * (c i).gV * quarkAddAntiquark f i x Q2 := by
  rw [neutralCurrentStructureFunctionsLO_gammaZF2]
  simp only [f2LO_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The leading-order pure-`Z` `F₁` has flavour weight `(g_Vᵢ² + g_Aᵢ²)/2`. -/
@[simp]
theorem neutralCurrentStructureFunctionsLO_zBosonF1_eq (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF1 =
      ∑ i, ((c i).gV ^ 2 + (c i).gA ^ 2) / 2 * quarkAddAntiquark f i x Q2 := by
  rw [neutralCurrentStructureFunctionsLO_zBosonF1]
  simp only [f1LO_def, ← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The leading-order pure-`Z` structure function has even weight `g_Vᵢ² + g_Aᵢ²`. -/
@[simp]
theorem neutralCurrentStructureFunctionsLO_zBosonF2_eq (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF2 =
      x * ∑ i, ((c i).gV ^ 2 + (c i).gA ^ 2) * quarkAddAntiquark f i x Q2 := by
  rw [neutralCurrentStructureFunctionsLO_zBosonF2]
  simp only [f2LO_def, ← mul_add, ← Finset.sum_add_distrib, add_mul]

-- Use pre-simp rules for the two products so they fire before the `F₃` projections simplify.
/-- The interference `xF₃` agrees with the existing valence-density structure function. -/
@[simp↓]
lemma x_mul_neutralCurrentStructureFunctionsLO_gammaZF3 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    x * (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF3 =
      xf3NCLO e (fun i => (c i).gA) f x Q2 := by
  rw [neutralCurrentStructureFunctionsLO_gammaZF3, mul_xf3NCLO_div_cancel]

/-- The pure-`Z` `xF₃` agrees with the existing valence-density structure function. -/
@[simp↓]
lemma x_mul_neutralCurrentStructureFunctionsLO_zBosonF3 (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    x * (neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF3 =
      xf3NCLO (fun i => (c i).gV) (fun i => (c i).gA) f x Q2 := by
  rw [neutralCurrentStructureFunctionsLO_zBosonF3, mul_xf3NCLO_div_cancel]

/-- **Parity in the parton model.** The parity-conjugate leading-order structure functions are
those of the parity-conjugate quark couplings `(g_V, -g_A)`. -/
@[simp]
theorem neutralCurrentStructureFunctionsLO_parityConj (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e c f x Q2).parityConj =
      neutralCurrentStructureFunctionsLO e (fun i => (c i).parityConj) f x Q2 := by
  ext <;> simp [neg_div]

-- Use pre-simp rules, so that the sign leaves the projection before the couplings simplify. The
-- projections then have one form whether the record or the projection is rewritten first.
/-- The interference `F₃` at the parity-conjugate quark couplings is the negated one. -/
@[simp↓]
theorem neutralCurrentStructureFunctionsLO_gammaZF3_parityConj (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e (fun i => (c i).parityConj) f x Q2).gammaZF3 =
      -(neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF3 := by
  rw [← neutralCurrentStructureFunctionsLO_parityConj,
    NeutralCurrentStructureFunctions.parityConj_gammaZF3]

/-- The pure-`Z` `F₃` at the parity-conjugate quark couplings is the negated one. -/
@[simp↓]
theorem neutralCurrentStructureFunctionsLO_zBosonF3_parityConj (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (neutralCurrentStructureFunctionsLO e (fun i => (c i).parityConj) f x Q2).zBosonF3 =
      -(neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF3 := by
  rw [← neutralCurrentStructureFunctionsLO_parityConj,
    NeutralCurrentStructureFunctions.parityConj_zBosonF3]

/-- **The interference pair obeys the Callan-Gross relation.** The leading-order photon-`Z`
interference structure functions satisfy `F₂ = 2 x F₁`, since each of the three leading-order
pairs from which they are polarised does (`DIS.f2LO_eq_two_mul_mul_f1LO`). -/
theorem isCallanGross_neutralCurrentStructureFunctionsLO_gammaZ (e : Flavor → ℝ)
    (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    IsCallanGross x (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF1
      (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF2 := by
  rw [isCallanGross_iff, neutralCurrentStructureFunctionsLO_gammaZF1,
    neutralCurrentStructureFunctionsLO_gammaZF2]
  simp only [f2LO_eq_two_mul_mul_f1LO]
  ring

/-- **The photon bracket in the parton model.** The parity-even bracket of the leading-order
photon structure functions is `x P Σᵢ eᵢ² (qᵢ + qbarᵢ)`, with `P = Y₊ - 2 M² x² y² / Q²`: the
leading-order pair is a Callan-Gross pair (`DIS.isCallanGross_f1LO_f2LO`), whose bracket is
`P F₂` (`Inclusive.crossSectionBracket_of_isCallanGross`). -/
theorem crossSectionBracket_neutralCurrentStructureFunctionsLO_photon (M y : ℝ)
    (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor))
    (x Q2 : ℝ) :
    crossSectionBracket M 0 x Q2 y (neutralCurrentStructureFunctionsLO e c f x Q2).photonF1
        (neutralCurrentStructureFunctionsLO e c f x Q2).photonF2 0 =
      x * ((Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) *
        ∑ i, e i ^ 2 * quarkAddAntiquark f i x Q2) := by
  rw [neutralCurrentStructureFunctionsLO_photonF1, neutralCurrentStructureFunctionsLO_photonF2,
    crossSectionBracket_of_isCallanGross (isCallanGross_f1LO_f2LO e _ x Q2), f2LO_def]
  ring

/-- **The interference bracket in the parton model.** The parity-even bracket of the leading-order
photon-`Z` interference structure functions is `2 x P Σᵢ eᵢ g_Vᵢ (qᵢ + qbarᵢ)`, with
`P = Y₊ - 2 M² x² y² / Q²`: the interference pair is a Callan-Gross pair
(`isCallanGross_neutralCurrentStructureFunctionsLO_gammaZ`), whose bracket is `P F₂`. -/
theorem crossSectionBracket_neutralCurrentStructureFunctionsLO_gammaZ (M y : ℝ)
    (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor))
    (x Q2 : ℝ) :
    crossSectionBracket M 0 x Q2 y (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF1
        (neutralCurrentStructureFunctionsLO e c f x Q2).gammaZF2 0 =
      x * (2 * (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) *
        ∑ i, e i * (c i).gV * quarkAddAntiquark f i x Q2) := by
  have hCG := isCallanGross_neutralCurrentStructureFunctionsLO_gammaZ e c f x Q2
  rw [crossSectionBracket_of_isCallanGross hCG, (isCallanGross_iff _ _ _).1 hCG,
    neutralCurrentStructureFunctionsLO_gammaZF1_eq]
  ring

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
