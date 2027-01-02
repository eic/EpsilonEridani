/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Asymmetry.FlavorRank

/-!
# Charged-current beam asymmetries

The beam-helicity asymmetry uses right minus left at fixed beam charge. For the massless
Standard Model vertices it saturates at `-1` for electrons and `1` for positrons whenever
the allowed cross section is nonzero.

The beam-charge asymmetry compares a left-handed electron to a right-handed positron at the
same kinematic point and on the same target, with the electron cross section first in the
difference. At leading order the `W⁻` and `W⁺` channels have a common prefactor. The numerator
after dividing out this prefactor selects the valence combination
`Σᵢⱼ |Vᵢⱼ|² (w (uᵢ - ubarᵢ) - w' (dⱼ - dbarⱼ))`, where `ubarᵢ` and `dbarⱼ` are
antiquark densities. The two weights include the common target-mass term of the inclusive bracket.

On the light-quark densities the charge numerator is independent of the two neutral-current
rows wherever the four proton, deuteron, `W⁻`, and `W⁺` rows are independent. Adding the charge
row to all four leaves the rank equal to the original rank, including at degenerate kinematics.
The rank statements concern the linear numerator after removing the common prefactor.
The asymmetry itself is a ratio whose denominator also depends on the densities.

## References

* H1 and ZEUS Collaborations, *Combination of measurements of inclusive deep inelastic e±p
  scattering cross sections and QCD analysis of HERA data*, Eur. Phys. J. C **75** (2015) 580,
  §2, for the leading-order charged-current flavour weights.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES

open Matrix CrossSection Electroweak Kinematics Lorentz Lorentz.Vector
open Particles.Parton (Species)
open Particles.Parton.Species (quark antiquark)
open Particles.Parton.PDF (Pdf)

section Helicity

variable (K : DisKinematics (Vector 3)) (GF mW : ℝ)

/-- The charged-current beam-helicity asymmetry `(σ_R - σ_L) / (σ_R + σ_L)` of a massless beam
with couplings `ℓ`, with the beam charge and absorbed-current structure functions held fixed. -/
def chargedCurrentHelicityAsymmetry (ℓ : VectorAxialCouplings) (F1 F2 F3 : ℝ) : ℝ :=
  (chargedCurrentCrossSection K GF mW ℓ true F1 F2 F3 -
    chargedCurrentCrossSection K GF mW ℓ false F1 F2 F3) /
  (chargedCurrentCrossSection K GF mW ℓ true F1 F2 F3 +
    chargedCurrentCrossSection K GF mW ℓ false F1 F2 F3)

/-- The helicity asymmetry in terms of the two cross sections at fixed charge. -/
theorem chargedCurrentHelicityAsymmetry_def (ℓ : VectorAxialCouplings) (F1 F2 F3 : ℝ) :
    chargedCurrentHelicityAsymmetry K GF mW ℓ F1 F2 F3 =
      (chargedCurrentCrossSection K GF mW ℓ true F1 F2 F3 -
        chargedCurrentCrossSection K GF mW ℓ false F1 F2 F3) /
      (chargedCurrentCrossSection K GF mW ℓ true F1 F2 F3 +
        chargedCurrentCrossSection K GF mW ℓ false F1 F2 F3) :=
  (rfl)

/-- With no right-handed coupling, the helicity asymmetry is `-1` wherever the
left-handed cross section is nonzero. -/
theorem chargedCurrentHelicityAsymmetry_eq_neg_one_of_gR_eq_zero
    {ℓ : VectorAxialCouplings} {F1 F2 F3 : ℝ} (hℓ : ℓ.gR = 0)
    (h : chargedCurrentCrossSection K GF mW ℓ false F1 F2 F3 ≠ 0) :
    chargedCurrentHelicityAsymmetry K GF mW ℓ F1 F2 F3 = -1 := by
  simp [chargedCurrentHelicityAsymmetry_def,
    chargedCurrentCrossSection_true_eq_zero_of_gR_eq_zero K GF mW hℓ, h]

/-- With no left-handed coupling, the helicity asymmetry is `1` wherever the
right-handed cross section is nonzero. -/
theorem chargedCurrentHelicityAsymmetry_eq_one_of_gL_eq_zero
    {ℓ : VectorAxialCouplings} {F1 F2 F3 : ℝ} (hℓ : ℓ.gL = 0)
    (h : chargedCurrentCrossSection K GF mW ℓ true F1 F2 F3 ≠ 0) :
    chargedCurrentHelicityAsymmetry K GF mW ℓ F1 F2 F3 = 1 := by
  simp [chargedCurrentHelicityAsymmetry_def,
    chargedCurrentCrossSection_false_eq_zero_of_gL_eq_zero K GF mW hℓ, h]

/-- The massless electron asymmetry is `-1` whenever the allowed cross section is nonzero. -/
theorem chargedCurrentHelicityAsymmetry_lepton {F1 F2 F3 : ℝ}
    (h : chargedCurrentCrossSection K GF mW leptonChargedCurrentCouplings false F1 F2 F3 ≠ 0) :
    chargedCurrentHelicityAsymmetry K GF mW leptonChargedCurrentCouplings F1 F2 F3 = -1 :=
  chargedCurrentHelicityAsymmetry_eq_neg_one_of_gR_eq_zero K GF mW
    leptonChargedCurrentCouplings_gR h

/-- The massless positron asymmetry is `1` whenever the allowed cross section is nonzero. -/
theorem chargedCurrentHelicityAsymmetry_antilepton {F1 F2 F3 : ℝ}
    (h : chargedCurrentCrossSection K GF mW antileptonChargedCurrentCouplings true F1 F2 F3 ≠ 0) :
    chargedCurrentHelicityAsymmetry K GF mW antileptonChargedCurrentCouplings F1 F2 F3 = 1 :=
  chargedCurrentHelicityAsymmetry_eq_one_of_gL_eq_zero K GF mW
    antileptonChargedCurrentCouplings_gL h

end Helicity

variable {Flavor ι κ : Type} [Fintype ι] [Fintype κ]

section Charge

variable (K : DisKinematics (Vector 3)) (GF mW : ℝ)
  (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor) (f : Pdf (Species Flavor))

/-- The leading-order charged-current beam-charge asymmetry `(σ⁻_L - σ⁺_R) / (σ⁻_L + σ⁺_R)`
for a massless left-handed electron and a massless right-handed positron at the same kinematic
point and on the same target. Here `σ⁻_L` is the electron cross section. -/
def chargedCurrentBeamChargeAsymmetryLO : ℝ :=
  let electron := chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down f
  let positron := chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f
  (electron - positron) / (electron + positron)

/-- The beam-charge asymmetry in terms of the two allowed helicity cross sections. -/
theorem chargedCurrentBeamChargeAsymmetryLO_def :
    chargedCurrentBeamChargeAsymmetryLO K GF mW V up down f =
      (chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down f -
        chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f) /
      (chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down f +
        chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f) :=
  (rfl)

end Charge

section Weight

variable [DecidableEq Flavor] (w w' : ℝ)
  (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)

/-- The flavour weight of the beam-charge numerator, with the common cross-section prefactor
removed. The positron weight is the electron weight evaluated on conjugate species. -/
def chargedCurrentBeamChargeWeight : Species Flavor → ℝ :=
  chargedCurrentMinusWeight w w' V up down -
    chargedCurrentMinusWeight w w' V up down ∘ Species.conj

/-- The charge weight is the difference of the electron weight and its charge conjugate. -/
theorem chargedCurrentBeamChargeWeight_def :
    chargedCurrentBeamChargeWeight w w' V up down =
      chargedCurrentMinusWeight w w' V up down -
        chargedCurrentMinusWeight w w' V up down ∘ Species.conj :=
  (rfl)

/-- At each species the charge weight is the difference of the electron and positron weights. -/
@[simp]
theorem chargedCurrentBeamChargeWeight_apply (s : Species Flavor) :
    chargedCurrentBeamChargeWeight w w' V up down s =
      chargedCurrentMinusWeight w w' V up down s -
        chargedCurrentMinusWeight w w' V up down s.conj :=
  (rfl)

/-- The charge numerator selects the up-type valence densities with weight `w |Vᵢⱼ|²`
and the down-type valence densities with weight `-w' |Vᵢⱼ|²`. -/
theorem chargedCurrentBeamChargeWeight_dotProduct [Fintype Flavor] (ρ : Species Flavor → ℝ) :
    chargedCurrentBeamChargeWeight w w' V up down ⬝ᵥ ρ =
      ∑ i, ∑ j, ‖V i j‖ ^ 2 *
        (w * (ρ (quark (up i)) - ρ (antiquark (up i))) -
          w' * (ρ (quark (down j)) - ρ (antiquark (down j)))) := by
  rw [chargedCurrentBeamChargeWeight_def, sub_dotProduct, Species.conj_involutive.comp_dotProduct,
    chargedCurrentMinusWeight_dotProduct, chargedCurrentMinusWeight_dotProduct]
  simp only [← Finset.sum_sub_distrib, Function.comp_apply, Species.conj_quark,
    Species.conj_antiquark]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Weight

section PartonModel

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

variable [DecidableEq Flavor] [Fintype Flavor] (K : DisKinematics (Vector 3)) {GF mW : ℝ}
  (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor) (f : Pdf (Species Flavor))

/-- The common leading-order prefactor of the allowed electron and positron cross sections. -/
private def beamChargeLOPrefactor (GF mW : ℝ) : ℝ :=
  GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2

private theorem beamChargeLOPrefactor_ne_zero
    (hGF : GF ≠ 0) (hmW : mW ≠ 0) (hprop : mW ^ 2 + K.Q2 g ≠ 0) :
    beamChargeLOPrefactor K GF mW ≠ 0 := by
  unfold beamChargeLOPrefactor
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ hGF) Real.pi_ne_zero)
    (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hmW) hprop))

/-- The allowed leading-order cross sections share a prefactor and have conjugate
flavour weights. -/
private theorem chargedCurrentLO_eq_prefactor_mul_dotProduct (M : ℝ)
    (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
    (hpk : g K.p K.k ≠ 0) (hx : K.xBj g ≠ 0) :
    let w := Inclusive.partonAngularWeight M (K.xBj g) (K.Q2 g) (K.yInel g)
    let W := chargedCurrentMinusWeight (w true) (w false) V up down
    let ρ := fun s => f s (K.xBj g) (K.Q2 g)
    chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down f =
      beamChargeLOPrefactor K GF mW * (W ⬝ᵥ ρ) ∧
    chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f =
      beamChargeLOPrefactor K GF mW * (W ∘ Species.conj ⬝ᵥ ρ) := by
  dsimp only
  constructor
  · rw [chargedCurrentMinusLO_eq_mul_dotProduct K GF mW _ _ V up down f M hk hk' hp hpk hx]
    norm_num [beamChargeLOPrefactor, VectorAxialCouplings.helicityCoupling_false,
      leptonChargedCurrentCouplings_gL]
  · rw [chargedCurrentPlusLO_eq_mul_dotProduct K GF mW _ _ V up down f M hk hk' hp hpk hx]
    norm_num [beamChargeLOPrefactor, VectorAxialCouplings.helicityCoupling_true,
      antileptonChargedCurrentCouplings_gR]

/-- With massless leptons and a nonzero common prefactor, the leading-order beam-charge
asymmetry is the charge-odd density combination divided by the charge-even one. Here the
kinematic weights `Inclusive.partonAngularWeight` are `w = 1 - μ` and `w' = (1 - y)² - μ`, with
`μ = M² x² y² / Q²`. The physical asymmetry is defined where the sum of the cross sections is
nonzero. -/
theorem chargedCurrentBeamChargeAsymmetryLO_eq_div_dotProduct (M : ℝ)
    (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
    (hpk : g K.p K.k ≠ 0) (hx : K.xBj g ≠ 0)
    (hGF : GF ≠ 0) (hmW : mW ≠ 0) (hprop : mW ^ 2 + K.Q2 g ≠ 0) :
    let w := Inclusive.partonAngularWeight M (K.xBj g) (K.Q2 g) (K.yInel g) true
    let w' := Inclusive.partonAngularWeight M (K.xBj g) (K.Q2 g) (K.yInel g) false
    let ρ := fun s => f s (K.xBj g) (K.Q2 g)
    chargedCurrentBeamChargeAsymmetryLO K GF mW V up down f =
      (chargedCurrentBeamChargeWeight w w' V up down ⬝ᵥ ρ) /
        ((chargedCurrentMinusWeight w w' V up down +
          chargedCurrentMinusWeight w w' V up down ∘ Species.conj) ⬝ᵥ ρ) := by
  dsimp only
  obtain ⟨hminus, hplus⟩ :=
    chargedCurrentLO_eq_prefactor_mul_dotProduct K (GF := GF) (mW := mW) V up down f M
      hk hk' hp hpk hx
  rw [chargedCurrentBeamChargeAsymmetryLO_def, hminus, hplus, ← mul_sub, ← mul_add,
    chargedCurrentBeamChargeWeight_def, sub_dotProduct, add_dotProduct]
  exact mul_div_mul_left _ _ (beamChargeLOPrefactor_ne_zero K hGF hmW hprop)

end PartonModel

section Rank

variable [DecidableEq Flavor] {P Ym w w' : ℝ} {ℓ : VectorAxialCouplings}
  {e : Flavor → ℝ} {c : Flavor → VectorAxialCouplings}
  {V : Matrix ι κ ℂ} {up : ι → Flavor} {down : κ → Flavor} {u d : Flavor}

/-- On the light species, the normalized charge numerator is the electron row minus the
positron row of the light-quark flavour matrix. -/
theorem chargedCurrentBeamChargeWeight_comp_lightSpecies (P Ym : ℝ) (ℓ : VectorAxialCouplings)
    (e : Flavor → ℝ) (c : Flavor → VectorAxialCouplings) :
    chargedCurrentBeamChargeWeight w w' V up down ∘ lightSpecies u d =
      (lightFlavorMatrix P Ym w w' ℓ e c V up down u d).row 2 -
        (lightFlavorMatrix P Ym w w' ℓ e c V up down u d).row 3 := by
  funext k
  simp [Matrix.row]

/-- Appending the charge numerator to the four light-quark rows leaves their rank unchanged,
even where the original matrix is singular. -/
theorem rank_lightFlavorMatrix_snoc_beamCharge :
    let A := lightFlavorMatrix P Ym w w' ℓ e c V up down u d
    (Matrix.of (Fin.snoc A.row
      (chargedCurrentBeamChargeWeight w w' V up down ∘ lightSpecies u d))).rank = A.rank := by
  dsimp only
  rw [chargedCurrentBeamChargeWeight_comp_lightSpecies P Ym ℓ e c,
    ← finrank_span_range_row, ← finrank_span_range_row]
  let A := lightFlavorMatrix P Ym w w' ℓ e c V up down u d
  have hspan : Submodule.span ℝ (Set.range (Matrix.of (Fin.snoc A.row (A.row 2 - A.row 3))).row) =
      Submodule.span ℝ (Set.range A.row) := by
    rw [Matrix.row_of, Fin.range_snoc, Submodule.span_insert_eq_span]
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self 2))
      (Submodule.subset_span (Set.mem_range_self 3))
  exact congrArg (fun S : Submodule ℝ (Fin 4 → ℝ) => Module.finrank ℝ S) hspan

/-- Subtracting the fourth vector from the third and then dropping the fourth preserves
linear independence. -/
private theorem linearIndependent_fin_three_of_sub_fourth
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {v : Fin 4 → M}
    (h : LinearIndependent R v) : LinearIndependent R ![v 0, v 1, v 2 - v 3] := by
  let c : Fin 4 → R := ![0, 0, -1, 0]
  have h' := (linearIndependent_add_smul_iff (v := v) (show c 3 = 0 by rfl)).mpr h
  convert h'.comp Fin.castSucc (Fin.castSucc_injective 3) using 1
  funext i
  fin_cases i <;> simp [c, sub_eq_add_neg]

/-- If the proton, deuteron, electron and positron rows are independent, the proton and
deuteron rows together with the beam-charge numerator have rank three. -/
theorem rank_lightFlavorMatrix_neutralCurrent_beamCharge_eq_three_of_linearIndependent
    (h : LinearIndependent ℝ (lightFlavorMatrix P Ym w w' ℓ e c V up down u d).row) :
    let A := lightFlavorMatrix P Ym w w' ℓ e c V up down u d
    (Matrix.of ![A.row 0, A.row 1,
      chargedCurrentBeamChargeWeight w w' V up down ∘ lightSpecies u d]).rank = 3 := by
  dsimp only
  rw [chargedCurrentBeamChargeWeight_comp_lightSpecies P Ym ℓ e c]
  let A := lightFlavorMatrix P Ym w w' ℓ e c V up down u d
  have hB : LinearIndependent ℝ (Matrix.of ![A.row 0, A.row 1, A.row 2 - A.row 3]).row :=
    linearIndependent_fin_three_of_sub_fourth h
  simpa using hB.rank_matrix

end Rank

end EpsilonEridani.QFT.Scattering.DIS.PVES
