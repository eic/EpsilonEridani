/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.Contraction
public import EpsilonEridani.QFT.Scattering.DIS.ChargedCurrent

/-!
# The charged-current cross section and its helicity structure

In charged-current deep-inelastic scattering the lepton exchanges a `W` boson with the target:
`e⁻ p → ν X` and `νbar p → e⁺ X` deliver a `W⁻` to the target, `e⁺ p → νbar X` and `ν p → e⁻ X` a
`W⁺`. This file defines the differential cross section `d²σ/dx dQ²` of a massless lepton of
definite helicity as the contraction of the helicity-projected leptonic Dirac trace
(`Electroweak.helicityLeptonicTrace`), with a charged-current vertex at each end, with the
hadronic tensor of the absorbed `W`, normalised by the `W` propagator factor.

## The vertex and the normalisation

The lepton vertex is `γ^μ (g_V - g_A γ⁵)` with a real coupling pair `ℓ`. For an incoming lepton
the Standard Model vertex is `γ^μ (1 - γ⁵) = 2 γ^μ P_L` (`leptonChargedCurrentCouplings`, the pair
`(1, 1)`), with `P_L` the left chiral projector
(`leptonChargedCurrentCouplings_vertex`). As in `CrossSection.neutralCurrent`, an incoming
antilepton is described by the charge-conjugate pair `(-1, 1)`
(`antileptonChargedCurrentCouplings`), whose vertex is `-2 γ^μ P_R`.

With the charged-current interaction `-(g / (2√2)) ψbar γ^μ (1 - γ⁵) ψ' W_μ` and
`G_F / √2 = g² / (8 M_W²)`, the `W`-exchange amplitude is the photon-exchange one with `e²/Q²`
replaced by `(g²/8) / (Q² + M_W²)`. In the normalisation of `Inclusive.dSigmaDxDQ2` this replaces
the photon flux factor `K / (x Q²) = 2π α² / (x Q⁴)` by `G_F² / (16 π x) · (M_W² / (M_W² + Q²))²`,
the square of the `W` propagator relative to its value at `Q² = 0`. The hadronic structure functions
`F₁`, `F₂`, `F₃` are those of the `W` current `γ^μ (1 - γ⁵)` on the target, in the normalisation
of `DIS.f2CCMinusLO`, which at leading order gives `F₂ = 2 x Σ ‖V_ij‖² (u_i + dbar_j)`.

## Main results

* `CrossSection.chargedCurrent_eq_mul_crossSectionBracket`: for massless leptons and target mass
  `M`, the trace contraction is `G_F²/(16π x) (M_W²/(M_W² + Q²))² (g_V - λ g_A)²` times the
  inclusive bracket `Inclusive.crossSectionBracket` at helicity sign `λ`.
* **The helicity theorem.** `CrossSection.chargedCurrent_true_eq_zero_of_gR_eq_zero`: for a purely
  left-handed vertex (`g_R = 0`), the cross section of a right-handed beam vanishes identically, at
  every kinematic point and for every hadronic tensor. The proof is the chiral projection: the
  right-helicity spin density `P_R (slash k)` is annihilated by the left-handed vertex
  (`Electroweak.helicityProjector_mul_va`), so the Dirac trace itself vanishes
  (`Electroweak.helicityLeptonicTrace_eq_zero_of_helicityCoupling_eq_zero`). In particular a
  right-handed electron and a left-handed positron have no charged-current cross section
  (`CrossSection.chargedCurrent_lepton_true`, `CrossSection.chargedCurrent_antilepton_false`). The
  hypotheses are named: the lepton is massless, which enters through the spin density, and the
  current is purely left-handed.
* **Leading order with quark mixing.** `CrossSection.chargedCurrentMinusLO` and
  `CrossSection.chargedCurrentPlusLO` evaluate the cross section on the parton-model structure
  functions `DIS.f2CCMinusLO`, `DIS.xf3CCMinusLO` (and their `W⁺` versions) with mixing matrix `V`
  and the Callan–Gross `F₁ = F₂ / (2x)`. They depend on `V` only through the moduli of its entries
  (`CrossSection.chargedCurrentMinusLO_eq_of_norm_eq`). For an electron and a positron beam they
  are the textbook `G_F²/π (M_W²/(M_W²+Q²))² Σᵢⱼ ‖V_ij‖² (u_i + (1-y)² dbar_j)` and
  `G_F²/π (M_W²/(M_W²+Q²))² Σᵢⱼ ‖V_ij‖² (ū_i + (1-y)² d_j)`
  (`CrossSection.chargedCurrentMinusLO_lepton_false`,
  `CrossSection.chargedCurrentPlusLO_antilepton_true`).
* **Flavour selection.** A `W⁻` is absorbed by the up-type quarks and the down-type antiquarks
  (`CrossSection.wMinusSpecies`), a `W⁺` by the down-type quarks and the up-type antiquarks
  (`CrossSection.wPlusSpecies`). The leading-order cross sections depend only on the densities of
  these species (`CrossSection.dependsOn_chargedCurrentMinusLO`,
  `CrossSection.dependsOn_chargedCurrentPlusLO`). The two sets are disjoint exactly when no
  up-type flavour is also a down-type flavour
  (`CrossSection.disjoint_wMinusSpecies_wPlusSpecies_iff`). For a left-handed electron and a
  right-handed positron these sets are exactly the species the cross section sees: it is
  determined by the densities on a set `S` if and only if `S` contains them
  (`CrossSection.dependsOn_chargedCurrentMinusLO_lepton_false_iff`,
  `CrossSection.dependsOn_chargedCurrentPlusLO_antilepton_true_iff`), provided `y ≠ 1`, the
  flavour labels are injective and no row or column of the mixing matrix vanishes.
* **Charge conjugation.** A right-handed antilepton on the parity-odd structure function `-F₃`
  has the cross section of a left-handed lepton on `F₃`
  (`CrossSection.chargedCurrent_antilepton_true_neg_eq_chargedCurrent_lepton_false`), so at
  leading order the positron cross section is the electron cross section of the charge-conjugate
  target (`CrossSection.chargedCurrentPlusLO_antilepton_true_eq_chargedCurrentMinusLO_chargeConj`).

## References

* H1 and ZEUS Collaborations, *Combination of measurements of inclusive deep inelastic
  e±p scattering cross sections and QCD analysis of HERA data*, Eur. Phys. J. C **75** (2015)
  580, section 2.
* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press (2004),
  ch. 3 and 5.
* Particle Data Group, *Review of Particle Physics*, reviews *Electroweak model and constraints on
  new physics* and *Structure functions*.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Inclusive Kinematics Lorentz Lorentz.Vector Function
open Particles.Parton (Species)
open Particles.Parton.Species (quark antiquark)
open Particles.Parton.PDF (Pdf chargeConj chargeConj_apply)

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

/-!
## The charged-current vertex
-/

/-- The vector/axial coupling pair `(1, 1)` of the charged-current vertex of an incoming lepton,
`γ^μ (1 - γ⁵) = 2 γ^μ P_L`. -/
def leptonChargedCurrentCouplings : FermionNeutralCurrentCouplings := ⟨1, 1⟩

/-- The charge-conjugate pair `(-1, 1)`, describing the charged-current vertex of an incoming
antilepton in the conventions of `CrossSection.neutralCurrent`. -/
def antileptonChargedCurrentCouplings : FermionNeutralCurrentCouplings := ⟨-1, 1⟩

/-- The lepton vertex has vector coupling `1`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gV : leptonChargedCurrentCouplings.gV = 1 := (rfl)

/-- The lepton vertex has axial coupling `1`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gA : leptonChargedCurrentCouplings.gA = 1 := (rfl)

/-- The antilepton vertex has vector coupling `-1`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gV : antileptonChargedCurrentCouplings.gV = -1 := (rfl)

/-- The antilepton vertex has axial coupling `1`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gA : antileptonChargedCurrentCouplings.gA = 1 := (rfl)

/-- The lepton vertex is purely left-handed: `g_R = 0`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gR : leptonChargedCurrentCouplings.gR = 0 := by
  simp [FermionNeutralCurrentCouplings.gR_def]

/-- The lepton vertex has `g_L = 1`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gL : leptonChargedCurrentCouplings.gL = 1 := by
  norm_num [FermionNeutralCurrentCouplings.gL_def]

/-- The antilepton vertex has no left-handed coupling: `g_L = 0`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gL : antileptonChargedCurrentCouplings.gL = 0 := by
  simp [FermionNeutralCurrentCouplings.gL_def]

/-- The antilepton vertex has `g_R = -1`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gR : antileptonChargedCurrentCouplings.gR = -1 := by
  norm_num [FermionNeutralCurrentCouplings.gR_def]

/-- The lepton vertex matrix `1 - γ⁵` is twice the left chiral projector. -/
theorem leptonChargedCurrentCouplings_vertex :
    leptonChargedCurrentCouplings.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        leptonChargedCurrentCouplings.gA • spaceTime.γ5 =
      (2 : ℂ) • spaceTime.leftChiralProjector := by
  rw [spaceTime.leftChiralProjector_eq, smul_smul]
  norm_num

/-- The antilepton vertex matrix `-1 - γ⁵` is minus twice the right chiral projector. -/
theorem antileptonChargedCurrentCouplings_vertex :
    antileptonChargedCurrentCouplings.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        antileptonChargedCurrentCouplings.gA • spaceTime.γ5 =
      (-2 : ℂ) • spaceTime.rightChiralProjector := by
  rw [spaceTime.rightChiralProjector_eq, smul_smul, antileptonChargedCurrentCouplings_gV,
    antileptonChargedCurrentCouplings_gA]
  norm_num
  module

/-!
## The charged-current cross section
-/

variable (K : DisKinematics (Vector 3))

/-- The charged-current cross section `d²σ/dx dQ²` of a massless lepton of helicity
`helicitySign h` with vertex couplings `ℓ`, Fermi constant `G_F` and `W` mass `M_W`, on a target
whose hadronic tensor for the absorbed `W` has structure functions `F₁`, `F₂`, `F₃`. It is the
contraction `CrossSection.helicityLeptonicContraction` of the helicity-projected Dirac trace with
the hadronic tensor, normalised by `G_F² / (16 π x)` times the squared `W` propagator
`(M_W² / (M_W² + Q²))²` and the factor `y² / (2 p·q)` of the inclusive cross section. -/
def chargedCurrent (GF mW : ℝ) (ℓ : FermionNeutralCurrentCouplings) (h : Bool)
    (F1 F2 F3 : ℝ) : ℝ :=
  GF ^ 2 / (16 * Real.pi * K.xBj g) * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
    (K.yInel g ^ 2 / (2 * g K.p K.q)) * helicityLeptonicContraction K h ℓ ℓ F1 F2 F3

/-- The charged-current cross section unfolded. -/
theorem chargedCurrent_def (GF mW : ℝ) (ℓ : FermionNeutralCurrentCouplings) (h : Bool)
    (F1 F2 F3 : ℝ) :
    chargedCurrent K GF mW ℓ h F1 F2 F3 =
      GF ^ 2 / (16 * Real.pi * K.xBj g) * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        (K.yInel g ^ 2 / (2 * g K.p K.q)) * helicityLeptonicContraction K h ℓ ℓ F1 F2 F3 :=
  (rfl)

/-- **The charged-current cross section in the structure functions.** For massless leptons and
target mass `M`, the trace contraction is the coupling factor `(c_V - λ c_A)²` of the two
vertices times `G_F² / (16 π x) (M_W² / (M_W² + Q²))²` and the inclusive bracket at helicity
sign `λ`. When `p·q = 0`, both sides vanish under the totalised division convention. -/
theorem chargedCurrent_eq_mul_crossSectionBracket (GF mW : ℝ) (ℓ : FermionNeutralCurrentCouplings)
    (h : Bool) (M F1 F2 F3 : ℝ) (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0)
    (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0) :
    chargedCurrent K GF mW ℓ h F1 F2 F3 =
      GF ^ 2 / (16 * Real.pi * K.xBj g) * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        ℓ.helicityCoupling h ^ 2 *
          crossSectionBracket M (helicitySign h) (K.xBj g) (K.Q2 g) (K.yInel g) F1 F2 F3 := by
  by_cases hpq : g K.p K.q = 0
  · simp [chargedCurrent_def, DisKinematics.xBj_def, hpq]
  have hy : K.yInel g ^ 2 / (2 * g K.p K.q) * helicityLeptonicContraction K h ℓ ℓ F1 F2 F3 =
      ℓ.helicityCoupling h ^ 2 *
        crossSectionBracket M (helicitySign h) (K.xBj g) (K.Q2 g) (K.yInel g) F1 F2 F3 := by
    rw [div_mul_eq_mul_div, yInel_sq_mul_helicityLeptonicContraction K h ℓ ℓ M F1 F2 F3 hk hk' hp
      hpk]
    field_simp
  rw [chargedCurrent_def, mul_assoc _ (K.yInel g ^ 2 / _), hy]
  ring

/-- **The helicity theorem, general form.** If the vertex annihilates the chiral component of
helicity `λ`, `c_V - λ c_A = 0`, the cross section of a beam of that helicity vanishes
identically: at every kinematic point and for every hadronic tensor. -/
theorem chargedCurrent_eq_zero_of_helicityCoupling_eq_zero (GF mW : ℝ)
    {ℓ : FermionNeutralCurrentCouplings} {h : Bool} (hℓ : ℓ.helicityCoupling h = 0)
    (F1 F2 F3 : ℝ) : chargedCurrent K GF mW ℓ h F1 F2 F3 = 0 := by
  simp [chargedCurrent_def, helicityLeptonicContraction_def,
    helicityLeptonicTrace_eq_zero_of_helicityCoupling_eq_zero K (Or.inl hℓ)]

/-- **The charged-current helicity theorem.** For a massless lepton and a purely left-handed
vertex (`g_R = 0`), the cross section of a right-handed beam is identically zero. -/
theorem chargedCurrent_true_eq_zero_of_gR_eq_zero (GF mW : ℝ)
    {ℓ : FermionNeutralCurrentCouplings} (hℓ : ℓ.gR = 0) (F1 F2 F3 : ℝ) :
    chargedCurrent K GF mW ℓ true F1 F2 F3 = 0 :=
  chargedCurrent_eq_zero_of_helicityCoupling_eq_zero K GF mW (by simp [hℓ]) F1 F2 F3

/-- For a massless antilepton and a vertex with no left-handed coupling (`g_L = 0`), the cross
section of a left-handed beam is identically zero. -/
theorem chargedCurrent_false_eq_zero_of_gL_eq_zero (GF mW : ℝ)
    {ℓ : FermionNeutralCurrentCouplings} (hℓ : ℓ.gL = 0) (F1 F2 F3 : ℝ) :
    chargedCurrent K GF mW ℓ false F1 F2 F3 = 0 :=
  chargedCurrent_eq_zero_of_helicityCoupling_eq_zero K GF mW (by simp [hℓ]) F1 F2 F3

/-- A right-handed lepton has no charged-current cross section. -/
@[simp]
theorem chargedCurrent_lepton_true (GF mW F1 F2 F3 : ℝ) :
    chargedCurrent K GF mW leptonChargedCurrentCouplings true F1 F2 F3 = 0 :=
  chargedCurrent_true_eq_zero_of_gR_eq_zero K GF mW leptonChargedCurrentCouplings_gR F1 F2 F3

/-- A left-handed antilepton has no charged-current cross section. -/
@[simp]
theorem chargedCurrent_antilepton_false (GF mW F1 F2 F3 : ℝ) :
    chargedCurrent K GF mW antileptonChargedCurrentCouplings false F1 F2 F3 = 0 :=
  chargedCurrent_false_eq_zero_of_gL_eq_zero K GF mW antileptonChargedCurrentCouplings_gL
    F1 F2 F3

/-!
## Leading order with quark mixing
-/

variable {Flavor ι κ : Type} [Fintype ι] [Fintype κ]

/-- The leading-order charged-current cross section for absorption of a `W⁻` (an incoming
electron, with `ℓ = leptonChargedCurrentCouplings`, or antineutrino, with
`ℓ = antileptonChargedCurrentCouplings`), on a target with parton densities `f`, mixing matrix
`V` and up- and down-type flavours `up`, `down`. The structure functions are `F₂ = DIS.f2CCMinusLO`,
`x F₃ = DIS.xf3CCMinusLO` and the Callan–Gross `F₁ = F₂ / (2x)`, at the Bjorken `x` and `Q²` of
`K`. -/
def chargedCurrentMinusLO (GF mW : ℝ) (ℓ : FermionNeutralCurrentCouplings) (h : Bool)
    (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor) (f : Pdf (Species Flavor)) : ℝ :=
  chargedCurrent K GF mW ℓ h (f2CCMinusLO V up down f (K.xBj g) (K.Q2 g) / (2 * K.xBj g))
    (f2CCMinusLO V up down f (K.xBj g) (K.Q2 g))
    (xf3CCMinusLO V up down f (K.xBj g) (K.Q2 g) / K.xBj g)

/-- The leading-order charged-current cross section for absorption of a `W⁺` (an incoming
positron, with `ℓ = antileptonChargedCurrentCouplings`, or neutrino, with
`ℓ = leptonChargedCurrentCouplings`), with `F₂ = DIS.f2CCPlusLO`, `x F₃ = DIS.xf3CCPlusLO` and the
Callan–Gross `F₁ = F₂ / (2x)`. -/
def chargedCurrentPlusLO (GF mW : ℝ) (ℓ : FermionNeutralCurrentCouplings) (h : Bool)
    (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor) (f : Pdf (Species Flavor)) : ℝ :=
  chargedCurrent K GF mW ℓ h (f2CCPlusLO V up down f (K.xBj g) (K.Q2 g) / (2 * K.xBj g))
    (f2CCPlusLO V up down f (K.xBj g) (K.Q2 g))
    (xf3CCPlusLO V up down f (K.xBj g) (K.Q2 g) / K.xBj g)

variable (GF mW : ℝ) (ℓ : FermionNeutralCurrentCouplings) (h : Bool) (V : Matrix ι κ ℂ)
  (up : ι → Flavor) (down : κ → Flavor) (f : Pdf (Species Flavor))

/-- The `W⁻` leading-order cross section unfolded. -/
theorem chargedCurrentMinusLO_def :
    chargedCurrentMinusLO K GF mW ℓ h V up down f =
      chargedCurrent K GF mW ℓ h (f2CCMinusLO V up down f (K.xBj g) (K.Q2 g) / (2 * K.xBj g))
        (f2CCMinusLO V up down f (K.xBj g) (K.Q2 g))
        (xf3CCMinusLO V up down f (K.xBj g) (K.Q2 g) / K.xBj g) :=
  (rfl)

/-- The `W⁺` leading-order cross section unfolded. -/
theorem chargedCurrentPlusLO_def :
    chargedCurrentPlusLO K GF mW ℓ h V up down f =
      chargedCurrent K GF mW ℓ h (f2CCPlusLO V up down f (K.xBj g) (K.Q2 g) / (2 * K.xBj g))
        (f2CCPlusLO V up down f (K.xBj g) (K.Q2 g))
        (xf3CCPlusLO V up down f (K.xBj g) (K.Q2 g) / K.xBj g) :=
  (rfl)

/-- A right-handed electron absorbs no `W⁻`. -/
@[simp]
theorem chargedCurrentMinusLO_lepton_true :
    chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings true V up down f = 0 :=
  chargedCurrent_lepton_true K GF mW _ _ _

/-- A left-handed positron absorbs no `W⁺`. -/
@[simp]
theorem chargedCurrentPlusLO_antilepton_false :
    chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings false V up down f = 0 :=
  chargedCurrent_antilepton_false K GF mW _ _ _

/-!
### Dependence on the mixing matrix
-/

variable {V} in
/-- **The `W⁻` cross section sees only the moduli of the mixing matrix.** Two mixing matrices
whose entries have equal moduli give the same leading-order cross section. -/
theorem chargedCurrentMinusLO_eq_of_norm_eq {W : Matrix ι κ ℂ} (hVW : ∀ i j, ‖V i j‖ = ‖W i j‖) :
    chargedCurrentMinusLO K GF mW ℓ h V up down f =
      chargedCurrentMinusLO K GF mW ℓ h W up down f := by
  simp only [chargedCurrentMinusLO_def, f2CCMinusLO_def, xf3CCMinusLO_def, hVW]

variable {V} in
/-- **The `W⁺` cross section sees only the moduli of the mixing matrix.** -/
theorem chargedCurrentPlusLO_eq_of_norm_eq {W : Matrix ι κ ℂ} (hVW : ∀ i j, ‖V i j‖ = ‖W i j‖) :
    chargedCurrentPlusLO K GF mW ℓ h V up down f =
      chargedCurrentPlusLO K GF mW ℓ h W up down f := by
  simp only [chargedCurrentPlusLO_def, f2CCPlusLO_def, xf3CCPlusLO_def, hVW]

/-!
### Charge conjugation
-/

/-- **Charge conjugation of the charged-current cross section.** For massless leptons, a
right-handed antilepton on a hadronic tensor with parity-odd structure function `-F₃` has the
cross section of a left-handed lepton on `F₃`. -/
theorem chargedCurrent_antilepton_true_neg_eq_chargedCurrent_lepton_false (M F1 F2 F3 : ℝ)
    (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
    (hpk : g K.p K.k ≠ 0) :
    chargedCurrent K GF mW antileptonChargedCurrentCouplings true F1 F2 (-F3) =
      chargedCurrent K GF mW leptonChargedCurrentCouplings false F1 F2 F3 := by
  rw [chargedCurrent_eq_mul_crossSectionBracket K GF mW _ true M _ _ _ hk hk' hp hpk,
    chargedCurrent_eq_mul_crossSectionBracket K GF mW _ false M _ _ _ hk hk' hp hpk]
  simp only [crossSectionBracket_def, FermionNeutralCurrentCouplings.helicityCoupling_def,
    helicitySign_true, helicitySign_false, antileptonChargedCurrentCouplings_gV,
    antileptonChargedCurrentCouplings_gA, leptonChargedCurrentCouplings_gV,
    leptonChargedCurrentCouplings_gA]
  ring

/-- **The positron cross section is the electron cross section of the charge-conjugate target.**
For massless leptons, the leading-order `W⁺` cross section of a right-handed positron is the `W⁻`
cross section of a left-handed electron on the target with quarks and antiquarks exchanged. -/
theorem chargedCurrentPlusLO_antilepton_true_eq_chargedCurrentMinusLO_chargeConj (M : ℝ)
    (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
    (hpk : g K.p K.k ≠ 0) :
    chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f =
      chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down
        (chargeConj f) := by
  rw [chargedCurrentPlusLO_def, chargedCurrentMinusLO_def, f2CCPlusLO_eq_f2CCMinusLO_chargeConj,
    xf3CCPlusLO_eq_neg_xf3CCMinusLO_chargeConj, neg_div,
    chargedCurrent_antilepton_true_neg_eq_chargedCurrent_lepton_false K GF mW M _ _ _ hk hk' hp hpk]

/-!
### The electron and positron cross sections
-/

/-- A channel sum `Σᵢⱼ wᵢⱼ (aᵢ + t bⱼ)` split into the parity-even and parity-odd channel sums
`Σᵢⱼ wᵢⱼ (aᵢ + bⱼ)` and `Σᵢⱼ wᵢⱼ (aᵢ - bⱼ)`. -/
private theorem sum_sum_mul_add_mul (w : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) (t : ℝ) :
    ∑ i, ∑ j, w i j * (a i + t * b j) =
      (1 + t) / 2 * ∑ i, ∑ j, w i j * (a i + b j) +
        (1 - t) / 2 * ∑ i, ∑ j, w i j * (a i - b j) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The electron cross section.** For a left-handed electron, massless leptons, a massless
target and `x ≠ 0`, the leading-order `W⁻` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² Σᵢⱼ ‖V_ij‖² (u_i + (1-y)² dbar_j)`. -/
theorem chargedCurrentMinusLO_lepton_false (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (up i)) (K.xBj g) (K.Q2 g) +
          (1 - K.yInel g) ^ 2 * f (antiquark (down j)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentMinusLO_def, chargedCurrent_eq_mul_crossSectionBracket K GF mW _ false 0 _ _ _
    hk hk' (by simp [hp]) hpk, sum_sum_mul_add_mul]
  simp only [crossSectionBracket_def, FermionNeutralCurrentCouplings.helicityCoupling_def,
    helicitySign_false, leptonChargedCurrentCouplings_gV, leptonChargedCurrentCouplings_gA,
    Yminus_def, f2CCMinusLO_def, xf3CCMinusLO_def]
  field_simp
  ring

/-- **The positron cross section.** For a right-handed positron, massless leptons, a massless
target and `x ≠ 0`, the leading-order `W⁺` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² Σᵢⱼ ‖V_ij‖² (ū_i + (1-y)² d_j)`. -/
theorem chargedCurrentPlusLO_antilepton_true (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (antiquark (up i)) (K.xBj g) (K.Q2 g) +
          (1 - K.yInel g) ^ 2 * f (quark (down j)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentPlusLO_antilepton_true_eq_chargedCurrentMinusLO_chargeConj K GF mW V up down f
    0 hk hk' (by simp [hp]) hpk, chargedCurrentMinusLO_lepton_false K GF mW V up down _ hk hk' hp
    hpk hx]
  simp only [chargeConj_apply, Species.conj_quark, Species.conj_antiquark]

/-!
### Flavour selection
-/

section FlavourSelection

omit [Fintype ι] [Fintype κ]

/-- The parton species that absorb a `W⁻`: the up-type quarks and the down-type antiquarks. -/
def wMinusSpecies (up : ι → Flavor) (down : κ → Flavor) : Set (Species Flavor) :=
  Set.range (fun i => quark (up i)) ∪ Set.range (fun j => antiquark (down j))

/-- The parton species that absorb a `W⁺`: the down-type quarks and the up-type antiquarks. -/
def wPlusSpecies (up : ι → Flavor) (down : κ → Flavor) : Set (Species Flavor) :=
  Set.range (fun j => quark (down j)) ∪ Set.range (fun i => antiquark (up i))

/-- A quark absorbs a `W⁻` exactly when its flavour is up-type. -/
@[simp]
theorem quark_mem_wMinusSpecies_iff (a : Flavor) :
    quark a ∈ wMinusSpecies up down ↔ a ∈ Set.range up := by
  simp [wMinusSpecies, eq_comm]

/-- An antiquark absorbs a `W⁻` exactly when its flavour is down-type. -/
@[simp]
theorem antiquark_mem_wMinusSpecies_iff (a : Flavor) :
    antiquark a ∈ wMinusSpecies up down ↔ a ∈ Set.range down := by
  simp [wMinusSpecies, eq_comm]

/-- The gluon does not absorb a `W⁻`. -/
@[simp]
theorem gluon_notMem_wMinusSpecies : Species.gluon ∉ wMinusSpecies up down := by
  simp [wMinusSpecies]

/-- A quark absorbs a `W⁺` exactly when its flavour is down-type. -/
@[simp]
theorem quark_mem_wPlusSpecies_iff (a : Flavor) :
    quark a ∈ wPlusSpecies up down ↔ a ∈ Set.range down := by
  simp [wPlusSpecies, eq_comm]

/-- An antiquark absorbs a `W⁺` exactly when its flavour is up-type. -/
@[simp]
theorem antiquark_mem_wPlusSpecies_iff (a : Flavor) :
    antiquark a ∈ wPlusSpecies up down ↔ a ∈ Set.range up := by
  simp [wPlusSpecies, eq_comm]

/-- The gluon does not absorb a `W⁺`. -/
@[simp]
theorem gluon_notMem_wPlusSpecies : Species.gluon ∉ wPlusSpecies up down := by
  simp [wPlusSpecies]

/-- A species absorbs a `W⁺` exactly when its charge conjugate absorbs a `W⁻`. -/
theorem conj_mem_wMinusSpecies_iff (s : Species Flavor) :
    s.conj ∈ wMinusSpecies up down ↔ s ∈ wPlusSpecies up down := by
  cases s <;> simp [Species.conj_quark, Species.conj_antiquark, Species.conj_gluon]

/-- **The two charged-current channels select disjoint species** exactly when no flavour is both
up-type and down-type. -/
theorem disjoint_wMinusSpecies_wPlusSpecies_iff :
    Disjoint (wMinusSpecies up down) (wPlusSpecies up down) ↔ ∀ i j, up i ≠ down j := by
  rw [Set.disjoint_left]
  constructor
  · rintro hd i j hij
    exact hd ((quark_mem_wMinusSpecies_iff up down _).2 ⟨i, rfl⟩)
      ((quark_mem_wPlusSpecies_iff up down _).2 ⟨j, hij.symm⟩)
  · rintro hne (a | a | _) hm hp
    · obtain ⟨i, rfl⟩ := (quark_mem_wMinusSpecies_iff up down _).1 hm
      obtain ⟨j, hj⟩ := (quark_mem_wPlusSpecies_iff up down _).1 hp
      exact hne i j hj.symm
    · obtain ⟨j, rfl⟩ := (antiquark_mem_wMinusSpecies_iff up down _).1 hm
      obtain ⟨i, hi⟩ := (antiquark_mem_wPlusSpecies_iff up down _).1 hp
      exact hne i j hi
    · exact gluon_notMem_wMinusSpecies up down hm

end FlavourSelection

/-- **Flavour selection for `W⁻`.** The leading-order `W⁻` cross section depends on the parton
densities only through those of the up-type quarks and the down-type antiquarks. -/
theorem dependsOn_chargedCurrentMinusLO :
    DependsOn (fun f : Pdf (Species Flavor) => chargedCurrentMinusLO K GF mW ℓ h V up down f)
      (wMinusSpecies up down) := by
  intro f f' hff'
  have hq : ∀ i, f (quark (up i)) = f' (quark (up i)) := fun i =>
    hff' _ ((quark_mem_wMinusSpecies_iff up down _).2 ⟨i, rfl⟩)
  have ha : ∀ j, f (antiquark (down j)) = f' (antiquark (down j)) := fun j =>
    hff' _ ((antiquark_mem_wMinusSpecies_iff up down _).2 ⟨j, rfl⟩)
  simp only [chargedCurrentMinusLO_def, f2CCMinusLO_def, xf3CCMinusLO_def, hq, ha]

/-- **Flavour selection for `W⁺`.** The leading-order `W⁺` cross section depends on the parton
densities only through those of the down-type quarks and the up-type antiquarks. -/
theorem dependsOn_chargedCurrentPlusLO :
    DependsOn (fun f : Pdf (Species Flavor) => chargedCurrentPlusLO K GF mW ℓ h V up down f)
      (wPlusSpecies up down) := by
  intro f f' hff'
  have hq : ∀ j, f (quark (down j)) = f' (quark (down j)) := fun j =>
    hff' _ ((quark_mem_wPlusSpecies_iff up down _).2 ⟨j, rfl⟩)
  have ha : ∀ i, f (antiquark (up i)) = f' (antiquark (up i)) := fun i =>
    hff' _ ((antiquark_mem_wPlusSpecies_iff up down _).2 ⟨i, rfl⟩)
  simp only [chargedCurrentPlusLO_def, f2CCPlusLO_def, xf3CCPlusLO_def, hq, ha]

section Selection

variable {K GF mW V up down}
variable (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0)
  (hpk : g K.p K.k ≠ 0) (hx : K.xBj g ≠ 0) (hGF : GF ≠ 0) (hmW : mW ≠ 0) (hQ2 : 0 ≤ K.Q2 g)
  (hy : K.yInel g ≠ 1) (hup : Injective up) (hdown : Injective down)
  (hrow : ∀ i, ∃ j, V i j ≠ 0) (hcol : ∀ j, ∃ i, V i j ≠ 0)
include hk hk' hp hpk hx hGF hmW hQ2 hy hup hdown hrow hcol

/-- The leading-order electron cross section is nonzero on the density that is one on a single
`W⁻`-absorbing species and zero elsewhere. -/
private theorem chargedCurrentMinusLO_lepton_false_single_ne_zero [DecidableEq Flavor]
    {s : Species Flavor}
    (hs : s ∈ wMinusSpecies up down) :
    chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down
      (fun t _ _ => if t = s then 1 else 0) ≠ 0 := by
  rw [chargedCurrentMinusLO_lepton_false K GF mW V up down _ hk hk' hp hpk hx]
  have hW : mW ^ 2 + K.Q2 g ≠ 0 := by positivity
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hGF) Real.pi_ne_zero)
    (pow_ne_zero 2 (div_ne_zero (pow_ne_zero 2 hmW) hW))) ?_
  rcases hs with ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩
  · obtain ⟨j, hj⟩ := hrow i₀
    simp only [mul_ite, mul_one, mul_zero, add_zero, reduceCtorEq, ↓reduceIte]
    -- Only the row `i₀` survives, since `up` is injective.
    rw [Finset.sum_eq_single i₀ (fun i _ hi => Finset.sum_eq_zero fun _ _ =>
        ite_eq_right fun h => hi (hup (Species.quark.inj h)))
      (fun h => absurd (Finset.mem_univ i₀) h), Finset.sum_congr rfl fun _ _ => ite_eq_left rfl]
    exact (Finset.sum_pos' (fun _ _ => by positivity)
      ⟨j, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hj) 2⟩).ne'
  · obtain ⟨i, hi⟩ := hcol j₀
    simp only [mul_ite, mul_one, mul_zero, zero_add, reduceCtorEq, ↓reduceIte]
    -- Only the column `j₀` survives, since `down` is injective.
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_eq_single j₀ (fun j _ hj =>
        ite_eq_right fun h => hj (hdown (Species.antiquark.inj h)))
      (fun h => absurd (Finset.mem_univ j₀) h), Finset.sum_congr rfl fun _ _ => ite_eq_left rfl,
      ← Finset.sum_mul]
    exact mul_ne_zero (Finset.sum_pos' (fun _ _ => by positivity)
      ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩).ne'
      (pow_ne_zero 2 (sub_ne_zero.2 hy.symm))

/-- **Flavour selection for an electron beam, as an equality of index sets.** For a left-handed
electron, the leading-order `W⁻` cross section is determined by the densities
on a set `S` of species exactly when `S` contains every up-type quark and every down-type
antiquark. So `wMinusSpecies` is the smallest such set. The hypotheses are the nondegeneracy
conditions under which each of these species contributes: massless leptons and target,
`x ≠ 0`, `G_F ≠ 0`, `M_W ≠ 0`, `Q² ≥ 0`, `y ≠ 1` (at `y = 1` the antiquarks drop out),
injective flavour labels, and no vanishing row or column of the mixing matrix. -/
theorem dependsOn_chargedCurrentMinusLO_lepton_false_iff {S : Set (Species Flavor)} :
    DependsOn (fun f : Pdf (Species Flavor) =>
        chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down f) S ↔
      wMinusSpecies up down ⊆ S := by
  classical
  refine ⟨fun hS s hs => ?_, fun hsub => (dependsOn_chargedCurrentMinusLO K GF mW _ false V up
    down).mono hsub⟩
  by_contra hsS
  apply chargedCurrentMinusLO_lepton_false_single_ne_zero hk hk' hp hpk hx hGF hmW hQ2 hy hup
    hdown hrow hcol hs
  refine (hS (y := 0) fun t ht => ?_).trans ?_
  · simp [ne_of_mem_of_not_mem ht hsS, Pi.zero_def]
  · simp [chargedCurrentMinusLO_lepton_false K GF mW V up down _ hk hk' hp hpk hx]

/-- **Flavour selection for a positron beam, as an equality of index sets.** For a right-handed
positron, the leading-order `W⁺` cross section is determined by the densities on a
set `S` of species exactly when `S` contains every down-type quark and every up-type antiquark,
under the nondegeneracy hypotheses of `dependsOn_chargedCurrentMinusLO_lepton_false_iff`. -/
theorem dependsOn_chargedCurrentPlusLO_antilepton_true_iff {S : Set (Species Flavor)} :
    DependsOn (fun f : Pdf (Species Flavor) =>
        chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f) S ↔
      wPlusSpecies up down ⊆ S := by
  classical
  refine ⟨fun hS s hs => ?_, fun hsub => (dependsOn_chargedCurrentPlusLO K GF mW _ true V up
    down).mono hsub⟩
  by_contra hsS
  apply chargedCurrentMinusLO_lepton_false_single_ne_zero hk hk' hp hpk hx hGF hmW hQ2 hy hup
    hdown hrow hcol ((conj_mem_wMinusSpecies_iff up down s).2 hs)
  have hconj : (fun t _ _ => if t = s.conj then 1 else 0 : Pdf (Species Flavor)) =
      chargeConj (fun t _ _ => if t = s then 1 else 0) := by
    funext t x Q2
    simp [chargeConj_apply, Species.conj_involutive.eq_iff]
  rw [hconj, ← chargedCurrentPlusLO_antilepton_true_eq_chargedCurrentMinusLO_chargeConj K GF mW V
    up down _ 0 hk hk' (by simp [hp]) hpk]
  refine (hS (y := 0) fun t ht => ?_).trans ?_
  · simp [ne_of_mem_of_not_mem ht hsS, Pi.zero_def]
  · simp [chargedCurrentPlusLO_antilepton_true K GF mW V up down _ hk hk' hp hpk hx]

end Selection

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
