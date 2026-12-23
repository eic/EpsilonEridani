/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.Contraction
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.ChargedCurrent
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
the Standard Model vertex is `γ^μ (1 - γ⁵) = 2 γ^μ P_L`
(`Electroweak.leptonChargedCurrentCouplings`, the pair `(1, 1)`), with `P_L` the left chiral
projector (`Electroweak.leptonChargedCurrentCouplings_va_eq_two_smul_leftChiralProjector`). As in
`CrossSection.neutralCurrent`, an incoming antilepton is described by the charge-conjugate pair
`(-1, 1)` (`Electroweak.antileptonChargedCurrentCouplings`), whose vertex is `-2 γ^μ P_R`.

With the charged-current interaction `-(g / (2√2)) ψbar γ^μ (1 - γ⁵) ψ' W_μ` and
`G_F / √2 = g² / (8 M_W²)`, the `W`-exchange amplitude is the photon-exchange one with `e²/Q²`
replaced by `(g²/8) / (Q² + M_W²)`. In the normalisation of `Inclusive.dSigmaDxDQ2` this replaces
the photon flux factor `K / (x Q²) = 2π α² / (x Q⁴)` by `G_F² / (16 π x) · (M_W² / (M_W² + Q²))²`,
the square of the `W` propagator relative to its value at `Q² = 0`. The hadronic structure functions
`F₁`, `F₂`, `F₃` are those of the `W` current `γ^μ (1 - γ⁵)` on the target, in the normalisation
of `DIS.f2CCMinusLO`, which at leading order gives `F₂ = 2 x Σ ‖V_ij‖² (u_i + dbar_j)`.

## Main results

* `CrossSection.chargedCurrentCrossSection_eq_mul_crossSectionBracket`: for massless leptons,
  target mass `M` and `p·k ≠ 0`, the charged-current cross section is
  `G_F²/(16π x) (M_W²/(M_W² + Q²))² (g_V - λ g_A)²` times the inclusive bracket
  `Inclusive.crossSectionBracket` at helicity sign `λ`.
* **The helicity theorem.** `CrossSection.chargedCurrentCrossSection_true_eq_zero_of_gR_eq_zero`:
  for a purely left-handed vertex (`g_R = 0`), the cross section of a right-handed beam vanishes
  identically, at every kinematic point and for all structure functions `F₁`, `F₂`, `F₃`. The
  proof is the chiral projection: the right-helicity spin density `P_R (slash k)` is annihilated
  by the left-handed vertex (`Electroweak.helicityProjector_mul_va`), so the Dirac trace itself
  vanishes (`Electroweak.helicityLeptonicTrace_eq_zero_of_helicityCoupling_eq_zero`). In
  particular a right-handed electron and a left-handed positron have no charged-current cross
  section (`CrossSection.chargedCurrentCrossSection_lepton_true`,
  `CrossSection.chargedCurrentCrossSection_antilepton_false`). The hypotheses are named: the
  lepton is massless, which enters through the spin density, and the current is purely
  left-handed.
* **Leading order with quark mixing.** `CrossSection.chargedCurrentMinusLO` and
  `CrossSection.chargedCurrentPlusLO` evaluate the cross section on the parton-model structure
  functions `DIS.f2CCMinusLO`, `DIS.xf3CCMinusLO` (and their `W⁺` versions) with mixing matrix `V`
  and the Callan–Gross `F₁ = F₂ / (2x)`. They depend on `V` only through the moduli of its entries
  (`CrossSection.chargedCurrentMinusLO_eq_of_norm_eq`). For any vertex `ℓ` and helicity, with
  massless leptons and target, `p·k ≠ 0` and `x ≠ 0`, they are
  `G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)² Σᵢⱼ ‖V_ij‖² (w u_i + w' dbar_j)` and
  `G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)² Σᵢⱼ ‖V_ij‖² (w d_j + w' ubar_i)`, with weights
  `(w, w') = (1, (1-y)²)` for a left-handed beam and `((1-y)², 1)` for a right-handed one
  (`CrossSection.chargedCurrentMinusLO_eq`, `CrossSection.chargedCurrentPlusLO_eq`). The
  electron, antineutrino, neutrino and positron cross sections are their specialisations
  (`CrossSection.chargedCurrentMinusLO_lepton_false`,
  `CrossSection.chargedCurrentMinusLO_antilepton_true`,
  `CrossSection.chargedCurrentPlusLO_lepton_false`,
  `CrossSection.chargedCurrentPlusLO_antilepton_true`).
* **Flavour selection.** A `W⁻` is absorbed by the up-type quarks and the down-type antiquarks
  (`DIS.wMinusSpecies`), a `W⁺` by the down-type quarks and the up-type antiquarks
  (`DIS.wPlusSpecies`). The leading-order cross sections depend only on the densities of
  these species (`CrossSection.dependsOn_chargedCurrentMinusLO`,
  `CrossSection.dependsOn_chargedCurrentPlusLO`), as the structure functions do
  (`DIS.dependsOn_f2CCMinusLO` and its siblings). For a beam whose helicity the vertex does not
  annihilate, `g_V - λ g_A ≠ 0`, these sets are exactly the species the cross section sees: it is
  determined by the densities on a set `S` if and only if `S` contains them
  (`CrossSection.dependsOn_chargedCurrentMinusLO_iff`,
  `CrossSection.dependsOn_chargedCurrentPlusLO_iff`), under the nondegeneracy hypotheses of these
  theorems: massless leptons and target, `p·k ≠ 0`, `x ≠ 0`, `G_F ≠ 0`, `M_W ≠ 0`, `Q² ≥ 0`,
  `y ≠ 1` and no vanishing row or column of the mixing matrix.
* **Charge conjugation.** A right-handed antilepton on the parity-odd structure function `-F₃`
  has the cross section of a left-handed lepton on `F₃`, at every kinematic point
  (`chargedCurrentCrossSection_antilepton_true_neg_eq_chargedCurrentCrossSection_lepton_false`),
  so at leading order the positron cross section is the electron cross section of the
  charge-conjugate target
  (`CrossSection.chargedCurrentPlusLO_antilepton_true_eq_chargedCurrentMinusLO_chargeConj`).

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
open Particles.Parton.PDF (Pdf chargeConj chargeConj_apply chargeConj_single)

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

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
def chargedCurrentCrossSection (GF mW : ℝ) (ℓ : VectorAxialCouplings) (h : Bool)
    (F1 F2 F3 : ℝ) : ℝ :=
  GF ^ 2 / (16 * Real.pi * K.xBj g) * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
    (K.yInel g ^ 2 / (2 * g K.p K.q)) * helicityLeptonicContraction K h ℓ ℓ F1 F2 F3

/-- The charged-current cross section unfolded. -/
theorem chargedCurrentCrossSection_def (GF mW : ℝ) (ℓ : VectorAxialCouplings) (h : Bool)
    (F1 F2 F3 : ℝ) :
    chargedCurrentCrossSection K GF mW ℓ h F1 F2 F3 =
      GF ^ 2 / (16 * Real.pi * K.xBj g) * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        (K.yInel g ^ 2 / (2 * g K.p K.q)) * helicityLeptonicContraction K h ℓ ℓ F1 F2 F3 :=
  (rfl)

/-- **The charged-current cross section in the structure functions.** For massless leptons,
target mass `M` and `p·k ≠ 0`, the charged-current cross section is the coupling factor
`(c_V - λ c_A)²` of the two vertices times `G_F² / (16 π x) (M_W² / (M_W² + Q²))²` and the
inclusive bracket at helicity sign `λ`. When `p·q = 0`, both sides vanish under the totalised
division convention. -/
theorem chargedCurrentCrossSection_eq_mul_crossSectionBracket (GF mW : ℝ) (ℓ : VectorAxialCouplings)
    (h : Bool) (M F1 F2 F3 : ℝ) (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0)
    (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0) :
    chargedCurrentCrossSection K GF mW ℓ h F1 F2 F3 =
      GF ^ 2 / (16 * Real.pi * K.xBj g) * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        ℓ.helicityCoupling h ^ 2 *
          crossSectionBracket M (helicitySign h) (K.xBj g) (K.Q2 g) (K.yInel g) F1 F2 F3 := by
  by_cases hpq : g K.p K.q = 0
  · simp [chargedCurrentCrossSection_def, DisKinematics.xBj_def, hpq]
  have hy : K.yInel g ^ 2 / (2 * g K.p K.q) * helicityLeptonicContraction K h ℓ ℓ F1 F2 F3 =
      ℓ.helicityCoupling h ^ 2 *
        crossSectionBracket M (helicitySign h) (K.xBj g) (K.Q2 g) (K.yInel g) F1 F2 F3 := by
    rw [div_mul_eq_mul_div, yInel_sq_mul_helicityLeptonicContraction K h ℓ ℓ M F1 F2 F3 hk hk' hp
      hpk]
    field_simp
  rw [chargedCurrentCrossSection_def, mul_assoc _ (K.yInel g ^ 2 / _), hy]
  ring

/-- **The helicity theorem, general form.** If the vertex annihilates the chiral component of
helicity `λ`, `c_V - λ c_A = 0`, the cross section of a beam of that helicity vanishes
identically: at every kinematic point and for all structure functions `F₁`, `F₂`, `F₃`. -/
theorem chargedCurrentCrossSection_eq_zero_of_helicityCoupling_eq_zero (GF mW : ℝ)
    {ℓ : VectorAxialCouplings} {h : Bool} (hℓ : ℓ.helicityCoupling h = 0)
    (F1 F2 F3 : ℝ) : chargedCurrentCrossSection K GF mW ℓ h F1 F2 F3 = 0 := by
  simp [chargedCurrentCrossSection_def, helicityLeptonicContraction_def,
    helicityLeptonicTrace_eq_zero_of_helicityCoupling_eq_zero K (Or.inl hℓ)]

/-- **The charged-current helicity theorem.** For a massless lepton and a purely left-handed
vertex (`g_R = 0`), the cross section of a right-handed beam is identically zero. -/
theorem chargedCurrentCrossSection_true_eq_zero_of_gR_eq_zero (GF mW : ℝ)
    {ℓ : VectorAxialCouplings} (hℓ : ℓ.gR = 0) (F1 F2 F3 : ℝ) :
    chargedCurrentCrossSection K GF mW ℓ true F1 F2 F3 = 0 :=
  chargedCurrentCrossSection_eq_zero_of_helicityCoupling_eq_zero K GF mW (by simp [hℓ]) F1 F2 F3

/-- For a massless antilepton and a vertex with no left-handed coupling (`g_L = 0`), the cross
section of a left-handed beam is identically zero. -/
theorem chargedCurrentCrossSection_false_eq_zero_of_gL_eq_zero (GF mW : ℝ)
    {ℓ : VectorAxialCouplings} (hℓ : ℓ.gL = 0) (F1 F2 F3 : ℝ) :
    chargedCurrentCrossSection K GF mW ℓ false F1 F2 F3 = 0 :=
  chargedCurrentCrossSection_eq_zero_of_helicityCoupling_eq_zero K GF mW (by simp [hℓ]) F1 F2 F3

/-- A right-handed lepton has no charged-current cross section. -/
@[simp]
theorem chargedCurrentCrossSection_lepton_true (GF mW F1 F2 F3 : ℝ) :
    chargedCurrentCrossSection K GF mW leptonChargedCurrentCouplings true F1 F2 F3 = 0 :=
  chargedCurrentCrossSection_true_eq_zero_of_gR_eq_zero K GF mW leptonChargedCurrentCouplings_gR F1
    F2 F3

/-- A left-handed antilepton has no charged-current cross section. -/
@[simp]
theorem chargedCurrentCrossSection_antilepton_false (GF mW F1 F2 F3 : ℝ) :
    chargedCurrentCrossSection K GF mW antileptonChargedCurrentCouplings false F1 F2 F3 = 0 :=
  chargedCurrentCrossSection_false_eq_zero_of_gL_eq_zero K GF mW
    antileptonChargedCurrentCouplings_gL F1 F2 F3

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
def chargedCurrentMinusLO (GF mW : ℝ) (ℓ : VectorAxialCouplings) (h : Bool)
    (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor) (f : Pdf (Species Flavor)) : ℝ :=
  chargedCurrentCrossSection K GF mW ℓ h
    (f2CCMinusLO V up down f (K.xBj g) (K.Q2 g) / (2 * K.xBj g))
    (f2CCMinusLO V up down f (K.xBj g) (K.Q2 g))
    (xf3CCMinusLO V up down f (K.xBj g) (K.Q2 g) / K.xBj g)

/-- The leading-order charged-current cross section for absorption of a `W⁺` (an incoming
positron, with `ℓ = antileptonChargedCurrentCouplings`, or neutrino, with
`ℓ = leptonChargedCurrentCouplings`), with `F₂ = DIS.f2CCPlusLO`, `x F₃ = DIS.xf3CCPlusLO` and the
Callan–Gross `F₁ = F₂ / (2x)`. -/
def chargedCurrentPlusLO (GF mW : ℝ) (ℓ : VectorAxialCouplings) (h : Bool)
    (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor) (f : Pdf (Species Flavor)) : ℝ :=
  chargedCurrentCrossSection K GF mW ℓ h
    (f2CCPlusLO V up down f (K.xBj g) (K.Q2 g) / (2 * K.xBj g))
    (f2CCPlusLO V up down f (K.xBj g) (K.Q2 g))
    (xf3CCPlusLO V up down f (K.xBj g) (K.Q2 g) / K.xBj g)

variable (GF mW : ℝ) (ℓ : VectorAxialCouplings) (h : Bool) (V : Matrix ι κ ℂ)
  (up : ι → Flavor) (down : κ → Flavor) (f : Pdf (Species Flavor))

/-- The `W⁻` leading-order cross section unfolded. -/
theorem chargedCurrentMinusLO_def :
    chargedCurrentMinusLO K GF mW ℓ h V up down f =
      chargedCurrentCrossSection K GF mW ℓ h
        (f2CCMinusLO V up down f (K.xBj g) (K.Q2 g) / (2 * K.xBj g))
        (f2CCMinusLO V up down f (K.xBj g) (K.Q2 g))
        (xf3CCMinusLO V up down f (K.xBj g) (K.Q2 g) / K.xBj g) :=
  (rfl)

/-- The `W⁺` leading-order cross section unfolded. -/
theorem chargedCurrentPlusLO_def :
    chargedCurrentPlusLO K GF mW ℓ h V up down f =
      chargedCurrentCrossSection K GF mW ℓ h
        (f2CCPlusLO V up down f (K.xBj g) (K.Q2 g) / (2 * K.xBj g))
        (f2CCPlusLO V up down f (K.xBj g) (K.Q2 g))
        (xf3CCPlusLO V up down f (K.xBj g) (K.Q2 g) / K.xBj g) :=
  (rfl)

/-- A right-handed electron has no leading-order `W⁻`-exchange cross section. -/
@[simp]
theorem chargedCurrentMinusLO_lepton_true :
    chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings true V up down f = 0 :=
  chargedCurrentCrossSection_lepton_true K GF mW _ _ _

/-- A left-handed positron has no leading-order `W⁺`-exchange cross section. -/
@[simp]
theorem chargedCurrentPlusLO_antilepton_false :
    chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings false V up down f = 0 :=
  chargedCurrentCrossSection_antilepton_false K GF mW _ _ _

/-- A left-handed antineutrino has no leading-order `W⁻`-exchange cross section. -/
@[simp]
theorem chargedCurrentMinusLO_antilepton_false :
    chargedCurrentMinusLO K GF mW antileptonChargedCurrentCouplings false V up down f = 0 :=
  chargedCurrentCrossSection_antilepton_false K GF mW _ _ _

/-- A right-handed neutrino has no leading-order `W⁺`-exchange cross section. -/
@[simp]
theorem chargedCurrentPlusLO_lepton_true :
    chargedCurrentPlusLO K GF mW leptonChargedCurrentCouplings true V up down f = 0 :=
  chargedCurrentCrossSection_lepton_true K GF mW _ _ _

/-!
### Dependence on the mixing matrix
-/

variable {V} in
/-- **The `W⁻` cross section sees only the moduli of the mixing matrix.** Two mixing matrices
whose entries have equal moduli give the same leading-order cross section. -/
theorem chargedCurrentMinusLO_eq_of_norm_eq {W : Matrix ι κ ℂ} (hVW : ∀ i j, ‖V i j‖ = ‖W i j‖) :
    chargedCurrentMinusLO K GF mW ℓ h V up down f =
      chargedCurrentMinusLO K GF mW ℓ h W up down f := by
  rw [chargedCurrentMinusLO_def, chargedCurrentMinusLO_def, f2CCMinusLO_eq_of_norm_eq hVW,
    xf3CCMinusLO_eq_of_norm_eq hVW]

variable {V} in
/-- **The `W⁺` cross section sees only the moduli of the mixing matrix.** -/
theorem chargedCurrentPlusLO_eq_of_norm_eq {W : Matrix ι κ ℂ} (hVW : ∀ i j, ‖V i j‖ = ‖W i j‖) :
    chargedCurrentPlusLO K GF mW ℓ h V up down f =
      chargedCurrentPlusLO K GF mW ℓ h W up down f := by
  rw [chargedCurrentPlusLO_def, chargedCurrentPlusLO_def, f2CCPlusLO_eq_of_norm_eq hVW,
    xf3CCPlusLO_eq_of_norm_eq hVW]

/-!
### Charge conjugation
-/

/-- **Charge conjugation of the charged-current cross section.** A right-handed antilepton on a
hadronic tensor with parity-odd structure function `-F₃` has the cross section of a left-handed
lepton on `F₃`, at every kinematic point: both vertices have squared chiral coupling `4`, and the
contraction depends on the helicity sign `λ` and `F₃` only through `λ F₃`. -/
theorem chargedCurrentCrossSection_antilepton_true_neg_eq_chargedCurrentCrossSection_lepton_false
    (F1 F2 F3 : ℝ) :
    chargedCurrentCrossSection K GF mW antileptonChargedCurrentCouplings true F1 F2 (-F3) =
      chargedCurrentCrossSection K GF mW leptonChargedCurrentCouplings false F1 F2 F3 := by
  simp only [chargedCurrentCrossSection_def]
  congr 1
  exact helicityLeptonicContraction_congr K
    (by norm_num [VectorAxialCouplings.helicityCoupling_def]) (by simp) F1 F2

/-- **The positron cross section is the electron cross section of the charge-conjugate target.**
The leading-order `W⁺` cross section of a right-handed positron is the `W⁻` cross section of a
left-handed electron on the target with quarks and antiquarks exchanged. -/
theorem chargedCurrentPlusLO_antilepton_true_eq_chargedCurrentMinusLO_chargeConj :
    chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f =
      chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down
        (chargeConj f) := by
  rw [chargedCurrentPlusLO_def, chargedCurrentMinusLO_def, f2CCPlusLO_eq_f2CCMinusLO_chargeConj,
    xf3CCPlusLO_eq_neg_xf3CCMinusLO_chargeConj, neg_div,
    chargedCurrentCrossSection_antilepton_true_neg_eq_chargedCurrentCrossSection_lepton_false K GF
      mW]

/-!
### The closed forms at leading order
-/

/-- The cross section on structure functions of the leading-order form
`F₂ = 2x Σᵢⱼ c_ij (a_ij + b_ij)`, `x F₃ = 2x Σᵢⱼ c_ij (a_ij - b_ij)` and the Callan–Gross
`F₁ = F₂ / (2x)`: the channels `a` and `b` enter with the weights `(1, (1-y)²)` for a left-handed
beam and `((1-y)², 1)` for a right-handed one. -/
private theorem chargedCurrentCrossSection_leadingOrder (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) (c a b : ι → κ → ℝ) :
    chargedCurrentCrossSection K GF mW ℓ h
        ((2 * K.xBj g * ∑ i, ∑ j, c i j * (a i j + b i j)) / (2 * K.xBj g))
        (2 * K.xBj g * ∑ i, ∑ j, c i j * (a i j + b i j))
        ((2 * K.xBj g * ∑ i, ∑ j, c i j * (a i j - b i j)) / K.xBj g) =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 *
        ∑ i, ∑ j, c i j * ((bif h then (1 - K.yInel g) ^ 2 else 1) * a i j +
          (bif h then 1 else (1 - K.yInel g) ^ 2) * b i j) := by
  rw [chargedCurrentCrossSection_eq_mul_crossSectionBracket K GF mW ℓ h 0 _ _ _ hk hk'
    (by simp [hp]) hpk]
  -- Split each channel term into its `F₂` and `x F₃` parts.
  have hterm (w w' : ℝ) : ∑ i, ∑ j, c i j * (w * a i j + w' * b i j) =
      (w + w') / 2 * ∑ i, ∑ j, c i j * (a i j + b i j) +
        (w - w') / 2 * ∑ i, ∑ j, c i j * (a i j - b i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hterm]
  cases h <;>
  · simp only [crossSectionBracket_def, VectorAxialCouplings.helicityCoupling_def,
      helicitySign_false, helicitySign_true, Bool.cond_false, Bool.cond_true, Yminus_def]
    field_simp
    ring

/-- **The leading-order `W⁻` cross section.** For any vertex `ℓ` and helicity, massless leptons,
a massless target, `p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁻` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)² Σᵢⱼ ‖V_ij‖² (w u_i + w' dbar_j)`, with weights
`(w, w') = (1, (1-y)²)` for a left-handed beam and `((1-y)², 1)` for a right-handed one. -/
theorem chargedCurrentMinusLO_eq (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0)
    (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0) (hx : K.xBj g ≠ 0) :
    chargedCurrentMinusLO K GF mW ℓ h V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 *
          ((bif h then (1 - K.yInel g) ^ 2 else 1) * f (quark (up i)) (K.xBj g) (K.Q2 g) +
            (bif h then 1 else (1 - K.yInel g) ^ 2) *
              f (antiquark (down j)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentMinusLO_def, f2CCMinusLO_def, xf3CCMinusLO_def]
  exact chargedCurrentCrossSection_leadingOrder K GF mW ℓ h hk hk' hp hpk hx
    (fun i j => ‖V i j‖ ^ 2) (fun i _ => f (quark (up i)) (K.xBj g) (K.Q2 g))
    (fun _ j => f (antiquark (down j)) (K.xBj g) (K.Q2 g))

/-- **The leading-order `W⁺` cross section.** For any vertex `ℓ` and helicity, massless leptons,
a massless target, `p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁺` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)² Σᵢⱼ ‖V_ij‖² (w d_j + w' ubar_i)`, with weights
`(w, w') = (1, (1-y)²)` for a left-handed beam and `((1-y)², 1)` for a right-handed one. -/
theorem chargedCurrentPlusLO_eq (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0)
    (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0) (hx : K.xBj g ≠ 0) :
    chargedCurrentPlusLO K GF mW ℓ h V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 *
          ((bif h then (1 - K.yInel g) ^ 2 else 1) * f (quark (down j)) (K.xBj g) (K.Q2 g) +
            (bif h then 1 else (1 - K.yInel g) ^ 2) * f (antiquark (up i)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentPlusLO_def, f2CCPlusLO_def, xf3CCPlusLO_def]
  exact chargedCurrentCrossSection_leadingOrder K GF mW ℓ h hk hk' hp hpk hx
    (fun i j => ‖V i j‖ ^ 2) (fun _ j => f (quark (down j)) (K.xBj g) (K.Q2 g))
    (fun i _ => f (antiquark (up i)) (K.xBj g) (K.Q2 g))

/-- **The electron cross section.** For a left-handed electron, massless leptons, a massless
target, `p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁻` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² Σᵢⱼ ‖V_ij‖² (u_i + (1-y)² dbar_j)`. -/
theorem chargedCurrentMinusLO_lepton_false (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentMinusLO K GF mW leptonChargedCurrentCouplings false V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (up i)) (K.xBj g) (K.Q2 g) +
          (1 - K.yInel g) ^ 2 * f (antiquark (down j)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentMinusLO_eq K GF mW _ false V up down f hk hk' hp hpk hx]
  norm_num [VectorAxialCouplings.helicityCoupling_def]

/-- **The antineutrino cross section.** For a right-handed antineutrino, massless leptons, a
massless target, `p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁻` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² Σᵢⱼ ‖V_ij‖² ((1-y)² u_i + dbar_j)`. -/
theorem chargedCurrentMinusLO_antilepton_true (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentMinusLO K GF mW antileptonChargedCurrentCouplings true V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 * ((1 - K.yInel g) ^ 2 * f (quark (up i)) (K.xBj g) (K.Q2 g) +
          f (antiquark (down j)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentMinusLO_eq K GF mW _ true V up down f hk hk' hp hpk hx]
  norm_num [VectorAxialCouplings.helicityCoupling_def]

/-- **The neutrino cross section.** For a left-handed neutrino, massless leptons, a massless
target, `p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁺` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² Σᵢⱼ ‖V_ij‖² (d_j + (1-y)² ubar_i)`. -/
theorem chargedCurrentPlusLO_lepton_false (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentPlusLO K GF mW leptonChargedCurrentCouplings false V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (down j)) (K.xBj g) (K.Q2 g) +
          (1 - K.yInel g) ^ 2 * f (antiquark (up i)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentPlusLO_eq K GF mW _ false V up down f hk hk' hp hpk hx]
  norm_num [VectorAxialCouplings.helicityCoupling_def]

/-- **The positron cross section.** For a right-handed positron, massless leptons, a massless
target, `p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁺` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² Σᵢⱼ ‖V_ij‖² (ū_i + (1-y)² d_j)`. -/
theorem chargedCurrentPlusLO_antilepton_true (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (antiquark (up i)) (K.xBj g) (K.Q2 g) +
          (1 - K.yInel g) ^ 2 * f (quark (down j)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentPlusLO_antilepton_true_eq_chargedCurrentMinusLO_chargeConj K GF mW V up down f,
    chargedCurrentMinusLO_lepton_false K GF mW V up down _ hk hk' hp
    hpk hx]
  simp only [chargeConj_apply, Species.conj_quark, Species.conj_antiquark]

/-!
### Flavour selection
-/

/-- **Flavour selection for `W⁻`.** The leading-order `W⁻` cross section depends on the parton
densities only through those of the up-type quarks and the down-type antiquarks. -/
theorem dependsOn_chargedCurrentMinusLO :
    DependsOn (fun f : Pdf (Species Flavor) => chargedCurrentMinusLO K GF mW ℓ h V up down f)
      (wMinusSpecies up down) := by
  intro f f' hff'
  have h2 : f2CCMinusLO V up down f (K.xBj g) (K.Q2 g) = f2CCMinusLO V up down f' _ _ :=
    dependsOn_f2CCMinusLO V up down _ _ hff'
  have h3 : xf3CCMinusLO V up down f (K.xBj g) (K.Q2 g) = xf3CCMinusLO V up down f' _ _ :=
    dependsOn_xf3CCMinusLO V up down _ _ hff'
  simp only [chargedCurrentMinusLO_def, h2, h3]

/-- **Flavour selection for `W⁺`.** The leading-order `W⁺` cross section depends on the parton
densities only through those of the down-type quarks and the up-type antiquarks. -/
theorem dependsOn_chargedCurrentPlusLO :
    DependsOn (fun f : Pdf (Species Flavor) => chargedCurrentPlusLO K GF mW ℓ h V up down f)
      (wPlusSpecies up down) := by
  intro f f' hff'
  have h2 : f2CCPlusLO V up down f (K.xBj g) (K.Q2 g) = f2CCPlusLO V up down f' _ _ :=
    dependsOn_f2CCPlusLO V up down _ _ hff'
  have h3 : xf3CCPlusLO V up down f (K.xBj g) (K.Q2 g) = xf3CCPlusLO V up down f' _ _ :=
    dependsOn_xf3CCPlusLO V up down _ _ hff'
  simp only [chargedCurrentPlusLO_def, h2, h3]

/-- A double sum `Σᵢⱼ ‖V_ij‖² (w a_ij + w' b_ij)` of positive weights `w`, `w'` evaluated on the
density `Pi.single s 1` is positive as soon as some nonzero entry `V_ij` has `a_ij = s` or
`b_ij = s`. -/
private theorem sum_pi_single_pos [DecidableEq Flavor] {V : Matrix ι κ ℂ}
    {a b : ι → κ → Species Flavor} {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') {s : Species Flavor}
    (hs : ∃ i j, V i j ≠ 0 ∧ (a i j = s ∨ b i j = s)) (x Q2 : ℝ) :
    0 < ∑ i, ∑ j, ‖V i j‖ ^ 2 * (w * (Pi.single s 1 : Pdf (Species Flavor)) (a i j) x Q2 +
      w' * (Pi.single s 1 : Pdf (Species Flavor)) (b i j) x Q2) := by
  have h0 (t : Species Flavor) : 0 ≤ (Pi.single s 1 : Pdf (Species Flavor)) t x Q2 := by
    rcases eq_or_ne t s with rfl | ht
    · simp
    · simp [ht]
  have hterm (i j) : 0 ≤ ‖V i j‖ ^ 2 * (w * (Pi.single s 1 : Pdf (Species Flavor)) (a i j) x Q2 +
      w' * (Pi.single s 1 : Pdf (Species Flavor)) (b i j) x Q2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hw.le (h0 _)) (mul_nonneg hw'.le (h0 _)))
  obtain ⟨i, j, hij, hab⟩ := hs
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hterm i j)
      ⟨j, Finset.mem_univ _, mul_pos (pow_pos (norm_pos_iff.2 hij) 2) ?_⟩⟩
  rcases hab with rfl | rfl
  · exact add_pos_of_pos_of_nonneg (by simpa using hw) (mul_nonneg hw'.le (h0 _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hw.le (h0 _)) (by simpa using hw')

section Selection

variable {K GF mW ℓ h V up down}
variable (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0)
  (hpk : g K.p K.k ≠ 0) (hx : K.xBj g ≠ 0) (hGF : GF ≠ 0) (hmW : mW ≠ 0) (hQ2 : 0 ≤ K.Q2 g)
  (hy : K.yInel g ≠ 1) (hrow : ∀ i, ∃ j, V i j ≠ 0) (hcol : ∀ j, ∃ i, V i j ≠ 0)
  (hℓ : ℓ.helicityCoupling h ≠ 0)
include hk hk' hp hpk hx hGF hmW hQ2 hy hrow hcol hℓ

omit hk hk' hp hpk hx hGF hmW hQ2 hrow hcol hℓ in
/-- Both leading-order weights are positive away from `y = 1`. -/
private theorem cond_weights_pos :
    0 < (bif h then (1 - K.yInel g) ^ 2 else 1) ∧ 0 < (bif h then 1 else (1 - K.yInel g) ^ 2) := by
  have hy' : 0 < (1 - K.yInel g) ^ 2 := even_two.pow_pos (sub_ne_zero.2 hy.symm)
  cases h <;> simp [hy']

omit hk hk' hp hpk hx hy hrow hcol in
/-- The prefactor `G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)²` of the leading-order closed
forms is nonzero. -/
private theorem prefactor_ne_zero :
    GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 ≠ 0 := by
  have hW : mW ^ 2 + K.Q2 g ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hGF) Real.pi_ne_zero)
    (pow_ne_zero 2 (div_ne_zero (pow_ne_zero 2 hmW) hW)))
    (pow_ne_zero 2 (div_ne_zero hℓ two_ne_zero))

/-- **Flavour selection for `W⁻`: the minimal set of species.** For a beam whose helicity the
vertex does not annihilate, `g_V - λ g_A ≠ 0`, the leading-order `W⁻` cross section is determined
by the densities on a set `S` of species exactly when `S` contains every up-type quark and every
down-type antiquark. So `wMinusSpecies` is the smallest such set. The hypotheses are the
nondegeneracy conditions under which each of these species contributes: massless leptons and
target, `p·k ≠ 0`, `x ≠ 0`, `G_F ≠ 0`, `M_W ≠ 0`, `Q² ≥ 0`, `y ≠ 1` (at `y = 1` one of the two
channels drops out), and no vanishing row or column of the mixing matrix. -/
theorem dependsOn_chargedCurrentMinusLO_iff {S : Set (Species Flavor)} :
    DependsOn (fun f : Pdf (Species Flavor) => chargedCurrentMinusLO K GF mW ℓ h V up down f) S ↔
      wMinusSpecies up down ⊆ S := by
  classical
  refine ⟨fun hS s hs => ?_, fun hsub => (dependsOn_chargedCurrentMinusLO K GF mW ℓ h V up
    down).mono hsub⟩
  by_contra hsS
  have hne : chargedCurrentMinusLO K GF mW ℓ h V up down (Pi.single s 1) ≠ 0 := by
    rw [chargedCurrentMinusLO_eq K GF mW ℓ h V up down _ hk hk' hp hpk hx]
    refine mul_ne_zero (prefactor_ne_zero hGF hmW hQ2 hℓ)
      (sum_pi_single_pos (cond_weights_pos hy).1 (cond_weights_pos hy).2 ?_ _ _).ne'
    rcases (mem_wMinusSpecies_iff up down s).1 hs with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨j, hj⟩ := hrow i
      exact ⟨i, j, hj, Or.inl rfl⟩
    · obtain ⟨i, hi⟩ := hcol j
      exact ⟨i, j, hi, Or.inr rfl⟩
  apply hne
  refine (@hS _ 0 fun t ht => ?_).trans ?_
  · simp [Pi.single_eq_of_ne (ne_of_mem_of_not_mem ht hsS)]
  · simp [chargedCurrentMinusLO_eq K GF mW ℓ h V up down _ hk hk' hp hpk hx]

/-- **Flavour selection for `W⁺`: the minimal set of species.** For a beam whose helicity the
vertex does not annihilate, `g_V - λ g_A ≠ 0`, the leading-order `W⁺` cross section is determined
by the densities on a set `S` of species exactly when `S` contains every down-type quark and every
up-type antiquark, under the nondegeneracy hypotheses of `dependsOn_chargedCurrentMinusLO_iff`. -/
theorem dependsOn_chargedCurrentPlusLO_iff {S : Set (Species Flavor)} :
    DependsOn (fun f : Pdf (Species Flavor) => chargedCurrentPlusLO K GF mW ℓ h V up down f) S ↔
      wPlusSpecies up down ⊆ S := by
  classical
  refine ⟨fun hS s hs => ?_, fun hsub => (dependsOn_chargedCurrentPlusLO K GF mW ℓ h V up
    down).mono hsub⟩
  by_contra hsS
  have hne : chargedCurrentPlusLO K GF mW ℓ h V up down (Pi.single s 1) ≠ 0 := by
    rw [chargedCurrentPlusLO_eq K GF mW ℓ h V up down _ hk hk' hp hpk hx]
    refine mul_ne_zero (prefactor_ne_zero hGF hmW hQ2 hℓ)
      (sum_pi_single_pos (cond_weights_pos hy).1 (cond_weights_pos hy).2 ?_ _ _).ne'
    rcases (mem_wPlusSpecies_iff up down s).1 hs with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨i, hi⟩ := hcol j
      exact ⟨i, j, hi, Or.inl rfl⟩
    · obtain ⟨j, hj⟩ := hrow i
      exact ⟨i, j, hj, Or.inr rfl⟩
  apply hne
  refine (@hS _ 0 fun t ht => ?_).trans ?_
  · simp [Pi.single_eq_of_ne (ne_of_mem_of_not_mem ht hsS)]
  · simp [chargedCurrentPlusLO_eq K GF mW ℓ h V up down _ hk hk' hp hpk hx]

end Selection

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
