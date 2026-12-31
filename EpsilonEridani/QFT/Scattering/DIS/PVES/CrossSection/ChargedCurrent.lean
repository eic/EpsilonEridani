/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.Contraction
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.ChargedCurrent
public import EpsilonEridani.QFT.Scattering.DIS.ChargedCurrent
public import EpsilonEridani.Mathematics.Data.Matrix.Mul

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
* `CrossSection.zBosonTerm_zPhotonRatio_eq_chargedCurrentCrossSection_two_mul_couplings`: under
  the same hypotheses and for `α ≠ 0`, the pure-`Z` term of the tree-level neutral-current cross
  section, for any beam couplings, is this cross section at the mass of the `Z` and twice the
  couplings.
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
  massless leptons, target mass `M`, `p·k ≠ 0` and `x ≠ 0`, they are
  `G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)² Σᵢⱼ ‖V_ij‖² (w u_i + w' dbar_j)` and
  `G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)² Σᵢⱼ ‖V_ij‖² (w d_j + w' ubar_i)`, with weights
  `(w, w') = (1 - μ, (1-y)² - μ)` for a left-handed beam and `((1-y)² - μ, 1 - μ)` for a
  right-handed one, where `μ = M² x² y² / Q²` is the target-mass term
  (`CrossSection.chargedCurrentMinusLO_eq`, `CrossSection.chargedCurrentPlusLO_eq`). The
  electron, antineutrino, neutrino and positron cross sections on a massless target are their
  specialisations (`CrossSection.chargedCurrentMinusLO_lepton_false`,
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
  theorems: massless leptons, target mass `M`, `p·k ≠ 0`, `x ≠ 0`, `G_F ≠ 0`, `M_W ≠ 0`,
  `M_W² + Q² ≠ 0`, nonzero weights of both channels in the closed form (for a massless target,
  `y ≠ 1`) and no vanishing row or column of the mixing matrix.
* **The flavour weight.** At a fixed kinematic point the leading-order cross sections are linear
  functionals `ρ ↦ w ⬝ᵥ ρ` of the parton densities `ρ s = f s x Q²`. The `W⁻` weight
  `CrossSection.chargedCurrentMinusWeight w w' V up down` gives the up-type quark `up i` the
  coefficient `w Σⱼ ‖V i j‖²` and the down-type antiquark `down j` the coefficient
  `w' Σᵢ ‖V i j‖²` (`CrossSection.chargedCurrentMinusWeight_quark_up`,
  `CrossSection.chargedCurrentMinusWeight_antiquark_down`), and the `W⁻` cross section is the
  prefactor of `CrossSection.chargedCurrentMinusLO_eq` times its functional
  (`CrossSection.chargedCurrentMinusLO_eq_mul_dotProduct`). The `W⁺` cross section is the same
  prefactor times the functional of the charge-conjugate weight `w ∘ Species.conj` of the
  opposite helicity (`CrossSection.chargedCurrentPlusLO_eq_mul_dotProduct`).
* **Charge conjugation.** On the parity-odd structure function `-F₃`, a beam with vertex
  `(g_V, g_A)` has the cross section of a beam of the opposite helicity with the charge-conjugate
  vertex `(-g_V, g_A)` on `F₃`, at every kinematic point
  (`CrossSection.chargedCurrentCrossSection_neg_eq_chargedCurrentCrossSection_chargeConj_not`),
  so at leading order the `W⁺` cross section is the `W⁻` cross section of the charge-conjugate
  vertex, beam helicity and target
  (`CrossSection.chargedCurrentPlusLO_eq_chargedCurrentMinusLO_chargeConj`): the positron cross
  section is the electron cross section of the charge-conjugate target.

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
open Particles.Parton.Species (quark antiquark gluon)
open Particles.Parton.PDF (Pdf chargeConj chargeConj_apply chargeConj_chargeConj
  dependsOn_comp_chargeConj)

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
  rw [chargedCurrentCrossSection_def, mul_assoc _ (K.yInel g ^ 2 / _),
    yInel_sq_div_mul_helicityLeptonicContraction K h ℓ ℓ M F1 F2 F3 hk hk' hp hpk hpq]
  ring

/-- **One formula for `W` and `Z` exchange.** For massless leptons, target mass `M`, `p·k ≠ 0` and
`α ≠ 0`, the pure-`Z` term of a beam with any couplings `(g_V, g_A)`, at the photon flux factor
`2π α² / Q²` and the tree-level ratio `Electroweak.zPhotonRatio`, is the charged-current cross
section with vertex `(2 g_V, 2 g_A)`, at the mass of the `Z` and the same structure functions. The
factor `2` appears because the `W` vertex `γ^μ (1 - γ⁵)` has twice the normalisation of the `Z`
vertex `γ^μ (g_V - g_A γ⁵)` of a neutrino, where `g_V = g_A = T³ = 1/2`. -/
theorem zBosonTerm_zPhotonRatio_eq_chargedCurrentCrossSection_two_mul_couplings (α GF mZ : ℝ)
    (ℓ : VectorAxialCouplings) (h : Bool) (M F1 F2 F3 : ℝ) (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0) (hα : α ≠ 0) :
    zBosonTerm (2 * Real.pi * α ^ 2 / K.Q2 g) M (K.xBj g) (K.Q2 g) (K.yInel g)
        (zPhotonRatio α GF mZ (K.Q2 g)) ℓ h F1 F2 F3 =
      chargedCurrentCrossSection K GF mZ { gV := 2 * ℓ.gV, gA := 2 * ℓ.gA } h F1 F2 F3 := by
  rw [chargedCurrentCrossSection_eq_mul_crossSectionBracket K GF mZ _ h M _ _ _ hk hk' hp hpk]
  by_cases hQ : K.Q2 g = 0
  · -- At `Q² = 0` also `x = 0`, and both prefactors vanish under the totalised division.
    simp [DisKinematics.xBj_def, hQ]
  rw [zBosonTerm_zPhotonRatio (hα := hα) (hQ := hQ), VectorAxialCouplings.helicityCoupling_def,
    VectorAxialCouplings.helicityCoupling_def]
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
## The flavour weight of the `W⁻` cross section
-/

section Weight

variable {Flavor ι κ : Type} [DecidableEq Flavor] [Fintype ι] [Fintype κ]
  (w w' : ℝ) (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)

/-- The **flavour weight of the `W⁻` cross section**: with the mixing matrix `V` between the
up-type flavours `up i` and the down-type flavours `down j`, the quark of flavour `a` carries
`w Σ_{up i = a} Σⱼ ‖V i j‖²` and the antiquark of flavour `a` carries
`w' Σ_{down j = a} Σᵢ ‖V i j‖²`, for the quark and antiquark weights `w`, `w'` of the beam. The
gluon does not enter. -/
def chargedCurrentMinusWeight : Species Flavor → ℝ
  | .quark a => w * ∑ i, if up i = a then ∑ j, ‖V i j‖ ^ 2 else 0
  | .antiquark a => w' * ∑ j, if down j = a then ∑ i, ‖V i j‖ ^ 2 else 0
  | .gluon => 0

theorem chargedCurrentMinusWeight_quark (a : Flavor) :
    chargedCurrentMinusWeight w w' V up down (quark a) =
      w * ∑ i, if up i = a then ∑ j, ‖V i j‖ ^ 2 else 0 :=
  (rfl)

theorem chargedCurrentMinusWeight_antiquark (a : Flavor) :
    chargedCurrentMinusWeight w w' V up down (antiquark a) =
      w' * ∑ j, if down j = a then ∑ i, ‖V i j‖ ^ 2 else 0 :=
  (rfl)

@[simp]
theorem chargedCurrentMinusWeight_gluon : chargedCurrentMinusWeight w w' V up down gluon = 0 :=
  (rfl)

/-- For injective up-type flavours, the quark `up i` carries `w Σⱼ ‖V i j‖²`. -/
theorem chargedCurrentMinusWeight_quark_up (hup : Function.Injective up) (i : ι) :
    chargedCurrentMinusWeight w w' V up down (quark (up i)) = w * ∑ j, ‖V i j‖ ^ 2 := by
  rw [chargedCurrentMinusWeight_quark,
    Finset.sum_eq_single i (fun b _ hb => by simp [hup.ne hb])
      (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- For injective down-type flavours, the antiquark `down j` carries `w' Σᵢ ‖V i j‖²`. -/
theorem chargedCurrentMinusWeight_antiquark_down (hdown : Function.Injective down) (j : κ) :
    chargedCurrentMinusWeight w w' V up down (antiquark (down j)) = w' * ∑ i, ‖V i j‖ ^ 2 := by
  rw [chargedCurrentMinusWeight_antiquark, Finset.sum_eq_single j
    (fun b _ hb => by simp [hdown.ne hb]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

/-- A quark of a flavour that is not up-type has no `W⁻` weight. -/
theorem chargedCurrentMinusWeight_quark_eq_zero {a : Flavor} (ha : ∀ i, up i ≠ a) :
    chargedCurrentMinusWeight w w' V up down (quark a) = 0 := by
  simp [chargedCurrentMinusWeight_quark, ha]

/-- An antiquark of a flavour that is not down-type has no `W⁻` weight. -/
theorem chargedCurrentMinusWeight_antiquark_eq_zero {a : Flavor} (ha : ∀ j, down j ≠ a) :
    chargedCurrentMinusWeight w w' V up down (antiquark a) = 0 := by
  simp [chargedCurrentMinusWeight_antiquark, ha]

variable [Fintype Flavor]

/-- The functional of the `W⁻` weight:
`w ⬝ᵥ ρ = Σᵢⱼ ‖V i j‖² (w ρ(up i) + w' ρ(down j bar))`. -/
theorem chargedCurrentMinusWeight_dotProduct (ρ : Species Flavor → ℝ) :
    chargedCurrentMinusWeight w w' V up down ⬝ᵥ ρ =
      ∑ i, ∑ j, ‖V i j‖ ^ 2 * (w * ρ (quark (up i)) + w' * ρ (antiquark (down j))) := by
  -- Regroup each flavour sum by the mixing-matrix index that feeds it.
  have hfib {α : Type} [Fintype α] (σ : α → Flavor) (r : α → ℝ) (F : Flavor → ℝ) (a : ℝ) :
      ∑ b, (a * ∑ i, if σ i = b then r i else 0) * F b = a * ∑ i, r i * F (σ i) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  rw [dotProduct, Species.sum_univ, chargedCurrentMinusWeight_gluon, zero_mul, add_zero]
  simp only [chargedCurrentMinusWeight_quark, chargedCurrentMinusWeight_antiquark, hfib]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end Weight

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

/-- **Charge conjugation of the charged-current cross section.** On a hadronic tensor with
parity-odd structure function `-F₃`, a beam of helicity `λ` with vertex `(g_V, g_A)` has the cross
section of a beam of the opposite helicity with the charge-conjugate vertex `(-g_V, g_A)` on `F₃`,
at every kinematic point: the two have opposite helicity couplings, and the contraction depends on
the helicity sign `λ` and `F₃` only through `λ F₃`. -/
theorem chargedCurrentCrossSection_neg_eq_chargedCurrentCrossSection_chargeConj_not
    (F1 F2 F3 : ℝ) :
    chargedCurrentCrossSection K GF mW ℓ h F1 F2 (-F3) =
      chargedCurrentCrossSection K GF mW ℓ.chargeConj (!h) F1 F2 F3 := by
  simp only [chargedCurrentCrossSection_def]
  congr 1
  exact helicityLeptonicContraction_congr K
    (by rw [VectorAxialCouplings.helicityCoupling_chargeConj_not, neg_mul_neg])
    (by cases h <;> simp) F1 F2

/-- **The `W⁺` cross section is the `W⁻` cross section of the charge-conjugate target.** The
leading-order `W⁺` cross section of a beam of helicity `λ` with vertex `(g_V, g_A)` is the `W⁻`
cross section of a beam of the opposite helicity with the charge-conjugate vertex `(-g_V, g_A)`,
on the target with quarks and antiquarks exchanged. For a right-handed positron this is a
left-handed electron, for a left-handed neutrino a right-handed antineutrino. -/
theorem chargedCurrentPlusLO_eq_chargedCurrentMinusLO_chargeConj :
    chargedCurrentPlusLO K GF mW ℓ h V up down f =
      chargedCurrentMinusLO K GF mW ℓ.chargeConj (!h) V up down (chargeConj f) := by
  rw [chargedCurrentPlusLO_def, chargedCurrentMinusLO_def, f2CCPlusLO_eq_f2CCMinusLO_chargeConj,
    xf3CCPlusLO_eq_neg_xf3CCMinusLO_chargeConj, neg_div,
    chargedCurrentCrossSection_neg_eq_chargedCurrentCrossSection_chargeConj_not]

/-!
### The closed forms at leading order
-/

/-- **The leading-order `W⁻` cross section.** For any vertex `ℓ` and helicity, massless leptons,
target mass `M`, `p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁻` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)² Σᵢⱼ ‖V_ij‖² (w u_i + w' dbar_j)`, with weights
`(w, w') = (1 - μ, (1-y)² - μ)` for a left-handed beam and `((1-y)² - μ, 1 - μ)` for a
right-handed one, where `μ = M² x² y² / Q²` is the target-mass term of the inclusive bracket. -/
theorem chargedCurrentMinusLO_eq (M : ℝ) (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0)
    (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0) (hx : K.xBj g ≠ 0) :
    chargedCurrentMinusLO K GF mW ℓ h V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 *
          (((bif h then (1 - K.yInel g) ^ 2 else 1) -
              M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g) *
              f (quark (up i)) (K.xBj g) (K.Q2 g) +
            ((bif h then 1 else (1 - K.yInel g) ^ 2) -
              M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g) *
              f (antiquark (down j)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentMinusLO_def, chargedCurrentCrossSection_eq_mul_crossSectionBracket K GF mW ℓ h
    M _ _ _ hk hk' hp hpk, f2CCMinusLO_def, xf3CCMinusLO_def]
  -- Split each channel term into its `F₂` and `x F₃` parts.
  have hterm (w w' : ℝ) : ∑ i, ∑ j, ‖V i j‖ ^ 2 * (w * f (quark (up i)) (K.xBj g) (K.Q2 g) +
        w' * f (antiquark (down j)) (K.xBj g) (K.Q2 g)) =
      (w + w') / 2 * ∑ i, ∑ j, ‖V i j‖ ^ 2 *
          (f (quark (up i)) (K.xBj g) (K.Q2 g) + f (antiquark (down j)) (K.xBj g) (K.Q2 g)) +
        (w - w') / 2 * ∑ i, ∑ j, ‖V i j‖ ^ 2 *
          (f (quark (up i)) (K.xBj g) (K.Q2 g) - f (antiquark (down j)) (K.xBj g) (K.Q2 g)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hterm]
  cases h <;>
  · simp only [crossSectionBracket_def, VectorAxialCouplings.helicityCoupling_def,
      helicitySign_false, helicitySign_true, Bool.cond_false, Bool.cond_true, Yminus_def]
    -- The target-mass term enters both sides only as the common shift `μ` of the two weights.
    generalize M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g = μ
    field_simp
    ring

/-- **The leading-order `W⁺` cross section.** For any vertex `ℓ` and helicity, massless leptons,
target mass `M`, `p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁺` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)² Σᵢⱼ ‖V_ij‖² (w d_j + w' ubar_i)`, with weights
`(w, w') = (1 - μ, (1-y)² - μ)` for a left-handed beam and `((1-y)² - μ, 1 - μ)` for a
right-handed one, where `μ = M² x² y² / Q²` is the target-mass term of the inclusive bracket. -/
theorem chargedCurrentPlusLO_eq (M : ℝ) (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0)
    (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0) (hx : K.xBj g ≠ 0) :
    chargedCurrentPlusLO K GF mW ℓ h V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 *
          (((bif h then (1 - K.yInel g) ^ 2 else 1) -
              M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g) *
              f (quark (down j)) (K.xBj g) (K.Q2 g) +
            ((bif h then 1 else (1 - K.yInel g) ^ 2) -
              M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g) *
              f (antiquark (up i)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentPlusLO_eq_chargedCurrentMinusLO_chargeConj,
    chargedCurrentMinusLO_eq K GF mW _ _ V up down _ M hk hk' hp hpk hx,
    VectorAxialCouplings.helicityCoupling_chargeConj_not,
    neg_div, neg_sq]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  cases h <;>
  · simp only [chargeConj_apply, Species.conj_quark, Species.conj_antiquark, Bool.not_false,
      Bool.not_true, Bool.cond_false, Bool.cond_true]
    ring

section ThroughWeight

variable [DecidableEq Flavor] [Fintype Flavor]

/-- **The `W⁻` cross section through its weight.** For massless leptons, target mass `M`,
`p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁻` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)²` times the functional of the densities at the
kinematic point with the weight `chargedCurrentMinusWeight w w' V up down`, where
`(w, w') = (1 - μ, (1-y)² - μ)` for a left-handed beam and `((1-y)² - μ, 1 - μ)` for a
right-handed one, `μ = M² x² y² / Q²`. -/
theorem chargedCurrentMinusLO_eq_mul_dotProduct (M : ℝ) (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentMinusLO K GF mW ℓ h V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 *
        (chargedCurrentMinusWeight
            ((bif h then (1 - K.yInel g) ^ 2 else 1) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g)
            ((bif h then 1 else (1 - K.yInel g) ^ 2) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g)
            V up down ⬝ᵥ fun s => f s (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentMinusLO_eq K GF mW ℓ h V up down f M hk hk' hp hpk hx,
    chargedCurrentMinusWeight_dotProduct]

/-- **The `W⁺` cross section through its weight.** Under the hypotheses of
`chargedCurrentMinusLO_eq_mul_dotProduct`, the leading-order `W⁺` cross section is the same
prefactor times the functional with the charge conjugate `w ∘ conj` of the `W⁻` weight
`w = chargedCurrentMinusWeight w₁ w₂ V up down`, where `(w₁, w₂)` are the `W⁻` weights of the
opposite helicity. In particular a right-handed positron has the weight `w ∘ conj` of the `W⁻`
weight `w` of a left-handed electron at the same kinematic point. -/
theorem chargedCurrentPlusLO_eq_mul_dotProduct (M : ℝ) (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentPlusLO K GF mW ℓ h V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 *
        (chargedCurrentMinusWeight
            ((bif h then 1 else (1 - K.yInel g) ^ 2) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g)
            ((bif h then (1 - K.yInel g) ^ 2 else 1) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g)
            V up down ∘ Species.conj ⬝ᵥ fun s => f s (K.xBj g) (K.Q2 g)) := by
  -- Charge conjugation of the species moves from the weight onto the densities.
  rw [chargedCurrentPlusLO_eq K GF mW ℓ h V up down f M hk hk' hp hpk hx,
    Species.conj_involutive.comp_dotProduct,
    chargedCurrentMinusWeight_dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, Species.conj_quark, Species.conj_antiquark]
  ring

end ThroughWeight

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
  rw [chargedCurrentMinusLO_eq K GF mW _ false V up down f 0 hk hk' (by simp [hp]) hpk hx]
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
  rw [chargedCurrentMinusLO_eq K GF mW _ true V up down f 0 hk hk' (by simp [hp]) hpk hx]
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
  rw [chargedCurrentPlusLO_eq K GF mW _ false V up down f 0 hk hk' (by simp [hp]) hpk hx]
  norm_num [VectorAxialCouplings.helicityCoupling_def]

/-- **The positron cross section.** For a right-handed positron, massless leptons, a massless
target, `p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁺` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² Σᵢⱼ ‖V_ij‖² ((1-y)² d_j + ū_i)`. -/
theorem chargedCurrentPlusLO_antilepton_true (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = 0) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentPlusLO K GF mW antileptonChargedCurrentCouplings true V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
        ∑ i, ∑ j, ‖V i j‖ ^ 2 * ((1 - K.yInel g) ^ 2 * f (quark (down j)) (K.xBj g) (K.Q2 g) +
          f (antiquark (up i)) (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentPlusLO_eq K GF mW _ true V up down f 0 hk hk' (by simp [hp]) hpk hx]
  norm_num [VectorAxialCouplings.helicityCoupling_def]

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
  have hF := dependsOn_comp_chargeConj
    (dependsOn_chargedCurrentMinusLO K GF mW ℓ.chargeConj (!h) V up down)
  rw [preimage_conj_wMinusSpecies] at hF
  convert hF using 1
  funext f
  exact chargedCurrentPlusLO_eq_chargedCurrentMinusLO_chargeConj K GF mW ℓ h V up down f

/-- A mixing-weighted double sum `∑ᵢⱼ ‖V_ij‖² w c_ij` with `w ≠ 0` and nonnegative entries `c`
is nonzero as soon as one entry `V_ij ≠ 0` has `c_ij > 0`. -/
private theorem sum_sum_norm_sq_mul_mul_ne_zero {w : ℝ} {c : ι → κ → ℝ} (hw : w ≠ 0)
    (hc : ∀ i j, 0 ≤ c i j) {i j} (hij : V i j ≠ 0) (hpos : 0 < c i j) :
    ∑ i, ∑ j, ‖V i j‖ ^ 2 * (w * c i j) ≠ 0 := by
  simp_rw [mul_left_comm _ w, ← Finset.mul_sum]
  have hterm (i j) : 0 ≤ ‖V i j‖ ^ 2 * c i j := mul_nonneg (sq_nonneg _) (hc i j)
  exact mul_ne_zero hw (Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hterm i j)
      ⟨j, Finset.mem_univ _, mul_pos (pow_pos (norm_pos_iff.2 hij) 2) hpos⟩⟩).ne'

section Selection

variable {K GF mW ℓ h V up down}
variable {M : ℝ} (hk : g K.k K.k = 0) (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2)
  (hpk : g K.p K.k ≠ 0) (hx : K.xBj g ≠ 0) (hGF : GF ≠ 0) (hmW : mW ≠ 0)
  (hW : mW ^ 2 + K.Q2 g ≠ 0)
  (hwq : (bif h then (1 - K.yInel g) ^ 2 else 1) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g ≠ 0)
  (hwqbar :
    (bif h then 1 else (1 - K.yInel g) ^ 2) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g ≠ 0)
  (hrow : ∀ i, ∃ j, V i j ≠ 0) (hcol : ∀ j, ∃ i, V i j ≠ 0) (hℓ : ℓ.helicityCoupling h ≠ 0)
include hk hk' hp hpk hx hGF hmW hW hwq hwqbar hrow hcol hℓ

/-- The leading-order `W⁻` cross section is nonzero on the density `Pi.single s 1` that is one on
a single `W⁻`-absorbing species `s` and zero elsewhere. -/
private theorem chargedCurrentMinusLO_single_ne_zero [DecidableEq Flavor]
    {s : Species Flavor} (hs : s ∈ wMinusSpecies up down) :
    chargedCurrentMinusLO K GF mW ℓ h V up down (Pi.single s 1) ≠ 0 := by
  rw [chargedCurrentMinusLO_eq K GF mW ℓ h V up down _ M hk hk' hp hpk hx]
  have hpre : GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 *
      (ℓ.helicityCoupling h / 2) ^ 2 ≠ 0 := by
    simp [hGF, hmW, hW, hℓ, Real.pi_ne_zero]
  refine mul_ne_zero hpre ?_
  have h0 (t : Species Flavor) :
      0 ≤ (Pi.single s 1 : Pdf (Species Flavor)) t (K.xBj g) (K.Q2 g) := by
    rcases eq_or_ne t s with rfl | ht
    · simp
    · simp [ht]
  -- Only the channel of `s` sees the density, so the sum is its weight times the mixing sum over
  -- the row or column of `s`, which contains a nonzero entry.
  rcases (mem_wMinusSpecies_iff up down s).1 hs with ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩
  · have hqbar (j : κ) : (Pi.single (quark (up i₀)) 1 : Pdf (Species Flavor))
        (antiquark (down j)) (K.xBj g) (K.Q2 g) = 0 := by simp
    obtain ⟨j, hj⟩ := hrow i₀
    simp only [hqbar, mul_zero, add_zero]
    exact sum_sum_norm_sq_mul_mul_ne_zero V hwq (fun _ _ => h0 _) hj (by simp)
  · have hq (i : ι) : (Pi.single (antiquark (down j₀)) 1 : Pdf (Species Flavor))
        (quark (up i)) (K.xBj g) (K.Q2 g) = 0 := by simp
    obtain ⟨i, hi⟩ := hcol j₀
    simp only [hq, mul_zero, zero_add]
    exact sum_sum_norm_sq_mul_mul_ne_zero V hwqbar (fun _ _ => h0 _) hi (by simp)

/-- **Flavour selection for `W⁻`: the minimal set of species.** For a beam whose helicity the
vertex does not annihilate, `g_V - λ g_A ≠ 0`, the leading-order `W⁻` cross section is determined
by the densities on a set `S` of species exactly when `S` contains every up-type quark and every
down-type antiquark. So `wMinusSpecies` is the smallest such set. The hypotheses are the
nondegeneracy conditions under which each of these species contributes: massless leptons, target
mass `M`, `p·k ≠ 0`, `x ≠ 0`, `G_F ≠ 0`, `M_W ≠ 0`, `M_W² + Q² ≠ 0`, nonzero weights
`w = (bif λ then (1-y)² else 1) - μ` of the quark channel and `w' = (bif λ then 1 else (1-y)²) - μ`
of the antiquark channel of `chargedCurrentMinusLO_eq`, with `μ = M² x² y² / Q²` (for a massless
target both reduce to `y ≠ 1`: at `y = 1` one of the two channels drops out), and no vanishing row
or column of the mixing matrix. -/
theorem dependsOn_chargedCurrentMinusLO_iff {S : Set (Species Flavor)} :
    DependsOn (fun f : Pdf (Species Flavor) => chargedCurrentMinusLO K GF mW ℓ h V up down f) S ↔
      wMinusSpecies up down ⊆ S := by
  classical
  refine ⟨fun hS s hs => ?_, fun hsub => (dependsOn_chargedCurrentMinusLO K GF mW ℓ h V up
    down).mono hsub⟩
  by_contra hsS
  apply chargedCurrentMinusLO_single_ne_zero hk hk' hp hpk hx hGF hmW hW hwq hwqbar hrow hcol hℓ hs
  refine (@hS _ 0 fun t ht => ?_).trans ?_
  · simp [Pi.single_eq_of_ne (ne_of_mem_of_not_mem ht hsS)]
  · simp [chargedCurrentMinusLO_eq K GF mW ℓ h V up down _ M hk hk' hp hpk hx]

/-- **Flavour selection for `W⁺`: the minimal set of species.** For a beam whose helicity the
vertex does not annihilate, `g_V - λ g_A ≠ 0`, the leading-order `W⁺` cross section is determined
by the densities on a set `S` of species exactly when `S` contains every down-type quark and every
up-type antiquark, under the nondegeneracy hypotheses of `dependsOn_chargedCurrentMinusLO_iff`
(the two channel weights being those of `chargedCurrentPlusLO_eq`). -/
theorem dependsOn_chargedCurrentPlusLO_iff {S : Set (Species Flavor)} :
    DependsOn (fun f : Pdf (Species Flavor) => chargedCurrentPlusLO K GF mW ℓ h V up down f) S ↔
      wPlusSpecies up down ⊆ S := by
  refine ⟨fun hS s hs => ?_, fun hsub => (dependsOn_chargedCurrentPlusLO K GF mW ℓ h V up
    down).mono hsub⟩
  -- The `W⁺` cross section is the `W⁻` one of the conjugate vertex on the conjugate target, so
  -- that `W⁻` cross section depends only on the conjugates of the species in `S`.
  have hS' : DependsOn (fun f : Pdf (Species Flavor) =>
      chargedCurrentMinusLO K GF mW ℓ.chargeConj (!h) V up down f) (Species.conj ⁻¹' S) := by
    convert dependsOn_comp_chargeConj hS using 1
    funext f
    rw [comp_apply, chargedCurrentPlusLO_eq_chargedCurrentMinusLO_chargeConj,
      chargeConj_chargeConj]
  have hℓ' : ℓ.chargeConj.helicityCoupling (!h) ≠ 0 := by
    rw [VectorAxialCouplings.helicityCoupling_chargeConj_not]
    exact neg_ne_zero.2 hℓ
  -- The conjugate helicity `!h` exchanges the two channel weights.
  have hs' := (dependsOn_chargedCurrentMinusLO_iff hk hk' hp hpk hx hGF hmW hW
    (by rwa [Bool.cond_not]) (by rwa [Bool.cond_not]) hrow hcol hℓ').1 hS'
    ((conj_mem_wMinusSpecies_iff up down s).2 hs)
  rwa [Set.mem_preimage, Species.conj_conj] at hs'

end Selection

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
