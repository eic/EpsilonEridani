/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.ChargedCurrent
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.Chirality
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.LeptonBeam

/-!
# Neutrino-nucleon cross sections from the electroweak cross sections of lepton beams

A neutrino scatters off a nucleon by exchanging a `W` (charged current) or a `Z` (neutral
current). Both cross sections are the electroweak cross sections of a lepton beam at the quantum
numbers of the neutrino. The hadronic structure functions, or the parton densities at leading
order, are arguments of these functions and do not depend on the beam.

**Neutral current.** The neutrino is the component `0` of the lepton doublet, and its cross section
is `CrossSection.leptonNeutralCurrent` at that component. It has no photon and no interference
term. Although the electron cross section depends on `α` and `sin²θ_W`, both drop out for the
neutrino, whose cross section on a given hadronic input is fixed by `G_F` and `M_Z`
(`CrossSection.leptonNeutralCurrent_zero_false`, `CrossSection.antileptonNeutralCurrent_zero_true`).

**Charged current.** The vertex of a neutrino is the lepton vertex `γ^μ (1 - γ⁵)`, and a neutrino
delivers a `W⁺` to the target. Its cross section is therefore `CrossSection.chargedCurrentPlusLO`
at `leptonChargedCurrentCouplings` at leading order
(`CrossSection.chargedCurrentPlusLO_lepton_false`), and that of an antineutrino is
`CrossSection.chargedCurrentMinusLO` at `antileptonChargedCurrentCouplings`
(`CrossSection.chargedCurrentMinusLO_antilepton_true`).

**One formula for both.** The neutral-current cross section of a neutrino, obtained from the
electron one by changing quantum numbers, is the Fermi-normalised contraction of the Dirac trace
of the vertex `γ^μ (1 - γ⁵)` which defines the charged-current cross section, with `M_W` and the `W`
structure functions replaced by `M_Z` and the `Z` ones
(`CrossSection.leptonNeutralCurrent_zero_eq_chargedCurrentCrossSection`). The `W` structure
functions are those of the current `γ^μ (1 - γ⁵)` and the `Z` ones those of `γ^μ (g_V - g_A γ⁵)`
with `g_A = T³`; in these normalisations the two exchanges have the same prefactor.

**Leading order.** In the parton model the neutral-current cross section of a neutrino is
`G_F²/π (M_Z²/(M_Z²+Q²))² Σᵢ (g_{L,i}² (w qᵢ + w' qbarᵢ) + g_{R,i}² (w' qᵢ + w qbarᵢ))`, with
`w = 1 - μ`, `w' = (1-y)² - μ` and the target-mass term `μ = M² x² y² / Q²`
(`CrossSection.leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false`). For an
antineutrino `w` and `w'` are exchanged
(`CrossSection.antileptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_true`).

## References

* R. Gandhi, C. Quigg, M. H. Reno and I. Sarcevic, *Neutrino interactions at ultrahigh energies*,
  Phys. Rev. D **58** (1998) 093009, arXiv:hep-ph/9807264, for the leading-order cross sections.
* Particle Data Group, *Review of Particle Physics*, review *Structure functions*.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Inclusive Kinematics Lorentz Lorentz.Vector
open Electroweak.GenerationAssignments (standardModel)
open Particles.Parton (Species)
open Particles.Parton.Species (quark antiquark)
open Particles.Parton.PDF (Pdf quarkAddAntiquark_apply)

section

variable (α GF mZ s2 M x Q2 y : ℝ) (H : NeutralCurrentStructureFunctions)

/-!
## The neutral-current cross section of a neutrino
-/

/-- The neutrino cross section is the pure-`Z` term at the couplings `g_V = g_A = 1/2`: the
neutrino has no electric charge, so the photon and interference terms are absent. -/
theorem leptonNeutralCurrent_zero (h : Bool) :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H h 0 =
      zBosonTerm (2 * Real.pi * α ^ 2 / Q2) M x Q2 y (zPhotonRatio α GF mZ Q2)
        { gV := 1 / 2, gA := 1 / 2 } h H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  rw [leptonNeutralCurrent_def, VectorAxialCouplings.ofQuantumNumbers_neutrino,
    doubletElectricCharge_standardModel_YL_zero, neutralCurrent_charge_zero]

/-- A right-handed neutrino has no neutral-current cross section. -/
@[simp]
theorem leptonNeutralCurrent_zero_true :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H true 0 = 0 := by
  simp [leptonNeutralCurrent_zero, zBosonTerm_def, VectorAxialCouplings.gR_def]

/-- A left-handed antineutrino has no neutral-current cross section. -/
@[simp]
theorem antileptonNeutralCurrent_zero_false :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H false 0 = 0 := by
  simp [antileptonNeutralCurrent_eq_leptonNeutralCurrent]

/-- **The neutrino cross section.** The neutral-current cross section of a left-handed neutrino is
`G_F² / (4π x) (M_Z² / (M_Z² + Q²))²` times the inclusive bracket of the `Z` structure functions at
helicity sign `-1`. It depends neither on `α` nor on `sin²θ_W`. -/
theorem leptonNeutralCurrent_zero_false (hα : α ≠ 0) (hQ : Q2 ≠ 0) :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H false 0 =
      GF ^ 2 / (4 * Real.pi * x) * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        crossSectionBracket M (-1) x Q2 y H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  rw [leptonNeutralCurrent_zero, zBosonTerm_zPhotonRatio (hα := hα) (hQ := hQ)]
  norm_num [VectorAxialCouplings.helicityCoupling_def]

/-- **The antineutrino cross section.** The neutral-current cross section of a right-handed
antineutrino is that of a left-handed neutrino with the opposite sign of the parity-odd term. -/
theorem antileptonNeutralCurrent_zero_true (hα : α ≠ 0) (hQ : Q2 ≠ 0) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H true 0 =
      GF ^ 2 / (4 * Real.pi * x) * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        crossSectionBracket M 1 x Q2 y H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent, Bool.not_true,
    leptonNeutralCurrent_zero_false (hα := hα) (hQ := hQ), crossSectionBracket_neg_sign]
  simp

end

/-!
## One formula for `W` and `Z` exchange
-/

section Trace

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

variable (K : DisKinematics (Vector 3)) (α GF mZ s2 M : ℝ) (H : NeutralCurrentStructureFunctions)
  (h : Bool)

/-- **The neutrino-nucleon cross section is the lepton cross section at the quantum numbers of the
neutrino.** For massless leptons, target mass `M`, `p·k ≠ 0` and `α ≠ 0`, the neutral-current cross
section of the lepton doublet at the neutrino component equals, for either helicity and every
hadronic input, the Fermi-normalised contraction of the Dirac trace of the neutrino vertex
`γ^μ (1 - γ⁵)` that defines `chargedCurrentCrossSection`, at the mass and the structure functions
of the `Z`. -/
theorem leptonNeutralCurrent_zero_eq_chargedCurrentCrossSection (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0) (hα : α ≠ 0) :
    leptonNeutralCurrent α GF mZ s2 M (K.xBj g) (K.Q2 g) (K.yInel g) H h 0 =
      chargedCurrentCrossSection K GF mZ leptonChargedCurrentCouplings h
        H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  cases h
  · rw [chargedCurrentCrossSection_eq_mul_crossSectionBracket K GF mZ _ false M _ _ _ hk hk' hp hpk]
    by_cases hQ : K.Q2 g = 0
    · -- At `Q² = 0` also `x = 0`, and both prefactors vanish under the totalised division.
      simp [leptonNeutralCurrent_zero, zBosonTerm_def, dSigmaDxDQ2_def, DisKinematics.xBj_def, hQ]
    rw [leptonNeutralCurrent_zero_false (hα := hα) (hQ := hQ),
      VectorAxialCouplings.helicityCoupling_false, leptonChargedCurrentCouplings_gL,
      helicitySign_false]
    ring
  · simp

/-- **The antineutrino-nucleon cross section** is the antilepton cross section at the quantum
numbers of the antineutrino: it equals the contraction that defines `chargedCurrentCrossSection`
for the antilepton vertex, at the mass and the structure functions of the `Z`. -/
theorem antileptonNeutralCurrent_zero_eq_chargedCurrentCrossSection (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0) (hα : α ≠ 0) :
    antileptonNeutralCurrent α GF mZ s2 M (K.xBj g) (K.Q2 g) (K.yInel g) H h 0 =
      chargedCurrentCrossSection K GF mZ antileptonChargedCurrentCouplings h
        H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent,
    leptonNeutralCurrent_zero_eq_chargedCurrentCrossSection K α GF mZ s2 M _ _ hk hk' hp hpk hα]
  simp [chargedCurrentCrossSection_neg_eq_chargedCurrentCrossSection_chargeConj_not]

end Trace

/-!
## Leading order in the parton model
-/

section LeadingOrder

variable {Flavor : Type} [Fintype Flavor] (α GF mZ s2 M x Q2 y : ℝ) (e : Flavor → ℝ)
  (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor))

/-- **The leading-order neutrino cross section.** On the leading-order structure functions of a
target with parton densities `f` and quark couplings `c`, a left-handed neutrino has the
neutral-current cross section
`G_F²/π (M_Z²/(M_Z²+Q²))² Σᵢ (g_{L,i}² (w qᵢ + w' qbarᵢ) + g_{R,i}² (w' qᵢ + w qbarᵢ))`, with
`w = 1 - μ`, `w' = (1-y)² - μ` and `μ = M² x² y² / Q²`. The quark charges `e` do not enter. -/
theorem leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false (hα : α ≠ 0)
    (hx : x ≠ 0) (hQ : Q2 ≠ 0) :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y (neutralCurrentStructureFunctionsLO e c f x Q2)
        false 0 =
      GF ^ 2 / Real.pi * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        ∑ i, ((c i).gL ^ 2 * ((1 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (quark i) x Q2 +
            ((1 - y) ^ 2 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (antiquark i) x Q2) +
          (c i).gR ^ 2 * (((1 - y) ^ 2 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (quark i) x Q2 +
            (1 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (antiquark i) x Q2)) := by
  have hbracket : crossSectionBracket M (-1) x Q2 y
        (neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF1
        (neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF2
        (neutralCurrentStructureFunctionsLO e c f x Q2).zBosonF3 =
      4 * x * ∑ i, ((c i).gL ^ 2 * ((1 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (quark i) x Q2 +
            ((1 - y) ^ 2 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (antiquark i) x Q2) +
          (c i).gR ^ 2 * (((1 - y) ^ 2 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (quark i) x Q2 +
            (1 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (antiquark i) x Q2)) := by
    rw [crossSectionBracket_def, x_mul_neutralCurrentStructureFunctionsLO_zBosonF3,
      neutralCurrentStructureFunctionsLO_zBosonF1_eq,
      neutralCurrentStructureFunctionsLO_zBosonF2_eq, xf3NCLO_def]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [quarkAddAntiquark_apply, Yminus_def, VectorAxialCouplings.gL_def,
      VectorAxialCouplings.gR_def]
    ring
  have hflux : GF ^ 2 / (4 * Real.pi * x) * (4 * x) = GF ^ 2 / Real.pi := by field_simp
  rw [leptonNeutralCurrent_zero_false (hα := hα) (hQ := hQ), hbracket, ← hflux]
  ring

/-- **The leading-order antineutrino cross section.** For a right-handed antineutrino the weights
`w = 1 - μ` and `w' = (1-y)² - μ` of
`leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false` are exchanged. -/
theorem antileptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_true (hα : α ≠ 0)
    (hx : x ≠ 0) (hQ : Q2 ≠ 0) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y (neutralCurrentStructureFunctionsLO e c f x Q2)
        true 0 =
      GF ^ 2 / Real.pi * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        ∑ i, ((c i).gL ^ 2 * (((1 - y) ^ 2 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (quark i) x Q2 +
            (1 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (antiquark i) x Q2) +
          (c i).gR ^ 2 * ((1 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (quark i) x Q2 +
            ((1 - y) ^ 2 - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * f (antiquark i) x Q2)) := by
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent, Bool.not_true,
    neutralCurrentStructureFunctionsLO_parityConj,
    leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false (hα := hα)
      (hx := hx) (hQ := hQ)]
  simp only [VectorAxialCouplings.parityConj_gL, VectorAxialCouplings.parityConj_gR]
  congr 1
  exact Finset.sum_congr rfl fun i _ => add_comm _ _

end LeadingOrder

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
