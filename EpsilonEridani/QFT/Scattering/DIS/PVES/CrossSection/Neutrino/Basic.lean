/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.ChargedCurrent
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.LeptonBeam

/-!
# The neutrino-nucleon cross section as a function on the kinematic domain

A neutrino scatters off a nucleon by exchanging a `W` (charged current) or a `Z` (neutral
current). Both cross sections are the electroweak cross sections of a lepton beam at the quantum
numbers of the neutrino. The hadronic structure functions are arguments of these functions. Those of
the `Z` are the same for every beam. In the charged current the beam selects the `W⁺` or the `W⁻`
structure functions of the target.

**Neutral current.** The neutrino is the component `0` of the lepton doublet, and its cross section
is `CrossSection.leptonNeutralCurrent` at that component. This file proves that it is the
Fermi-normalised contraction of the Dirac trace of the vertex `γ^μ (1 - γ⁵)` which defines the
charged-current cross section, with `M_W` and the `W` structure functions replaced by `M_Z` and the
`Z` ones. The hypotheses are that the leptons are massless, the target has mass `M`, `p·k ≠ 0` and
`α ≠ 0`. The equality is stated at a point
(`CrossSection.leptonNeutralCurrent_zero_eq_chargedCurrentCrossSection`) and as an equality of
functions on the set of kinematics that satisfy these hypotheses, for hadronic structure functions
that vary with the kinematics
(`CrossSection.eqOn_leptonNeutralCurrent_zero_chargedCurrentCrossSection`). Under the same
hypotheses the antineutrino corresponds to the antilepton vertex.

The `W` structure functions are those of the current `γ^μ (1 - γ⁵)` and the `Z` ones those of
`γ^μ (g_V - g_A γ⁵)` with `g_A = T³`; in these normalisations the two exchanges have the same
prefactor.

**Charged current.** The vertex of a neutrino is the lepton vertex `γ^μ (1 - γ⁵)`, and a neutrino
delivers a `W⁺` to the target. Its cross section is therefore `CrossSection.chargedCurrentPlusLO`
at `leptonChargedCurrentCouplings` at leading order
(`CrossSection.chargedCurrentPlusLO_lepton_false`), and that of an antineutrino is
`CrossSection.chargedCurrentMinusLO` at `antileptonChargedCurrentCouplings`
(`CrossSection.chargedCurrentMinusLO_antilepton_true`).

## References

* Particle Data Group, *Review of Particle Physics*, review *Structure functions*.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Kinematics Lorentz Lorentz.Vector

local notation "g" => ContinuousLinearMap.toBilinForm (minkowskiProduct (d := 3))

section Pointwise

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
  have hℓ : ({ gV := 2 * (1 / 2), gA := 2 * (1 / 2) } : VectorAxialCouplings) =
      leptonChargedCurrentCouplings := by
    ext <;> simp
  rw [leptonNeutralCurrent_zero,
    zBosonTerm_zPhotonRatio_eq_chargedCurrentCrossSection_two_mul_couplings K α GF mZ _ h M _ _ _
      hk hk' hp hpk hα, hℓ]

/-- **The antineutrino-nucleon cross section** is the antilepton cross section at the quantum
numbers of the antineutrino. Under the hypotheses of
`leptonNeutralCurrent_zero_eq_chargedCurrentCrossSection`, namely massless leptons, target mass `M`,
`p·k ≠ 0` and `α ≠ 0`, it equals the contraction that defines `chargedCurrentCrossSection` for the
antilepton vertex, at the mass and the structure functions of the `Z`. -/
theorem antileptonNeutralCurrent_zero_eq_chargedCurrentCrossSection (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0) (hα : α ≠ 0) :
    antileptonNeutralCurrent α GF mZ s2 M (K.xBj g) (K.Q2 g) (K.yInel g) H h 0 =
      chargedCurrentCrossSection K GF mZ antileptonChargedCurrentCouplings h
        H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not,
    leptonNeutralCurrent_zero_eq_chargedCurrentCrossSection K α GF mZ s2 M _ _ hk hk' hp hpk hα]
  simp [chargedCurrentCrossSection_neg_eq_chargedCurrentCrossSection_chargeConj_not]

end Pointwise

/-!
## Equalities of functions of the kinematics
-/

section Functions

variable {α : ℝ} (GF mZ s2 M : ℝ)
  (H : DisKinematics (Vector 3) → NeutralCurrentStructureFunctions) (h : Bool)

/-- **The neutrino-nucleon cross section as a function.** For `α ≠ 0` and hadronic structure
functions `H` that may vary with the kinematics, the neutral-current cross section of the neutrino
and the contraction that defines `chargedCurrentCrossSection`, at the mass and the structure
functions of the `Z`, are equal as functions on the kinematics with massless leptons, target mass
`M` and `p·k ≠ 0`. -/
theorem eqOn_leptonNeutralCurrent_zero_chargedCurrentCrossSection (hα : α ≠ 0) :
    Set.EqOn
      (fun K => leptonNeutralCurrent α GF mZ s2 M (K.xBj g) (K.Q2 g) (K.yInel g) (H K) h 0)
      (fun K => chargedCurrentCrossSection K GF mZ leptonChargedCurrentCouplings h
        (H K).zBosonF1 (H K).zBosonF2 (H K).zBosonF3)
      {K | g K.k K.k = 0 ∧ g K.kPrime K.kPrime = 0 ∧ g K.p K.p = M ^ 2 ∧ g K.p K.k ≠ 0} :=
  fun K ⟨hk, hk', hp, hpk⟩ =>
    leptonNeutralCurrent_zero_eq_chargedCurrentCrossSection K α GF mZ s2 M (H K) h hk hk' hp hpk hα

/-- **The antineutrino-nucleon cross section as a function.** On the same kinematics and for
`α ≠ 0`, the neutral-current cross section of the antineutrino and the contraction for the
antilepton vertex are equal as functions. -/
theorem eqOn_antileptonNeutralCurrent_zero_chargedCurrentCrossSection (hα : α ≠ 0) :
    Set.EqOn
      (fun K => antileptonNeutralCurrent α GF mZ s2 M (K.xBj g) (K.Q2 g) (K.yInel g) (H K) h 0)
      (fun K => chargedCurrentCrossSection K GF mZ antileptonChargedCurrentCouplings h
        (H K).zBosonF1 (H K).zBosonF2 (H K).zBosonF3)
      {K | g K.k K.k = 0 ∧ g K.kPrime K.kPrime = 0 ∧ g K.p K.p = M ^ 2 ∧ g K.p K.k ≠ 0} :=
  fun K ⟨hk, hk', hp, hpk⟩ =>
    antileptonNeutralCurrent_zero_eq_chargedCurrentCrossSection K α GF mZ s2 M (H K) h hk hk' hp hpk
      hα

end Functions

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
