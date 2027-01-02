/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.NeutralCurrent

/-!
# The neutral-current cross section of a Standard Model lepton beam

`CrossSection.neutralCurrent` takes the charge and the `Z` couplings of the beam, the flux factor
and the `Z`-to-photon ratio `η` as free parameters. This file evaluates it at tree level for the
two components of the lepton doublet, so that an electron and a neutrino beam are one function at
two sets of quantum numbers.

* `CrossSection.leptonNeutralCurrent` is `neutralCurrent` at the photon flux factor
  `K = 2π α² / Q²`, at the tree-level ratio `Electroweak.zPhotonRatio`, and at the charge
  `Q = T³ + Y/2` and the couplings of the component `i` of the lepton doublet: `i = 0` is the
  neutrino (`CrossSection.leptonNeutralCurrent_zero_eq_neutralCurrent`) and `i = 1` the electron
  (`CrossSection.leptonNeutralCurrent_one`).
* `CrossSection.antileptonNeutralCurrent` is the cross section of the antiparticle. It is defined as
  the lepton cross section at the opposite helicity, with both parity-odd structure functions, the
  photon-`Z` interference `F₃^{γZ}` and the pure-`Z` `F₃^Z`, negated.
  `CrossSection.antileptonNeutralCurrent_eq_neutralCurrent_neg_chargeConj` proves that this is
  `neutralCurrent` at the opposite charge and the charge-conjugate couplings, at the helicity of the
  antilepton and on the original structure functions. The component `1` is the positron
  (`CrossSection.antileptonNeutralCurrent_one`).
* **The neutrino.** The component `0` has no photon and no interference term
  (`CrossSection.leptonNeutralCurrent_zero`, `CrossSection.antileptonNeutralCurrent_zero`). When `α`
  and `Q²` are nonzero, the explicit dependence on the beam parameters `α` and `sin²θ_W` disappears
  at fixed kinematics, `G_F`, `M_Z` and `Z` structure functions
  (`CrossSection.leptonNeutralCurrent_zero_false`,
  `CrossSection.antileptonNeutralCurrent_zero_true`). The `Z` structure functions of a target can
  still depend on `sin²θ_W` through the quark couplings. A right-handed neutrino and a left-handed
  antineutrino have no neutral-current cross section.

## References

* Particle Data Group, *Review of Particle Physics*, review *Structure functions*, for the ratio
  `η` and the cross sections of charged-lepton and neutrino beams.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Inclusive
open Electroweak.GenerationAssignments (standardModel)

section

variable (α GF mZ s2 M x Q2 y : ℝ) (H : NeutralCurrentStructureFunctions) (h : Bool)

/-!
## The two components of the lepton doublet
-/

/-- The tree-level neutral-current cross section `d²σ/dx dQ²` of a massless lepton of helicity
`helicitySign h` which is the component `i` of the Standard Model lepton doublet, the neutrino for
`i = 0` and the electron for `i = 1`. It is `CrossSection.neutralCurrent` at the photon flux factor
`2π α² / Q²`, the ratio `zPhotonRatio`, and the electric charge and `Z` couplings that follow from
the weak isospin and the hypercharge of the component. -/
def leptonNeutralCurrent (i : Fin 2) : ℝ :=
  neutralCurrent (2 * Real.pi * α ^ 2 / Q2) M x Q2 y
    (doubletElectricCharge (standardModel.YL : ℝ) i) (zPhotonRatio α GF mZ Q2)
    (.ofQuantumNumbers (isospinWeight i) (doubletElectricCharge (standardModel.YL : ℝ) i) s2) H h

/-- The lepton cross section unfolded. -/
theorem leptonNeutralCurrent_def (i : Fin 2) :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H h i =
      neutralCurrent (2 * Real.pi * α ^ 2 / Q2) M x Q2 y
        (doubletElectricCharge (standardModel.YL : ℝ) i) (zPhotonRatio α GF mZ Q2)
        (.ofQuantumNumbers (isospinWeight i) (doubletElectricCharge (standardModel.YL : ℝ) i) s2)
        H h :=
  (rfl)

/-- The lepton cross section vanishes at `Q² = 0` under the totalised division. -/
@[simp]
theorem leptonNeutralCurrent_Q2_zero (i : Fin 2) :
    leptonNeutralCurrent α GF mZ s2 M x 0 y H h i = 0 := by
  simp [leptonNeutralCurrent_def, photonTerm_def, dSigmaDxDQ2_def]

/-- The lower component of the lepton doublet is the electron: charge `-1` and the tree-level
electron couplings. -/
theorem leptonNeutralCurrent_one :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H h 1 =
      neutralCurrent (2 * Real.pi * α ^ 2 / Q2) M x Q2 y (-1) (zPhotonRatio α GF mZ Q2)
        (smTreeLevelCouplings s2).electron H h := by
  rw [leptonNeutralCurrent_def, ← smTreeLevelCouplings_electron_eq_ofQuantumNumbers,
    doubletElectricCharge_standardModel_YL_one]

/-!
## Antileptons
-/

/-- The tree-level neutral-current cross section of the antiparticle of the component `i` of the
lepton doublet, the antineutrino for `i = 0` and the positron for `i = 1`, at helicity
`helicitySign h`. It is the lepton cross section at the opposite helicity, with the photon-`Z`
interference and pure-`Z` structure functions `F₃^{γZ}` and `F₃^Z` both negated. This is the
cross section at the opposite charge and the charge-conjugate couplings
(`antileptonNeutralCurrent_eq_neutralCurrent_neg_chargeConj`). -/
def antileptonNeutralCurrent (i : Fin 2) : ℝ :=
  leptonNeutralCurrent α GF mZ s2 M x Q2 y H.parityConj (!h) i

/-- **An antilepton is a lepton of the opposite helicity with both `F₃^{γZ}` and `F₃^Z` negated.**
This unfolds the antilepton cross section. -/
theorem antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not (i : Fin 2) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H h i =
      leptonNeutralCurrent α GF mZ s2 M x Q2 y H.parityConj (!h) i :=
  (rfl)

/-- **An antilepton has the opposite charge and the charge-conjugate couplings.** The antilepton
cross section is `CrossSection.neutralCurrent` at charge `-Q` and couplings `(-g_V, g_A)`, where `Q`
and `(g_V, g_A)` are those of the lepton, at the same helicity and structure functions. -/
theorem antileptonNeutralCurrent_eq_neutralCurrent_neg_chargeConj (i : Fin 2) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H h i =
      neutralCurrent (2 * Real.pi * α ^ 2 / Q2) M x Q2 y
        (-doubletElectricCharge (standardModel.YL : ℝ) i) (zPhotonRatio α GF mZ Q2)
        (VectorAxialCouplings.ofQuantumNumbers (isospinWeight i)
          (doubletElectricCharge (standardModel.YL : ℝ) i) s2).chargeConj H h := by
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not, leptonNeutralCurrent_def,
    neutralCurrent_neg_chargeConj]

/-- The antiparticle of the lower component of the lepton doublet is the positron: charge `1` and
the charge conjugate of the tree-level electron couplings. -/
theorem antileptonNeutralCurrent_one :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H h 1 =
      neutralCurrent (2 * Real.pi * α ^ 2 / Q2) M x Q2 y 1 (zPhotonRatio α GF mZ Q2)
        (smTreeLevelCouplings s2).electron.chargeConj H h := by
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not, leptonNeutralCurrent_one,
    ← neutralCurrent_neg_chargeConj, neg_neg]

/-- The antilepton cross section vanishes at `Q² = 0` under the totalised division. -/
@[simp]
theorem antileptonNeutralCurrent_Q2_zero (i : Fin 2) :
    antileptonNeutralCurrent α GF mZ s2 M x 0 y H h i = 0 := by
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not, leptonNeutralCurrent_Q2_zero]

end

/-!
## The neutrino and the antineutrino
-/

section

variable (α GF mZ s2 M x Q2 y : ℝ) (H : NeutralCurrentStructureFunctions)

/-- The upper component of the lepton doublet is the neutrino: charge `0` and the couplings
`g_V = g_A = 1/2`, for every value of `sin²θ_W`. -/
theorem leptonNeutralCurrent_zero_eq_neutralCurrent (h : Bool) :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H h 0 =
      neutralCurrent (2 * Real.pi * α ^ 2 / Q2) M x Q2 y 0 (zPhotonRatio α GF mZ Q2)
        { gV := 1 / 2, gA := 1 / 2 } H h := by
  rw [leptonNeutralCurrent_def, VectorAxialCouplings.ofQuantumNumbers_neutrino,
    doubletElectricCharge_standardModel_YL_zero]

/-- The neutrino cross section is the pure-`Z` term at the couplings `g_V = g_A = 1/2`: the
neutrino has no electric charge, so the photon and interference terms are absent. -/
theorem leptonNeutralCurrent_zero (h : Bool) :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H h 0 =
      zBosonTerm (2 * Real.pi * α ^ 2 / Q2) M x Q2 y (zPhotonRatio α GF mZ Q2)
        { gV := 1 / 2, gA := 1 / 2 } h H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  rw [leptonNeutralCurrent_zero_eq_neutralCurrent, neutralCurrent_charge_zero]

/-- The antineutrino cross section is the pure-`Z` term at the charge conjugate of the neutrino
couplings `g_V = g_A = 1/2`: the photon and interference terms are absent. -/
theorem antileptonNeutralCurrent_zero (h : Bool) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H h 0 =
      zBosonTerm (2 * Real.pi * α ^ 2 / Q2) M x Q2 y (zPhotonRatio α GF mZ Q2)
        (VectorAxialCouplings.chargeConj { gV := 1 / 2, gA := 1 / 2 }) h
        H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not,
    leptonNeutralCurrent_zero_eq_neutralCurrent, ← neutralCurrent_neg_chargeConj, neg_zero,
    neutralCurrent_charge_zero]

/-- A right-handed neutrino has no neutral-current cross section. -/
@[simp]
theorem leptonNeutralCurrent_zero_true :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H true 0 = 0 := by
  simp [leptonNeutralCurrent_zero, zBosonTerm_def, VectorAxialCouplings.gR_def]

/-- A left-handed antineutrino has no neutral-current cross section. -/
@[simp]
theorem antileptonNeutralCurrent_zero_false :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H false 0 = 0 := by
  simp [antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not]

/-- **The neutrino cross section.** For nonzero `α` and `Q²`, the neutral-current cross section of a
left-handed neutrino is `G_F² / (4π x) (M_Z² / (M_Z² + Q²))²` times the inclusive bracket of the `Z`
structure functions at helicity sign `-1`. At fixed kinematics, `G_F`, `M_Z` and `Z` structure
functions, the explicit dependence on the beam parameters `α` and `sin²θ_W` disappears. The
structure functions `H` can still depend on `sin²θ_W` through the quark couplings. -/
theorem leptonNeutralCurrent_zero_false (hα : α ≠ 0) (hQ : Q2 ≠ 0) :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H false 0 =
      GF ^ 2 / (4 * Real.pi * x) * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        crossSectionBracket M (-1) x Q2 y H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  rw [leptonNeutralCurrent_zero, zBosonTerm_zPhotonRatio (hα := hα) (hQ := hQ)]
  norm_num [VectorAxialCouplings.helicityCoupling_def]

/-- **The antineutrino cross section.** For nonzero `α` and `Q²`, the neutral-current cross section
of a right-handed antineutrino is that of a left-handed neutrino with the opposite sign of the
parity-odd term. -/
theorem antileptonNeutralCurrent_zero_true (hα : α ≠ 0) (hQ : Q2 ≠ 0) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H true 0 =
      GF ^ 2 / (4 * Real.pi * x) * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        crossSectionBracket M 1 x Q2 y H.zBosonF1 H.zBosonF2 H.zBosonF3 := by
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not, Bool.not_true,
    leptonNeutralCurrent_zero_false (hα := hα) (hQ := hQ), crossSectionBracket_neg_sign]
  simp

end

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
