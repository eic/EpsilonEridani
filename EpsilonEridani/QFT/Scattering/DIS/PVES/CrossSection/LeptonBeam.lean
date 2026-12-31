/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.NeutralCurrent
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.Couplings

/-!
# The neutral-current cross section of a Standard Model lepton beam

`CrossSection.neutralCurrent` takes the charge and the `Z` couplings of the beam, the flux factor
and the `Z`-to-photon ratio `η` as free parameters. This file evaluates it at tree level for the
two components of the lepton doublet, so that an electron and a neutrino beam are one function at
two sets of quantum numbers.

* `CrossSection.zPhotonRatio` is the tree-level ratio
  `η = G_F M_Z² / (2 √2 π α) · Q² / (Q² + M_Z²)`, in the normalisation of the couplings
  `g_V = T³ - 2 Q sin²θ_W`, `g_A = T³`. With the tree-level relations between the couplings and
  the masses it is `Q² / (4 sin²θ_W cos²θ_W (Q² + M_Z²))`
  (`CrossSection.zPhotonRatio_eq_of_consistencyAssumptions`).
* `CrossSection.leptonNeutralCurrent` is `neutralCurrent` at the photon flux factor
  `K = 2π α² / Q²`, at this ratio, and at the charge `Q = T³ + Y/2` and the couplings of the
  component `i` of the lepton doublet: `i = 0` is the neutrino and `i = 1` the electron
  (`CrossSection.leptonNeutralCurrent_one`).
* `CrossSection.antileptonNeutralCurrent` is the same for the antiparticle, with the opposite
  charge and the charge-conjugate couplings. It is the lepton cross section at the opposite
  helicity and with `F₃` negated (`CrossSection.antileptonNeutralCurrent_eq_leptonNeutralCurrent`).

In the pure-`Z` term `α` cancels between the flux factor and `η²`, which leaves the normalisation
`G_F² / (4π x) · (M_Z² / (M_Z² + Q²))²` (`CrossSection.zBosonTerm_zPhotonRatio`).

## References

* Particle Data Group, *Review of Particle Physics*, review *Structure functions*, for the ratio
  `η` and the cross sections of charged-lepton and neutrino beams.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak Inclusive
open Electroweak.GenerationAssignments (standardModel)

/-!
## The tree-level ratio of `Z` to photon exchange
-/

/-- The tree-level ratio of the `Z`-exchange to the photon-exchange propagator-and-coupling factor,
`η = G_F M_Z² / (2 √2 π α) · Q² / (Q² + M_Z²)`, for `Z` couplings in the normalisation
`g_V = T³ - 2 Q sin²θ_W`, `g_A = T³`. -/
def zPhotonRatio (α GF mZ Q2 : ℝ) : ℝ :=
  GF * mZ ^ 2 / (2 * √2 * Real.pi * α) * (Q2 / (Q2 + mZ ^ 2))

/-- The tree-level `Z`-to-photon ratio unfolded. -/
theorem zPhotonRatio_def (α GF mZ Q2 : ℝ) :
    zPhotonRatio α GF mZ Q2 = GF * mZ ^ 2 / (2 * √2 * Real.pi * α) * (Q2 / (Q2 + mZ ^ 2)) :=
  (rfl)

/-- **The `Z`-to-photon ratio in the mixing angle.** With `α = e² / (4π)`, `G_F = √2 g² / (8 M_W²)`
and the tree-level relations between the electroweak parameters, the ratio is
`Q² / (4 sin²θ_W cos²θ_W (Q² + M_Z²))`. -/
theorem zPhotonRatio_eq_of_consistencyAssumptions {P : Parameters} (hP : ConsistencyAssumptions P)
    (hg : P.gSU2 ≠ 0) (hs : P.sin2ThetaW ≠ 0) (hW : P.mW ≠ 0) (Q2 : ℝ) :
    zPhotonRatio (P.electricCharge ^ 2 / (4 * Real.pi)) (√2 * P.gSU2 ^ 2 / (8 * P.mW ^ 2)) P.mZ Q2 =
      1 / (4 * P.sin2ThetaW * cos2ThetaW P) * (Q2 / (Q2 + P.mZ ^ 2)) := by
  have he : P.electricCharge ^ 2 = P.gSU2 ^ 2 * P.sin2ThetaW :=
    electricCharge_sq_eq_gSU2_sq_mul_sin2ThetaW P hP.weakMixing hP.electricCharge (by positivity)
  have hm : P.mW ^ 2 = P.mZ ^ 2 * cos2ThetaW P := hP.weakMassRatio
  have hZc : P.mZ ^ 2 * cos2ThetaW P ≠ 0 := hm ▸ pow_ne_zero 2 hW
  have hZ : P.mZ ≠ 0 := by simpa using left_ne_zero_of_mul hZc
  have hc : cos2ThetaW P ≠ 0 := right_ne_zero_of_mul hZc
  rw [zPhotonRatio_def, he, hm]
  congr 1
  field_simp
  norm_num

section

variable (α GF mZ s2 M x Q2 y : ℝ) (H : NeutralCurrentStructureFunctions) (h : Bool)

/-- **The pure-`Z` term in the Fermi constant.** At the photon flux factor `K = 2π α² / Q²` and
the tree-level ratio `η`, the fine-structure constant cancels from the pure-`Z` term, which is
`G_F² / (4π x) (M_Z² / (M_Z² + Q²))² (g_V - λ g_A)²` times the inclusive bracket. -/
theorem zBosonTerm_zPhotonRatio (ℓ : VectorAxialCouplings) (F1 F2 F3 : ℝ) (hα : α ≠ 0)
    (hQ : Q2 ≠ 0) :
    zBosonTerm (2 * Real.pi * α ^ 2 / Q2) M x Q2 y (zPhotonRatio α GF mZ Q2) ℓ h F1 F2 F3 =
      GF ^ 2 / (4 * Real.pi * x) * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 * ℓ.helicityCoupling h ^ 2 *
        crossSectionBracket M (helicitySign h) x Q2 y F1 F2 F3 := by
  have hflux : 2 * Real.pi * α ^ 2 / Q2 / (x * Q2) * zPhotonRatio α GF mZ Q2 ^ 2 =
      GF ^ 2 / (4 * Real.pi * x) * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 := by
    rw [zPhotonRatio_def, add_comm Q2]
    simp only [mul_pow, div_pow, Real.sq_sqrt (zero_le_two (α := ℝ))]
    field_simp
    ring
  rw [zBosonTerm_def, dSigmaDxDQ2_def, ← hflux]
  ring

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

/-- The tree-level neutral-current cross section of the antiparticle of the component `i` of the
lepton doublet, the antineutrino for `i = 0` and the positron for `i = 1`: the charge is reversed
and the couplings are the charge-conjugate ones. -/
def antileptonNeutralCurrent (i : Fin 2) : ℝ :=
  neutralCurrent (2 * Real.pi * α ^ 2 / Q2) M x Q2 y
    (-doubletElectricCharge (standardModel.YL : ℝ) i) (zPhotonRatio α GF mZ Q2)
    (VectorAxialCouplings.ofQuantumNumbers (isospinWeight i)
      (doubletElectricCharge (standardModel.YL : ℝ) i) s2).chargeConj H h

/-- The antilepton cross section unfolded. -/
theorem antileptonNeutralCurrent_def (i : Fin 2) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H h i =
      neutralCurrent (2 * Real.pi * α ^ 2 / Q2) M x Q2 y
        (-doubletElectricCharge (standardModel.YL : ℝ) i) (zPhotonRatio α GF mZ Q2)
        (VectorAxialCouplings.ofQuantumNumbers (isospinWeight i)
          (doubletElectricCharge (standardModel.YL : ℝ) i) s2).chargeConj H h :=
  (rfl)

/-- The lower component of the lepton doublet is the electron: charge `-1` and the tree-level
electron couplings. -/
theorem leptonNeutralCurrent_one :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y H h 1 =
      neutralCurrent (2 * Real.pi * α ^ 2 / Q2) M x Q2 y (-1) (zPhotonRatio α GF mZ Q2)
        (smTreeLevelCouplings s2).electron H h := by
  rw [leptonNeutralCurrent_def, ← smTreeLevelCouplings_electron_eq_ofQuantumNumbers,
    doubletElectricCharge_standardModel_YL_one]

/-- **An antilepton is a lepton of the opposite helicity with `F₃` negated.** -/
theorem antileptonNeutralCurrent_eq_leptonNeutralCurrent (i : Fin 2) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y H h i =
      leptonNeutralCurrent α GF mZ s2 M x Q2 y H.parityConj (!h) i := by
  rw [antileptonNeutralCurrent_def, neutralCurrent_neg_chargeConj, leptonNeutralCurrent_def]

end

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
