/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.NeutralCurrent

/-!
# The neutral-current cross section with a polarised beam and a polarised target

A massless lepton of helicity `λ` scatters off a nucleon of helicity `λ_N` by photon and `Z`
exchange. The cross section is affine in the target helicity,

`σ(λ, λ_N) = σ(λ) - (λ_N / 2) Δσ(λ)`,

where `σ(λ)` is the target-spin-averaged cross section `CrossSection.neutralCurrent` and
`Δσ = σ(λ_N = -1) - σ(λ_N = +1)` is the spin-dependent difference, written with the spin
structure functions `g₁`, `g₄`, `g₅` of the three pairs of currents. This file defines both, at
leading power in `M² / Q²`, and proves that reversing both helicities is the same as reflecting
the couplings and the hadronic input by parity.

## The spin-dependent difference

In the limit `M² / Q² → 0` the spin-dependent part of the hadronic tensor has the same tensor
structure as the spin-independent part, with `g₅`, `g₄` and `g₁` in the places of `F₁`, `F₂`
and `F₃`. The spin-dependent difference is therefore twice the inclusive cross section
`Inclusive.dSigmaDxDQ2` at zero target mass with `F₁ → -g₅`, `F₂ → -g₄`, `F₃ → 2 g₁`
(`CrossSection.neutralCurrentSpinDifference`). As in `CrossSection.neutralCurrent`, the
effective structure functions are the coupling-weighted sums
`g_i = q² g_i^γ + q (η c_Z) g_i^{γZ} + (η c_Z)² g_i^Z` with `c_Z = g_V - λ g_A`, and the
explicit helicity sign sits in the parity-odd slot, so beyond the coupling `c_Z` it multiplies
only the antisymmetric structure `g₁`, not the symmetric `g₄`, `g₅`. The electromagnetic current
conserves parity, so it has no `g₄^γ` or `g₅^γ`. In terms of `Y₊`, `Y₋` and `g_L = g₄ - 2 x g₅`
this is the familiar form
`Δσ = 2 (K / (x Q²)) (-Y₊ g₄ - 2 λ Y₋ x g₁ + y² g_L)`
(`CrossSection.neutralCurrentSpinDifference_eq_FL`). The structure functions `g₂` and `g₃` and the
target-mass terms enter only at order `M² / Q²` for a longitudinally polarised target and are
not included; consistently, the target-spin-averaged part is `neutralCurrent` at zero target
mass. The hadronic structure functions are inputs at a fixed kinematic point, bundled as
`CrossSection.PolarizedNeutralCurrentStructureFunctions`; their parton content is not developed
here.

## Main results

* `CrossSection.doublePolarizedNeutralCurrent_false_sub_true` and
  `CrossSection.doublePolarizedNeutralCurrent_true_add_false`: the target-helicity difference
  is `Δσ` and the target-helicity sum is twice the unpolarised-target cross section.
* `CrossSection.doublePolarizedNeutralCurrent_not_not`: **parity.** The cross section with both
  helicities reversed equals the cross section with the lepton's axial coupling and the
  parity-odd structure functions `F₃`, `g₄`, `g₅` negated.
* `CrossSection.doublePolarizedNeutralCurrent_parityConj`: the same statement as an equality of
  functions of the two helicities, the form used to evaluate helicity combinations.
* `CrossSection.neutralCurrentSpinDifference_true_sub_false` and
  `CrossSection.neutralCurrentSpinDifference_true_add_false`: the beam-helicity difference and
  sum of `Δσ` in structure functions. The difference carries `g₁` with the vector-type couplings
  `q²`, `q g_V`, `g_V² + g_A²` and `g₄`, `g₅` with `q g_A`, `2 g_V g_A`; the sum carries the
  opposite assignment.

## References

* Particle Data Group, *Review of Particle Physics* (2024), section 18 "Structure functions",
  eqs. (18.13)–(18.16), for the spin-dependent difference and its relation to the unpolarised
  cross section.
* D. A. Dicus, [Phys. Rev. D **5** (1972) 1367](https://doi.org/10.1103/PhysRevD.5.1367),
  for the relation `g₄ = 2 x g₅`.
* M. Anselmino, P. Gambino and J. Kalinowski, *Polarized deep inelastic scattering at high
  energies and parity violating structure functions*, Z. Phys. C **64** (1994) 267.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES

open Inclusive

namespace CrossSection

open Electroweak

/-- The spin-dependent hadronic input of the neutral-current cross section at a fixed kinematic
point, at leading power in `M² / Q²`: the structure function `g₁^γ` of the electromagnetic
current, and `g₁`, `g₄`, `g₅` of the photon-`Z` interference and of the `Z` current. The
electromagnetic current conserves parity, so it has no `g₄` or `g₅`. -/
@[ext]
structure PolarizedNeutralCurrentStructureFunctions where
  /-- `g₁^γ`. -/
  photonG1 : ℝ
  /-- `g₁^{γZ}`, from both orderings of the two currents. -/
  gammaZG1 : ℝ
  /-- `g₄^{γZ}`, from both orderings of the two currents. -/
  gammaZG4 : ℝ
  /-- `g₅^{γZ}`, from both orderings of the two currents. -/
  gammaZG5 : ℝ
  /-- `g₁^Z`. -/
  zBosonG1 : ℝ
  /-- `g₄^Z`. -/
  zBosonG4 : ℝ
  /-- `g₅^Z`. -/
  zBosonG5 : ℝ

namespace PolarizedNeutralCurrentStructureFunctions

variable (G : PolarizedNeutralCurrentStructureFunctions)

/-- The parity-conjugate spin-dependent hadronic input: the parity-odd structure functions `g₄`
and `g₅` change sign, `g₁` is unchanged. -/
def parityConj : PolarizedNeutralCurrentStructureFunctions :=
  { G with
    gammaZG4 := -G.gammaZG4
    gammaZG5 := -G.gammaZG5
    zBosonG4 := -G.zBosonG4
    zBosonG5 := -G.zBosonG5 }

@[simp] theorem parityConj_photonG1 : G.parityConj.photonG1 = G.photonG1 := (rfl)

@[simp] theorem parityConj_gammaZG1 : G.parityConj.gammaZG1 = G.gammaZG1 := (rfl)

@[simp] theorem parityConj_gammaZG4 : G.parityConj.gammaZG4 = -G.gammaZG4 := (rfl)

@[simp] theorem parityConj_gammaZG5 : G.parityConj.gammaZG5 = -G.gammaZG5 := (rfl)

@[simp] theorem parityConj_zBosonG1 : G.parityConj.zBosonG1 = G.zBosonG1 := (rfl)

@[simp] theorem parityConj_zBosonG4 : G.parityConj.zBosonG4 = -G.zBosonG4 := (rfl)

@[simp] theorem parityConj_zBosonG5 : G.parityConj.zBosonG5 = -G.zBosonG5 := (rfl)

/-- Parity conjugation of the spin-dependent hadronic input is an involution. -/
@[simp]
theorem parityConj_parityConj : G.parityConj.parityConj = G := by
  ext <;> simp

/-- The spin-dependent hadronic input is parity-invariant exactly when the parity-odd structure
functions `g₄` and `g₅` of both the interference and the `Z` current vanish. -/
theorem parityConj_eq_self_iff :
    G.parityConj = G ↔
      G.gammaZG4 = 0 ∧ G.gammaZG5 = 0 ∧ G.zBosonG4 = 0 ∧ G.zBosonG5 = 0 := by
  rw [PolarizedNeutralCurrentStructureFunctions.ext_iff]
  simp only [parityConj_photonG1, parityConj_gammaZG1, parityConj_gammaZG4, parityConj_gammaZG5,
    parityConj_zBosonG1, parityConj_zBosonG4, parityConj_zBosonG5, true_and]
  grind

end PolarizedNeutralCurrentStructureFunctions

section

variable (K x Q2 y q η : ℝ) (ℓ : VectorAxialCouplings) (H : NeutralCurrentStructureFunctions)
  (G : PolarizedNeutralCurrentStructureFunctions) (h hN : Bool)

/-- The spin-dependent difference `Δσ = σ(λ_N = -1) - σ(λ_N = +1)` of the neutral-current cross
section `d²σ/dx dQ²` of a massless lepton of charge `q`, couplings `ℓ` and helicity
`λ = helicitySign h`, at leading power in `M² / Q²`. It is twice the inclusive cross section at
zero target mass, with the helicity sign in the parity-odd slot, evaluated with `F₁ → -g₅`,
`F₂ → -g₄`, `F₃ → 2 g₁` on the coupling-weighted structure functions
`g_i = q² g_i^γ + q (η c_Z) g_i^{γZ} + (η c_Z)² g_i^Z`, `c_Z = g_V - λ g_A`. -/
def neutralCurrentSpinDifference : ℝ :=
  2 * dSigmaDxDQ2 K 0 (helicitySign h) x Q2 y
    (-(q * (η * ℓ.helicityCoupling h) * G.gammaZG5 + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG5))
    (-(q * (η * ℓ.helicityCoupling h) * G.gammaZG4 + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG4))
    (2 * (q ^ 2 * G.photonG1 + q * (η * ℓ.helicityCoupling h) * G.gammaZG1
      + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG1))

/-- The spin-dependent difference unfolded. -/
theorem neutralCurrentSpinDifference_def :
    neutralCurrentSpinDifference K x Q2 y q η ℓ G h =
      2 * dSigmaDxDQ2 K 0 (helicitySign h) x Q2 y
        (-(q * (η * ℓ.helicityCoupling h) * G.gammaZG5
          + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG5))
        (-(q * (η * ℓ.helicityCoupling h) * G.gammaZG4
          + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG4))
        (2 * (q ^ 2 * G.photonG1 + q * (η * ℓ.helicityCoupling h) * G.gammaZG1
          + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG1)) :=
  (rfl)

/-- The spin-dependent difference in the form `2 (K / (x Q²)) (-Y₊ g₄ - 2 λ Y₋ x g₁ + y² g_L)`
with `g_L = g₄ - 2 x g₅ = FL x g₅ g₄`, on the coupling-weighted structure functions. It is
`Inclusive.dSigmaDxDQ2_eq_FL` at zero target mass. -/
theorem neutralCurrentSpinDifference_eq_FL :
    neutralCurrentSpinDifference K x Q2 y q η ℓ G h =
      2 * (K / (x * Q2)) *
        (-Yplus y * (q * (η * ℓ.helicityCoupling h) * G.gammaZG4
            + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG4)
          - 2 * helicitySign h * Yminus y * (x * (q ^ 2 * G.photonG1
            + q * (η * ℓ.helicityCoupling h) * G.gammaZG1
            + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG1))
          + y ^ 2 * Tensors.Longitudinal.FL x
            (q * (η * ℓ.helicityCoupling h) * G.gammaZG5
              + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG5)
            (q * (η * ℓ.helicityCoupling h) * G.gammaZG4
              + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG4)) := by
  rw [neutralCurrentSpinDifference_def, dSigmaDxDQ2_eq_FL, Tensors.Longitudinal.FL_def,
    Tensors.Longitudinal.FL_def]
  ring

/-- If the Dicus relation `g₄ = 2 x g₅`, expressed by `IsCallanGross x g₅ g₄`, holds in both
weak channels, then `g_L = 0` and `Δσ = 2 (K / (x Q²)) (-Y₊ g₄ - 2 λ Y₋ x g₁)` on the
coupling-weighted structure functions. -/
theorem neutralCurrentSpinDifference_of_isCallanGross
    (hγZ : Tensors.Longitudinal.IsCallanGross x G.gammaZG5 G.gammaZG4)
    (hZ : Tensors.Longitudinal.IsCallanGross x G.zBosonG5 G.zBosonG4) :
    neutralCurrentSpinDifference K x Q2 y q η ℓ G h =
      2 * (K / (x * Q2)) *
        (-Yplus y * (q * (η * ℓ.helicityCoupling h) * G.gammaZG4
            + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG4)
          - 2 * helicitySign h * Yminus y * (x * (q ^ 2 * G.photonG1
            + q * (η * ℓ.helicityCoupling h) * G.gammaZG1
            + (η * ℓ.helicityCoupling h) ^ 2 * G.zBosonG1))) := by
  rw [neutralCurrentSpinDifference_eq_FL, (Tensors.Longitudinal.isCallanGross_iff _ _ _).mp hγZ,
    (Tensors.Longitudinal.isCallanGross_iff _ _ _).mp hZ, Tensors.Longitudinal.FL_def]
  ring

/-- The cross section `d²σ/dx dQ²` of a massless lepton of charge `q`, couplings `ℓ` and helicity
`helicitySign h` on a nucleon of helicity `helicitySign hN`, at leading power in `M² / Q²`: the
target-spin-averaged cross section `neutralCurrent` at zero target mass, minus `λ_N / 2` times
the spin-dependent difference `neutralCurrentSpinDifference`. The first helicity argument is the
beam's, the second the target's. -/
def doublePolarizedNeutralCurrent : ℝ :=
  neutralCurrent K 0 x Q2 y q η ℓ H h
    - helicitySign hN / 2 * neutralCurrentSpinDifference K x Q2 y q η ℓ G h

/-- The double-polarised cross section unfolded. -/
theorem doublePolarizedNeutralCurrent_def :
    doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G h hN =
      neutralCurrent K 0 x Q2 y q η ℓ H h
        - helicitySign hN / 2 * neutralCurrentSpinDifference K x Q2 y q η ℓ G h :=
  (rfl)

/-- The target-helicity difference `σ(λ, λ_N = -1) - σ(λ, λ_N = +1)` of the double-polarised
cross section is the spin-dependent difference. -/
theorem doublePolarizedNeutralCurrent_false_sub_true :
    doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G h false
        - doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G h true =
      neutralCurrentSpinDifference K x Q2 y q η ℓ G h := by
  rw [doublePolarizedNeutralCurrent_def, doublePolarizedNeutralCurrent_def, helicitySign_false,
    helicitySign_true]
  ring

/-- The target-helicity sum of the double-polarised cross section is twice the
unpolarised-target cross section `neutralCurrent` at zero target mass. -/
theorem doublePolarizedNeutralCurrent_true_add_false :
    doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G h true
        + doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G h false =
      2 * neutralCurrent K 0 x Q2 y q η ℓ H h := by
  rw [doublePolarizedNeutralCurrent_def, doublePolarizedNeutralCurrent_def, helicitySign_false,
    helicitySign_true]
  ring

/-- **Parity of the spin-dependent difference.** At the opposite beam helicity the
spin-dependent difference is minus that of the parity-reflected couplings and hadronic input. -/
theorem neutralCurrentSpinDifference_not :
    neutralCurrentSpinDifference K x Q2 y q η ℓ G (!h) =
      -neutralCurrentSpinDifference K x Q2 y q η ℓ.parityConj G.parityConj h := by
  simp only [neutralCurrentSpinDifference_def, dSigmaDxDQ2_def, crossSectionBracket_def,
    VectorAxialCouplings.helicityCoupling_parityConj, helicitySign_not,
    PolarizedNeutralCurrentStructureFunctions.parityConj_photonG1,
    PolarizedNeutralCurrentStructureFunctions.parityConj_gammaZG1,
    PolarizedNeutralCurrentStructureFunctions.parityConj_gammaZG4,
    PolarizedNeutralCurrentStructureFunctions.parityConj_gammaZG5,
    PolarizedNeutralCurrentStructureFunctions.parityConj_zBosonG1,
    PolarizedNeutralCurrentStructureFunctions.parityConj_zBosonG4,
    PolarizedNeutralCurrentStructureFunctions.parityConj_zBosonG5]
  ring

/-- **Parity.** Reversing both the beam and the target helicity is the same as reflecting the
couplings and the hadronic input by parity: the lepton's axial coupling and the parity-odd
structure functions `F₃`, `g₄`, `g₅` change sign. -/
theorem doublePolarizedNeutralCurrent_not_not :
    doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G (!h) (!hN) =
      doublePolarizedNeutralCurrent K x Q2 y q η ℓ.parityConj H.parityConj G.parityConj h hN := by
  rw [doublePolarizedNeutralCurrent_def, doublePolarizedNeutralCurrent_def, neutralCurrent_not,
    neutralCurrentSpinDifference_not, helicitySign_not]
  ring

/-- **Parity, as functions of the helicities.** The double-polarised cross section of the
parity-reflected couplings and hadronic input is the original with both helicities reversed. -/
theorem doublePolarizedNeutralCurrent_parityConj :
    doublePolarizedNeutralCurrent K x Q2 y q η ℓ.parityConj H.parityConj G.parityConj =
      fun h hN => doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G (!h) (!hN) := by
  funext h hN
  rw [doublePolarizedNeutralCurrent_not_not]

/-- **The three terms of the spin-dependent difference.** By linearity, the spin-dependent
difference is twice a pure-photon contraction with `F₃ = 2 g₁^γ`, minus the interference and
pure-`Z` terms evaluated on `(F₁, F₂, F₃) = (g₅, g₄, -2 g₁)`: the replacement
`F₁ → -g₅`, `F₂ → -g₄`, `F₃ → 2 g₁` with its sign taken outside. -/
theorem neutralCurrentSpinDifference_eq_add :
    neutralCurrentSpinDifference K x Q2 y q η ℓ G h =
      2 * (q ^ 2 * dSigmaDxDQ2 K 0 (helicitySign h) x Q2 y 0 0 (2 * G.photonG1)
        - gammaZTerm K 0 x Q2 y q η ℓ h G.gammaZG5 G.gammaZG4 (-(2 * G.gammaZG1))
        - zBosonTerm K 0 x Q2 y η ℓ h G.zBosonG5 G.zBosonG4 (-(2 * G.zBosonG1))) := by
  simp only [neutralCurrentSpinDifference_def, gammaZTerm_def, zBosonTerm_def, dSigmaDxDQ2_def,
    crossSectionBracket_def]
  ring

/-- The beam-helicity difference of the spin-dependent difference:
`Δσ_R - Δσ_L = 4 (K / (x Q²)) (η q g_A B₅^{γZ} + 2 η² g_V g_A B₅^Z
  - 2 Y₋ x (q² g₁^γ + η q g_V g₁^{γZ} + η² (g_V² + g_A²) g₁^Z))`,
with `B₅ = 2 x y² g₅ + 2 (1 - y) g₄` the zero-mass parity-even bracket of `(g₅, g₄)`. -/
theorem neutralCurrentSpinDifference_true_sub_false :
    neutralCurrentSpinDifference K x Q2 y q η ℓ G true
        - neutralCurrentSpinDifference K x Q2 y q η ℓ G false =
      4 * (K / (x * Q2)) *
        (η * q * ℓ.gA * crossSectionBracket 0 0 x Q2 y G.gammaZG5 G.gammaZG4 0
          + 2 * η ^ 2 * ℓ.gV * ℓ.gA * crossSectionBracket 0 0 x Q2 y G.zBosonG5 G.zBosonG4 0
          - 2 * Yminus y * (x * (q ^ 2 * G.photonG1 + η * q * ℓ.gV * G.gammaZG1
            + η ^ 2 * (ℓ.gV ^ 2 + ℓ.gA ^ 2) * G.zBosonG1))) := by
  have hγ := add_helicitySign_mul_mul_dSigmaDxDQ2_true_sub_false K 0 x Q2 y 0 0
    (2 * G.photonG1) (q ^ 2) 0
  have hγZ := gammaZTerm_true_sub_false K 0 x Q2 y q η ℓ G.gammaZG5 G.gammaZG4
    (-(2 * G.gammaZG1))
  have hZ := zBosonTerm_true_sub_false K 0 x Q2 y η ℓ G.zBosonG5 G.zBosonG4
    (-(2 * G.zBosonG1))
  rw [neutralCurrentSpinDifference_eq_add, neutralCurrentSpinDifference_eq_add]
  linear_combination 2 * (hγ - hγZ - hZ)

/-- The beam-helicity sum of the spin-dependent difference:
`Δσ_R + Δσ_L = -4 (K / (x Q²)) (η q g_V B₅^{γZ} + η² (g_V² + g_A²) B₅^Z
  - 2 Y₋ x (η q g_A g₁^{γZ} + 2 η² g_V g_A g₁^Z))`,
with `B₅ = 2 x y² g₅ + 2 (1 - y) g₄` the zero-mass parity-even bracket of `(g₅, g₄)`. The
electromagnetic `g₁^γ` cancels. -/
theorem neutralCurrentSpinDifference_true_add_false :
    neutralCurrentSpinDifference K x Q2 y q η ℓ G true
        + neutralCurrentSpinDifference K x Q2 y q η ℓ G false =
      -4 * (K / (x * Q2)) *
        (η * q * ℓ.gV * crossSectionBracket 0 0 x Q2 y G.gammaZG5 G.gammaZG4 0
          + η ^ 2 * (ℓ.gV ^ 2 + ℓ.gA ^ 2) * crossSectionBracket 0 0 x Q2 y G.zBosonG5 G.zBosonG4 0
          - 2 * Yminus y * (x * (η * q * ℓ.gA * G.gammaZG1
            + 2 * η ^ 2 * ℓ.gV * ℓ.gA * G.zBosonG1))) := by
  have hγ := add_helicitySign_mul_mul_dSigmaDxDQ2_true_add_false K 0 x Q2 y 0 0
    (2 * G.photonG1) (q ^ 2) 0
  rw [crossSectionBracket_zero] at hγ
  have hγZ := gammaZTerm_true_add_false K 0 x Q2 y q η ℓ G.gammaZG5 G.gammaZG4
    (-(2 * G.gammaZG1))
  have hZ := zBosonTerm_true_add_false K 0 x Q2 y η ℓ G.zBosonG5 G.zBosonG4
    (-(2 * G.zBosonG1))
  rw [neutralCurrentSpinDifference_eq_add, neutralCurrentSpinDifference_eq_add]
  linear_combination 2 * (hγ - hγZ - hZ)

end

end CrossSection

end EpsilonEridani.QFT.Scattering.DIS.PVES
