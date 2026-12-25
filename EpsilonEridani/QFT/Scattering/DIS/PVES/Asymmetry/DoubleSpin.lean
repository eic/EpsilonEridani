/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Basic
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.DoubleSpin
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Asymmetry

/-!
# Double-spin asymmetries and the parity-violating combination

With a polarised beam and a polarised target there are four cross sections `σ(λ, λ_N)`, one for
each pair of beam helicity `λ` and target helicity `λ_N`. The four helicity combinations
`Polarized.polarizationSum`, `Polarized.beamOddTargetEven`, `Polarized.beamEvenTargetOdd`,
`Polarized.beamOddTargetOdd` and the asymmetries `Polarized.beamSpinAsymmetry`,
`Polarized.doubleSpinAsymmetry` are defined for any `σ : Bool → Bool → ℝ` in
`EpsilonEridani.QFT.Scattering.DIS.Polarized.Asymmetry`. This file evaluates them on the
electroweak neutral-current cross section `CrossSection.doublePolarizedNeutralCurrent` and shows
which of them isolate its parity-violating part.

## Parity

Parity reverses both helicities. By `CrossSection.doublePolarizedNeutralCurrent_not_not`, for the
neutral-current cross section this is the same as the parity reflection of the inputs: the
lepton's axial coupling and the parity-odd structure functions `F₃`, `g₄`, `g₅` change sign.
A combination odd under the joint reversal is therefore odd under this reflection: its
parity-conserving part, even under the reflection, drops out exactly. This is the content of

* `beamOddTargetEven_doublePolarizedNeutralCurrent_parityConj` and
  `beamEvenTargetOdd_doublePolarizedNeutralCurrent_parityConj`: the beam-odd target-even and the
  beam-even target-odd combinations change sign under the parity reflection, so they isolate
  the parity-violating part, and vanish when the lepton vertex and the hadronic input they
  depend on are parity-invariant (`beamOddTargetEven_doublePolarizedNeutralCurrent_eq_zero`,
  `beamEvenTargetOdd_doublePolarizedNeutralCurrent_eq_zero`);
* `beamOddTargetOdd_doublePolarizedNeutralCurrent_parityConj` and
  `polarizationSum_doublePolarizedNeutralCurrent_parityConj`: the complementary combinations are
  invariant, so they are parity-conserving.

Each combination is also exhibited explicitly:
`beamOddTargetEven_doublePolarizedNeutralCurrent` is twice the beam-helicity difference of the
unpolarised-target cross section, so `beamSpinAsymmetry` of the double-polarised cross section is
the single-spin asymmetry `asymmetryPV` (`beamSpinAsymmetry_doublePolarizedNeutralCurrent`), and
`beamOddTargetOdd_doublePolarizedNeutralCurrent` is minus the beam-helicity difference of the
spin-dependent difference, which carries `g₁` with the couplings `q²`, `q g_V`, `g_V² + g_A²`
and `g₄`, `g₅` with `q g_A`, `2 g_V g_A`
(`CrossSection.neutralCurrentSpinDifference_true_sub_false`).

## References

* Particle Data Group, *Review of Particle Physics* (2024), section 18 "Structure functions",
  eqs. (18.13)–(18.16).
* M. Anselmino, P. Gambino and J. Kalinowski, *Polarized deep inelastic scattering at high
  energies and parity violating structure functions*, Z. Phys. C **64** (1994) 267.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES

open Electroweak CrossSection Polarized

section neutralCurrent

variable (K x Q2 y q η : ℝ) (ℓ : VectorAxialCouplings) (H : NeutralCurrentStructureFunctions)
  (G : PolarizedNeutralCurrentStructureFunctions)

/-- The polarisation sum of the double-polarised cross section is twice the helicity sum of the
unpolarised-target cross section. -/
theorem polarizationSum_doublePolarizedNeutralCurrent :
    polarizationSum (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) =
      2 * (neutralCurrent K 0 x Q2 y q η ℓ H true + neutralCurrent K 0 x Q2 y q η ℓ H false) := by
  rw [polarizationSum_def, mul_add,
    ← doublePolarizedNeutralCurrent_true_add_false K x Q2 y q η ℓ H G true,
    ← doublePolarizedNeutralCurrent_true_add_false K x Q2 y q η ℓ H G false]
  ring

/-- The beam-odd target-even combination of the double-polarised cross section is twice the
beam-helicity difference of the unpolarised-target cross section: the spin-dependent part
cancels. -/
theorem beamOddTargetEven_doublePolarizedNeutralCurrent :
    beamOddTargetEven (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) =
      2 * (neutralCurrent K 0 x Q2 y q η ℓ H true - neutralCurrent K 0 x Q2 y q η ℓ H false) := by
  rw [beamOddTargetEven_def, mul_sub,
    ← doublePolarizedNeutralCurrent_true_add_false K x Q2 y q η ℓ H G true,
    ← doublePolarizedNeutralCurrent_true_add_false K x Q2 y q η ℓ H G false]
  ring

/-- The beam-even target-odd combination of the double-polarised cross section is minus the
beam-helicity sum of the spin-dependent difference. -/
theorem beamEvenTargetOdd_doublePolarizedNeutralCurrent :
    beamEvenTargetOdd (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) =
      -(neutralCurrentSpinDifference K x Q2 y q η ℓ G true
        + neutralCurrentSpinDifference K x Q2 y q η ℓ G false) := by
  rw [beamEvenTargetOdd_def, ← doublePolarizedNeutralCurrent_false_sub_true K x Q2 y q η ℓ H G true,
    ← doublePolarizedNeutralCurrent_false_sub_true K x Q2 y q η ℓ H G false]
  ring

/-- The beam-odd target-odd combination of the double-polarised cross section is minus the
beam-helicity difference of the spin-dependent difference. -/
theorem beamOddTargetOdd_doublePolarizedNeutralCurrent :
    beamOddTargetOdd (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) =
      -(neutralCurrentSpinDifference K x Q2 y q η ℓ G true
        - neutralCurrentSpinDifference K x Q2 y q η ℓ G false) := by
  rw [beamOddTargetOdd_def, ← doublePolarizedNeutralCurrent_false_sub_true K x Q2 y q η ℓ H G true,
    ← doublePolarizedNeutralCurrent_false_sub_true K x Q2 y q η ℓ H G false]
  ring

/-- **The beam-spin asymmetry of a polarised target is the single-spin asymmetry.** Averaging
over the target helicity, the beam-spin asymmetry of the double-polarised cross section is the
parity-violating asymmetry `asymmetryPV` at zero target mass. -/
theorem beamSpinAsymmetry_doublePolarizedNeutralCurrent :
    beamSpinAsymmetry (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) =
      asymmetryPV K 0 x Q2 y q η ℓ H := by
  rw [beamSpinAsymmetry_def, beamOddTargetEven_doublePolarizedNeutralCurrent,
    polarizationSum_doublePolarizedNeutralCurrent, asymmetryPV_def,
    mul_div_mul_left _ _ two_ne_zero]

/-- The double-spin asymmetry of the double-polarised cross section in terms of the
spin-dependent difference and the unpolarised-target cross section:
`A_LL = -(Δσ_R - Δσ_L) / (2 (σ_R + σ_L))`. -/
theorem doubleSpinAsymmetry_doublePolarizedNeutralCurrent :
    doubleSpinAsymmetry (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) =
      -(neutralCurrentSpinDifference K x Q2 y q η ℓ G true
          - neutralCurrentSpinDifference K x Q2 y q η ℓ G false) /
        (2 * (neutralCurrent K 0 x Q2 y q η ℓ H true
          + neutralCurrent K 0 x Q2 y q η ℓ H false)) := by
  rw [doubleSpinAsymmetry_def, beamOddTargetOdd_doublePolarizedNeutralCurrent,
    polarizationSum_doublePolarizedNeutralCurrent]

/-- **The beam-odd target-even combination is parity-violating.** Under the parity reflection of
the couplings and the hadronic input it changes sign, so its parity-conserving part cancels
exactly. -/
theorem beamOddTargetEven_doublePolarizedNeutralCurrent_parityConj :
    beamOddTargetEven
        (doublePolarizedNeutralCurrent K x Q2 y q η ℓ.parityConj H.parityConj G.parityConj) =
      -beamOddTargetEven (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) := by
  rw [doublePolarizedNeutralCurrent_parityConj, beamOddTargetEven_not_not]

/-- **The beam-even target-odd combination is parity-violating.** Under the parity reflection of
the couplings and the hadronic input it changes sign. -/
theorem beamEvenTargetOdd_doublePolarizedNeutralCurrent_parityConj :
    beamEvenTargetOdd
        (doublePolarizedNeutralCurrent K x Q2 y q η ℓ.parityConj H.parityConj G.parityConj) =
      -beamEvenTargetOdd (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) := by
  rw [doublePolarizedNeutralCurrent_parityConj, beamEvenTargetOdd_not_not]

/-- **The beam-odd target-odd combination is parity-conserving.** It is invariant under the
parity reflection of the couplings and the hadronic input. -/
theorem beamOddTargetOdd_doublePolarizedNeutralCurrent_parityConj :
    beamOddTargetOdd
        (doublePolarizedNeutralCurrent K x Q2 y q η ℓ.parityConj H.parityConj G.parityConj) =
      beamOddTargetOdd (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) := by
  rw [doublePolarizedNeutralCurrent_parityConj, beamOddTargetOdd_not_not]

/-- **The polarisation sum is parity-conserving.** It is invariant under the parity reflection of
the couplings and the hadronic input. -/
theorem polarizationSum_doublePolarizedNeutralCurrent_parityConj :
    polarizationSum
        (doublePolarizedNeutralCurrent K x Q2 y q η ℓ.parityConj H.parityConj G.parityConj) =
      polarizationSum (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) := by
  rw [doublePolarizedNeutralCurrent_parityConj, polarizationSum_not_not]

/-- The beam-spin asymmetry of the double-polarised cross section changes sign under the parity
reflection of the couplings and the hadronic input. -/
theorem beamSpinAsymmetry_doublePolarizedNeutralCurrent_parityConj :
    beamSpinAsymmetry
        (doublePolarizedNeutralCurrent K x Q2 y q η ℓ.parityConj H.parityConj G.parityConj) =
      -beamSpinAsymmetry (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) := by
  rw [beamSpinAsymmetry_def, beamSpinAsymmetry_def,
    beamOddTargetEven_doublePolarizedNeutralCurrent_parityConj,
    polarizationSum_doublePolarizedNeutralCurrent_parityConj, neg_div]

/-- The double-spin asymmetry of the double-polarised cross section is invariant under the parity
reflection of the couplings and the hadronic input. -/
theorem doubleSpinAsymmetry_doublePolarizedNeutralCurrent_parityConj :
    doubleSpinAsymmetry
        (doublePolarizedNeutralCurrent K x Q2 y q η ℓ.parityConj H.parityConj G.parityConj) =
      doubleSpinAsymmetry (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) := by
  rw [doubleSpinAsymmetry_def, doubleSpinAsymmetry_def,
    beamOddTargetOdd_doublePolarizedNeutralCurrent_parityConj,
    polarizationSum_doublePolarizedNeutralCurrent_parityConj]

variable {ℓ H G}

/-- For a parity-invariant lepton vertex and spin-independent hadronic input (no lepton axial
coupling and no parity-odd structure function `F₃`), the beam-odd target-even combination of the
double-polarised cross section vanishes, whatever the spin-dependent input. -/
theorem beamOddTargetEven_doublePolarizedNeutralCurrent_eq_zero (hℓ : ℓ.parityConj = ℓ)
    (hH : H.parityConj = H) :
    beamOddTargetEven (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) = 0 := by
  have h := neutralCurrent_not K 0 x Q2 y q η ℓ H true
  rw [hℓ, hH, Bool.not_true] at h
  rw [beamOddTargetEven_doublePolarizedNeutralCurrent, h, sub_self, mul_zero]

/-- For a parity-invariant lepton vertex and spin-dependent hadronic input (no lepton axial
coupling and no parity-odd structure functions `g₄`, `g₅`), the beam-even target-odd combination
of the double-polarised cross section vanishes, whatever the spin-independent input. -/
theorem beamEvenTargetOdd_doublePolarizedNeutralCurrent_eq_zero (hℓ : ℓ.parityConj = ℓ)
    (hG : G.parityConj = G) :
    beamEvenTargetOdd (doublePolarizedNeutralCurrent K x Q2 y q η ℓ H G) = 0 := by
  have h := neutralCurrentSpinDifference_not K x Q2 y q η ℓ G true
  rw [hℓ, hG, Bool.not_true] at h
  rw [beamEvenTargetOdd_doublePolarizedNeutralCurrent, h, add_neg_cancel, neg_zero]

end neutralCurrent

end EpsilonEridani.QFT.Scattering.DIS.PVES
