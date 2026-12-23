/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.Parameters
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.NeutralCurrent
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Interference.Basic
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Processes.EE
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Processes.EP
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Examples.Basic
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Examples.Moller.Basic
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.Contraction
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.Chirality
/-!

# DIS PVES Basic API

This module exports base PVES interfaces:
- electroweak parameter and effective coupling contracts,
- neutral-current mediator and gamma/Z/interference decomposition contracts,
- neutral-current cross sections from the leptonic trace contraction,
- the single-spin parity-violating asymmetry `asymmetryPV` of the neutral-current cross section,
  with its photon-free numerator, its independence of the flux normalisation and its leading
  order in the `Z`-to-photon propagator ratio.

## Scope of the present formalization

Two limitations are load-bearing for anyone building on these modules, and are recorded here
rather than left to be rediscovered.

**The interface asymmetry chain carries no electroweak content.** `Interference`, both
`Processes` and both `Examples` are stated over `Electroweak.NeutralCurrentDecomposition`, an
abstract triple of functions `ℝ → ℝ → ℝ`. The bridge theorems relating their regularised
beam-helicity asymmetry to the interference-over-total ratio are algebraic consequences of that
decomposition; `sin^2(theta_W)` appears nowhere in them, and `Electroweak.EffectiveModel` and
`Electroweak.NeutralCurrentFeynmanRules` are declared but never instantiated. The single-spin
asymmetry `asymmetryPV` at the end of this file is instead built on the neutral-current cross
section `CrossSection.neutralCurrent`, so it carries the neutral-current couplings of the beam
and the structure functions of the three exchange terms.

**`Electroweak.Parameters` is tree-level and on-shell.** `weakMassRatioConsistency` is
equivalent to `rho = 1` (`Electroweak.rhoParameter_eq_one_of_weakMassRatio`), and the structure
carries no renormalization-scheme or scale label, so two parameter sets differing only by scheme
are indistinguishable. It therefore cannot represent the running MS-bar angle
`sin^2(theta-hat_W)(mu)` used in low-`Q^2` parity-violating deep-inelastic analyses, nor the
`rho_PV` and `kappa` factors through which electroweak radiative corrections act on the
effective couplings.

-/

@[expose] public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace PVES

/-- Re-export alias for the electroweak effective model contract. -/
abbrev EffectiveElectroweakModel := Electroweak.EffectiveModel

/-- Re-export alias for neutral-current decomposition contracts. -/
abbrev NeutralCurrentDecomposition := Electroweak.NeutralCurrentDecomposition

end PVES
end DIS
end Scattering
end QFT
end EpsilonEridani

end

/-!
## The single-spin parity-violating asymmetry

A longitudinally polarised lepton beam of helicity `λ = ±1` scatters on an unpolarised target.
The single-spin asymmetry is `A_PV = (σ_R - σ_L) / (σ_R + σ_L)`, with `σ_R` and `σ_L` the
neutral-current cross sections `CrossSection.neutralCurrent` of the right-handed (`true`,
`λ = 1`) and left-handed (`false`, `λ = -1`) beam, the beam helicity being the argument of the
cross section that is reversed. Its properties:

* `asymmetryPV_eq_sub_add_sub_div`: the pure-photon term cancels from the numerator, which is
  the helicity difference of the interference and pure-`Z` terms alone.
* `asymmetryPV_const_mul_flux`: rescaling the flux factor `K`, which carries the overall
  normalisation of the cross section, by any nonzero constant leaves the asymmetry unchanged.
* `asymmetryPV_eq_neg_div`: where `K / (x Q²) ≠ 0` the asymmetry is the ratio
  `-(η q N₁ + η² N₂) / (q² B^γ + η q D₁ + η² D₂)` of linear combinations of the structure
  functions, with no flux factor left.
* `isBigO_asymmetryPV_sub_mul`, `hasDerivAt_asymmetryPV_zero`: at fixed kinematics and hadronic
  input, `A_PV = η · leadingAsymmetryPV + O(η²)` as the `Z`-to-photon propagator ratio `η` tends
  to `0`, with `leadingAsymmetryPV = -(g_A B^{γZ} + g_V Y₋ x F₃^{γZ}) / (q B^γ)`.
* `isBigO_asymmetryPV_comp_sub_mul`, `isBigO_asymmetryPV_propagator_sub_mul`: if
  `η(r) = κ r + O(r²)`, in particular for the propagator form `η(r) = κ r / (1 + r)` in the
  ratio `r = Q² / M_Z²`, then `A_PV = κ r · leadingAsymmetryPV + O(r²)`: the asymmetry is
  proportional to `Q² / M_Z²` at leading order in that ratio.

Here `B^γ`, `B^{γZ}`, `B^Z` are the parity-even brackets `crossSectionBracket M 0 x Q2 y F₁ F₂ 0`
of the three pairs of currents and `Y₋ x F₃` the parity-odd ones, as in
`CrossSection.gammaZTerm_true_sub_false`. At tree level the photon and `Z` vertices
`-i e q γ^μ` and `-i (g / cos θ_W) γ^μ (g_V - g_A γ⁵) / 2` give
`κ = (g² + g'²) / (4 e²) = 1 / (4 sin² θ_W cos² θ_W)`; this value is not used below, where `κ`
is a parameter.

## References

* C. Y. Prescott et al., *Parity non-conservation in inelastic electron scattering*, Phys. Lett.
  B **77** (1978) 347.
* R. N. Cahn and F. J. Gilman, *Polarized-electron–nucleon scattering in gauge theories of weak
  and electromagnetic interactions*, Phys. Rev. D **17** (1978) 1313.
* Particle Data Group, *Electroweak model and constraints on new physics*, for the asymmetry in
  terms of the photon-`Z` interference structure functions.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES

open Asymptotics Filter Topology Inclusive CrossSection Electroweak

section asymmetry

variable (K M x Q2 y q η : ℝ) (ℓ : FermionNeutralCurrentCouplings)
  (H : NeutralCurrentStructureFunctions)

/-- The single-spin parity-violating asymmetry `A_PV = (σ_R - σ_L) / (σ_R + σ_L)` of a polarised
lepton beam on an unpolarised target, at photon flux factor `K`, target mass `M`, kinematic point
`(x, Q², y)`, beam charge `q`, `Z`-to-photon propagator ratio `η`, beam neutral-current couplings
`ℓ` and structure functions `H`. The cross sections are `CrossSection.neutralCurrent` at beam
helicity `true` (right-handed, `σ_R`) and `false` (left-handed, `σ_L`), and the difference is
taken in that order. Where `σ_R + σ_L = 0` the value is `0`. -/
def asymmetryPV : ℝ :=
  (neutralCurrent K M x Q2 y q η ℓ H true - neutralCurrent K M x Q2 y q η ℓ H false) /
    (neutralCurrent K M x Q2 y q η ℓ H true + neutralCurrent K M x Q2 y q η ℓ H false)

/-- The single-spin asymmetry unfolded. -/
theorem asymmetryPV_def :
    asymmetryPV K M x Q2 y q η ℓ H =
      (neutralCurrent K M x Q2 y q η ℓ H true - neutralCurrent K M x Q2 y q η ℓ H false) /
        (neutralCurrent K M x Q2 y q η ℓ H true + neutralCurrent K M x Q2 y q η ℓ H false) :=
  (rfl)

/-- **The pure-photon term cancels from the numerator.** The numerator of the single-spin
asymmetry is the helicity difference of the photon-`Z` interference and pure-`Z` terms alone
(`CrossSection.neutralCurrent_true_sub_false`). -/
theorem asymmetryPV_eq_sub_add_sub_div :
    asymmetryPV K M x Q2 y q η ℓ H =
      ((gammaZTerm K M x Q2 y q η ℓ true H.gammaZF1 H.gammaZF2 H.gammaZF3
          - gammaZTerm K M x Q2 y q η ℓ false H.gammaZF1 H.gammaZF2 H.gammaZF3)
        + (zBosonTerm K M x Q2 y η ℓ true H.zBosonF1 H.zBosonF2 H.zBosonF3
          - zBosonTerm K M x Q2 y η ℓ false H.zBosonF1 H.zBosonF2 H.zBosonF3)) /
        (neutralCurrent K M x Q2 y q η ℓ H true + neutralCurrent K M x Q2 y q η ℓ H false) := by
  rw [asymmetryPV_def, neutralCurrent_true_sub_false]

/-- Without `Z` exchange there is no single-spin asymmetry. -/
@[simp]
theorem asymmetryPV_eta_zero : asymmetryPV K M x Q2 y q 0 ℓ H = 0 := by
  simp [asymmetryPV_def]

/-- **Independence of the normalisation.** The flux factor `K` multiplies both helicity cross
sections, so rescaling it by any nonzero constant, as a change of the overall luminosity
normalisation does, leaves the asymmetry unchanged. -/
theorem asymmetryPV_const_mul_flux {c : ℝ} (hc : c ≠ 0) :
    asymmetryPV (c * K) M x Q2 y q η ℓ H = asymmetryPV K M x Q2 y q η ℓ H := by
  have hσ (h : Bool) : neutralCurrent (c * K) M x Q2 y q η ℓ H h =
      c * neutralCurrent K M x Q2 y q η ℓ H h := by
    simp only [neutralCurrent_def, dSigmaDxDQ2_def]
    ring
  rw [asymmetryPV_def, asymmetryPV_def, hσ, hσ, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hc]

/-- **The asymmetry in structure functions.** Where `K / (x Q²) ≠ 0` the flux factor cancels and
the single-spin asymmetry is `-(η q N₁ + η² N₂) / (q² B^γ + η q D₁ + η² D₂)`, with numerator
coefficients `N₁ = g_A B^{γZ} + g_V Y₋ x F₃^{γZ}` and
`N₂ = 2 g_V g_A B^Z + (g_V² + g_A²) Y₋ x F₃^Z`, and denominator coefficients
`D₁ = g_V B^{γZ} + g_A Y₋ x F₃^{γZ}` and `D₂ = (g_V² + g_A²) B^Z + 2 g_V g_A Y₋ x F₃^Z`. The
electromagnetic structure functions enter the denominator only. -/
theorem asymmetryPV_eq_neg_div (hK : K / (x * Q2) ≠ 0) :
    asymmetryPV K M x Q2 y q η ℓ H =
      -(η * (q * (ℓ.gA * crossSectionBracket M 0 x Q2 y H.gammaZF1 H.gammaZF2 0
              + ℓ.gV * (Yminus y * (x * H.gammaZF3))))
          + η ^ 2 * (2 * ℓ.gV * ℓ.gA * crossSectionBracket M 0 x Q2 y H.zBosonF1 H.zBosonF2 0
              + (ℓ.gV ^ 2 + ℓ.gA ^ 2) * (Yminus y * (x * H.zBosonF3)))) /
        (q ^ 2 * crossSectionBracket M 0 x Q2 y H.photonF1 H.photonF2 0
          + η * (q * (ℓ.gV * crossSectionBracket M 0 x Q2 y H.gammaZF1 H.gammaZF2 0
              + ℓ.gA * (Yminus y * (x * H.gammaZF3))))
          + η ^ 2 * ((ℓ.gV ^ 2 + ℓ.gA ^ 2) * crossSectionBracket M 0 x Q2 y H.zBosonF1 H.zBosonF2 0
              + 2 * ℓ.gV * ℓ.gA * (Yminus y * (x * H.zBosonF3)))) := by
  -- Both helicity combinations carry the common factor `2 K / (x Q²)`, which then cancels.
  have hsub : neutralCurrent K M x Q2 y q η ℓ H true - neutralCurrent K M x Q2 y q η ℓ H false =
      2 * (K / (x * Q2)) *
        -(η * (q * (ℓ.gA * crossSectionBracket M 0 x Q2 y H.gammaZF1 H.gammaZF2 0
              + ℓ.gV * (Yminus y * (x * H.gammaZF3))))
          + η ^ 2 * (2 * ℓ.gV * ℓ.gA * crossSectionBracket M 0 x Q2 y H.zBosonF1 H.zBosonF2 0
              + (ℓ.gV ^ 2 + ℓ.gA ^ 2) * (Yminus y * (x * H.zBosonF3)))) := by
    rw [neutralCurrent_true_sub_false, gammaZTerm_true_sub_false, zBosonTerm_true_sub_false]
    ring
  have hadd : neutralCurrent K M x Q2 y q η ℓ H true + neutralCurrent K M x Q2 y q η ℓ H false =
      2 * (K / (x * Q2)) *
        (q ^ 2 * crossSectionBracket M 0 x Q2 y H.photonF1 H.photonF2 0
          + η * (q * (ℓ.gV * crossSectionBracket M 0 x Q2 y H.gammaZF1 H.gammaZF2 0
              + ℓ.gA * (Yminus y * (x * H.gammaZF3))))
          + η ^ 2 * ((ℓ.gV ^ 2 + ℓ.gA ^ 2) * crossSectionBracket M 0 x Q2 y H.zBosonF1 H.zBosonF2 0
              + 2 * ℓ.gV * ℓ.gA * (Yminus y * (x * H.zBosonF3)))) := by
    rw [neutralCurrent_eq_add, neutralCurrent_eq_add, photonTerm_def, dSigmaDxDQ2_def]
    linear_combination gammaZTerm_true_add_false K M x Q2 y q η ℓ H.gammaZF1 H.gammaZF2 H.gammaZF3
      + zBosonTerm_true_add_false K M x Q2 y η ℓ H.zBosonF1 H.zBosonF2 H.zBosonF3
  rw [asymmetryPV_def, hsub, hadd, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hK)]

/-- The coefficient of the `Z`-to-photon propagator ratio `η` in the single-spin asymmetry at
small `η`: `-(g_A B^{γZ} + g_V Y₋ x F₃^{γZ}) / (q B^γ)`, the parity-violating interference
combination over the electromagnetic one. It does not depend on the flux factor. -/
def leadingAsymmetryPV : ℝ :=
  -(ℓ.gA * crossSectionBracket M 0 x Q2 y H.gammaZF1 H.gammaZF2 0
      + ℓ.gV * (Yminus y * (x * H.gammaZF3))) /
    (q * crossSectionBracket M 0 x Q2 y H.photonF1 H.photonF2 0)

/-- The leading single-spin asymmetry coefficient unfolded. -/
theorem leadingAsymmetryPV_def :
    leadingAsymmetryPV M x Q2 y q ℓ H =
      -(ℓ.gA * crossSectionBracket M 0 x Q2 y H.gammaZF1 H.gammaZF2 0
          + ℓ.gV * (Yminus y * (x * H.gammaZF3))) /
        (q * crossSectionBracket M 0 x Q2 y H.photonF1 H.photonF2 0) :=
  (rfl)

/-- **The asymmetry at leading order in `η`.** At fixed kinematics and hadronic input, with
`K / (x Q²) ≠ 0` and a nonvanishing electromagnetic term `q B^γ ≠ 0`, the single-spin asymmetry
is `η · leadingAsymmetryPV + O(η²)` as `η → 0`. -/
theorem isBigO_asymmetryPV_sub_mul (hK : K / (x * Q2) ≠ 0)
    (hγ : q * crossSectionBracket M 0 x Q2 y H.photonF1 H.photonF2 0 ≠ 0) :
    (fun η => asymmetryPV K M x Q2 y q η ℓ H - η * leadingAsymmetryPV M x Q2 y q ℓ H)
      =O[𝓝 0] fun η => η ^ 2 := by
  -- A ratio `-(t a + t² b) / (c + t d + t² e)` with `c ≠ 0` is `-t a / c + O(t²)`: the
  -- difference is `t²` times a function continuous at `0`.
  have key (a b c d e : ℝ) (hc : c ≠ 0) :
      (fun t : ℝ => -(t * a + t ^ 2 * b) / (c + t * d + t ^ 2 * e) + t * (a / c))
        =O[𝓝 0] fun t => t ^ 2 := by
    have hD : ContinuousAt (fun t : ℝ => c + t * d + t ^ 2 * e) 0 := by fun_prop
    have hg : ContinuousAt
        (fun t : ℝ => (a * d - b * c + t * a * e) / ((c + t * d + t ^ 2 * e) * c)) 0 :=
      (by fun_prop : Continuous fun t : ℝ => a * d - b * c + t * a * e).continuousAt.div
        (hD.mul continuousAt_const) (by simpa using mul_ne_zero hc hc)
    refine ((isBigO_refl (fun t : ℝ => t ^ 2) _).mul (hg.tendsto.isBigO_one ℝ)).congr' ?_
      (Eventually.of_forall fun t => mul_one _)
    filter_upwards [hD.eventually_ne (by simpa using hc)] with t ht
    field_simp
    ring
  set Bγ := crossSectionBracket M 0 x Q2 y H.photonF1 H.photonF2 0
  have hq : q ≠ 0 := left_ne_zero_of_mul hγ
  have hB : Bγ ≠ 0 := right_ne_zero_of_mul hγ
  have hL : leadingAsymmetryPV M x Q2 y q ℓ H =
      -(q * (ℓ.gA * crossSectionBracket M 0 x Q2 y H.gammaZF1 H.gammaZF2 0
          + ℓ.gV * (Yminus y * (x * H.gammaZF3))) / (q ^ 2 * Bγ)) := by
    rw [leadingAsymmetryPV_def, neg_div, pow_two, mul_assoc, mul_div_mul_left _ _ hq]
  refine (key (q * (ℓ.gA * crossSectionBracket M 0 x Q2 y H.gammaZF1 H.gammaZF2 0
          + ℓ.gV * (Yminus y * (x * H.gammaZF3))))
      (2 * ℓ.gV * ℓ.gA * crossSectionBracket M 0 x Q2 y H.zBosonF1 H.zBosonF2 0
          + (ℓ.gV ^ 2 + ℓ.gA ^ 2) * (Yminus y * (x * H.zBosonF3)))
      (q ^ 2 * Bγ)
      (q * (ℓ.gV * crossSectionBracket M 0 x Q2 y H.gammaZF1 H.gammaZF2 0
          + ℓ.gA * (Yminus y * (x * H.gammaZF3))))
      ((ℓ.gV ^ 2 + ℓ.gA ^ 2) * crossSectionBracket M 0 x Q2 y H.zBosonF1 H.zBosonF2 0
          + 2 * ℓ.gV * ℓ.gA * (Yminus y * (x * H.zBosonF3)))
      (mul_ne_zero (pow_ne_zero 2 hq) hB)).congr' (Eventually.of_forall fun t => ?_)
    EventuallyEq.rfl
  dsimp only
  rw [asymmetryPV_eq_neg_div K M x Q2 y q t ℓ H hK, hL]
  ring

/-- **The slope of the asymmetry.** Under the hypotheses of `isBigO_asymmetryPV_sub_mul`, the
single-spin asymmetry, as a function of the `Z`-to-photon propagator ratio, vanishes at `η = 0`
with derivative `leadingAsymmetryPV` there. -/
theorem hasDerivAt_asymmetryPV_zero (hK : K / (x * Q2) ≠ 0)
    (hγ : q * crossSectionBracket M 0 x Q2 y H.photonF1 H.photonF2 0 ≠ 0) :
    HasDerivAt (fun η => asymmetryPV K M x Q2 y q η ℓ H) (leadingAsymmetryPV M x Q2 y q ℓ H) 0 := by
  rw [hasDerivAt_iff_isLittleO]
  simpa using (isBigO_asymmetryPV_sub_mul K M x Q2 y q ℓ H hK hγ).trans_isLittleO
    (isLittleO_pow_id one_lt_two)

/-- **The asymmetry at leading order in a ratio of scales.** If the `Z`-to-photon propagator
ratio depends on a parameter `r` as `η(r) = κ r + O(r²)` near `r = 0`, then at fixed kinematics and
hadronic input the single-spin asymmetry is `κ r · leadingAsymmetryPV + O(r²)`. -/
theorem isBigO_asymmetryPV_comp_sub_mul {η : ℝ → ℝ} {κ : ℝ} (hK : K / (x * Q2) ≠ 0)
    (hγ : q * crossSectionBracket M 0 x Q2 y H.photonF1 H.photonF2 0 ≠ 0)
    (hη : (fun r => η r - κ * r) =O[𝓝 0] fun r => r ^ 2) :
    (fun r => asymmetryPV K M x Q2 y q (η r) ℓ H - κ * leadingAsymmetryPV M x Q2 y q ℓ H * r)
      =O[𝓝 0] fun r => r ^ 2 := by
  have hηr : η =O[𝓝 0] fun r => r := by
    simpa using (hη.trans (isLittleO_pow_id one_lt_two).isBigO).add
      ((isBigO_refl (fun r : ℝ => r) _).const_mul_left κ)
  have h1 := ((isBigO_asymmetryPV_sub_mul K M x Q2 y q ℓ H hK hγ).comp_tendsto
    (hηr.trans_tendsto tendsto_id)).trans (hηr.pow 2)
  refine (h1.add (hη.const_mul_left (leadingAsymmetryPV M x Q2 y q ℓ H))).congr'
    (Eventually.of_forall fun r => ?_) EventuallyEq.rfl
  simp only [Function.comp_apply]
  ring

/-- **The asymmetry is proportional to `Q² / M_Z²` at leading order.** For the propagator form
`η(r) = κ r / (1 + r)` of the `Z`-to-photon ratio in `r = Q² / M_Z²`, at fixed kinematics and
hadronic input the single-spin asymmetry is `κ r · leadingAsymmetryPV + O(r²)` as `r → 0`. -/
theorem isBigO_asymmetryPV_propagator_sub_mul (κ : ℝ) (hK : K / (x * Q2) ≠ 0)
    (hγ : q * crossSectionBracket M 0 x Q2 y H.photonF1 H.photonF2 0 ≠ 0) :
    (fun r => asymmetryPV K M x Q2 y q (κ * r / (1 + r)) ℓ H
        - κ * leadingAsymmetryPV M x Q2 y q ℓ H * r) =O[𝓝 0] fun r => r ^ 2 := by
  refine isBigO_asymmetryPV_comp_sub_mul K M x Q2 y q ℓ H (η := fun r => κ * r / (1 + r)) hK hγ ?_
  -- `κ r / (1 + r) - κ r = r² · (-κ / (1 + r))`, and `-κ / (1 + r)` is bounded near `0`.
  have h1 : ContinuousAt (fun r : ℝ => 1 + r) 0 := by fun_prop
  have hg : ContinuousAt (fun r : ℝ => -κ / (1 + r)) 0 :=
    continuousAt_const.div h1 (by norm_num)
  refine ((isBigO_refl (fun r : ℝ => r ^ 2) _).mul (hg.tendsto.isBigO_one ℝ)).congr' ?_
    (Eventually.of_forall fun r => mul_one _)
  filter_upwards [h1.eventually_ne (by norm_num : (1 : ℝ) + 0 ≠ 0)] with r hr
  field_simp
  ring

end asymmetry

end EpsilonEridani.QFT.Scattering.DIS.PVES
