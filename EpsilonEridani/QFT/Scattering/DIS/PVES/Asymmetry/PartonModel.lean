/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Basic
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.LowEnergyCouplings
public import EpsilonEridani.Particles.Parton.PDF.Isospin
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Isospin
import EpsilonEridani.Mathematics.Algebra.BigOperators.Group.Finset.BasicExtensions

/-!
# The parity-violating asymmetry in the parton model, and the isoscalar target

`PVES.asymmetryPVSlope` is the coefficient of the `Z`-to-photon propagator ratio `η` in the
single-spin asymmetry `A_PV = η · asymmetryPVSlope + O(η²)`, written in structure functions. This
file evaluates it on the leading-order parton-model structure functions
`CrossSection.neutralCurrentStructureFunctionsLO` and then specialises to an isoscalar target.

**The parton-model form.** For quark charges `eᵢ`, quark neutral-current couplings `cᵢ`, beam
couplings `ℓ` and target densities `f`, at `x ≠ 0`,

`asymmetryPVSlope =
  -(P Σᵢ eᵢ C₁ᵢ (qᵢ + qbarᵢ) + Y₋ Σᵢ eᵢ C₂ᵢ (qᵢ - qbarᵢ)) / (q P Σᵢ eᵢ² (qᵢ + qbarᵢ))`,

with `C₁ᵢ = 2 g_A^ℓ g_V^i`, `C₂ᵢ = 2 g_V^ℓ g_A^i` (`FermionNeutralCurrentCouplings.c1`, `.c2`),
`q` the beam charge and `P = Y₊ - 2 M² x² y² / Q²` the parity-even inelasticity factor of a
Callan-Gross pair (`P = Y₊` at zero target mass). No structure function remains: the asymmetry
is a ratio of flavour sums of the densities with coupling weights.

**The isoscalar target.** Suppose two flavours `u ≠ d` carry the charges `2/3` and `-1/3` and the
couplings of a bundle `C : NeutralCurrentCouplings`, and the target has equal up and down quark
densities and equal up and down antiquark densities at the kinematic point. This is the case for
a free deuteron, the isoscalar average of a proton and a neutron, under exact isospin symmetry of
the free nucleons. Then the light-quark densities cancel between numerator and denominator up to
their valence fraction `R_V = (u - ū) / (u + ū)`, and the slope is

`isoscalarAsymmetryPVSlope = -(3 / (5 q)) ((2 C_{1u} - C_{1d}) + R_V (Y₋ / P) (2 C_{2u} - C_{2d}))`

plus the contribution of the remaining flavours, `isoscalarAsymmetryPVRemainder`, which is
exhibited exactly and vanishes when the other flavours carry no density. The Cahn-Gilman slope
itself splits as its value at `R_V = 1`, which depends on the electroweak couplings and the
inelasticity alone, plus the light-sea term `isoscalarAsymmetryPVSeaRemainder`, proportional to
`R_V - 1 = -2 ū / (u + ū)`; the main statements are written in this three-term form. If moreover
`ū = 0`, `u ≠ 0` and the other flavours carry no density, then `R_V = 1`, both remainders
vanish, and the slope is the density-free value. The three assumptions are kept separate: isospin
symmetry and the treatment of the deuteron as a free isoscalar target are used only through the
two equalities of densities, so a nuclear correction enters as a violation of those equalities;
the neglect of heavier flavours is the vanishing of the heavier-flavour remainder.

## Main definitions

* `isoscalarAsymmetryPVSlope M x Q2 y q R C`: the Cahn-Gilman slope of an isoscalar target with
  valence fraction `R`.
* `isoscalarAsymmetryPVSeaRemainder M x Q2 y q R C`: the light-sea term, the shift of the
  Cahn-Gilman slope from valence fraction `1` to `R`.
* `isoscalarAsymmetryPVRemainder`: the exact contribution of the flavours other than `u` and `d`.

## Main statements

* `asymmetryPVSlope_neutralCurrentStructureFunctionsLO`: the parton-model form of the slope.
* `isoscalarAsymmetryPVSlope_eq_isoscalarAsymmetryPVSlope_one_add`: the Cahn-Gilman slope is its
  density-free value at valence fraction `1` plus the light-sea term.
* `asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_add`: for an
  isoscalar target, the slope is the density-free Cahn-Gilman slope plus the light-sea term plus
  the heavier-flavour remainder.
* `asymmetryPVSlope_neutralCurrentStructureFunctionsLO_isoscalarAverage_speciesSwapFlavor`:
  the same for the isoscalar average of a proton and its isospin partner, without assuming the
  up/down density equalities, which isospin supplies, and with the light-sea term at the valence
  fraction `(u - ū + d - dbar) / (u + ū + d + dbar)` in the proton densities; the proton's
  `u + ū + d + dbar` and the target's electromagnetic sum must still be nonzero.
* `isoscalarAsymmetryPVRemainder_eq_zero`: the remainder vanishes without heavier flavours, as do
  the flavour sums over them (`PDF.sum_mul_quarkAddAntiquark_eq_zero`,
  `PDF.sum_mul_quarkSubAntiquark_eq_zero`).
* `isBigO_asymmetryPV_propagator_sub_isoscalarAsymmetryPVSlope_add_mul`: the isoscalar asymmetry
  itself is `κ r` times this three-term slope, up to `O(r²)` in the propagator ratio
  `r = Q² / M_Z²`.
* `asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_one`: with
  only valence up and down quarks, the slope is
  `-(3 / (5 q)) ((2 C_{1u} - C_{1d}) + (Y₋ / P) (2 C_{2u} - C_{2d}))`.
* `isoscalarAsymmetryPVSlope_smTreeLevelCouplings`: its tree-level value in `sin² θ_W`.

## References

* R. N. Cahn and F. J. Gilman, *Polarized-electron–nucleon scattering in gauge theories of weak
  and electromagnetic interactions*, Phys. Rev. D **17** (1978) 1313, for the deuteron asymmetry.
* C. Y. Prescott et al., *Further measurements of parity non-conservation in inelastic electron
  scattering*, Phys. Lett. B **84** (1979) 524.
* D. Wang et al. (PVDIS Collaboration), *Measurement of parity violation in electron–quark
  scattering*, Nature **506** (2014) 67, for the form with the valence fraction `R_V`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES

open Asymptotics Topology Inclusive CrossSection Electroweak
open Particles.Parton (Species)
open Particles.Parton.PDF (Pdf quarkAddAntiquark quarkSubAntiquark quarkAddAntiquark_apply
  quarkSubAntiquark_apply sum_mul_quarkAddAntiquark_eq_zero sum_mul_quarkSubAntiquark_eq_zero
  speciesSwapFlavor speciesSwapFlavor_apply isoscalarAverage)

variable {Flavor : Type} [Fintype Flavor]

section partonModel

variable (M x Q2 y q : ℝ) (ℓ : FermionNeutralCurrentCouplings) (e : Flavor → ℝ)
  (c : Flavor → FermionNeutralCurrentCouplings) (f : Pdf (Species Flavor))

/-- **The parton-model form of the asymmetry slope.** At `x ≠ 0`, on the leading-order
structure functions the slope of the single-spin asymmetry is
`-(P Σᵢ eᵢ C₁ᵢ (qᵢ + qbarᵢ) + Y₋ Σᵢ eᵢ C₂ᵢ (qᵢ - qbarᵢ)) / (q P Σᵢ eᵢ² (qᵢ + qbarᵢ))`, with
`P = Y₊ - 2 M² x² y² / Q²`, `C₁ᵢ = 2 g_A^ℓ g_V^i` and `C₂ᵢ = 2 g_V^ℓ g_A^i`. -/
theorem asymmetryPVSlope_neutralCurrentStructureFunctionsLO (hx : x ≠ 0) :
    asymmetryPVSlope M x Q2 y q ℓ (neutralCurrentStructureFunctionsLO e c f x Q2) =
      -((Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) *
            ∑ i, e i * ℓ.c1 (c i) * quarkAddAntiquark f i x Q2
          + Yminus y * ∑ i, e i * ℓ.c2 (c i) * quarkSubAntiquark f i x Q2) /
        (q * (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) *
          ∑ i, e i ^ 2 * quarkAddAntiquark f i x Q2) := by
  -- Pull the constant couplings out of the flavour sums.
  have hA : ∑ i, e i * ℓ.c1 (c i) * quarkAddAntiquark f i x Q2 =
      2 * ℓ.gA * ∑ i, e i * (c i).gV * quarkAddAntiquark f i x Q2 := by
    simp only [Finset.mul_sum, FermionNeutralCurrentCouplings.c1_def]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB : ∑ i, e i * ℓ.c2 (c i) * quarkSubAntiquark f i x Q2 =
      2 * ℓ.gV * ∑ i, e i * (c i).gA * quarkSubAntiquark f i x Q2 := by
    simp only [Finset.mul_sum, FermionNeutralCurrentCouplings.c2_def]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB2 : xf3NCLO e (fun i => (c i).gA) f x Q2 =
      x * (2 * ∑ i, e i * (c i).gA * quarkSubAntiquark f i x Q2) := by
    simp only [xf3NCLO_def, Finset.mul_sum, quarkSubAntiquark_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [asymmetryPVSlope_def, crossSectionBracket_neutralCurrentStructureFunctionsLO_photon,
    crossSectionBracket_neutralCurrentStructureFunctionsLO_gammaZ,
    x_mul_neutralCurrentStructureFunctionsLO_gammaZF3, hB2, hA, hB]
  -- Every term carries a factor `x`, which cancels.
  refine Eq.trans ?_ (mul_div_mul_left _ _ hx)
  congr 1 <;> ring

end partonModel

section isoscalar

variable (M x Q2 y q R : ℝ) (C : NeutralCurrentCouplings)

/-- The **Cahn-Gilman slope** of the single-spin asymmetry on an isoscalar target,
`-(3 / (5 q)) ((2 C_{1u} - C_{1d}) + R (Y₋ / P) (2 C_{2u} - C_{2d}))` with
`P = Y₊ - 2 M² x² y² / Q²`, for beam charge `q`, the electron-quark couplings `C_{1q}`, `C_{2q}` of
the bundle `C` and the valence fraction `R = (u - ū) / (u + ū)` of the target. It depends on the
target, apart from the target mass `M` in `P`, only through `R`, which is `1` when the target
carries no light antiquarks and a nonzero up-quark density. -/
def isoscalarAsymmetryPVSlope : ℝ :=
  -3 / (5 * q) * ((2 * C.c1Up - C.c1Down) +
    R * (Yminus y / (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2)) * (2 * C.c2Up - C.c2Down))

/-- The Cahn-Gilman slope unfolded. -/
theorem isoscalarAsymmetryPVSlope_def :
    isoscalarAsymmetryPVSlope M x Q2 y q R C =
      -3 / (5 * q) * ((2 * C.c1Up - C.c1Down) +
        R * (Yminus y / (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2)) * (2 * C.c2Up - C.c2Down)) :=
  (rfl)

/-- **The Cahn-Gilman slope at tree level.** With the Standard Model couplings at `sin² θ_W = s`,
`2 C_{1u} - C_{1d} = -3/2 + (10/3) s` and `2 C_{2u} - C_{2d} = -3/2 + 6 s`. -/
theorem isoscalarAsymmetryPVSlope_smTreeLevelCouplings (s : ℝ) :
    isoscalarAsymmetryPVSlope M x Q2 y q R (smTreeLevelCouplings s) =
      -3 / (5 * q) * ((-3 / 2 + 10 / 3 * s) +
        R * (Yminus y / (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2)) * (-3 / 2 + 6 * s)) := by
  rw [isoscalarAsymmetryPVSlope_def, smTreeLevelCouplings_two_mul_c1Up_sub_c1Down,
    smTreeLevelCouplings_two_mul_c2Up_sub_c2Down]

/-- The **light-sea term** of the slope of the single-spin asymmetry on an isoscalar target,
`-(3 / (5 q)) (R - 1) (Y₋ / P) (2 C_{2u} - C_{2d})` with `P = Y₊ - 2 M² x² y² / Q²`: the shift of
the Cahn-Gilman slope away from its density-free value at valence fraction `1`. For the valence
fraction `R = (u - ū) / (u + ū)` of the target, `R - 1 = -2 ū / (u + ū)` is minus twice the ratio
of the light sea to the light-quark density, so the term vanishes without light antiquarks. -/
def isoscalarAsymmetryPVSeaRemainder : ℝ :=
  -3 / (5 * q) * ((R - 1) * (Yminus y / (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2)) *
    (2 * C.c2Up - C.c2Down))

/-- The light-sea term unfolded. -/
theorem isoscalarAsymmetryPVSeaRemainder_def :
    isoscalarAsymmetryPVSeaRemainder M x Q2 y q R C =
      -3 / (5 * q) * ((R - 1) * (Yminus y / (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2)) *
        (2 * C.c2Up - C.c2Down)) :=
  (rfl)

/-- At valence fraction `1` there is no light-sea term. -/
@[simp]
theorem isoscalarAsymmetryPVSeaRemainder_one :
    isoscalarAsymmetryPVSeaRemainder M x Q2 y q 1 C = 0 := by
  simp [isoscalarAsymmetryPVSeaRemainder_def]

/-- **The Cahn-Gilman slope splits off its light sea.** At any valence fraction `R` it is the
density-free slope at valence fraction `1` plus the light-sea term. -/
theorem isoscalarAsymmetryPVSlope_eq_isoscalarAsymmetryPVSlope_one_add :
    isoscalarAsymmetryPVSlope M x Q2 y q R C =
      isoscalarAsymmetryPVSlope M x Q2 y q 1 C +
        isoscalarAsymmetryPVSeaRemainder M x Q2 y q R C := by
  rw [isoscalarAsymmetryPVSlope_def, isoscalarAsymmetryPVSlope_def,
    isoscalarAsymmetryPVSeaRemainder_def]
  ring

variable [DecidableEq Flavor] (e : Flavor → ℝ) (c : Flavor → FermionNeutralCurrentCouplings)
  (f : Pdf (Species Flavor))

/-- The contribution of the flavours other than `u` and `d` to the slope of the single-spin
asymmetry on an isoscalar target, beyond the Cahn-Gilman slope `isoscalarAsymmetryPVSlope`:
`-(N' - (3/5) L D') / (q ((5/9) S + D'))`. Here `S = u + ū` and `V = u - ū` are the light-quark
densities, `L = (2 C_{1u} - C_{1d}) + (V / S) (Y₋ / P) (2 C_{2u} - C_{2d})` the bracket of the
Cahn-Gilman slope, and `N' = Σᵢ eᵢ C₁ᵢ (qᵢ + qbarᵢ) + (Y₋ / P) Σᵢ eᵢ C₂ᵢ (qᵢ - qbarᵢ)` and
`D' = Σᵢ eᵢ² (qᵢ + qbarᵢ)` the parity-violating and electromagnetic sums over the other flavours,
with the couplings `C₁ᵢ`, `C₂ᵢ` of the electron of `C` to the quark of flavour `i`. Dividing
numerator and denominator by `S` writes it through the ratios `N' / S` and `D' / S` of the
heavier-flavour combinations to the light ones. -/
def isoscalarAsymmetryPVRemainder (u d : Flavor) : ℝ :=
  -((∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i * C.electron.c1 (c i) * quarkAddAntiquark f i x Q2
        + Yminus y / (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) *
          ∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i * C.electron.c2 (c i) * quarkSubAntiquark f i x Q2)
      - 3 / 5 * ((2 * C.c1Up - C.c1Down) + quarkSubAntiquark f u x Q2 / quarkAddAntiquark f u x Q2 *
          (Yminus y / (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2)) * (2 * C.c2Up - C.c2Down)) *
        ∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i ^ 2 * quarkAddAntiquark f i x Q2) /
    (q * (5 / 9 * quarkAddAntiquark f u x Q2 +
      ∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i ^ 2 * quarkAddAntiquark f i x Q2))

/-- The heavier-flavour remainder unfolded. -/
theorem isoscalarAsymmetryPVRemainder_def (u d : Flavor) :
    isoscalarAsymmetryPVRemainder M x Q2 y q C e c f u d =
      -((∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i * C.electron.c1 (c i) * quarkAddAntiquark f i x Q2
            + Yminus y / (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) *
              ∑ i ∈ ({u, d} : Finset Flavor)ᶜ,
                e i * C.electron.c2 (c i) * quarkSubAntiquark f i x Q2)
          - 3 / 5 * ((2 * C.c1Up - C.c1Down) +
              quarkSubAntiquark f u x Q2 / quarkAddAntiquark f u x Q2 *
                (Yminus y / (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2)) * (2 * C.c2Up - C.c2Down)) *
            ∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i ^ 2 * quarkAddAntiquark f i x Q2) /
        (q * (5 / 9 * quarkAddAntiquark f u x Q2 +
          ∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i ^ 2 * quarkAddAntiquark f i x Q2)) :=
  (rfl)

/-- **Without heavier flavours there is no remainder.** If every flavour other than `u` and `d`,
that is every flavour in `{u, d}ᶜ`, has vanishing quark and antiquark densities at the kinematic
point, the remainder vanishes. -/
theorem isoscalarAsymmetryPVRemainder_eq_zero {u d : Flavor}
    (h : ∀ i ∈ ({u, d} : Finset Flavor)ᶜ, f (.quark i) x Q2 = 0 ∧ f (.antiquark i) x Q2 = 0) :
    isoscalarAsymmetryPVRemainder M x Q2 y q C e c f u d = 0 := by
  rw [isoscalarAsymmetryPVRemainder_def, sum_mul_quarkAddAntiquark_eq_zero h,
    sum_mul_quarkAddAntiquark_eq_zero h, sum_mul_quarkSubAntiquark_eq_zero h]
  simp

/-- **The isoscalar asymmetry.** Let the flavours `u ≠ d` carry the charges `2/3` and `-1/3` and
the up- and down-type couplings of the bundle `C`, whose electron is the beam, and let the target
have equal up and down quark densities and equal up and down antiquark densities at the kinematic
point. Then, at `x ≠ 0`, with `P = Y₊ - 2 M² x² y² / Q²`, `u + ū` and the electromagnetic sum
`Σᵢ eᵢ² (qᵢ + qbarᵢ)` nonzero, the parton-model slope of the single-spin asymmetry is the
density-free Cahn-Gilman slope at valence fraction `1`, plus the light-sea term at the valence
fraction `(u - ū) / (u + ū)`, plus the heavier-flavour remainder. -/
theorem asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_add
    {u d : Flavor} (hud : u ≠ d) (heu : e u = 2 / 3) (hed : e d = -1 / 3) (hcu : c u = C.upType)
    (hcd : c d = C.downType) (hq : f (.quark u) x Q2 = f (.quark d) x Q2)
    (hqbar : f (.antiquark u) x Q2 = f (.antiquark d) x Q2) (hx : x ≠ 0)
    (hP : Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 ≠ 0) (hS : quarkAddAntiquark f u x Q2 ≠ 0)
    (hD : ∑ i, e i ^ 2 * quarkAddAntiquark f i x Q2 ≠ 0) :
    asymmetryPVSlope M x Q2 y q C.electron (neutralCurrentStructureFunctionsLO e c f x Q2) =
      isoscalarAsymmetryPVSlope M x Q2 y q 1 C +
          isoscalarAsymmetryPVSeaRemainder M x Q2 y q
            (quarkSubAntiquark f u x Q2 / quarkAddAntiquark f u x Q2) C +
        isoscalarAsymmetryPVRemainder M x Q2 y q C e c f u d := by
  rw [← isoscalarAsymmetryPVSlope_eq_isoscalarAsymmetryPVSlope_one_add]
  have hSd : quarkAddAntiquark f d x Q2 = quarkAddAntiquark f u x Q2 := by
    simp only [quarkAddAntiquark_apply, hq, hqbar]
  have hVd : quarkSubAntiquark f d x Q2 = quarkSubAntiquark f u x Q2 := by
    simp only [quarkSubAntiquark_apply, hq, hqbar]
  -- The electromagnetic sum is `(5/9) (u + ū)` plus that of the other flavours, which is the
  -- denominator of the remainder.
  have hE : ∑ i, e i ^ 2 * quarkAddAntiquark f i x Q2 =
      5 / 9 * quarkAddAntiquark f u x Q2 +
        ∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i ^ 2 * quarkAddAntiquark f i x Q2 := by
    rw [Fintype.sum_eq_add_add_sum_compl hud, heu, hed, hSd]
    ring
  rw [asymmetryPVSlope_neutralCurrentStructureFunctionsLO M x Q2 y q C.electron e c f hx,
    isoscalarAsymmetryPVSlope_def, isoscalarAsymmetryPVRemainder_def, ← hE]
  generalize ∑ i, e i ^ 2 * quarkAddAntiquark f i x Q2 = E at hD hE ⊢
  -- Split the parity-violating flavour sums into their `u` and `d` terms and the rest.
  rw [Fintype.sum_eq_add_add_sum_compl hud, Fintype.sum_eq_add_add_sum_compl hud]
  simp only [heu, hed, hcu, hcd, hSd, hVd, NeutralCurrentCouplings.c1Up_def,
    NeutralCurrentCouplings.c1Down_def, NeutralCurrentCouplings.c2Up_def,
    NeutralCurrentCouplings.c2Down_def]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  -- What is left is an identity of rational functions in the light densities `S`, `V`, the
  -- heavier-flavour sums `A`, `B`, `D'`, the electromagnetic sum `E`, the inelasticity factors
  -- and the couplings.
  generalize quarkAddAntiquark f u x Q2 = S at hS hE ⊢
  generalize quarkSubAntiquark f u x Q2 = V
  generalize ∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i * C.electron.c1 (c i) * quarkAddAntiquark f i x Q2
    = A
  generalize ∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i * C.electron.c2 (c i) * quarkSubAntiquark f i x Q2
    = B
  generalize ∑ i ∈ ({u, d} : Finset Flavor)ᶜ, e i ^ 2 * quarkAddAntiquark f i x Q2 = D' at hE ⊢
  generalize Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 = P at hP ⊢
  obtain rfl : D' = E - 5 / 9 * S := by linear_combination -hE
  field_simp
  ring

/-- **The isoscalar asymmetry at leading order in `Q² / M_Z²`.** Under the hypotheses of
`asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_add`, with a
charged beam `q ≠ 0` and `K / (x Q²) ≠ 0`, for the propagator form `η(r) = κ r / (1 + r)` of the
`Z`-to-photon ratio, the single-spin asymmetry is
`κ r (isoscalarAsymmetryPVSlope 1 + isoscalarAsymmetryPVSeaRemainder +
isoscalarAsymmetryPVRemainder) + O(r²)` as `r → 0`, at fixed
kinematics and densities; `r` reads as `Q² / M_Z²`, as in
`isBigO_asymmetryPV_propagator_sub_mul`. -/
theorem isBigO_asymmetryPV_propagator_sub_isoscalarAsymmetryPVSlope_add_mul (K κ : ℝ)
    {u d : Flavor} (hud : u ≠ d) (heu : e u = 2 / 3) (hed : e d = -1 / 3) (hcu : c u = C.upType)
    (hcd : c d = C.downType) (hq : f (.quark u) x Q2 = f (.quark d) x Q2)
    (hqbar : f (.antiquark u) x Q2 = f (.antiquark d) x Q2) (hx : x ≠ 0)
    (hP : Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 ≠ 0) (hS : quarkAddAntiquark f u x Q2 ≠ 0)
    (hD : ∑ i, e i ^ 2 * quarkAddAntiquark f i x Q2 ≠ 0) (hK : K / (x * Q2) ≠ 0) (hq0 : q ≠ 0) :
    (fun r => asymmetryPV K M x Q2 y q (κ * r / (1 + r)) C.electron
        (neutralCurrentStructureFunctionsLO e c f x Q2) -
      κ * (isoscalarAsymmetryPVSlope M x Q2 y q 1 C +
          isoscalarAsymmetryPVSeaRemainder M x Q2 y q
            (quarkSubAntiquark f u x Q2 / quarkAddAntiquark f u x Q2) C +
        isoscalarAsymmetryPVRemainder M x Q2 y q C e c f u d) * r) =O[𝓝 0] fun r => r ^ 2 := by
  rw [← asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_add
    M x Q2 y q C e c f hud heu hed hcu hcd hq hqbar hx hP hS hD]
  refine isBigO_asymmetryPV_propagator_sub_mul K M x Q2 y q C.electron _ κ hK ?_
  rw [crossSectionBracket_neutralCurrentStructureFunctionsLO_photon]
  exact mul_ne_zero hq0 (mul_ne_zero hx (mul_ne_zero hP hD))

/-- **The valence isoscalar asymmetry.** Under the hypotheses of
`asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_add`,
if moreover the target carries no up antiquarks (hence no down antiquarks), a nonzero up-quark
density and no density of any other flavour (any flavour in `{u, d}ᶜ`) at the kinematic point,
the parton-model slope of the
single-spin asymmetry is the Cahn-Gilman slope at valence fraction `1`,
`-(3 / (5 q)) ((2 C_{1u} - C_{1d}) + (Y₋ / P) (2 C_{2u} - C_{2d}))`: the parton densities have
cancelled completely. -/
theorem asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_one
    {u d : Flavor} (hud : u ≠ d) (heu : e u = 2 / 3) (hed : e d = -1 / 3) (hcu : c u = C.upType)
    (hcd : c d = C.downType) (hq : f (.quark u) x Q2 = f (.quark d) x Q2)
    (hqbar : f (.antiquark u) x Q2 = f (.antiquark d) x Q2) (hx : x ≠ 0)
    (hP : Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 ≠ 0) (hu : f (.quark u) x Q2 ≠ 0)
    (hubar : f (.antiquark u) x Q2 = 0)
    (hheavy : ∀ i ∈ ({u, d} : Finset Flavor)ᶜ,
      f (.quark i) x Q2 = 0 ∧ f (.antiquark i) x Q2 = 0) :
    asymmetryPVSlope M x Q2 y q C.electron (neutralCurrentStructureFunctionsLO e c f x Q2) =
      isoscalarAsymmetryPVSlope M x Q2 y q 1 C := by
  have hS : quarkAddAntiquark f u x Q2 = f (.quark u) x Q2 := by
    simp [quarkAddAntiquark_apply, hubar]
  have hV : quarkSubAntiquark f u x Q2 = f (.quark u) x Q2 := by
    simp [quarkSubAntiquark_apply, hubar]
  -- Only the up and down flavours contribute to the electromagnetic sum, equally.
  have hD : ∑ i, e i ^ 2 * quarkAddAntiquark f i x Q2 = 5 / 9 * f (.quark u) x Q2 := by
    rw [Fintype.sum_eq_add_add_sum_compl hud, sum_mul_quarkAddAntiquark_eq_zero hheavy]
    simp only [quarkAddAntiquark_apply, heu, hed, ← hq, ← hqbar, hubar]
    ring
  have hD0 : ∑ i, e i ^ 2 * quarkAddAntiquark f i x Q2 ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (by norm_num) hu
  rw [asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_add
      M x Q2 y q C e c f hud heu hed hcu hcd hq hqbar hx hP (by rwa [hS]) hD0,
    isoscalarAsymmetryPVRemainder_eq_zero M x Q2 y q C e c f hheavy, add_zero, hS, hV,
    div_self hu, isoscalarAsymmetryPVSeaRemainder_one, add_zero]

/-- **The free deuteron.** Let the target be the isoscalar average of a proton with densities `p`
and of the neutron obtained from it by exchanging the up and down flavours, as exact isospin
symmetry gives for a deuteron treated as a free proton-neutron pair. Its up and down densities
are then equal, so the density equalities of
`asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_add` need not be
assumed. With the flavours `u ≠ d`, charges and couplings as there, at `x ≠ 0`, with
`P = Y₊ - 2 M² x² y² / Q²` nonzero, the proton's `u + ū + d + dbar` nonzero and the target's
electromagnetic sum `Σᵢ eᵢ² (qᵢ + qbarᵢ)` nonzero, the slope is the density-free Cahn-Gilman
slope at valence fraction `1`, plus the light-sea term at the valence fraction
`(u - ū + d - dbar) / (u + ū + d + dbar)` of the proton, plus the heavier-flavour remainder of the
target. -/
theorem
    asymmetryPVSlope_neutralCurrentStructureFunctionsLO_isoscalarAverage_speciesSwapFlavor
    (p : Pdf (Species Flavor)) {u d : Flavor} (hud : u ≠ d) (heu : e u = 2 / 3)
    (hed : e d = -1 / 3) (hcu : c u = C.upType) (hcd : c d = C.downType) (hx : x ≠ 0)
    (hP : Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 ≠ 0)
    (hS : quarkAddAntiquark p u x Q2 + quarkAddAntiquark p d x Q2 ≠ 0)
    (hD : ∑ i, e i ^ 2 *
      quarkAddAntiquark (isoscalarAverage p (speciesSwapFlavor u d p)) i x Q2 ≠ 0) :
    asymmetryPVSlope M x Q2 y q C.electron
        (neutralCurrentStructureFunctionsLO e c (isoscalarAverage p (speciesSwapFlavor u d p)) x
          Q2) =
      isoscalarAsymmetryPVSlope M x Q2 y q 1 C +
          isoscalarAsymmetryPVSeaRemainder M x Q2 y q
            ((quarkSubAntiquark p u x Q2 + quarkSubAntiquark p d x Q2) /
              (quarkAddAntiquark p u x Q2 + quarkAddAntiquark p d x Q2)) C +
        isoscalarAsymmetryPVRemainder M x Q2 y q C e c
          (isoscalarAverage p (speciesSwapFlavor u d p)) u d := by
  -- The light densities of the average at `u` are the means of the proton's at `u` and `d`.
  have hSu := Particles.Parton.PDF.quarkAddAntiquark_isoscalarAverage_speciesSwapFlavor_left p u d
    x Q2
  have hR : (quarkSubAntiquark p u x Q2 + quarkSubAntiquark p d x Q2) /
      (quarkAddAntiquark p u x Q2 + quarkAddAntiquark p d x Q2) =
      quarkSubAntiquark (isoscalarAverage p (speciesSwapFlavor u d p)) u x Q2 /
        quarkAddAntiquark (isoscalarAverage p (speciesSwapFlavor u d p)) u x Q2 := by
    rw [hSu, Particles.Parton.PDF.quarkSubAntiquark_isoscalarAverage_speciesSwapFlavor_left,
      div_div_div_cancel_right₀ two_ne_zero]
  -- The average is invariant under the isospin exchange, so its `u` and `d` densities agree.
  have hinv := Particles.Parton.PDF.comap_isoscalarAverage_comap_self
    (Species.map_involutive (Equiv.swap_apply_self u d)) p
  simp only [← Particles.Parton.PDF.speciesSwapFlavor_eq_comap] at hinv
  rw [hR]
  refine asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_isoscalarAsymmetryPVSlope_add
    M x Q2 y q C e c _ hud heu hed hcu hcd ?_ ?_ hx hP
    (by rw [hSu]; exact div_ne_zero hS two_ne_zero) hD <;>
  · conv_lhs => rw [← hinv]
    simp only [speciesSwapFlavor_apply, Species.map_quark, Species.map_antiquark,
      Equiv.swap_apply_left]

end isoscalar

end EpsilonEridani.QFT.Scattering.DIS.PVES
