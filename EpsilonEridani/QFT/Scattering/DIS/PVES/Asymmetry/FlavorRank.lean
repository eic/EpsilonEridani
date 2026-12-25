/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Asymmetry.PartonModel
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.ChargedCurrent
public import EpsilonEridani.Mathematics.Data.Matrix.Mul
public import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Rank

/-!
# The flavour combinations selected by the electroweak observables, and their rank

At leading order in the parton model and at a fixed kinematic point, the numerator of the
parity-violating asymmetry and the charged-current cross sections are linear functionals of the
parton densities `ρ s = f s x Q²` at that point. Each is `ρ ↦ w ⬝ᵥ ρ` for a *weight* `w` on the
parton species, the flavour combination it selects. This file computes the weights and the rank
of the four of them that probe the light quarks.

**The neutral-current asymmetry.** The slope of the single-spin asymmetry is
`-(w ⬝ᵥ ρ) / (q P Σᵢ eᵢ² (qᵢ + qbarᵢ))`
(`asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_neg_dotProduct_div`), with the weight
`asymmetryPVWeight P Y₋ ℓ e c` that gives the quark and antiquark of flavour `i` the coefficients
`eᵢ (P C₁ᵢ ± Y₋ C₂ᵢ)`. For a deuteron treated as the isoscalar average of a free
proton and its isospin partner, the numerator is the same functional of the averaged densities,
equivalently the functional of the *proton* densities with the isospin-averaged weight
`isoscalarAverage w (w ∘ Species.map (Equiv.swap u d))`
(`asymmetryPVSlope_neutralCurrentStructureFunctionsLO_isoscalarAverage_eq_neg_dotProduct_div`).

**The charged current.** The `W⁻` cross section is a prefactor times `w ⬝ᵥ ρ` with the weight
`chargedCurrentMinusWeight w w' V up down`, which gives the up-type quark `up i` the coefficient
`w Σⱼ ‖V i j‖²` and the down-type antiquark `down j` the coefficient `w' Σᵢ ‖V i j‖²`
(`chargedCurrentMinusLO_eq_mul_dotProduct`). The `W⁺` weight is a `W⁻` weight composed with
charge conjugation of the species (`chargedCurrentPlusLO_eq_mul_dotProduct`); a left-handed
electron and a right-handed positron at the same kinematic point have the weights `w` and
`w ∘ conj` with the *same* `w`. Since the opposite beam helicities have no charged-current cross
section (`CrossSection.chargedCurrentMinusLO_lepton_true`,
`CrossSection.chargedCurrentPlusLO_antilepton_false`), these are also, up to sign, the numerators
of the charged-current beam-helicity asymmetries.

**The rank.** Restricted to the up and down quarks and antiquarks `u, d, ū, dbar`
(`lightSpecies`), the proton and deuteron asymmetry weights for beam couplings `ℓ` and the
electron and positron charged-current weights form a `4 × 4` matrix, which maps densities
supported on the light species to the four functionals (`lightFlavorMatrix_mulVec`). If the `W⁻`
weight vanishes on `d` and `ū`, its determinant depends on that weight only through its values
on `u` and `dbar` (`det_lightFlavorMatrix_of_chargedCurrentMinusWeight_eq_zero`). For injective
flavour maps with disjoint images, and with `C₁ᵢ = ℓ.c1 (c i)` and `C₂ᵢ = ℓ.c2 (c i)`, the
determinant is
`P Y₋ ((w² R² + w'² R'²) e_u e_d (C_{2u} C_{1d} - C_{1u} C_{2d})
  - 2 w w' R R' (e_u² C_{1u} C_{2u} - e_d² C_{1d} C_{2d}))`,
with the row and column sums `R = Σⱼ ‖V_{u j}‖²` and `R' = Σᵢ ‖V_{i d}‖²` of the mixing matrix,
both `1` for a unitary one (`det_lightFlavorMatrix`, and
`det_lightFlavorMatrix_neutralCurrentCouplings` in the low-energy couplings of a bundle). The four
functionals are linearly independent on the light-quark densities, and the matrix has rank four,
exactly when the determinant is nonzero (`Matrix.linearIndependent_row_iff` with
`Matrix.nonsingular_iff_det_ne_zero`, and `Matrix.rank_eq_card_iff_det_ne_zero`), that is, when
this closed form is nonzero (`linearIndependent_row_lightFlavorMatrix_iff`,
`rank_lightFlavorMatrix_eq_four_iff`). With the tree-level Standard Model couplings at
`sin² θ_W = s` the determinant is
`P Y₋ (4s - 1) / 54 · ((9 - 28 s) w w' R R' - 4 s (w² R² + w'² R'²))`
(`det_lightFlavorMatrix_smTreeLevelCouplings`). The rank therefore drops at `y = 0`, where
`Y₋ = 0`; at `s = 1/4`, where `C_{2q} = 0` and the neutral current sees only `q + qbar`; and on the
curve in the charged-current weights where the last factor vanishes. Away from these, the four
functionals (the two asymmetry numerators and the two charged-current weights) determine the up
and down quark and antiquark densities at the kinematic point once the contributions of the other
flavours are known. Recovering the asymmetry numerators from the measured asymmetries also needs
their denominators, which themselves depend on the light-quark densities.

## Main definitions

* `asymmetryPVWeight P Ym ℓ e c`: the flavour weight of the numerator of the parity-violating
  asymmetry.
* `chargedCurrentMinusWeight w w' V up down`: the flavour weight of the `W⁻` cross section.
* `lightSpecies u d`: the light quarks and antiquarks `u, d, ū, dbar`.
* `lightFlavorMatrix P Ym w w' ℓ e c V up down u d`: the four weights on the light species.

## Main statements

* `asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_neg_dotProduct_div`,
  `asymmetryPVSlope_neutralCurrentStructureFunctionsLO_isoscalarAverage_eq_neg_dotProduct_div`:
  the proton and deuteron asymmetries through their weights.
* `chargedCurrentMinusLO_eq_mul_dotProduct`, `chargedCurrentPlusLO_eq_mul_dotProduct`: the
  charged-current cross sections through their weights.
* `lightFlavorMatrix_mulVec`: the matrix computes the four functionals on light-quark densities.
* `det_lightFlavorMatrix_of_chargedCurrentMinusWeight_eq_zero`, `det_lightFlavorMatrix`,
  `det_lightFlavorMatrix_neutralCurrentCouplings`,
  `linearIndependent_row_lightFlavorMatrix_iff`, `rank_lightFlavorMatrix_eq_four_iff`: the
  determinant and rank of the light-quark matrix.
* `det_lightFlavorMatrix_smTreeLevelCouplings`,
  `rank_lightFlavorMatrix_smTreeLevelCouplings_eq_four_iff`: the same at tree level.

## References

* R. N. Cahn and F. J. Gilman, *Polarized-electron–nucleon scattering in gauge theories of weak
  and electromagnetic interactions*, Phys. Rev. D **17** (1978) 1313, for the parton-model
  asymmetry of the proton and the deuteron.
* H1 and ZEUS Collaborations, *Combination of measurements of inclusive deep inelastic
  e±p scattering cross sections and QCD analysis of HERA data*, Eur. Phys. J. C **75** (2015)
  580, section 2, for the leading-order charged-current cross sections and the flavour
  separation they provide.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES

open Matrix Inclusive CrossSection Electroweak Kinematics Lorentz
open Particles.Parton (Species)
open Particles.Parton.Species (quark antiquark gluon)
open Particles.Parton.PDF (Pdf quarkAddAntiquark quarkSubAntiquark quarkAddAntiquark_apply
  quarkSubAntiquark_apply speciesSwapFlavor_apply isoscalarAverage isoscalarAverage_eq_div
  pi_isoscalarAverage_apply isoscalarAverage_apply)

variable {Flavor : Type}

/-!
## The neutral-current asymmetry
-/

section neutralCurrent

variable (P Ym : ℝ) (ℓ : VectorAxialCouplings) (e : Flavor → ℝ)
  (c : Flavor → VectorAxialCouplings)

/-- The **flavour weight of the parity-violating asymmetry**: the coefficients with which the
quark and the antiquark of flavour `i` enter the numerator of the single-spin asymmetry,
`eᵢ (P C₁ᵢ + Y₋ C₂ᵢ)` and `eᵢ (P C₁ᵢ - Y₋ C₂ᵢ)`, for the parity-even and parity-odd inelasticity
factors `P` and `Ym`, beam couplings `ℓ`, quark charges `e` and quark couplings `c`, with
`C₁ᵢ = 2 g_A^ℓ g_V^i` and `C₂ᵢ = 2 g_V^ℓ g_A^i`. The gluon does not enter. -/
def asymmetryPVWeight : Species Flavor → ℝ
  | .quark i => e i * (P * ℓ.c1 (c i) + Ym * ℓ.c2 (c i))
  | .antiquark i => e i * (P * ℓ.c1 (c i) - Ym * ℓ.c2 (c i))
  | .gluon => 0

@[simp]
theorem asymmetryPVWeight_quark (i : Flavor) :
    asymmetryPVWeight P Ym ℓ e c (quark i) = e i * (P * ℓ.c1 (c i) + Ym * ℓ.c2 (c i)) :=
  (rfl)

@[simp]
theorem asymmetryPVWeight_antiquark (i : Flavor) :
    asymmetryPVWeight P Ym ℓ e c (antiquark i) = e i * (P * ℓ.c1 (c i) - Ym * ℓ.c2 (c i)) :=
  (rfl)

@[simp]
theorem asymmetryPVWeight_gluon : asymmetryPVWeight P Ym ℓ e c gluon = 0 :=
  (rfl)

variable [Fintype Flavor]

/-- The functional of the asymmetry weight:
`w ⬝ᵥ ρ = P Σᵢ eᵢ C₁ᵢ (qᵢ + qbarᵢ) + Y₋ Σᵢ eᵢ C₂ᵢ (qᵢ - qbarᵢ)`. -/
theorem asymmetryPVWeight_dotProduct (ρ : Species Flavor → ℝ) :
    asymmetryPVWeight P Ym ℓ e c ⬝ᵥ ρ =
      P * ∑ i, e i * ℓ.c1 (c i) * (ρ (quark i) + ρ (antiquark i)) +
        Ym * ∑ i, e i * ℓ.c2 (c i) * (ρ (quark i) - ρ (antiquark i)) := by
  simp only [dotProduct, Species.sum_univ, asymmetryPVWeight_quark, asymmetryPVWeight_antiquark,
    asymmetryPVWeight_gluon, zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (M x Q2 y q : ℝ) (f : Pdf (Species Flavor))

/-- **The proton asymmetry through its weight.** At `x ≠ 0`, the parton-model slope of the
single-spin asymmetry is `-(w ⬝ᵥ ρ) / (q P Σᵢ eᵢ² (qᵢ + qbarᵢ))`, with `w` the asymmetry weight
at `P = Y₊ - 2 M² x² y² / Q²` and `Y₋`, and `ρ` the densities at the kinematic point. -/
theorem asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_neg_dotProduct_div (hx : x ≠ 0) :
    asymmetryPVSlope M x Q2 y q ℓ (neutralCurrentStructureFunctionsLO e c f x Q2) =
      -(asymmetryPVWeight (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) (Yminus y) ℓ e c ⬝ᵥ
          fun s => f s x Q2) /
        (q * (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) *
          ∑ i, e i ^ 2 * quarkAddAntiquark f i x Q2) := by
  rw [asymmetryPVSlope_neutralCurrentStructureFunctionsLO M x Q2 y q ℓ e c f hx,
    asymmetryPVWeight_dotProduct]
  simp only [quarkAddAntiquark_apply, quarkSubAntiquark_apply]

/-- **The deuteron asymmetry through its weight.** For the isoscalar average of a proton with
densities `p` and the neutron obtained by exchanging the flavours `u` and `d`, at `x ≠ 0`, the
numerator of the parton-model slope is the functional of the *proton* densities with the
isospin-averaged weight `avg(w, w ∘ swap)`, where `w` is the asymmetry weight. -/
theorem asymmetryPVSlope_neutralCurrentStructureFunctionsLO_isoscalarAverage_eq_neg_dotProduct_div
    [DecidableEq Flavor] (p : Pdf (Species Flavor)) (u d : Flavor) (hx : x ≠ 0) :
    asymmetryPVSlope M x Q2 y q ℓ
        (neutralCurrentStructureFunctionsLO e c
          (isoscalarAverage p (Particles.Parton.PDF.speciesSwapFlavor u d p)) x Q2) =
      -(isoscalarAverage
            (asymmetryPVWeight (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) (Yminus y) ℓ e c)
            (asymmetryPVWeight (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) (Yminus y) ℓ e c ∘
              Species.map (Equiv.swap u d)) ⬝ᵥ fun s => p s x Q2) /
        (q * (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) * ∑ i, e i ^ 2 *
          quarkAddAntiquark (isoscalarAverage p (Particles.Parton.PDF.speciesSwapFlavor u d p))
            i x Q2) := by
  set w := asymmetryPVWeight (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) (Yminus y) ℓ e c
  set σ : Species Flavor → Species Flavor := Species.map (Equiv.swap u d)
  set ρ : Species Flavor → ℝ := fun s => p s x Q2
  -- The averaged densities are `(ρ + ρ ∘ σ) / 2`, and the involution `σ` moves onto the weight.
  have hσ : Function.Involutive σ := Species.map_involutive (Equiv.swap_apply_self u d)
  have hρ : (fun s => isoscalarAverage p (Particles.Parton.PDF.speciesSwapFlavor u d p) s x Q2) =
      (1 / 2 : ℝ) • (ρ + ρ ∘ σ) := by
    ext s
    simp only [isoscalarAverage_apply, speciesSwapFlavor_apply, Pi.smul_apply, Pi.add_apply,
      Function.comp_apply, smul_eq_mul, ρ, σ]
    ring
  have hw : isoscalarAverage w (w ∘ σ) = (1 / 2 : ℝ) • (w + w ∘ σ) := by
    ext s
    simp only [pi_isoscalarAverage_apply, isoscalarAverage_eq_div, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    ring
  rw [asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_neg_dotProduct_div ℓ e c M x Q2 y q _
    hx, hρ, hw]
  simp only [dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct,
    ← hσ.comp_dotProduct, smul_eq_mul]
  ring

end neutralCurrent

/-!
## The charged current
-/

section chargedCurrent

variable [DecidableEq Flavor] {ι κ : Type} [Fintype ι] [Fintype κ]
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

variable (K : DisKinematics (Lorentz.Vector 3)) (GF mW M : ℝ) (ℓ : VectorAxialCouplings)
  (h : Bool) (f : Pdf (Species Flavor))

local notation "g" => ContinuousLinearMap.toBilinForm (Lorentz.Vector.minkowskiProduct (d := 3))

/-- **The `W⁻` cross section through its weight.** For massless leptons, target mass `M`,
`p·k ≠ 0` and `x ≠ 0`, the leading-order `W⁻` cross section is
`G_F²/π (M_W²/(M_W²+Q²))² ((g_V - λ g_A)/2)²` times the functional of the densities at the
kinematic point with the weight `chargedCurrentMinusWeight w w' V up down`, where
`(w, w') = (1 - μ, (1-y)² - μ)` for a left-handed beam and `((1-y)² - μ, 1 - μ)` for a
right-handed one, `μ = M² x² y² / Q²`. -/
theorem chargedCurrentMinusLO_eq_mul_dotProduct (hk : g K.k K.k = 0)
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
theorem chargedCurrentPlusLO_eq_mul_dotProduct (hk : g K.k K.k = 0)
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

end chargedCurrent

/-!
## The rank on the light quarks
-/

section rank

/-- The **light quarks and antiquarks** `u, d, ū, dbar` of the flavours `u` and `d`, the
coordinates of the four-dimensional space of light-quark densities. -/
def lightSpecies (u d : Flavor) : Fin 4 → Species Flavor :=
  ![quark u, quark d, antiquark u, antiquark d]

@[simp]
theorem lightSpecies_zero (u d : Flavor) : lightSpecies u d 0 = quark u := (rfl)

@[simp]
theorem lightSpecies_one (u d : Flavor) : lightSpecies u d 1 = quark d := (rfl)

@[simp]
theorem lightSpecies_two (u d : Flavor) : lightSpecies u d 2 = antiquark u := (rfl)

@[simp]
theorem lightSpecies_three (u d : Flavor) : lightSpecies u d 3 = antiquark d := (rfl)

variable [DecidableEq Flavor] {ι κ : Type} [Fintype ι] [Fintype κ]
  (P Ym w w' : ℝ) (ℓ : VectorAxialCouplings) (e : Flavor → ℝ)
  (c : Flavor → VectorAxialCouplings) (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
  (u d : Flavor)

/-- The **light-quark flavour matrix**: the rows are the weights of the proton asymmetry with beam
couplings `ℓ`, the deuteron asymmetry (the proton weight averaged with its `u ↔ d` image), the
`W⁻` cross section and the `W⁺` cross section of the charge-conjugate weight, and the columns are
the light species `u, d, ū, dbar`. Its rows are the restrictions of the four functionals to the
light-quark densities. -/
def lightFlavorMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.of ![asymmetryPVWeight P Ym ℓ e c,
      isoscalarAverage (asymmetryPVWeight P Ym ℓ e c)
        (asymmetryPVWeight P Ym ℓ e c ∘ Species.map (Equiv.swap u d)),
      chargedCurrentMinusWeight w w' V up down,
      chargedCurrentMinusWeight w w' V up down ∘ Species.conj]).submatrix id (lightSpecies u d)

/-- The entry of the light-quark flavour matrix in row `k` and column `l` is the `k`-th weight at
the `l`-th light species. -/
theorem lightFlavorMatrix_apply (k l : Fin 4) :
    lightFlavorMatrix P Ym w w' ℓ e c V up down u d k l =
      ![asymmetryPVWeight P Ym ℓ e c,
        isoscalarAverage (asymmetryPVWeight P Ym ℓ e c)
          (asymmetryPVWeight P Ym ℓ e c ∘ Species.map (Equiv.swap u d)),
        chargedCurrentMinusWeight w w' V up down,
        chargedCurrentMinusWeight w w' V up down ∘ Species.conj] k (lightSpecies u d l) :=
  (rfl)

variable {P Ym w w' ℓ e c V up down u d}

omit [DecidableEq Flavor] in
/-- The **light species are distinct** when the flavours `u` and `d` are. -/
theorem lightSpecies_injective (hud : u ≠ d) : Function.Injective (lightSpecies u d) := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [lightSpecies, hud.symm]

/-- **The light-quark matrix computes the four functionals.** For distinct `u` and `d` and
densities `ρ` that vanish off the light species, the light-quark flavour matrix applied to the
light-quark densities gives the four functionals `W ⬝ᵥ ρ` of the proton and deuteron asymmetry
weights and the two charged-current weights. -/
theorem lightFlavorMatrix_mulVec [Fintype Flavor] (hud : u ≠ d) {ρ : Species Flavor → ℝ}
    (hρ : ∀ s ∉ Set.range (lightSpecies u d), ρ s = 0) :
    lightFlavorMatrix P Ym w w' ℓ e c V up down u d *ᵥ (ρ ∘ lightSpecies u d) =
      fun k => ![asymmetryPVWeight P Ym ℓ e c,
        isoscalarAverage (asymmetryPVWeight P Ym ℓ e c)
          (asymmetryPVWeight P Ym ℓ e c ∘ Species.map (Equiv.swap u d)),
        chargedCurrentMinusWeight w w' V up down,
        chargedCurrentMinusWeight w w' V up down ∘ Species.conj] k ⬝ᵥ ρ := by
  funext k
  simp only [mulVec, dotProduct, lightFlavorMatrix_apply, Function.comp_apply]
  exact Fintype.sum_of_injective _ (lightSpecies_injective hud) _ _
    (fun s hs => by rw [hρ s hs, mul_zero]) fun _ => rfl

/-- **The determinant from the charged-current entries.** If the `W⁻` weight vanishes on the
quark `d` and on the antiquark `ū`, then, with `a` and `b` its values on the quark `u` and the
antiquark `dbar`, and `C₁ᵢ = ℓ.c1 (c i)`, `C₂ᵢ = ℓ.c2 (c i)`, the determinant of the light-quark
flavour matrix is
`P Y₋ ((a² + b²) e_u e_d (C_{2u} C_{1d} - C_{1u} C_{2d})
  - 2 a b (e_u² C_{1u} C_{2u} - e_d² C_{1d} C_{2d}))`. -/
theorem det_lightFlavorMatrix_of_chargedCurrentMinusWeight_eq_zero
    (hd : chargedCurrentMinusWeight w w' V up down (quark d) = 0)
    (hu : chargedCurrentMinusWeight w w' V up down (antiquark u) = 0) :
    (lightFlavorMatrix P Ym w w' ℓ e c V up down u d).det =
      P * Ym * ((chargedCurrentMinusWeight w w' V up down (quark u) ^ 2 +
            chargedCurrentMinusWeight w w' V up down (antiquark d) ^ 2) *
          e u * e d * (ℓ.c2 (c u) * ℓ.c1 (c d) - ℓ.c1 (c u) * ℓ.c2 (c d)) -
        2 * chargedCurrentMinusWeight w w' V up down (quark u) *
          chargedCurrentMinusWeight w w' V up down (antiquark d) *
          (e u ^ 2 * ℓ.c1 (c u) * ℓ.c2 (c u) - e d ^ 2 * ℓ.c1 (c d) * ℓ.c2 (c d))) := by
  set a := chargedCurrentMinusWeight w w' V up down (quark u)
  set b := chargedCurrentMinusWeight w w' V up down (antiquark d)
  -- The sixteen entries of the matrix.
  have hM : lightFlavorMatrix P Ym w w' ℓ e c V up down u d =
      !![asymmetryPVWeight P Ym ℓ e c (quark u), asymmetryPVWeight P Ym ℓ e c (quark d),
        asymmetryPVWeight P Ym ℓ e c (antiquark u), asymmetryPVWeight P Ym ℓ e c (antiquark d);
      (asymmetryPVWeight P Ym ℓ e c (quark u) + asymmetryPVWeight P Ym ℓ e c (quark d)) / 2,
      (asymmetryPVWeight P Ym ℓ e c (quark d) + asymmetryPVWeight P Ym ℓ e c (quark u)) / 2,
      (asymmetryPVWeight P Ym ℓ e c (antiquark u) +
        asymmetryPVWeight P Ym ℓ e c (antiquark d)) / 2,
      (asymmetryPVWeight P Ym ℓ e c (antiquark d) +
        asymmetryPVWeight P Ym ℓ e c (antiquark u)) / 2;
      a, 0, 0, b;
      0, b, a, 0] := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [lightFlavorMatrix_apply, lightSpecies, isoscalarAverage_eq_div, a, b, hd, hu]
  -- Expand along the first row, then each `3 × 3` minor by `det_fin_three`.
  rw [hM, det_succ_row_zero, Fin.sum_univ_four]
  simp [det_fin_three, Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_le_castSucc, Fin.lt_def,
    Fin.le_def]
  ring

/-- **The determinant of the light-quark flavour matrix.** Let the up-type and down-type flavours
be injective with disjoint images, and let `u = up i₀` and `d = down j₀`. Then, with
`C₁ᵢ = ℓ.c1 (c i)` and `C₂ᵢ = ℓ.c2 (c i)`, the determinant is
`P Y₋ ((w² R² + w'² R'²) e_u e_d (C_{2u} C_{1d} - C_{1u} C_{2d})
  - 2 w w' R R' (e_u² C_{1u} C_{2u} - e_d² C_{1d} C_{2d}))`
with the row and column sums `R = Σⱼ ‖V i₀ j‖²` and `R' = Σᵢ ‖V i j₀‖²` of the mixing matrix. -/
theorem det_lightFlavorMatrix (hup : Function.Injective up) (hdown : Function.Injective down)
    (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ} (hu : up i₀ = u) (hd : down j₀ = d) :
    (lightFlavorMatrix P Ym w w' ℓ e c V up down u d).det =
      P * Ym * ((w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2) *
          e u * e d * (ℓ.c2 (c u) * ℓ.c1 (c d) - ℓ.c1 (c u) * ℓ.c2 (c d)) -
        2 * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) *
          (e u ^ 2 * ℓ.c1 (c u) * ℓ.c2 (c u) - e d ^ 2 * ℓ.c1 (c d) * ℓ.c2 (c d))) := by
  subst hu hd
  rw [det_lightFlavorMatrix_of_chargedCurrentMinusWeight_eq_zero
      (chargedCurrentMinusWeight_quark_eq_zero w w' V up down fun i => hdisj i j₀)
      (chargedCurrentMinusWeight_antiquark_eq_zero w w' V up down fun j => (hdisj i₀ j).symm),
    chargedCurrentMinusWeight_quark_up w w' V up down hup i₀,
    chargedCurrentMinusWeight_antiquark_down w w' V up down hdown j₀]
  ring

/-- **The determinant for a coupling bundle.** Under the hypotheses of `det_lightFlavorMatrix`,
with the electron of the bundle `C` as the beam and `u` and `d` carrying its up- and down-type
couplings, the determinant is
`P Y₋ ((w² R² + w'² R'²) e_u e_d (C_{2u} C_{1d} - C_{1u} C_{2d})
  - 2 w w' R R' (e_u² C_{1u} C_{2u} - e_d² C_{1d} C_{2d}))` in the low-energy couplings of `C`. -/
theorem det_lightFlavorMatrix_neutralCurrentCouplings (C : NeutralCurrentCouplings)
    (hup : Function.Injective up) (hdown : Function.Injective down)
    (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ} (hu : up i₀ = u) (hd : down j₀ = d)
    (hcu : c u = C.upType) (hcd : c d = C.downType) :
    (lightFlavorMatrix P Ym w w' C.electron e c V up down u d).det =
      P * Ym * ((w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2) *
          e u * e d * (C.c2Up * C.c1Down - C.c1Up * C.c2Down) -
        2 * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) *
          (e u ^ 2 * C.c1Up * C.c2Up - e d ^ 2 * C.c1Down * C.c2Down)) := by
  rw [det_lightFlavorMatrix hup hdown hdisj hu hd, hcu, hcd, NeutralCurrentCouplings.c1Up_def,
    NeutralCurrentCouplings.c1Down_def, NeutralCurrentCouplings.c2Up_def,
    NeutralCurrentCouplings.c2Down_def]

/-- **Linear independence on the light quarks.** Under the hypotheses of
`det_lightFlavorMatrix`, the restrictions of the proton and deuteron asymmetry functionals and of
the two charged-current functionals to the light-quark densities are linearly independent exactly
when the determinant is nonzero. -/
theorem linearIndependent_row_lightFlavorMatrix_iff (hup : Function.Injective up)
    (hdown : Function.Injective down) (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ}
    (hu : up i₀ = u) (hd : down j₀ = d) :
    LinearIndependent ℝ (lightFlavorMatrix P Ym w w' ℓ e c V up down u d).row ↔
      P * Ym * ((w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2) *
          e u * e d * (ℓ.c2 (c u) * ℓ.c1 (c d) - ℓ.c1 (c u) * ℓ.c2 (c d)) -
        2 * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) *
          (e u ^ 2 * ℓ.c1 (c u) * ℓ.c2 (c u) - e d ^ 2 * ℓ.c1 (c d) * ℓ.c2 (c d))) ≠ 0 := by
  rw [linearIndependent_row_iff, nonsingular_iff_det_ne_zero,
    det_lightFlavorMatrix hup hdown hdisj hu hd]

/-- **The rank on the light quarks.** Under the hypotheses of `det_lightFlavorMatrix`, the
light-quark flavour matrix has rank four exactly when the closed form of its determinant is
nonzero. -/
theorem rank_lightFlavorMatrix_eq_four_iff (hup : Function.Injective up)
    (hdown : Function.Injective down) (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ}
    (hu : up i₀ = u) (hd : down j₀ = d) :
    (lightFlavorMatrix P Ym w w' ℓ e c V up down u d).rank = 4 ↔
      P * Ym * ((w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2) *
          e u * e d * (ℓ.c2 (c u) * ℓ.c1 (c d) - ℓ.c1 (c u) * ℓ.c2 (c d)) -
        2 * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) *
          (e u ^ 2 * ℓ.c1 (c u) * ℓ.c2 (c u) - e d ^ 2 * ℓ.c1 (c d) * ℓ.c2 (c d))) ≠ 0 := by
  have hrank := rank_eq_card_iff_det_ne_zero (A := lightFlavorMatrix P Ym w w' ℓ e c V up down u d)
  rw [Fintype.card_fin] at hrank
  rw [hrank, det_lightFlavorMatrix hup hdown hdisj hu hd]

/-- **The determinant at tree level.** With the Standard Model couplings at `sin² θ_W = s`, the
electron of that bundle as the beam, and the quark charges `e_u = 2/3`, `e_d = -1/3`, under the
hypotheses of `det_lightFlavorMatrix_neutralCurrentCouplings` the determinant of the light-quark
flavour matrix is `P Y₋ (4s - 1) / 54 · ((9 - 28 s) w w' R R' - 4 s (w² R² + w'² R'²))`, with `R`
and `R'` the row and column sums of the mixing matrix. -/
theorem det_lightFlavorMatrix_smTreeLevelCouplings (s : ℝ) (hup : Function.Injective up)
    (hdown : Function.Injective down) (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ}
    (hu : up i₀ = u) (hd : down j₀ = d) (heu : e u = 2 / 3) (hed : e d = -1 / 3)
    (hcu : c u = (smTreeLevelCouplings s).upType)
    (hcd : c d = (smTreeLevelCouplings s).downType) :
    (lightFlavorMatrix P Ym w w' (smTreeLevelCouplings s).electron e c V up down u d).det =
      P * Ym * (4 * s - 1) / 54 *
        ((9 - 28 * s) * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) -
          4 * s * (w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2)) := by
  rw [det_lightFlavorMatrix_neutralCurrentCouplings _ hup hdown hdisj hu hd hcu hcd, heu, hed,
    smTreeLevelCouplings_c1Up, smTreeLevelCouplings_c1Down, smTreeLevelCouplings_c2Up,
    smTreeLevelCouplings_c2Down]
  ring

/-- **The rank at tree level.** With the Standard Model couplings at `sin² θ_W = s`, the electron
of that bundle as the beam, and the quark charges `e_u = 2/3`, `e_d = -1/3`, under the hypotheses
of `det_lightFlavorMatrix_neutralCurrentCouplings` the light-quark flavour matrix has rank four
exactly when `P ≠ 0`, `Y₋ ≠ 0`, `s ≠ 1/4` (where the axial quark couplings `C_{2q}` vanish) and
`(9 - 28 s) w w' R R' ≠ 4 s (w² R² + w'² R'²)`. -/
theorem rank_lightFlavorMatrix_smTreeLevelCouplings_eq_four_iff (s : ℝ)
    (hup : Function.Injective up) (hdown : Function.Injective down)
    (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ} (hu : up i₀ = u) (hd : down j₀ = d)
    (heu : e u = 2 / 3) (hed : e d = -1 / 3) (hcu : c u = (smTreeLevelCouplings s).upType)
    (hcd : c d = (smTreeLevelCouplings s).downType) :
    (lightFlavorMatrix P Ym w w' (smTreeLevelCouplings s).electron e c V up down u d).rank = 4 ↔
      P ≠ 0 ∧ Ym ≠ 0 ∧ s ≠ 1 / 4 ∧
        (9 - 28 * s) * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) ≠
          4 * s * (w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2) := by
  have hrank := rank_eq_card_iff_det_ne_zero
    (A := lightFlavorMatrix P Ym w w' (smTreeLevelCouplings s).electron e c V up down u d)
  rw [Fintype.card_fin] at hrank
  rw [hrank, det_lightFlavorMatrix_smTreeLevelCouplings s hup hdown hdisj hu hd heu hed hcu hcd]
  -- Only the sign pattern of a product remains; the mixing-matrix sums are opaque reals here.
  generalize ∑ j, ‖V i₀ j‖ ^ 2 = R
  generalize ∑ i, ‖V i j₀‖ ^ 2 = R'
  have h4 : 4 * s = 1 ↔ s = 1 / 4 := by
    constructor <;> intro h <;> linarith
  simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, OfNat.ofNat_ne_zero, or_false,
    not_or, h4, and_assoc]

end rank

end EpsilonEridani.QFT.Scattering.DIS.PVES
