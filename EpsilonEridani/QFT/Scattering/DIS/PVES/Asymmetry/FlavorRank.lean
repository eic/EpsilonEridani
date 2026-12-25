/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Asymmetry.PartonModel
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.ChargedCurrent
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The flavour combinations selected by the electroweak observables, and their rank

At leading order in the parton model every electroweak deep-inelastic observable used to separate
flavours is, at a fixed kinematic point, a linear functional of the parton densities
`ρ s = f s x Q²` at that point: the numerator of the parity-violating asymmetry, and the
charged-current cross sections. Each such functional is `ρ ↦ w ⬝ᵥ ρ` for a *weight* `w` on the
parton species, the flavour combination the observable selects. This file computes the weights
and the rank of the four of them that probe the light quarks.

**The neutral-current asymmetry.** The slope of the single-spin asymmetry is
`-(w ⬝ᵥ ρ) / (q P Σᵢ eᵢ² (qᵢ + qbarᵢ))`
(`asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_dotProduct`), with the weight
`asymmetryPVWeight P Y₋ ℓ e c` that gives the quark and antiquark of flavour `i` the coefficients
`eᵢ (P C₁ᵢ ± Y₋ C₂ᵢ)`. For a deuteron treated as the isoscalar average of a free
proton and its isospin partner, the numerator is the same functional of the averaged densities,
equivalently the functional of the *proton* densities with the isospin-averaged weight
`isoscalarAverage w (w ∘ Species.map (Equiv.swap u d))`
(`asymmetryPVSlope_neutralCurrentStructureFunctionsLO_isoscalarAverage_eq_dotProduct`).

**The charged current.** The `W⁻` cross section is a prefactor times `w ⬝ᵥ ρ` with the weight
`chargedCurrentWeight w w' V up down`, which gives the up-type quark `up i` the coefficient
`w Σⱼ ‖V i j‖²` and the down-type antiquark `down j` the coefficient `w' Σᵢ ‖V i j‖²`
(`chargedCurrentMinusLO_eq_mul_dotProduct`). The `W⁺` weight is a `W⁻` weight composed with
charge conjugation of the species (`chargedCurrentPlusLO_eq_mul_dotProduct`); a left-handed
electron and a right-handed positron at the same kinematic point have the weights `w` and
`w ∘ conj` with the *same* `w`. Since the opposite beam helicities have no charged-current cross
section (`CrossSection.chargedCurrentMinusLO_lepton_true`,
`CrossSection.chargedCurrentPlusLO_antilepton_false`), these are also, up to sign, the numerators
of the charged-current beam-helicity asymmetries.

**The rank.** Restricted to the up and down quarks and antiquarks `u, d, ū, dbar`
(`lightSpecies`), the proton and deuteron asymmetry weights and the electron and positron
charged-current weights form a `4 × 4` matrix. Its determinant is
`P Y₋ ((w² R² + w'² R'²) e_u e_d (C_{2u} C_{1d} - C_{1u} C_{2d})
  - 2 w w' R R' (e_u² C_{1u} C_{2u} - e_d² C_{1d} C_{2d}))`,
with the row and column sums `R = Σⱼ ‖V_{u j}‖²` and `R' = Σᵢ ‖V_{i d}‖²` of the mixing matrix,
both `1` for a unitary one (`det_lightFlavorMatrix`), so the four
functionals are linearly independent on the light-quark densities, and the matrix has rank four,
exactly when this is nonzero (`linearIndependent_row_lightFlavorMatrix_iff`,
`rank_lightFlavorMatrix_eq_four_iff`). With the tree-level Standard Model couplings at
`sin² θ_W = s` the determinant is
`P Y₋ (4s - 1) / 54 · ((9 - 28 s) w w' R R' - 4 s (w² R² + w'² R'²))`
(`det_lightFlavorMatrix_smTreeLevelCouplings`). The rank therefore drops at `y = 0`, where
`Y₋ = 0`; at `s = 1/4`, where `C_{2q} = 0` and the neutral current sees only `q + qbar`; and on the
curve in the charged-current weights where the last factor vanishes. Away from these, the four
observables determine the up and down quark and antiquark densities at the kinematic point once
the contributions of the other flavours are known.

## Main definitions

* `asymmetryPVWeight P Ym ℓ e c`: the flavour weight of the numerator of the parity-violating
  asymmetry.
* `chargedCurrentWeight w w' V up down`: the flavour weight of the `W⁻` cross section.
* `lightSpecies u d`: the light quarks and antiquarks `u, d, ū, dbar`.

## Main statements

* `asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_dotProduct`,
  `asymmetryPVSlope_neutralCurrentStructureFunctionsLO_isoscalarAverage_eq_dotProduct`:
  the proton and deuteron asymmetries through their weights.
* `chargedCurrentMinusLO_eq_mul_dotProduct`, `chargedCurrentPlusLO_eq_mul_dotProduct`: the
  charged-current cross sections through their weights.
* `det_lightFlavorMatrix`, `linearIndependent_row_lightFlavorMatrix_iff`,
  `rank_lightFlavorMatrix_eq_four_iff`: the determinant and rank of the light-quark matrix.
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
  rw [dotProduct, Species.sum_univ, asymmetryPVWeight_gluon, zero_mul, add_zero,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [asymmetryPVWeight_quark, asymmetryPVWeight_antiquark]
  ring

variable (M x Q2 y q : ℝ) (f : Pdf (Species Flavor))

/-- **The proton asymmetry through its weight.** At `x ≠ 0`, the parton-model slope of the
single-spin asymmetry is `-(w ⬝ᵥ ρ) / (q P Σᵢ eᵢ² (qᵢ + qbarᵢ))`, with `w` the asymmetry weight
at `P = Y₊ - 2 M² x² y² / Q²` and `Y₋`, and `ρ` the densities at the kinematic point. -/
theorem asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_dotProduct (hx : x ≠ 0) :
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
theorem asymmetryPVSlope_neutralCurrentStructureFunctionsLO_isoscalarAverage_eq_dotProduct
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
  have hswap : w ⬝ᵥ ρ ∘ σ = w ∘ σ ⬝ᵥ ρ := by
    simpa [hσ.toPerm_symm] using dotProduct_comp_equiv_symm w ρ (hσ.toPerm σ)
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
  rw [asymmetryPVSlope_neutralCurrentStructureFunctionsLO_eq_dotProduct ℓ e c M x Q2 y q _ hx, hρ,
    hw, dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct, hswap, add_comm (w ⬝ᵥ ρ)]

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
def chargedCurrentWeight : Species Flavor → ℝ
  | .quark a => w * ∑ i, if up i = a then ∑ j, ‖V i j‖ ^ 2 else 0
  | .antiquark a => w' * ∑ j, if down j = a then ∑ i, ‖V i j‖ ^ 2 else 0
  | .gluon => 0

theorem chargedCurrentWeight_quark (a : Flavor) :
    chargedCurrentWeight w w' V up down (quark a) =
      w * ∑ i, if up i = a then ∑ j, ‖V i j‖ ^ 2 else 0 :=
  (rfl)

theorem chargedCurrentWeight_antiquark (a : Flavor) :
    chargedCurrentWeight w w' V up down (antiquark a) =
      w' * ∑ j, if down j = a then ∑ i, ‖V i j‖ ^ 2 else 0 :=
  (rfl)

@[simp]
theorem chargedCurrentWeight_gluon : chargedCurrentWeight w w' V up down gluon = 0 :=
  (rfl)

/-- For injective up-type flavours, the quark `up i` carries `w Σⱼ ‖V i j‖²`. -/
theorem chargedCurrentWeight_quark_up (hup : Function.Injective up) (i : ι) :
    chargedCurrentWeight w w' V up down (quark (up i)) = w * ∑ j, ‖V i j‖ ^ 2 := by
  rw [chargedCurrentWeight_quark, Finset.sum_eq_single i (fun b _ hb => by simp [hup.ne hb])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

/-- For injective down-type flavours, the antiquark `down j` carries `w' Σᵢ ‖V i j‖²`. -/
theorem chargedCurrentWeight_antiquark_down (hdown : Function.Injective down) (j : κ) :
    chargedCurrentWeight w w' V up down (antiquark (down j)) = w' * ∑ i, ‖V i j‖ ^ 2 := by
  rw [chargedCurrentWeight_antiquark, Finset.sum_eq_single j
    (fun b _ hb => by simp [hdown.ne hb]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

/-- A quark of a flavour that is not up-type has no `W⁻` weight. -/
theorem chargedCurrentWeight_quark_eq_zero {a : Flavor} (ha : ∀ i, up i ≠ a) :
    chargedCurrentWeight w w' V up down (quark a) = 0 := by
  simp [chargedCurrentWeight_quark, ha]

/-- An antiquark of a flavour that is not down-type has no `W⁻` weight. -/
theorem chargedCurrentWeight_antiquark_eq_zero {a : Flavor} (ha : ∀ j, down j ≠ a) :
    chargedCurrentWeight w w' V up down (antiquark a) = 0 := by
  simp [chargedCurrentWeight_antiquark, ha]

variable [Fintype Flavor]

/-- The functional of the `W⁻` weight:
`w ⬝ᵥ ρ = Σᵢⱼ ‖V i j‖² (w ρ(up i) + w' ρ(down j bar))`. -/
theorem chargedCurrentWeight_dotProduct (ρ : Species Flavor → ℝ) :
    chargedCurrentWeight w w' V up down ⬝ᵥ ρ =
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
  rw [dotProduct, Species.sum_univ, chargedCurrentWeight_gluon, zero_mul, add_zero]
  simp only [chargedCurrentWeight_quark, chargedCurrentWeight_antiquark, hfib]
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
kinematic point with the weight `chargedCurrentWeight w w' V up down`, where
`(w, w') = (1 - μ, (1-y)² - μ)` for a left-handed beam and `((1-y)² - μ, 1 - μ)` for a
right-handed one, `μ = M² x² y² / Q²`. -/
theorem chargedCurrentMinusLO_eq_mul_dotProduct (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentMinusLO K GF mW ℓ h V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 *
        (chargedCurrentWeight
            ((bif h then (1 - K.yInel g) ^ 2 else 1) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g)
            ((bif h then 1 else (1 - K.yInel g) ^ 2) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g)
            V up down ⬝ᵥ fun s => f s (K.xBj g) (K.Q2 g)) := by
  rw [chargedCurrentMinusLO_eq K GF mW ℓ h V up down f M hk hk' hp hpk hx,
    chargedCurrentWeight_dotProduct]

/-- **The `W⁺` cross section through its weight.** Under the hypotheses of
`chargedCurrentMinusLO_eq_mul_dotProduct`, the leading-order `W⁺` cross section is the same
prefactor times the functional with the charge conjugate `w ∘ conj` of the `W⁻` weight
`w = chargedCurrentWeight w₁ w₂ V up down`, where `(w₁, w₂)` are the `W⁻` weights of the opposite
helicity. In particular a right-handed positron has the weight `w ∘ conj` of the `W⁻` weight `w`
of a left-handed electron at the same kinematic point. -/
theorem chargedCurrentPlusLO_eq_mul_dotProduct (hk : g K.k K.k = 0)
    (hk' : g K.kPrime K.kPrime = 0) (hp : g K.p K.p = M ^ 2) (hpk : g K.p K.k ≠ 0)
    (hx : K.xBj g ≠ 0) :
    chargedCurrentPlusLO K GF mW ℓ h V up down f =
      GF ^ 2 / Real.pi * (mW ^ 2 / (mW ^ 2 + K.Q2 g)) ^ 2 * (ℓ.helicityCoupling h / 2) ^ 2 *
        (chargedCurrentWeight
            ((bif h then 1 else (1 - K.yInel g) ^ 2) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g)
            ((bif h then (1 - K.yInel g) ^ 2 else 1) - M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / K.Q2 g)
            V up down ∘ Species.conj ⬝ᵥ fun s => f s (K.xBj g) (K.Q2 g)) := by
  -- Charge conjugation of the species moves from the weight onto the densities.
  have hconj (w ρ : Species Flavor → ℝ) : w ∘ Species.conj ⬝ᵥ ρ = w ⬝ᵥ ρ ∘ Species.conj := by
    simpa [Species.conj_involutive.toPerm_symm] using
      (dotProduct_comp_equiv_symm w ρ (Species.conj_involutive.toPerm _)).symm
  rw [chargedCurrentPlusLO_eq K GF mW ℓ h V up down f M hk hk' hp hpk hx, hconj,
    chargedCurrentWeight_dotProduct]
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
  (P Ym w w' : ℝ) (C : NeutralCurrentCouplings) (e : Flavor → ℝ)
  (c : Flavor → VectorAxialCouplings) (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
  (u d : Flavor)

/-- The **light-quark flavour matrix**: the rows are the weights of the proton asymmetry, the
deuteron asymmetry (the proton weight averaged with its `u ↔ d` image), the `W⁻` cross section and
the `W⁺` cross section of the charge-conjugate weight, and the columns are the light species
`u, d, ū, dbar`. Its rows are the restrictions of the four functionals to the light-quark
densities. -/
def lightFlavorMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.of ![asymmetryPVWeight P Ym C.electron e c,
      isoscalarAverage (asymmetryPVWeight P Ym C.electron e c)
        (asymmetryPVWeight P Ym C.electron e c ∘ Species.map (Equiv.swap u d)),
      chargedCurrentWeight w w' V up down,
      chargedCurrentWeight w w' V up down ∘ Species.conj]).submatrix id (lightSpecies u d)

/-- The entry of the light-quark flavour matrix in row `k` and column `l` is the `k`-th weight at
the `l`-th light species. -/
theorem lightFlavorMatrix_apply (k l : Fin 4) :
    lightFlavorMatrix P Ym w w' C e c V up down u d k l =
      ![asymmetryPVWeight P Ym C.electron e c,
        isoscalarAverage (asymmetryPVWeight P Ym C.electron e c)
          (asymmetryPVWeight P Ym C.electron e c ∘ Species.map (Equiv.swap u d)),
        chargedCurrentWeight w w' V up down,
        chargedCurrentWeight w w' V up down ∘ Species.conj] k (lightSpecies u d l) :=
  (rfl)

variable {P Ym w w' C e c V up down u d}

/-- **The determinant of the light-quark flavour matrix.** Let the up-type and down-type flavours
be injective with disjoint images, `u = up i₀` and `d = down j₀`, and let `u` and `d` carry the
up- and down-type couplings of the bundle `C`, whose electron is the beam. Then the determinant is
`P Y₋ ((w² R² + w'² R'²) e_u e_d (C_{2u} C_{1d} - C_{1u} C_{2d})
  - 2 w w' R R' (e_u² C_{1u} C_{2u} - e_d² C_{1d} C_{2d}))`
with the row and column sums `R = Σⱼ ‖V i₀ j‖²` and `R' = Σᵢ ‖V i j₀‖²` of the mixing matrix. -/
theorem det_lightFlavorMatrix (hup : Function.Injective up) (hdown : Function.Injective down)
    (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ} (hu : up i₀ = u) (hd : down j₀ = d)
    (hcu : c u = C.upType) (hcd : c d = C.downType) :
    (lightFlavorMatrix P Ym w w' C e c V up down u d).det =
      P * Ym * ((w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2) *
          e u * e d * (C.c2Up * C.c1Down - C.c1Up * C.c2Down) -
        2 * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) *
          (e u ^ 2 * C.c1Up * C.c2Up - e d ^ 2 * C.c1Down * C.c2Down)) := by
  subst hu hd
  -- The sixteen entries of the matrix.
  have h0 := chargedCurrentWeight_quark_up w w' V up down hup i₀
  have h1 : chargedCurrentWeight w w' V up down (quark (down j₀)) = 0 :=
    chargedCurrentWeight_quark_eq_zero w w' V up down fun i => hdisj i j₀
  have h2 : chargedCurrentWeight w w' V up down (antiquark (up i₀)) = 0 :=
    chargedCurrentWeight_antiquark_eq_zero w w' V up down fun j => (hdisj i₀ j).symm
  have h3 := chargedCurrentWeight_antiquark_down w w' V up down hdown j₀
  have hM : lightFlavorMatrix P Ym w w' C e c V up down (up i₀) (down j₀) =
      !![asymmetryPVWeight P Ym C.electron e c (quark (up i₀)),
        asymmetryPVWeight P Ym C.electron e c (quark (down j₀)),
        asymmetryPVWeight P Ym C.electron e c (antiquark (up i₀)),
        asymmetryPVWeight P Ym C.electron e c (antiquark (down j₀));
      (asymmetryPVWeight P Ym C.electron e c (quark (up i₀)) +
        asymmetryPVWeight P Ym C.electron e c (quark (down j₀))) / 2,
      (asymmetryPVWeight P Ym C.electron e c (quark (down j₀)) +
        asymmetryPVWeight P Ym C.electron e c (quark (up i₀))) / 2,
      (asymmetryPVWeight P Ym C.electron e c (antiquark (up i₀)) +
        asymmetryPVWeight P Ym C.electron e c (antiquark (down j₀))) / 2,
      (asymmetryPVWeight P Ym C.electron e c (antiquark (down j₀)) +
        asymmetryPVWeight P Ym C.electron e c (antiquark (up i₀))) / 2;
      w * ∑ j, ‖V i₀ j‖ ^ 2, 0, 0, w' * ∑ i, ‖V i j₀‖ ^ 2;
      0, w' * ∑ i, ‖V i j₀‖ ^ 2, w * ∑ j, ‖V i₀ j‖ ^ 2, 0] := by
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [lightFlavorMatrix_apply, lightSpecies, isoscalarAverage_eq_div, h0, h1, h2, h3]
  rw [hM, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_succ_row_zero, Fin.succAbove, hcu, hcd,
    NeutralCurrentCouplings.c1Up_def, NeutralCurrentCouplings.c1Down_def,
    NeutralCurrentCouplings.c2Up_def, NeutralCurrentCouplings.c2Down_def]
  ring

/-- **Linear independence on the light quarks.** Under the hypotheses of
`det_lightFlavorMatrix`, the restrictions of the proton and deuteron asymmetry functionals and of
the two charged-current functionals to the light-quark densities are linearly independent exactly
when the determinant is nonzero. -/
theorem linearIndependent_row_lightFlavorMatrix_iff (hup : Function.Injective up)
    (hdown : Function.Injective down) (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ}
    (hu : up i₀ = u) (hd : down j₀ = d) (hcu : c u = C.upType) (hcd : c d = C.downType) :
    LinearIndependent ℝ (lightFlavorMatrix P Ym w w' C e c V up down u d).row ↔
      P * Ym * ((w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2) *
          e u * e d * (C.c2Up * C.c1Down - C.c1Up * C.c2Down) -
        2 * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) *
          (e u ^ 2 * C.c1Up * C.c2Up - e d ^ 2 * C.c1Down * C.c2Down)) ≠ 0 := by
  rw [← det_lightFlavorMatrix hup hdown hdisj hu hd hcu hcd, ← isUnit_iff_ne_zero,
    ← isUnit_iff_isUnit_det, linearIndependent_row_iff_isUnit]

/-- **The rank on the light quarks.** Under the hypotheses of `det_lightFlavorMatrix`, the
light-quark flavour matrix has rank four exactly when its determinant is nonzero. -/
theorem rank_lightFlavorMatrix_eq_four_iff (hup : Function.Injective up)
    (hdown : Function.Injective down) (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ}
    (hu : up i₀ = u) (hd : down j₀ = d) (hcu : c u = C.upType) (hcd : c d = C.downType) :
    (lightFlavorMatrix P Ym w w' C e c V up down u d).rank = 4 ↔
      P * Ym * ((w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2) *
          e u * e d * (C.c2Up * C.c1Down - C.c1Up * C.c2Down) -
        2 * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) *
          (e u ^ 2 * C.c1Up * C.c2Up - e d ^ 2 * C.c1Down * C.c2Down)) ≠ 0 := by
  rw [← det_lightFlavorMatrix hup hdown hdisj hu hd hcu hcd, ← isUnit_iff_ne_zero,
    ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit, mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin]

/-- **The determinant at tree level.** With the Standard Model couplings at `sin² θ_W = s` and
the quark charges `e_u = 2/3`, `e_d = -1/3`, under the hypotheses of `det_lightFlavorMatrix` the
determinant of the light-quark flavour matrix is
`P Y₋ (4s - 1) / 54 · ((9 - 28 s) w w' R R' - 4 s (w² R² + w'² R'²))`, with `R` and `R'` the row
and column sums of the mixing matrix. -/
theorem det_lightFlavorMatrix_smTreeLevelCouplings (s : ℝ) (hup : Function.Injective up)
    (hdown : Function.Injective down) (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ}
    (hu : up i₀ = u) (hd : down j₀ = d) (heu : e u = 2 / 3) (hed : e d = -1 / 3)
    (hcu : c u = (smTreeLevelCouplings s).upType)
    (hcd : c d = (smTreeLevelCouplings s).downType) :
    (lightFlavorMatrix P Ym w w' (smTreeLevelCouplings s) e c V up down u d).det =
      P * Ym * (4 * s - 1) / 54 *
        ((9 - 28 * s) * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) -
          4 * s * (w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2)) := by
  rw [det_lightFlavorMatrix hup hdown hdisj hu hd hcu hcd, heu, hed,
    smTreeLevelCouplings_c1Up, smTreeLevelCouplings_c1Down, smTreeLevelCouplings_c2Up,
    smTreeLevelCouplings_c2Down]
  ring

/-- **The rank at tree level.** With the Standard Model couplings at `sin² θ_W = s` and the quark
charges `e_u = 2/3`, `e_d = -1/3`, under the hypotheses of `det_lightFlavorMatrix` the light-quark
flavour matrix has rank four exactly when `P ≠ 0`, `Y₋ ≠ 0`, `s ≠ 1/4` (where the axial quark
couplings `C_{2q}` vanish) and `(9 - 28 s) w w' R R' ≠ 4 s (w² R² + w'² R'²)`. -/
theorem rank_lightFlavorMatrix_smTreeLevelCouplings_eq_four_iff (s : ℝ)
    (hup : Function.Injective up) (hdown : Function.Injective down)
    (hdisj : ∀ i j, up i ≠ down j) {i₀ : ι} {j₀ : κ} (hu : up i₀ = u) (hd : down j₀ = d)
    (heu : e u = 2 / 3) (hed : e d = -1 / 3) (hcu : c u = (smTreeLevelCouplings s).upType)
    (hcd : c d = (smTreeLevelCouplings s).downType) :
    (lightFlavorMatrix P Ym w w' (smTreeLevelCouplings s) e c V up down u d).rank = 4 ↔
      P ≠ 0 ∧ Ym ≠ 0 ∧ s ≠ 1 / 4 ∧
        (9 - 28 * s) * w * w' * (∑ j, ‖V i₀ j‖ ^ 2) * (∑ i, ‖V i j₀‖ ^ 2) ≠
          4 * s * (w ^ 2 * (∑ j, ‖V i₀ j‖ ^ 2) ^ 2 + w' ^ 2 * (∑ i, ‖V i j₀‖ ^ 2) ^ 2) := by
  rw [rank_lightFlavorMatrix_eq_four_iff hup hdown hdisj hu hd hcu hcd,
    ← det_lightFlavorMatrix hup hdown hdisj hu hd hcu hcd,
    det_lightFlavorMatrix_smTreeLevelCouplings s hup hdown hdisj hu hd heu hed hcu hcd]
  -- Only the sign pattern of a product remains; the mixing-matrix sums are opaque reals here.
  generalize ∑ j, ‖V i₀ j‖ ^ 2 = R
  generalize ∑ i, ‖V i j₀‖ ^ 2 = R'
  have h4 : 4 * s = 1 ↔ s = 1 / 4 := by
    constructor <;> intro h <;> linarith
  simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, OfNat.ofNat_ne_zero, or_false,
    not_or, h4, and_assoc]

end rank

end EpsilonEridani.QFT.Scattering.DIS.PVES
