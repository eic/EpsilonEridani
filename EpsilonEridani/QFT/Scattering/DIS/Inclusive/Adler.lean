/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.InvSeaModel
public import EpsilonEridani.QFT.Scattering.DIS.ChargedCurrent
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Moment

/-!
# The Adler sum rule

The Adler sum is the `dx / x` moment (`momentF` with the weight `1/x`) of the difference of the
antineutrino and the neutrino charged-current structure functions of a target,

  `S_A(Q²) = ∫₀¹ (dx / x) (F₂^{νbar p}(x, Q²) - F₂^{ν p}(x, Q²))`.

An antineutrino emits a `W⁻` and a neutrino a `W⁺`, so in the quark-parton model these are
`DIS.f2CCMinusLO` and `DIS.f2CCPlusLO`. Their difference is a combination of valence densities
`q - qbar` (`DIS.f2CCMinusLO_sub_f2CCPlusLO`): dividing it by `x`,

  `S_A = 2 ∫₀¹ (Σᵢ rᵢ (u_i - ubar_i) - Σⱼ cⱼ (d_j - dbar_j))`,

where `u_i`, `d_j` are the up-type and down-type flavours of the charged current and `rᵢ`, `cⱼ`
are the squared norms of the rows and columns of the mixing matrix `V`. When every row and every
column of `V` has unit norm the mixing drops out, and for a proton, with up and down valence
numbers `2` and `1`, this is the **Adler sum rule**

  `S_A = 2 (2 - 1) = 2`,

which is `4 I₃` for the target isospin `I₃ = 1/2`.

## Convergence

The `1/x` weight is the one that can fail to converge: a sea rising like `1/x` at small `x` has
no zeroth moment, so neither `∫₀¹ (dx / x) F₂^{νbar p}` nor `∫₀¹ (dx / x) F₂^{ν p}` need exist.
The sum rule needs only the valence densities `q - qbar` of the active flavours to be integrable
on the unit interval, and for the proton not even that has to be assumed: the up and down
valence integrals are prescribed and nonzero, which already makes the valence densities
integrable. `PDF.invSeaModelPdf`, a density no species of which is integrable, therefore obeys
the sum rule (`momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_invSeaModelPdf`).

The sum rule is stated here at the level of the parton model. That it receives no perturbative
correction, being a consequence of the isospin current algebra, is not proved here.

## Main statements

* `momentF_inv_f2CCMinusLO_sub_f2CCPlusLO`: the structure-function form of the Adler sum is its
  density form, `S_A = 2 ∫₀¹ (Σᵢ rᵢ (u_i - ubar_i) - Σⱼ cⱼ (d_j - dbar_j))`, for every mixing
  matrix and with no hypothesis.
* `momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_eq_sum_integral`: when the valence densities of the
  active flavours are integrable, `S_A = 2 (Σᵢ rᵢ ∫₀¹ (u_i - ubar_i) - Σⱼ cⱼ ∫₀¹ (d_j - dbar_j))`,
  and `momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_eq_sum_valenceNumber`: the same in terms of
  `PDF.valenceNumber` when the quark and antiquark densities are separately integrable.
* `momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_of_sum_norm_sq_eq_one`: with unit-norm rows and columns
  of the mixing matrix, `S_A = 2 (Σᵢ ∫₀¹ (u_i - ubar_i) - Σⱼ ∫₀¹ (d_j - dbar_j))`.
* `adler_sumRule`: the Adler sum rule `S_A = 2` for a proton with `∫₀¹ (u - ubar) = 2` and
  `∫₀¹ (d - dbar) = 1`, with no convergence hypothesis on the sea.
* `momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_invSeaModelPdf`: the sum rule holds for
  `PDF.invSeaModelPdf`, a density none of whose species is integrable.

## References

* S. L. Adler, *Sum rules giving tests of local current commutation relations in high-energy
  neutrino reactions*, Phys. Rev. **143** (1966) 1144.
* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press (2004),
  ch. 5.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Inclusive

open MeasureTheory
open Particles.Parton (Species LightFlavor)
open Particles.Parton.PDF (Pdf valenceNumber valenceNumber_eq_intervalIntegral
  invSeaModelPdf)

/-!
## The Adler sum and its parton-model form
-/

section General

variable {Flavor ι κ : Type} [Fintype ι] [Fintype κ]

/-- **The Adler sum in terms of the densities.** For the leading-order charged-current structure
functions with the mixing matrix `V`, the `dx / x` moment of `F₂^{W⁻} - F₂^{W⁺}` is
`2 ∫₀¹ (Σᵢ rᵢ (u_i - ubar_i) - Σⱼ cⱼ (d_j - dbar_j))`, each up-type valence density weighted by
the squared norm `rᵢ` of its row of `V` and each down-type one by the squared norm `cⱼ` of its
column. No hypothesis is needed: the two integrands agree on `(0, 1]`, so either both integrals
exist or both are `0`. -/
theorem momentF_inv_f2CCMinusLO_sub_f2CCPlusLO (V : Matrix ι κ ℂ) (up : ι → Flavor)
    (down : κ → Flavor) (f : Pdf (Species Flavor)) (Q2 : ℝ) :
    momentF (fun x Q2 => f2CCMinusLO V up down f x Q2 - f2CCPlusLO V up down f x Q2)
        (fun x => x⁻¹) Q2
      = 2 * ∫ x in (0 : ℝ)..1,
          (∑ i, (∑ j, ‖V i j‖ ^ 2) * (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) -
            ∑ j, (∑ i, ‖V i j‖ ^ 2) *
              (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2)) := by
  rw [momentF_congr (v := fun _ => 2) (G := fun x Q2 =>
      ∑ i, (∑ j, ‖V i j‖ ^ 2) * (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) -
        ∑ j, (∑ i, ‖V i j‖ ^ 2) * (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2))
      fun x hx => by
        rw [f2CCMinusLO_sub_f2CCPlusLO]
        field_simp [hx.1.ne'],
    momentF_def, intervalIntegral.integral_const_mul]

variable {V : Matrix ι κ ℂ} {up : ι → Flavor} {down : κ → Flavor} {f : Pdf (Species Flavor)}
  {Q2 : ℝ}

/-- **The Adler sum as a sum of valence integrals.** When the valence density `q - qbar` of every
active flavour is integrable on the unit interval, the `dx / x` moment of `F₂^{W⁻} - F₂^{W⁺}` is
`2 (Σᵢ rᵢ ∫₀¹ (u_i - ubar_i) - Σⱼ cⱼ ∫₀¹ (d_j - dbar_j))`, with the row and column weights of
`momentF_inv_f2CCMinusLO_sub_f2CCPlusLO`. Only the valence densities are assumed integrable, not
the quark and antiquark densities separately. -/
theorem momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_eq_sum_integral
    (hup : ∀ i, IntervalIntegrable
      (fun x => f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) volume 0 1)
    (hdown : ∀ j, IntervalIntegrable
      (fun x => f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2) volume 0 1) :
    momentF (fun x Q2 => f2CCMinusLO V up down f x Q2 - f2CCPlusLO V up down f x Q2)
        (fun x => x⁻¹) Q2
      = 2 * (∑ i, (∑ j, ‖V i j‖ ^ 2) *
            (∫ x in (0 : ℝ)..1, (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2)) -
          ∑ j, (∑ i, ‖V i j‖ ^ 2) *
            (∫ x in (0 : ℝ)..1, (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2))) := by
  have hup' (i : ι) := (hup i).const_mul (∑ j, ‖V i j‖ ^ 2)
  have hdown' (j : κ) := (hdown j).const_mul (∑ i, ‖V i j‖ ^ 2)
  rw [momentF_inv_f2CCMinusLO_sub_f2CCPlusLO,
    intervalIntegral.integral_sub
      (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => hup' i)
      (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ => hdown' j),
    intervalIntegral.integral_finsetSum fun i _ => hup' i,
    intervalIntegral.integral_finsetSum fun j _ => hdown' j]
  simp only [intervalIntegral.integral_const_mul]

/-- **The Adler sum with unit-norm rows and columns.** When every row and every column of the
mixing matrix has unit norm, as for a unitary matrix, and the valence densities of the active
flavours are integrable, the mixing drops out:
`∫₀¹ (dx / x) (F₂^{W⁻} - F₂^{W⁺}) = 2 (Σᵢ ∫₀¹ (u_i - ubar_i) - Σⱼ ∫₀¹ (d_j - dbar_j))`. -/
theorem momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_of_sum_norm_sq_eq_one
    (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1) (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1)
    (hup : ∀ i, IntervalIntegrable
      (fun x => f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) volume 0 1)
    (hdown : ∀ j, IntervalIntegrable
      (fun x => f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2) volume 0 1) :
    momentF (fun x Q2 => f2CCMinusLO V up down f x Q2 - f2CCPlusLO V up down f x Q2)
        (fun x => x⁻¹) Q2
      = 2 * (∑ i, (∫ x in (0 : ℝ)..1, (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2)) -
          ∑ j, (∫ x in (0 : ℝ)..1, (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2))) := by
  simp only [momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_eq_sum_integral hup hdown, hrow, hcol,
    one_mul]

/-- **The Adler sum in terms of valence numbers.** When the quark and the antiquark densities of
every active flavour are separately integrable on the unit interval, the `dx / x` moment of
`F₂^{W⁻} - F₂^{W⁺}` is `2 (Σᵢ rᵢ N_{u_i} - Σⱼ cⱼ N_{d_j})`, with `N` the valence numbers
`PDF.valenceNumber` and the row and column weights of `momentF_inv_f2CCMinusLO_sub_f2CCPlusLO`. -/
theorem momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_eq_sum_valenceNumber
    (hqu : ∀ i, IntervalIntegrable (fun x => f (.quark (up i)) x Q2) volume 0 1)
    (hqbaru : ∀ i, IntervalIntegrable (fun x => f (.antiquark (up i)) x Q2) volume 0 1)
    (hqd : ∀ j, IntervalIntegrable (fun x => f (.quark (down j)) x Q2) volume 0 1)
    (hqbard : ∀ j, IntervalIntegrable (fun x => f (.antiquark (down j)) x Q2) volume 0 1) :
    momentF (fun x Q2 => f2CCMinusLO V up down f x Q2 - f2CCPlusLO V up down f x Q2)
        (fun x => x⁻¹) Q2
      = 2 * (∑ i, (∑ j, ‖V i j‖ ^ 2) * valenceNumber f (up i) Q2 -
          ∑ j, (∑ i, ‖V i j‖ ^ 2) * valenceNumber f (down j) Q2) := by
  simp only [momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_eq_sum_integral
    (fun i => (hqu i).sub (hqbaru i)) (fun j => (hqd j).sub (hqbard j)),
    valenceNumber_eq_intervalIntegral (hqu _) (hqbaru _),
    valenceNumber_eq_intervalIntegral (hqd _) (hqbard _)]

end General

/-!
## The light flavours: the Adler sum rule
-/

section LightFlavor

open Particles.Parton.LightFlavor

variable {f : Pdf (Species LightFlavor)} {Q2 : ℝ}

/-- **The Adler sum rule.** For the charged current joining the up and the down quark without
mixing, and a proton with `∫₀¹ (u - ubar) = 2` and `∫₀¹ (d - dbar) = 1`,
`∫₀¹ (dx / x) (F₂^{νbar p} - F₂^{ν p}) = 2`, which is `4 I₃` for the proton isospin
`I₃ = 1/2`. The sea is arbitrary and needs no convergence hypothesis: the two valence integrals
are nonzero, so the valence densities are integrable, and the sea enters only through them. -/
theorem adler_sumRule (hu : ∫ x in (0 : ℝ)..1, (f (.quark u) x Q2 - f (.antiquark u) x Q2) = 2)
    (hd : ∫ x in (0 : ℝ)..1, (f (.quark d) x Q2 - f (.antiquark d) x Q2) = 1) :
    momentF (fun x Q2 => f2CCMinusLO (1 : Matrix Unit Unit ℂ) (fun _ => u) (fun _ => d) f x Q2 -
        f2CCPlusLO (1 : Matrix Unit Unit ℂ) (fun _ => u) (fun _ => d) f x Q2) (fun x => x⁻¹) Q2
      = 2 := by
  rw [momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_of_sum_norm_sq_eq_one
    Matrix.sum_norm_sq_one_row_eq_one Matrix.sum_norm_sq_one_col_eq_one
    (fun _ => intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hu]; norm_num))
    (fun _ => intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hd]; norm_num))]
  simp only [Finset.univ_unique, Finset.sum_singleton, hu, hd]
  norm_num

/-- **The Adler sum rule for the `1/x`-sea model.** `PDF.invSeaModelPdf a` obeys the Adler sum
rule for every sea asymmetry `a`, although none of its quark or antiquark densities is integrable
on the unit interval (`PDF.not_intervalIntegrable_invSeaModelPdf`): the sum rule sees only the
valence densities, which are integrable. The integrand is the no-mixing structure-function
difference `F₂^{W⁻} - F₂^{W⁺}` of `adler_sumRule`, in the expanded form that `f2CCMinusLO_one`
and `f2CCPlusLO_one` give for the up and the down flavour. -/
@[simp]
theorem momentF_inv_f2CCMinusLO_sub_f2CCPlusLO_invSeaModelPdf (a Q2 : ℝ) :
    momentF (fun x Q2 =>
        2 * x * (invSeaModelPdf a (.quark u) x Q2 + invSeaModelPdf a (.antiquark d) x Q2) -
          2 * x * (invSeaModelPdf a (.quark d) x Q2 + invSeaModelPdf a (.antiquark u) x Q2))
        (fun x => x⁻¹) Q2
      = 2 := by
  simpa only [f2CCMinusLO_one, f2CCPlusLO_one, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_const, Finset.card_singleton, smul_add, one_smul] using
    adler_sumRule (by simp) (by simp)

end LightFlavor

end Inclusive
end DIS
end Scattering
end QFT
end EpsilonEridani
