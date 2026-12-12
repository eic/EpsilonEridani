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
column of `V` has unit norm the mixing drops out, and for a proton, with up-type and down-type
valence integrals `∫₀¹ Σᵢ (u_i - ubar_i) = 2` and `∫₀¹ Σⱼ (d_j - dbar_j) = 1`, this is the
**Adler sum rule**

  `S_A = 2 (2 - 1) = 2`,

which is `4 I₃` for the target isospin `I₃ = 1/2`.

## Convergence

The `1/x` weight is the one that can fail to converge: a sea rising like `1/x` at small `x` has
no zeroth moment, so neither `∫₀¹ (dx / x) F₂^{νbar p}` nor `∫₀¹ (dx / x) F₂^{ν p}` need exist.
The sum rule needs only the summed up-type and down-type valence densities `Σᵢ (u_i - ubar_i)`
and `Σⱼ (d_j - dbar_j)` to be integrable on the unit interval, and for the proton not even that
has to be assumed: their integrals are prescribed and nonzero, which already makes them
integrable. `PDF.invSeaModelPdf`, a density no species of which is integrable, therefore obeys
the sum rule (`momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_invSeaModelPdf`).

The sum rule is stated here at the level of the parton model. That it receives no perturbative
correction, being a consequence of the isospin current algebra, is not proved here.

## Main statements

* `momentF_f2CCMinusLO_sub_f2CCPlusLO_inv`: the structure-function form of the Adler sum is its
  density form, `S_A = 2 ∫₀¹ (Σᵢ rᵢ (u_i - ubar_i) - Σⱼ cⱼ (d_j - dbar_j))`, for every mixing
  matrix and with no hypothesis.
* `momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_eq_sum_integral`: when the valence densities of the
  active flavours are integrable, `S_A = 2 (Σᵢ rᵢ ∫₀¹ (u_i - ubar_i) - Σⱼ cⱼ ∫₀¹ (d_j - dbar_j))`,
  and `momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_eq_sum_valenceNumber`: the same in terms of
  `PDF.valenceNumber` when the quark and antiquark densities are separately integrable.
* `momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_of_sum_norm_sq_eq_one`: with unit-norm rows and columns
  of the mixing matrix and integrable summed valence densities `Σᵢ (u_i - ubar_i)` and
  `Σⱼ (d_j - dbar_j)`, `S_A = 2 (∫₀¹ Σᵢ (u_i - ubar_i) - ∫₀¹ Σⱼ (d_j - dbar_j))`.
* `momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_eq_two`: the Adler sum rule `S_A = 2` for a mixing
  matrix with unit-norm rows and columns and a target with `∫₀¹ Σᵢ (u_i - ubar_i) = 2` and
  `∫₀¹ Σⱼ (d_j - dbar_j) = 1`, with no convergence hypothesis on the sea.
* `momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_invSeaModelPdf`: the sum rule holds for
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
open Particles.Parton (Species)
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
theorem momentF_f2CCMinusLO_sub_f2CCPlusLO_inv (V : Matrix ι κ ℂ) (up : ι → Flavor)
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
`momentF_f2CCMinusLO_sub_f2CCPlusLO_inv`. Only the valence densities are assumed integrable, not
the quark and antiquark densities separately. -/
theorem momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_eq_sum_integral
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
  rw [momentF_f2CCMinusLO_sub_f2CCPlusLO_inv,
    intervalIntegral.integral_sub
      (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => hup' i)
      (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ => hdown' j),
    intervalIntegral.integral_finsetSum fun i _ => hup' i,
    intervalIntegral.integral_finsetSum fun j _ => hdown' j]
  simp only [intervalIntegral.integral_const_mul]

/-- **The Adler sum with unit-norm rows and columns.** When every row and every column of the
mixing matrix has unit norm, as for a unitary matrix, the mixing drops out, and when the summed
up-type and down-type valence densities are integrable,
`∫₀¹ (dx / x) (F₂^{W⁻} - F₂^{W⁺}) = 2 (∫₀¹ Σᵢ (u_i - ubar_i) - ∫₀¹ Σⱼ (d_j - dbar_j))`. Only the
two sums are assumed integrable, not the valence density of each flavour. -/
theorem momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_of_sum_norm_sq_eq_one
    (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1) (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1)
    (hup : IntervalIntegrable
      (fun x => ∑ i, (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2)) volume 0 1)
    (hdown : IntervalIntegrable
      (fun x => ∑ j, (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2)) volume 0 1) :
    momentF (fun x Q2 => f2CCMinusLO V up down f x Q2 - f2CCPlusLO V up down f x Q2)
        (fun x => x⁻¹) Q2
      = 2 * ((∫ x in (0 : ℝ)..1, ∑ i, (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2)) -
          ∫ x in (0 : ℝ)..1, ∑ j, (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2)) := by
  simp only [momentF_f2CCMinusLO_sub_f2CCPlusLO_inv, hrow, hcol, one_mul,
    intervalIntegral.integral_sub hup hdown]

/-- **The Adler sum in terms of valence numbers.** When the quark and the antiquark densities of
every active flavour are separately integrable on the unit interval, the `dx / x` moment of
`F₂^{W⁻} - F₂^{W⁺}` is `2 (Σᵢ rᵢ N_{u_i} - Σⱼ cⱼ N_{d_j})`, with `N` the valence numbers
`PDF.valenceNumber` and the row and column weights of `momentF_f2CCMinusLO_sub_f2CCPlusLO_inv`. -/
theorem momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_eq_sum_valenceNumber
    (hqu : ∀ i, IntervalIntegrable (fun x => f (.quark (up i)) x Q2) volume 0 1)
    (hqbaru : ∀ i, IntervalIntegrable (fun x => f (.antiquark (up i)) x Q2) volume 0 1)
    (hqd : ∀ j, IntervalIntegrable (fun x => f (.quark (down j)) x Q2) volume 0 1)
    (hqbard : ∀ j, IntervalIntegrable (fun x => f (.antiquark (down j)) x Q2) volume 0 1) :
    momentF (fun x Q2 => f2CCMinusLO V up down f x Q2 - f2CCPlusLO V up down f x Q2)
        (fun x => x⁻¹) Q2
      = 2 * (∑ i, (∑ j, ‖V i j‖ ^ 2) * valenceNumber f (up i) Q2 -
          ∑ j, (∑ i, ‖V i j‖ ^ 2) * valenceNumber f (down j) Q2) := by
  simp only [momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_eq_sum_integral
    (fun i => (hqu i).sub (hqbaru i)) (fun j => (hqd j).sub (hqbard j)),
    valenceNumber_eq_intervalIntegral (hqu _) (hqbaru _),
    valenceNumber_eq_intervalIntegral (hqd _) (hqbard _)]

/-- **The Adler sum rule.** For a charged current whose mixing matrix has unit-norm rows and
columns, as for a unitary matrix, and a target with up-type and down-type valence integrals
`∫₀¹ Σᵢ (u_i - ubar_i) = 2` and `∫₀¹ Σⱼ (d_j - dbar_j) = 1`, such as the proton,
`∫₀¹ (dx / x) (F₂^{νbar p} - F₂^{ν p}) = 2`, which is `4 I₃` for the proton isospin `I₃ = 1/2`.
The sea is arbitrary and needs no convergence hypothesis: the two valence integrals are nonzero,
so the summed valence densities are integrable, and the sea enters only through them. -/
theorem momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_eq_two
    (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1) (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1)
    (hu : ∫ x in (0 : ℝ)..1, ∑ i, (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) = 2)
    (hd : ∫ x in (0 : ℝ)..1, ∑ j, (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2)
      = 1) :
    momentF (fun x Q2 => f2CCMinusLO V up down f x Q2 - f2CCPlusLO V up down f x Q2)
        (fun x => x⁻¹) Q2
      = 2 := by
  rw [momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_of_sum_norm_sq_eq_one hrow hcol
    (intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hu]; norm_num))
    (intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hd]; norm_num)), hu, hd]
  norm_num

end General

/-!
## The light flavours: the `1/x`-sea model
-/

section LightFlavor

open Particles.Parton.LightFlavor

/-- **The Adler sum rule for the `1/x`-sea model.** `PDF.invSeaModelPdf a` obeys the Adler sum
rule `momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_eq_two` for the charged current joining the up and
the down flavour without mixing, and every sea asymmetry `a`, although none of its quark or
antiquark densities is integrable on the unit interval
(`PDF.not_intervalIntegrable_invSeaModelPdf`): the sum rule sees only the valence densities,
which are integrable. -/
theorem momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_invSeaModelPdf (a Q2 : ℝ) :
    momentF (fun x Q2 =>
        f2CCMinusLO (1 : Matrix Unit Unit ℂ) (fun _ => u) (fun _ => d) (invSeaModelPdf a) x Q2 -
          f2CCPlusLO (1 : Matrix Unit Unit ℂ) (fun _ => u) (fun _ => d) (invSeaModelPdf a) x Q2)
        (fun x => x⁻¹) Q2
      = 2 :=
  momentF_f2CCMinusLO_sub_f2CCPlusLO_inv_eq_two Matrix.sum_norm_sq_one_row_eq_one
    Matrix.sum_norm_sq_one_col_eq_one (by simp) (by simp)

end LightFlavor

end Inclusive
end DIS
end Scattering
end QFT
end EpsilonEridani
