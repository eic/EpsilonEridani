/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.InvSeaModel
public import EpsilonEridani.QFT.Factorization.DIS.NonSinglet
public import EpsilonEridani.QFT.Scattering.DIS.ChargedCurrent
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Moment

/-!
# The Gross–Llewellyn Smith sum rule

The Gross–Llewellyn Smith sum is the unweighted integral over the Bjorken variable of the
parity-odd charged-current structure function `F₃`,

  `S_GLS(Q²) = ∫₀¹ dx F₃(x, Q²) = ∫₀¹ (dx / x) x F₃(x, Q²)`,

so it is `momentF` of `x F₃` with the weight `1/x`. Two averages of `F₃` are in use.

* The neutrino–antineutrino average `(F₃^{νbar} + F₃^{ν}) / 2` on one target. An antineutrino
  emits a `W⁻` and a neutrino a `W⁺`, so in the quark-parton model `x F₃^{W⁻} + x F₃^{W⁺}` is a
  sum of valence densities `q - qbar` (`DIS.xf3CCMinusLO_add_xf3CCPlusLO`), and

    `∫₀¹ dx (F₃^{W⁻} + F₃^{W⁺}) / 2 = ∫₀¹ (Σᵢ rᵢ (u_i - ubar_i) + Σⱼ cⱼ (d_j - dbar_j))`,

  where `u_i`, `d_j` are the up-type and down-type flavours of the charged current and `rᵢ`, `cⱼ`
  are the squared norms of the rows and columns of the mixing matrix `V`. When every row and
  every column of `V` has unit norm the mixing drops out and the right-hand side is the total
  number of valence quarks of the active flavours. For a target with three valence quarks, such
  as the proton (two up and one down), this is the **Gross–Llewellyn Smith sum rule**

    `S_GLS = 3`.

* The isoscalar neutrino average `F₃^{νN} = (F₃^{ν p} + F₃^{ν n}) / 2` over a nucleon and its
  isospin partner. For a current joining one up-type flavour `u` to one down-type flavour `d`
  without further mixing, isospin exchanges the roles of the two currents,
  `F₃^{ν n} = F₃^{νbar p}` (`DIS.xf3CCPlusLO_speciesSwapFlavor`), so the isoscalar average is the
  neutrino–antineutrino average on the proton and obeys the same sum rule. With several
  generations or with Cabibbo mixing this identification fails, and the isoscalar neutrino average
  picks up strange and charm contributions that the neutrino–antineutrino average does not.

## Convergence

The sum `∫₀¹ dx F₃` exists exactly when the weighted valence density on the right-hand side is
integrable on the unit interval; nothing is assumed about the quark and antiquark densities
separately, so a sea rising like `1/x` is allowed. For the value `3` nothing beyond the value of
the total valence integral is assumed: the identity with the valence integral holds with no
hypothesis at all. `PDF.invSeaModelPdf`, a density no species of which is integrable, therefore
obeys the sum rule (`momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_invSeaModelPdf`).

For the isoscalar neutrino average, the massless MS-bar result through one loop is
`S_GLS = 3 (1 - α_s(Q²) / π)`, at `μ_F = μ_R = Q`. It follows from the first Mellin moment
of the partonic coefficient `Factorization.DIS.msbarF3NonSingletOneLoop`. The Born normalization
to three implies integrability of the Born combination. The plus part requires absolute
convergence of its joint integrand. Higher perturbative orders are outside this truncation.

## Main statements

* `momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv`: the Gross–Llewellyn Smith sum of the
  neutrino–antineutrino average is the integral of the row- and column-weighted valence
  densities, for every mixing matrix and with no hypothesis.
* `momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_sum_integral`: when the valence density
  of every active flavour is integrable, the sum of the weighted valence integrals, and
  `momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_sum_valenceNumber`: the same in terms of
  `PDF.valenceNumber` when the quark and antiquark densities are separately integrable.
* `momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_of_sum_norm_sq_eq_one`: with unit-norm rows
  and columns of the mixing matrix, the integral of the total valence density of the active
  flavours, with no hypothesis.
* `momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_three`: the Gross–Llewellyn Smith sum
  rule `S_GLS = 3` for a target with three valence quarks, with no convergence hypothesis on the
  sea.
* `momentF_xf3CCPlusLO_add_xf3CCPlusLO_speciesSwapFlavor_div_two_inv`: for a current joining
  one up-type to one down-type flavour, the isoscalar neutrino average over a target and its
  isospin partner has the same Gross–Llewellyn Smith sum as the neutrino–antineutrino average,
  for every mixing matrix and with no hypothesis, and
  `momentF_xf3CCPlusLO_add_xf3CCPlusLO_speciesSwapFlavor_div_two_inv_eq_three`: the sum rule
  `S_GLS = 3` for the isoscalar average of a one-generation current.
* `momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_invSeaModelPdf`: the sum rule holds for
  `PDF.invSeaModelPdf`, a density none of whose species is integrable.
* `intervalIntegrable_f3CCIsoscalarNLO_and_integral_f3CCIsoscalarNLO_eq_three_mul`:
  the convergent first moment of the isoscalar neutrino average through one loop for a
  one-generation current.

## References

* D. J. Gross and C. H. Llewellyn Smith, *High-energy neutrino-nucleon scattering, current
  algebra and partons*, Nucl. Phys. B **14** (1969) 337.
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
  invSeaModelPdf speciesSwapFlavor)

/-!
## The Gross–Llewellyn Smith sum and its parton-model form
-/

section General

variable {Flavor ι κ : Type} [Fintype ι] [Fintype κ]

/-- **The Gross–Llewellyn Smith sum in terms of the densities.** For the leading-order
charged-current structure functions with the mixing matrix `V`, the unweighted integral
`∫₀¹ dx (F₃^{W⁻} + F₃^{W⁺}) / 2`, written as the `dx / x` moment of the average of `x F₃`, is
`∫₀¹ (Σᵢ rᵢ (u_i - ubar_i) + Σⱼ cⱼ (d_j - dbar_j))`, each up-type valence density weighted by
the squared norm `rᵢ` of its row of `V` and each down-type one by the squared norm `cⱼ` of its
column. No hypothesis is needed: the two integrands agree on `(0, 1]`, so either both integrals
exist or both are `0`. -/
theorem momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv (V : Matrix ι κ ℂ) (up : ι → Flavor)
    (down : κ → Flavor) (f : Pdf (Species Flavor)) (Q2 : ℝ) :
    momentF (fun x Q2 => (xf3CCMinusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2) / 2)
        (fun x => x⁻¹) Q2
      = ∫ x in (0 : ℝ)..1,
          (∑ i, (∑ j, ‖V i j‖ ^ 2) * (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) +
            ∑ j, (∑ i, ‖V i j‖ ^ 2) *
              (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2)) := by
  rw [momentF_congr (v := fun _ => 1) (G := fun x Q2 =>
      ∑ i, (∑ j, ‖V i j‖ ^ 2) * (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) +
        ∑ j, (∑ i, ‖V i j‖ ^ 2) * (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2))
      fun x hx => by
        rw [xf3CCMinusLO_add_xf3CCPlusLO]
        field_simp [hx.1.ne'],
    momentF_def]
  simp only [one_mul]

variable {V : Matrix ι κ ℂ} {up : ι → Flavor} {down : κ → Flavor} {f : Pdf (Species Flavor)}
  {Q2 : ℝ}

/-- **The Gross–Llewellyn Smith sum as a sum of valence integrals.** When the valence density
`q - qbar` of every active flavour is integrable on the unit interval,
`∫₀¹ dx (F₃^{W⁻} + F₃^{W⁺}) / 2 = Σᵢ rᵢ ∫₀¹ (u_i - ubar_i) + Σⱼ cⱼ ∫₀¹ (d_j - dbar_j)`, with the
row and column weights of `momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv`. Only the valence
densities are assumed integrable, not the quark and antiquark densities separately. -/
theorem momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_sum_integral
    (hup : ∀ i, IntervalIntegrable
      (fun x => f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) volume 0 1)
    (hdown : ∀ j, IntervalIntegrable
      (fun x => f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2) volume 0 1) :
    momentF (fun x Q2 => (xf3CCMinusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2) / 2)
        (fun x => x⁻¹) Q2
      = ∑ i, (∑ j, ‖V i j‖ ^ 2) *
            (∫ x in (0 : ℝ)..1, (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2)) +
          ∑ j, (∑ i, ‖V i j‖ ^ 2) *
            (∫ x in (0 : ℝ)..1, (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2)) := by
  have hup' (i : ι) := (hup i).const_mul (∑ j, ‖V i j‖ ^ 2)
  have hdown' (j : κ) := (hdown j).const_mul (∑ i, ‖V i j‖ ^ 2)
  rw [momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv,
    intervalIntegral.integral_add
      (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => hup' i)
      (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ => hdown' j),
    intervalIntegral.integral_finsetSum fun i _ => hup' i,
    intervalIntegral.integral_finsetSum fun j _ => hdown' j]
  simp only [intervalIntegral.integral_const_mul]

/-- **The Gross–Llewellyn Smith sum in terms of valence numbers.** When the quark and the
antiquark densities of every active flavour are separately integrable on the unit interval,
`∫₀¹ dx (F₃^{W⁻} + F₃^{W⁺}) / 2 = Σᵢ rᵢ N_{u_i} + Σⱼ cⱼ N_{d_j}`, with `N` the valence numbers
`PDF.valenceNumber` and the row and column weights of
`momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv`. -/
theorem momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_sum_valenceNumber
    (hqu : ∀ i, IntervalIntegrable (fun x => f (.quark (up i)) x Q2) volume 0 1)
    (hqbaru : ∀ i, IntervalIntegrable (fun x => f (.antiquark (up i)) x Q2) volume 0 1)
    (hqd : ∀ j, IntervalIntegrable (fun x => f (.quark (down j)) x Q2) volume 0 1)
    (hqbard : ∀ j, IntervalIntegrable (fun x => f (.antiquark (down j)) x Q2) volume 0 1) :
    momentF (fun x Q2 => (xf3CCMinusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2) / 2)
        (fun x => x⁻¹) Q2
      = ∑ i, (∑ j, ‖V i j‖ ^ 2) * valenceNumber f (up i) Q2 +
          ∑ j, (∑ i, ‖V i j‖ ^ 2) * valenceNumber f (down j) Q2 := by
  simp only [momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_sum_integral
    (fun i => (hqu i).sub (hqbaru i)) (fun j => (hqd j).sub (hqbard j)),
    valenceNumber_eq_intervalIntegral (hqu _) (hqbaru _),
    valenceNumber_eq_intervalIntegral (hqd _) (hqbard _)]

/-- **The Gross–Llewellyn Smith sum with unit-norm rows and columns.** When every row and every
column of the mixing matrix has unit norm, as for a unitary matrix, the mixing drops out:
`∫₀¹ dx (F₃^{W⁻} + F₃^{W⁺}) / 2 = ∫₀¹ (Σᵢ (u_i - ubar_i) + Σⱼ (d_j - dbar_j))`, the integral of
the total valence density of the active flavours. No hypothesis is needed. -/
theorem momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_of_sum_norm_sq_eq_one
    (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1) (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) :
    momentF (fun x Q2 => (xf3CCMinusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2) / 2)
        (fun x => x⁻¹) Q2
      = ∫ x in (0 : ℝ)..1,
          (∑ i, (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) +
            ∑ j, (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2)) := by
  simp only [momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv, hrow, hcol, one_mul]

/-- **The Gross–Llewellyn Smith sum rule.** For a charged current whose mixing matrix has
unit-norm rows and columns, as for a unitary matrix, and a target whose active flavours carry
three valence quarks in total, `∫₀¹ (Σᵢ (u_i - ubar_i) + Σⱼ (d_j - dbar_j)) = 3`, such as the
proton, `∫₀¹ dx (F₃^{νbar} + F₃^{ν}) / 2 = 3`. The sea is arbitrary and needs no convergence
hypothesis: the sea enters only through the valence densities, and the identity with the valence
integral needs no integrability. -/
theorem momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_three
    (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1) (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1)
    (hval : ∫ x in (0 : ℝ)..1,
        (∑ i, (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) +
          ∑ j, (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2)) = 3) :
    momentF (fun x Q2 => (xf3CCMinusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2) / 2)
        (fun x => x⁻¹) Q2
      = 3 := by
  rw [momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_of_sum_norm_sq_eq_one hrow hcol, hval]

/-- **The isoscalar neutrino average is the neutrino–antineutrino average.** For a charged
current joining one up-type flavour `u` to one down-type flavour `d`, with any mixing matrix `V`,
the Gross–Llewellyn Smith sum of the isoscalar neutrino average over the target and its isospin
partner `PDF.speciesSwapFlavor u d f`, `∫₀¹ dx (F₃^{ν p} + F₃^{ν n}) / 2`, is the
Gross–Llewellyn Smith sum of the neutrino–antineutrino average on the target,
`∫₀¹ dx (F₃^{νbar p} + F₃^{ν p}) / 2`: isospin maps `F₃^{ν n}` to `F₃^{νbar p}`
(`DIS.xf3CCPlusLO_speciesSwapFlavor`). No hypothesis is needed. -/
theorem momentF_xf3CCPlusLO_add_xf3CCPlusLO_speciesSwapFlavor_div_two_inv [DecidableEq Flavor]
    (V : Matrix ι κ ℂ) (u d : Flavor) (f : Pdf (Species Flavor)) (Q2 : ℝ) :
    momentF (fun x Q2 => (xf3CCPlusLO V (fun _ => u) (fun _ => d) f x Q2 +
          xf3CCPlusLO V (fun _ => u) (fun _ => d) (speciesSwapFlavor u d f) x Q2) / 2)
        (fun x => x⁻¹) Q2
      = momentF (fun x Q2 => (xf3CCMinusLO V (fun _ => u) (fun _ => d) f x Q2 +
          xf3CCPlusLO V (fun _ => u) (fun _ => d) f x Q2) / 2)
        (fun x => x⁻¹) Q2 := by
  simp only [xf3CCPlusLO_speciesSwapFlavor, add_comm (xf3CCPlusLO _ _ _ f _ _)]

/-- **The Gross–Llewellyn Smith sum rule for the isoscalar neutrino average.** For a charged
current joining one up-type flavour `u` to one down-type flavour `d` through a single
unit-modulus coupling `V`, and a target with `∫₀¹ (u - ubar + d - dbar) = 3`, the isoscalar
neutrino average over the target and its isospin partner `PDF.speciesSwapFlavor u d f` obeys
`∫₀¹ dx (F₃^{ν p} + F₃^{ν n}) / 2 = 3`. -/
theorem momentF_xf3CCPlusLO_add_xf3CCPlusLO_speciesSwapFlavor_div_two_inv_eq_three
    [DecidableEq Flavor] {V : Matrix Unit Unit ℂ} {u d : Flavor} (hV : ‖V () ()‖ = 1)
    (hval : ∫ x in (0 : ℝ)..1,
        (f (.quark u) x Q2 - f (.antiquark u) x Q2 + (f (.quark d) x Q2 - f (.antiquark d) x Q2))
          = 3) :
    momentF (fun x Q2 => (xf3CCPlusLO V (fun _ => u) (fun _ => d) f x Q2 +
          xf3CCPlusLO V (fun _ => u) (fun _ => d) (speciesSwapFlavor u d f) x Q2) / 2)
        (fun x => x⁻¹) Q2
      = 3 := by
  rw [momentF_xf3CCPlusLO_add_xf3CCPlusLO_speciesSwapFlavor_div_two_inv]
  refine momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_three
    (fun _ => by simp [hV]) (fun _ => by simp [hV]) ?_
  simpa only [Finset.univ_unique, Finset.sum_singleton] using hval

/-!
## The first-order perturbative correction
-/

open EpsilonEridani.QFT.Factorization.CoefficientFunctional
open EpsilonEridani.QFT.Factorization.Convolution
open Factorization.DIS (msbarF3NonSingletNLO msbarCCOneLoopPlusKernel
  intervalIntegrable_convolve_msbarF3NonSingletNLO_and_integral_eq)

/-- The unweighted neutrino–antineutrino average of the Born `F₃` functions. Its value at
`x = 0` is immaterial for the convolution and the sum rule. -/
def f3CCAverageLO (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
    (f : Pdf (Species Flavor)) (x Q2 : ℝ) : ℝ :=
  x⁻¹ * ((xf3CCMinusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2) / 2)

/-- Express the Born charge average in terms of the two `x F₃` functions. -/
theorem f3CCAverageLO_def (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
    (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    f3CCAverageLO V up down f x Q2 =
      x⁻¹ * ((xf3CCMinusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2) / 2) := (rfl)

/-- The charged-current average through one loop in massless three-colour QCD, in MS-bar
at the hard scale with `C_F = 4/3`. The two coefficients act on the same nonsinglet density. -/
def f3CCAverageNLO (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
    (f : Pdf (Species Flavor)) (αs x Q2 : ℝ) : ℝ :=
  convolve (msbarF3NonSingletNLO (4 / 3) αs)
    (fun z => f3CCAverageLO V up down f z Q2) x

/-- Express the charge average through one loop as a convolution of the Born average. -/
theorem f3CCAverageNLO_def (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
    (f : Pdf (Species Flavor)) (αs x Q2 : ℝ) :
    f3CCAverageNLO V up down f αs x Q2 =
      convolve (msbarF3NonSingletNLO (4 / 3) αs)
        (fun z => f3CCAverageLO V up down f z Q2) x := (rfl)

/-- At zero coupling the average agrees with the unweighted Born result on the unit interval. -/
@[simp] theorem f3CCAverageNLO_zero (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
    (f : Pdf (Species Flavor)) {x Q2 : ℝ} (hx : x ≤ 1) :
    f3CCAverageNLO V up down f 0 x Q2 = f3CCAverageLO V up down f x Q2 := by
  simp [f3CCAverageNLO, hx]

/-- The Gross–Llewellyn Smith sum through one loop for a mixing matrix with unit-norm rows
and columns and a total active valence number of three. The normalization ensures convergence of
the Born average, and the joint plus integrand is assumed integrable. -/
theorem intervalIntegrable_f3CCAverageNLO_and_integral_f3CCAverageNLO_eq_three_mul
    (αs : ℝ) (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1)
    (hval : ∫ x in (0 : ℝ)..1,
        (∑ i, (f (.quark (up i)) x Q2 - f (.antiquark (up i)) x Q2) +
          ∑ j, (f (.quark (down j)) x Q2 - f (.antiquark (down j)) x Q2)) = 3)
    (hplus : IntegrableOn
      (plusConvolveIntegrand msbarCCOneLoopPlusKernel (fun x => f3CCAverageLO V up down f x Q2) 1)
      (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)) :
    IntervalIntegrable (fun x => f3CCAverageNLO V up down f αs x Q2) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, f3CCAverageNLO V up down f αs x Q2) =
        3 * (1 - αs / Real.pi) := by
  have hBornThree : (∫ x in (0 : ℝ)..1, f3CCAverageLO V up down f x Q2) = 3 := by
    simpa only [f3CCAverageLO_def, momentF_def] using
      momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_three hrow hcol hval
  have hBorn := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (hBornThree.trans_ne (by norm_num))
  obtain ⟨hi, h⟩ :=
    intervalIntegrable_convolve_msbarF3NonSingletNLO_and_integral_eq (4 / 3) αs hBorn hplus
  refine ⟨hi, ?_⟩
  simp only [f3CCAverageNLO_def, h, hBornThree]
  ring

/-- The unweighted Born neutrino average over a target and its isospin partner,
for a current coupling the up-type flavour `u` to the down-type flavour `d`. -/
def f3CCIsoscalarLO [DecidableEq Flavor] (V : Matrix ι κ ℂ) (u d : Flavor)
    (f : Pdf (Species Flavor)) (x Q2 : ℝ) : ℝ :=
  x⁻¹ * ((xf3CCPlusLO V (fun _ => u) (fun _ => d) f x Q2 +
    xf3CCPlusLO V (fun _ => u) (fun _ => d) (speciesSwapFlavor u d f) x Q2) / 2)

/-- In the isospin model the partner's Born neutrino observable equals the target's
antineutrino observable, so the two Born averages coincide pointwise. -/
@[simp] theorem f3CCIsoscalarLO_eq_f3CCAverageLO [DecidableEq Flavor] (V : Matrix ι κ ℂ)
    (u d : Flavor) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    f3CCIsoscalarLO V u d f x Q2 = f3CCAverageLO V (fun _ => u) (fun _ => d) f x Q2 := by
  simp only [f3CCIsoscalarLO, f3CCAverageLO, xf3CCPlusLO_speciesSwapFlavor,
    add_comm (xf3CCPlusLO _ _ _ f _ _)]

/-- The isoscalar neutrino average through one loop in massless three-colour QCD. The common
MS-bar coefficient acts on the averaged Born input, so convergence can be imposed after the
target and its isospin partner have been combined. -/
def f3CCIsoscalarNLO [DecidableEq Flavor] (V : Matrix ι κ ℂ) (u d : Flavor)
    (f : Pdf (Species Flavor)) (αs x Q2 : ℝ) : ℝ :=
  convolve (msbarF3NonSingletNLO (4 / 3) αs)
    (fun z => f3CCIsoscalarLO V u d f z Q2) x

/-- The shared one-loop convolution preserves the pointwise isospin identity of the two
averages. -/
@[simp] theorem f3CCIsoscalarNLO_eq_f3CCAverageNLO [DecidableEq Flavor] (V : Matrix ι κ ℂ)
    (u d : Flavor) (f : Pdf (Species Flavor)) (αs x Q2 : ℝ) :
    f3CCIsoscalarNLO V u d f αs x Q2 =
      f3CCAverageNLO V (fun _ => u) (fun _ => d) f αs x Q2 := by
  simp only [f3CCIsoscalarNLO, f3CCAverageNLO, f3CCIsoscalarLO_eq_f3CCAverageLO]

/-- The Gross–Llewellyn Smith sum for the isoscalar neutrino average through one loop.
The one-generation current has unit-modulus mixing and the active valence number is three.
The normalization ensures convergence of the Born average, and the joint plus integrand
is assumed integrable. -/
theorem intervalIntegrable_f3CCIsoscalarNLO_and_integral_f3CCIsoscalarNLO_eq_three_mul
    [DecidableEq Flavor]
    {V : Matrix Unit Unit ℂ} {u d : Flavor} (αs : ℝ) (hV : ‖V () ()‖ = 1)
    (hval : ∫ x in (0 : ℝ)..1,
        (f (.quark u) x Q2 - f (.antiquark u) x Q2 + (f (.quark d) x Q2 - f (.antiquark d) x Q2))
          = 3)
    (hplus : IntegrableOn
      (plusConvolveIntegrand msbarCCOneLoopPlusKernel (fun x => f3CCIsoscalarLO V u d f x Q2) 1)
      (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)) :
    IntervalIntegrable (fun x => f3CCIsoscalarNLO V u d f αs x Q2) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, f3CCIsoscalarNLO V u d f αs x Q2) =
        3 * (1 - αs / Real.pi) := by
  simp only [f3CCIsoscalarNLO_eq_f3CCAverageNLO]
  simp only [f3CCIsoscalarLO_eq_f3CCAverageLO] at hplus
  refine intervalIntegrable_f3CCAverageNLO_and_integral_f3CCAverageNLO_eq_three_mul αs
    (fun _ => by simp [hV]) (fun _ => by simp [hV]) ?_ hplus
  simpa only [Finset.univ_unique, Finset.sum_singleton] using hval

end General

/-!
## The light flavours: the `1/x`-sea model
-/

section LightFlavor

open Particles.Parton.LightFlavor
open Particles.Parton.PDF (intervalIntegrable_invSeaModelPdf_sub)

/-- **The Gross–Llewellyn Smith sum rule for the `1/x`-sea model.** `PDF.invSeaModelPdf a` obeys
the Gross–Llewellyn Smith sum rule `momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_three`
for the charged current joining the up and the down flavour without mixing, and every sea
asymmetry `a`, although none of its quark or antiquark densities is integrable on the unit
interval (`PDF.not_intervalIntegrable_invSeaModelPdf`): the sum rule sees only the valence
densities, which are integrable. -/
theorem momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_invSeaModelPdf (a Q2 : ℝ) :
    momentF (fun x Q2 =>
        (xf3CCMinusLO (1 : Matrix Unit Unit ℂ) (fun _ => u) (fun _ => d) (invSeaModelPdf a) x Q2 +
          xf3CCPlusLO (1 : Matrix Unit Unit ℂ) (fun _ => u) (fun _ => d) (invSeaModelPdf a) x Q2)
            / 2)
        (fun x => x⁻¹) Q2
      = 3 := by
  refine momentF_xf3CCMinusLO_add_xf3CCPlusLO_div_two_inv_eq_three
    Matrix.sum_norm_sq_one_row_eq_one Matrix.sum_norm_sq_one_col_eq_one ?_
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [intervalIntegral.integral_add (intervalIntegrable_invSeaModelPdf_sub a Q2 _ _)
    (intervalIntegrable_invSeaModelPdf_sub a Q2 _ _)]
  norm_num

end LightFlavor

end Inclusive
end DIS
end Scattering
end QFT
end EpsilonEridani
