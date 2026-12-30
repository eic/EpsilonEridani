/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Model
public import EpsilonEridani.QFT.Scattering.DIS.ChargedCurrent
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Moment

/-!
# The momentum sum rule and the unweighted moment of `F₂`

The momentum sum rule of a target, `Σₛ ∫₀¹ x fₛ(x, Q²) dx = 1` over all parton species, the gluon
included, is a hypothesis here, needed only at the scale considered (it is the momentum field of
`PDF.SumRuleAssumptions` at that scale). In the quark-parton model `F₂ = x Σᵢ eᵢ² (qᵢ + qbarᵢ)`
(`DIS.f2LO`), so every `xⁿ`-weighted moment of `F₂` is a charge-weighted sum of the `(n + 1)`-th
moments of the quarks and antiquarks (`momentF_f2LO_quarkAddAntiquark_pow`). In particular the
unweighted integral of `F₂`, the moment `∫₀¹ dx F₂` that the operator-product expansion counts as
the second moment of `F₂` (weight `x^(N-2)` at `N = 2`), is a charge-weighted sum of quark and
antiquark momentum fractions (`momentF_f2LO_quarkAddAntiquark_weight_one`):

  `∫₀¹ dx F₂(x, Q²) = Σᵢ eᵢ² (∫₀¹ x qᵢ + ∫₀¹ x qbarᵢ)`.

The gluon carries no electroweak charge and does not appear. Through the momentum sum rule the
momenta of the quarks and antiquarks add up to `1 - ∫₀¹ x g`
(`PDF.sum_mellinMoment_one_quark_add_antiquark_eq_one_sub`), so:

* for couplings with a common square `eᵢ² = c`, `∫₀¹ dx F₂ = c (1 - ∫₀¹ x g)`
  (`momentF_f2LO_quarkAddAntiquark_weight_one_of_sq_eq`): the deficit of `∫₀¹ dx F₂ / c`
  relative to `1` is exactly the gluon momentum fraction;
* for non-negative densities and couplings with `eᵢ² ≤ c` (respectively `c ≤ eᵢ²`) for every
  flavour, `∫₀¹ dx F₂ ≤ c (1 - ∫₀¹ x g)` (respectively `≥`)
  (`momentF_f2LO_quarkAddAntiquark_weight_one_le`,
  `mul_one_sub_le_momentF_f2LO_quarkAddAntiquark_weight_one`). For the light-quark charges,
  `eᵢ² ∈ {1/9, 4/9}`, the two bounds apply with `c = 4/9` and `c = 1/9`.

The charged current is flavour blind when the mixing matrix has unit rows and columns, so the
neutrino–antineutrino average `(F₂^{W⁻} + F₂^{W⁺}) / 2` of a target whose every flavour is up-type
or down-type integrates to the quark momentum fraction itself,

  `∫₀¹ dx (F₂^{W⁻} + F₂^{W⁺}) / 2 = 1 - ∫₀¹ x g`

(`momentF_f2CCMinusLO_add_f2CCPlusLO_div_two_weight_one`). This is the classic measurement of the
momentum fraction carried by gluons. A rescaled model density shows that the statement is not
vacuous (`momentF_f2CCMinusLO_add_f2CCPlusLO_div_two_weight_one_weight_modelPdf_zero_one`).

The momentum sum rule itself, the gluon momentum fraction and its scale dependence are inputs here:
that the total is exactly `1` is the forward matrix element of the energy–momentum tensor, and that
it is independent of `Q²` is the vanishing of the `N = 2` anomalous dimension of the total momentum.

## Main statements

* `momentF_f2LO_quarkAddAntiquark_pow`: the `xⁿ`-weighted moment of `F₂` is the charge-weighted sum
  of the `(n + 1)`-th quark and antiquark moments.
* `momentF_f2LO_quarkAddAntiquark_weight_one`: `∫₀¹ dx F₂` is the charge-weighted sum of the quark
  and antiquark momentum fractions.
* `momentF_f2LO_quarkAddAntiquark_weight_one_of_sq_eq`: for flavour-blind couplings, the gluon
  momentum fraction is the deficit of `∫₀¹ dx F₂`.
* `momentF_f2LO_quarkAddAntiquark_weight_one_le`,
  `mul_one_sub_le_momentF_f2LO_quarkAddAntiquark_weight_one`: the bounds for couplings bounded
  above or below.
* `momentF_f2CCMinusLO_add_f2CCPlusLO_div_two_weight_one`: the neutrino–antineutrino average of
  `∫₀¹ dx F₂` is the quark momentum fraction.

## References

* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press (2004),
  ch. 5.
* F. Halzen and A. D. Martin, *Quarks and Leptons*, Wiley (1984), §9.3.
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
open Particles.Parton.PDF (Pdf IsPartonDensity mellinMoment mellinMoment_quarkAddAntiquark
  quarkAddAntiquark quarkAddAntiquark_apply sum_mellinMoment_one_quark_add_antiquark_eq_one_sub)

variable {ι : Type} [Fintype ι] {f : Pdf (Species ι)} {Q2 : ℝ}

/-- **The `xⁿ`-weighted moment of `F₂` is a sum of quark and antiquark moments.** When the moment
integrands `x^(n+1) qᵢ` and `x^(n+1) qbarᵢ` are integrable on the unit interval at the scale `Q2`,
the `xⁿ`-weighted moment of the leading-order `F₂ = x Σᵢ eᵢ² (qᵢ + qbarᵢ)` is
`Σᵢ eᵢ² (∫₀¹ x^(n+1) qᵢ + ∫₀¹ x^(n+1) qbarᵢ)`. -/
theorem momentF_f2LO_quarkAddAntiquark_pow {n : ℕ}
    (hq : ∀ i, IntervalIntegrable (fun x => x ^ (n + 1) * f (.quark i) x Q2) volume 0 1)
    (hqbar : ∀ i, IntervalIntegrable (fun x => x ^ (n + 1) * f (.antiquark i) x Q2) volume 0 1)
    (e : ι → ℝ) :
    momentF (f2LO e (quarkAddAntiquark f)) (fun x => x ^ n) Q2
      = ∑ i, e i ^ 2 *
          (mellinMoment f (n + 1) (.quark i) Q2 + mellinMoment f (n + 1) (.antiquark i) Q2) := by
  rw [momentF_f2LO_pow (fun i => by
    simpa only [quarkAddAntiquark_apply, mul_add] using (hq i).add (hqbar i)) e]
  exact Finset.sum_congr rfl fun i _ => by rw [mellinMoment_quarkAddAntiquark (hq i) (hqbar i)]

/-- **The unweighted moment of `F₂` is a sum of momentum fractions.** When the quark and antiquark
momentum integrands `x qᵢ` and `x qbarᵢ` are integrable on the unit interval at the scale `Q2`, the
integral `∫₀¹ dx F₂` of the leading-order `F₂ = x Σᵢ eᵢ² (qᵢ + qbarᵢ)` is
`Σᵢ eᵢ² (∫₀¹ x qᵢ + ∫₀¹ x qbarᵢ)`: the case `n = 0` of `momentF_f2LO_quarkAddAntiquark_pow`. -/
theorem momentF_f2LO_quarkAddAntiquark_weight_one
    (hq : ∀ i, IntervalIntegrable (fun x => x * f (.quark i) x Q2) volume 0 1)
    (hqbar : ∀ i, IntervalIntegrable (fun x => x * f (.antiquark i) x Q2) volume 0 1)
    (e : ι → ℝ) :
    momentF (f2LO e (quarkAddAntiquark f)) (fun _ => 1) Q2
      = ∑ i, e i ^ 2 * (mellinMoment f 1 (.quark i) Q2 + mellinMoment f 1 (.antiquark i) Q2) := by
  simpa only [pow_zero, zero_add] using momentF_f2LO_quarkAddAntiquark_pow (n := 0)
    (fun i => by simpa only [zero_add, pow_one] using hq i)
    (fun i => by simpa only [zero_add, pow_one] using hqbar i) e

/-- **The gluon momentum fraction is the deficit of `∫₀¹ dx F₂`.** For a density carrying the
momentum sum rule, with integrable quark and antiquark momentum integrands at the scale `Q2`, and
couplings with a common square `eᵢ² = c`, the leading-order `F₂` satisfies
`∫₀¹ dx F₂ = c (1 - ∫₀¹ x g)`. -/
theorem momentF_f2LO_quarkAddAntiquark_weight_one_of_sq_eq (hmom : ∑ s, mellinMoment f 1 s Q2 = 1)
    (hq : ∀ i, IntervalIntegrable (fun x => x * f (.quark i) x Q2) volume 0 1)
    (hqbar : ∀ i, IntervalIntegrable (fun x => x * f (.antiquark i) x Q2) volume 0 1)
    {e : ι → ℝ} {c : ℝ} (he : ∀ i, e i ^ 2 = c) :
    momentF (f2LO e (quarkAddAntiquark f)) (fun _ => 1) Q2
      = c * (1 - mellinMoment f 1 .gluon Q2) := by
  rw [momentF_f2LO_quarkAddAntiquark_weight_one hq hqbar,
    ← sum_mellinMoment_one_quark_add_antiquark_eq_one_sub hmom, Finset.mul_sum]
  simp only [he]

/-- **Upper bound on `∫₀¹ dx F₂` from the gluon momentum fraction.** For a parton density carrying
the momentum sum rule, with integrable quark and antiquark momentum integrands at the scale `Q2`,
and couplings with `eᵢ² ≤ c` for every flavour, the leading-order `F₂` satisfies
`∫₀¹ dx F₂ ≤ c (1 - ∫₀¹ x g)`. -/
theorem momentF_f2LO_quarkAddAntiquark_weight_one_le (hf : IsPartonDensity f)
    (hmom : ∑ s, mellinMoment f 1 s Q2 = 1)
    (hq : ∀ i, IntervalIntegrable (fun x => x * f (.quark i) x Q2) volume 0 1)
    (hqbar : ∀ i, IntervalIntegrable (fun x => x * f (.antiquark i) x Q2) volume 0 1)
    {e : ι → ℝ} {c : ℝ} (he : ∀ i, e i ^ 2 ≤ c) :
    momentF (f2LO e (quarkAddAntiquark f)) (fun _ => 1) Q2
      ≤ c * (1 - mellinMoment f 1 .gluon Q2) := by
  rw [momentF_f2LO_quarkAddAntiquark_weight_one hq hqbar,
    ← sum_mellinMoment_one_quark_add_antiquark_eq_one_sub hmom, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i)
    (add_nonneg (hf.mellinMoment_nonneg 1 _ Q2) (hf.mellinMoment_nonneg 1 _ Q2))

/-- **Lower bound on `∫₀¹ dx F₂` from the gluon momentum fraction.** For a parton density carrying
the momentum sum rule, with integrable quark and antiquark momentum integrands at the scale `Q2`,
and couplings with `c ≤ eᵢ²` for every flavour, the leading-order `F₂` satisfies
`c (1 - ∫₀¹ x g) ≤ ∫₀¹ dx F₂`. -/
theorem mul_one_sub_le_momentF_f2LO_quarkAddAntiquark_weight_one (hf : IsPartonDensity f)
    (hmom : ∑ s, mellinMoment f 1 s Q2 = 1)
    (hq : ∀ i, IntervalIntegrable (fun x => x * f (.quark i) x Q2) volume 0 1)
    (hqbar : ∀ i, IntervalIntegrable (fun x => x * f (.antiquark i) x Q2) volume 0 1)
    {e : ι → ℝ} {c : ℝ} (he : ∀ i, c ≤ e i ^ 2) :
    c * (1 - mellinMoment f 1 .gluon Q2)
      ≤ momentF (f2LO e (quarkAddAntiquark f)) (fun _ => 1) Q2 := by
  rw [momentF_f2LO_quarkAddAntiquark_weight_one hq hqbar,
    ← sum_mellinMoment_one_quark_add_antiquark_eq_one_sub hmom, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i)
    (add_nonneg (hf.mellinMoment_nonneg 1 _ Q2) (hf.mellinMoment_nonneg 1 _ Q2))

section ChargedCurrent

variable {Flavor κ : Type} [Fintype Flavor] [Fintype κ] {f : Pdf (Species Flavor)}
  {V : Matrix ι κ ℂ} {up : ι → Flavor} {down : κ → Flavor}

/-- **The neutrino–antineutrino average of `∫₀¹ dx F₂` is the quark momentum fraction.** For a
charged current whose up-type and down-type flavours together run over every flavour exactly once,
with a mixing matrix whose rows and columns have unit norm, and a density carrying the momentum sum
rule with integrable quark and antiquark momentum integrands at the scale `Q2`, the average
`(F₂^{W⁻} + F₂^{W⁺}) / 2` of the leading-order charged-current structure functions satisfies
`∫₀¹ dx (F₂^{W⁻} + F₂^{W⁺}) / 2 = 1 - ∫₀¹ x g`. -/
theorem momentF_f2CCMinusLO_add_f2CCPlusLO_div_two_weight_one
    (hbij : Function.Bijective (Sum.elim up down)) (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1)
    (hmom : ∑ s, mellinMoment f 1 s Q2 = 1)
    (hq : ∀ i, IntervalIntegrable (fun x => x * f (.quark i) x Q2) volume 0 1)
    (hqbar : ∀ i, IntervalIntegrable (fun x => x * f (.antiquark i) x Q2) volume 0 1) :
    momentF (fun x Q2 => (f2CCMinusLO V up down f x Q2 + f2CCPlusLO V up down f x Q2) / 2)
        (fun _ => 1) Q2
      = 1 - mellinMoment f 1 .gluon Q2 := by
  rw [momentF_congr (G := f2LO (fun _ => 1) (quarkAddAntiquark f)) (v := fun _ => 1)
    fun x _ => by
      have hx := f2CCMinusLO_add_f2CCPlusLO_eq_two_mul_f2LO up down f x Q2 hbij hrow
        hcol
      simp only [f2LO_def, quarkAddAntiquark_apply] at hx ⊢
      rw [hx]
      ring,
    momentF_f2LO_quarkAddAntiquark_weight_one_of_sq_eq hmom hq hqbar fun _ => one_pow 2, one_mul]

open Particles.Parton.PDF (weight modelPdf regularity_modelPdf mellinMoment_weight
  mellinMoment_modelPdf_zero_one sumRuleAssumptionsWeightModelPdfZeroOne) in
/-- **The neutrino–antineutrino average of `∫₀¹ dx F₂` in a model.** For the shape `1 - x` at every
species, rescaled by weights `w` summing to six (`PDF.sumRuleAssumptionsWeightModelPdfZeroOne`),
each unit of weight carries momentum fraction `1/6`, and the average `(F₂^{W⁻} + F₂^{W⁺}) / 2` of a
charged current as in `momentF_f2CCMinusLO_add_f2CCPlusLO_div_two_weight_one` integrates to
`1 - w_g / 6`, one minus the gluon momentum fraction. -/
theorem momentF_f2CCMinusLO_add_f2CCPlusLO_div_two_weight_one_weight_modelPdf_zero_one
    (hbij : Function.Bijective (Sum.elim up down)) (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) {w : Species Flavor → ℝ} (hw : ∑ s, w s = 6) (Q2 : ℝ) :
    momentF (fun x Q2 => (f2CCMinusLO V up down (weight w (modelPdf (Species Flavor) 0 1)) x Q2
        + f2CCPlusLO V up down (weight w (modelPdf (Species Flavor) 0 1)) x Q2) / 2)
        (fun _ => 1) Q2
      = 1 - w .gluon / 6 := by
  have hreg := (regularity_modelPdf (Species Flavor) 0 1).weight w
  rw [momentF_f2CCMinusLO_add_f2CCPlusLO_div_two_weight_one hbij hrow hcol
    ((sumRuleAssumptionsWeightModelPdfZeroOne hw).momentum Q2)
    (fun i => by simpa only [pow_one] using hreg.momentIntervalIntegrable 1 (.quark i) Q2 0 1)
    (fun i => by
      simpa only [pow_one] using hreg.momentIntervalIntegrable 1 (.antiquark i) Q2 0 1),
    mellinMoment_weight, mellinMoment_modelPdf_zero_one]
  norm_num
  ring

end ChargedCurrent

end Inclusive
end DIS
end Scattering
end QFT
end EpsilonEridani
