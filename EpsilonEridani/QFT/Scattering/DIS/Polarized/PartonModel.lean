/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.Flavor
public import EpsilonEridani.Particles.Parton.PDF.Positivity
public import EpsilonEridani.Particles.Parton.PDF.QuarkSinglet
public import EpsilonEridani.Particles.Parton.Species
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.AxialCharges
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.SumRules

/-!
# The parton-model polarized structure functions

In the naive parton model at leading order a longitudinally polarized nucleon is an incoherent
sum of free, massless quarks and antiquarks moving collinearly with it, and the spin-dependent
structure function `g₁` is the charge-weighted sum of their helicity densities,

`g₁(x, Q²) = (1/2) ∑_q e_q² (Δq(x, Q²) + Δqbar(x, Q²))`,

while `g₂` vanishes. That is a property of the naive model of free, massless, collinear quarks,
not of twist-2 QCD: the Wandzura-Wilczek `g₂` built from the same `g₁` (`Polarized.g2WW`,
`Polarized.wandzuraWilczek`) does not vanish in general.

This file builds that structure-function pair, `Polarized.partonModel`, from a charge assignment
`charge : Flavor → ℝ` on an arbitrary finite flavour type and a helicity distribution
`Δ : PDF.Pdf (Species Flavor)` over the quark, antiquark and gluon species. The gluon helicity
`Δ gluon` does not enter at this order: `g₁` is half the quark singlet `PDF.quarkSinglet` of the
charge-weighted helicity density `PDF.weight (chargeSqWeight charge) Δ`, the gluon being
electrically neutral.

The structure function and the densities are different objects: `g1_partonModel` is the place
where the structure function `StructureFunctions.g1` meets the charge-weighted sum of densities.
Since only the quark and antiquark entries of `Δ` enter, every hypothesis below constrains those
entries alone, as separate quark and antiquark hypotheses or as hypotheses on the restrictions
`PDF.comap Species.quark Δ` and `PDF.comap Species.antiquark Δ`, and leaves `Δ gluon` free.

When the quark and antiquark helicity distributions are read off families of spin-density
matrices (`PDF.helicityPdfOfSpinDensity`), the support and integrability fields of
`Polarized.Assumptions` are discharged rather than assumed
(`assumptions_partonModel_helicityPdfOfSpinDensity`), while measurability in `x` is supplied by
the user: support follows from helicity dominance `|Δq| ≤ q`, and integrability from domination
by the unpolarized density. The gluon entry of the spin-density family is unconstrained, and a
family satisfying `PDF.SpinDensityAssumptions` on all species supplies the quark and antiquark
hypotheses through `PDF.SpinDensityAssumptions.comap`. This is the polarized counterpart of
`PDF.assumptions_pdfOfSpinDensity`, and it makes the moments of the parton-model `g₁` integrals
of integrable functions. A complex helicity-amplitude matrix family `ρ` enters through its real
part, `PDF.helicityPdfOfSpinDensity fun s x Q2 => (ρ s x Q2).re`,
whose entries are `(ρ s x Q2).deltaQ`.

The first moment of the parton-model `g₁` is the charge-weighted sum of the helicity charges
`PDF.helicityCharge Δ q = ∫₀¹ dx (Δq + Δqbar)` (`firstMomentG1_partonModel`). For the light
flavours it is the leading-twist value `HelicityCharges.partonFirstMomentG1` of the charge
record `HelicityCharges.ofHelicityPdf Δ` built from those charges
(`firstMomentG1_partonModel_lightFlavor`), so the charge-basis API of `Polarized.AxialCharges`
— the axial charges `a₀`, `a₃`, `a₈` and the sum rules restated in terms of them — applies to
the parton model. In particular the parton model carries the flavour decomposition of
`Polarized.EllisJaffeSumRule` with vanishing perturbative correction, and the Ellis–Jaffe sum
rule holds for it exactly when the strange helicity charge vanishes
(`ellisJaffeSumRule_partonModel_iff`). Because `g₂`
vanishes identically in this model, its first moment vanishes and the Burkhardt-Cottingham sum
rule holds unconditionally (`firstMomentG2_partonModel_eq_zero`, `burkhardtCottingham_partonModel`).

## Main definitions

* `Polarized.partonModel charge Δ`: the leading-order parton-model pair `(g₁, g₂)`.
* `Polarized.chargeSqWeight charge`: the squared-charge weight on species, `e_f²` on the quark
  and antiquark of flavour `f` and `0` on the gluon.
* `Polarized.HelicityCharges.ofHelicityPdf Δ`: the helicity charges of a light-flavour helicity
  distribution as a `HelicityCharges` record, the bridge to the charge basis.

## Main statements

* `Polarized.g1_partonModel`: `g₁ = (1/2) ∑_q e_q² (Δq + Δqbar)`.
* `Polarized.g1_partonModel_eq_singlet_add_nonSinglet`: the decomposition of `g₁` into the
  helicity singlet contribution and the charge-weighted non-singlet sum.
* `Polarized.g2_partonModel`: `g₂ = 0`.
* `Polarized.hasPhysicalSupport_partonModel`, `Polarized.regularity_partonModel`: support and
  regularity of the quark and antiquark helicity distributions pass to the parton-model pair.
* `Polarized.assumptions_partonModel`: support, measurability and integrability on `[0, 1]` of
  the quark and antiquark helicity distributions give `Polarized.Assumptions`.
* `Polarized.assumptions_partonModel_of_pdfRegularity`: the same, from the support postulate and
  `PDF.Regularity` bundles of the quark and antiquark restrictions of the helicity distribution.
* `Polarized.assumptions_partonModel_helicityPdfOfSpinDensity`: the same, with support and
  integrability discharged from the structural assumptions of the quark and antiquark
  spin-density families, and measurability of their helicity densities supplied.
* `Polarized.firstMomentG1_partonModel`: `Γ₁ = (1/2) ∑_q e_q² ∫₀¹ dx (Δq + Δqbar)`.
* `Polarized.firstMomentG1_partonModel_lightFlavor`: for the light flavours, `Γ₁` is the
  `HelicityCharges.partonFirstMomentG1` of `HelicityCharges.ofHelicityPdf Δ`, whose
  `partonFirstMomentG1_eq_helicityCharges` form is `(1/2) ((4/9) Δu + (1/9) Δd + (1/9) Δs)`.
* `Polarized.HelicityCharges.a0_ofHelicityPdf_eq_integral_quarkSinglet`: the light-flavour
  singlet axial charge is the first moment of the helicity singlet density.
* `Polarized.firstMomentG2_partonModel_eq_zero`: `Γ₂ = 0`.
* `Polarized.burkhardtCottingham_partonModel`: the Burkhardt-Cottingham sum rule,
  unconditionally.
* `Polarized.ellisJaffeSumRule_partonModel_iff`: the light-flavour parton model satisfies the
  Ellis–Jaffe sum rule, with zero correction, exactly when the strange helicity charge vanishes.

## References

* M. Anselmino, A. Efremov and E. Leader, *The theory and phenomenology of polarized deep
  inelastic scattering*, Phys. Rept. **261** (1995) 1 (arXiv:hep-ph/9501369).
* B. Lampe and E. Reya, *Spin physics and polarized structure functions*, Phys. Rept. **332**
  (2000) 1 (arXiv:hep-ph/9810270).
* J. Ellis and R. Jaffe, *Sum rule for deep-inelastic electroproduction from polarized protons*,
  Phys. Rev. D **9** (1974) 1444.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Polarized

open EpsilonEridani.Particles.Parton
open EpsilonEridani.Particles.Parton.PDF (Pdf helicityCharge SpinDensity SpinDensityAssumptions
  helicityPdfOfSpinDensity)
open MeasureTheory

variable {Flavor : Type} [Fintype Flavor]

/-- The squared-charge weight on the parton species: `charge f ^ 2` on the quark and the
antiquark of flavour `f`, and `0` on the electrically neutral gluon. It is the weight with which
each species enters the charge-weighted sums of the parton model, as in `partonModel`. -/
def chargeSqWeight (charge : Flavor → ℝ) : Species Flavor → ℝ
  | .quark f => charge f ^ 2
  | .antiquark f => charge f ^ 2
  | .gluon => 0

omit [Fintype Flavor] in
@[simp]
theorem chargeSqWeight_quark (charge : Flavor → ℝ) (f : Flavor) :
    chargeSqWeight charge (.quark f) = charge f ^ 2 :=
  (rfl)

omit [Fintype Flavor] in
@[simp]
theorem chargeSqWeight_antiquark (charge : Flavor → ℝ) (f : Flavor) :
    chargeSqWeight charge (.antiquark f) = charge f ^ 2 :=
  (rfl)

omit [Fintype Flavor] in
@[simp]
theorem chargeSqWeight_gluon (charge : Flavor → ℝ) : chargeSqWeight charge .gluon = 0 :=
  (rfl)

/-- The leading-order parton-model polarized structure functions of a target whose quark
flavours carry the electric charges `charge` (in units of the positron charge) and whose
species carry the helicity distribution `Δ`:

`g₁(x, Q²) = (1/2) ∑_q e_q² (Δq(x, Q²) + Δqbar(x, Q²))`, `g₂ = 0`.

This is the naive parton model of free, massless quarks collinear with the target, in which the
transverse-spin structure function `g₂` vanishes. The sum is the quark singlet `PDF.quarkSinglet`
of the charge-weighted helicity density `PDF.weight (chargeSqWeight charge) Δ`: the gluon, which
carries no electric charge, has weight `0`. -/
def partonModel (charge : Flavor → ℝ) (Δ : Pdf (Species Flavor)) : StructureFunctions where
  g1 x Q2 := (1 / 2) * PDF.quarkSinglet (PDF.weight (chargeSqWeight charge) Δ) x Q2
  g2 _ _ := 0

/-- **The parton-model expression for `g₁`**: the structure function is half the
charge-weighted sum over flavours of the quark and antiquark helicity densities. -/
@[simp]
theorem g1_partonModel (charge : Flavor → ℝ) (Δ : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (partonModel charge Δ).g1 x Q2 =
      (1 / 2) * ∑ f, charge f ^ 2 * (Δ (.quark f) x Q2 + Δ (.antiquark f) x Q2) := by
  simp only [partonModel, PDF.quarkSinglet_apply, PDF.quarkAddAntiquark_apply, PDF.weight_apply,
    chargeSqWeight_quark, chargeSqWeight_antiquark, ← mul_add]

/-- At leading order the singlet contribution to `g₁` is weighted by the mean squared charge,
and each non-singlet density is weighted by its own flavour's squared charge. -/
theorem g1_partonModel_eq_singlet_add_nonSinglet (charge : Flavor → ℝ)
    (Δ : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (partonModel charge Δ).g1 x Q2 =
      (1 / 2) * (((∑ f, charge f ^ 2) / Fintype.card Flavor) * PDF.quarkSinglet Δ x Q2 +
        ∑ f, charge f ^ 2 * PDF.quarkNonSinglet Δ f x Q2) := by
  rw [g1_partonModel]
  simp only [← PDF.quarkAddAntiquark_apply]
  simp_rw [← PDF.quarkNonSinglet_add_quarkSinglet_div_card, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

/-- In the leading-order parton model `g₂` vanishes. -/
@[simp]
theorem g2_partonModel (charge : Flavor → ℝ) (Δ : Pdf (Species Flavor)) (x Q2 : ℝ) :
    (partonModel charge Δ).g2 x Q2 = 0 :=
  (rfl)

/-- The parton-model pair is supported in the physical interval whenever the quark and
antiquark helicity distributions are; the gluon entry of `Δ` is unconstrained. -/
theorem hasPhysicalSupport_partonModel (charge : Flavor → ℝ) {Δ : Pdf (Species Flavor)}
    (hq : ∀ f x Q2, x < 0 ∨ 1 < x → Δ (.quark f) x Q2 = 0)
    (hqbar : ∀ f x Q2, x < 0 ∨ 1 < x → Δ (.antiquark f) x Q2 = 0) :
    HasPhysicalSupport (partonModel charge Δ) where
  support_g1 x Q2 hx := by simp [hq _ x Q2 hx, hqbar _ x Q2 hx]
  support_g2 x Q2 _ := g2_partonModel charge Δ x Q2

/-- The parton-model pair is regular whenever the quark and antiquark helicity distributions are
measurable and integrable on the physical interval at every scale; the gluon entry of `Δ` is
unconstrained. -/
theorem regularity_partonModel (charge : Flavor → ℝ) {Δ : Pdf (Species Flavor)}
    (hmq : ∀ f Q2, AEStronglyMeasurable (fun x : ℝ => Δ (.quark f) x Q2))
    (hmqbar : ∀ f Q2, AEStronglyMeasurable (fun x : ℝ => Δ (.antiquark f) x Q2))
    (hiq : ∀ f Q2, IntegrableOn (fun x : ℝ => Δ (.quark f) x Q2) (Set.Icc 0 1))
    (hiqbar : ∀ f Q2, IntegrableOn (fun x : ℝ => Δ (.antiquark f) x Q2) (Set.Icc 0 1)) :
    Regularity (partonModel charge Δ) where
  measurable_g1 Q2 := by
    simp only [g1_partonModel]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun f _ =>
      ((hmq f Q2).add (hmqbar f Q2)).const_mul _).const_mul _
  measurable_g2 Q2 := by
    simp only [g2_partonModel]
    exact aestronglyMeasurable_const
  integrableOn_g1 Q2 := by
    simp only [g1_partonModel]
    exact (integrable_finsetSum _ fun f _ => ((hiq f Q2).add (hiqbar f Q2)).const_mul _).const_mul _
  integrableOn_g2 Q2 := by
    simp only [g2_partonModel]
    exact integrableOn_zero

/-- The parton-model pair satisfies the polarized structural assumptions whenever the quark and
antiquark helicity distributions are supported in the physical interval, measurable, and
integrable there; the gluon entry of `Δ` is unconstrained. -/
theorem assumptions_partonModel (charge : Flavor → ℝ) {Δ : Pdf (Species Flavor)}
    (hq : ∀ f x Q2, x < 0 ∨ 1 < x → Δ (.quark f) x Q2 = 0)
    (hqbar : ∀ f x Q2, x < 0 ∨ 1 < x → Δ (.antiquark f) x Q2 = 0)
    (hmq : ∀ f Q2, AEStronglyMeasurable (fun x : ℝ => Δ (.quark f) x Q2))
    (hmqbar : ∀ f Q2, AEStronglyMeasurable (fun x : ℝ => Δ (.antiquark f) x Q2))
    (hiq : ∀ f Q2, IntegrableOn (fun x : ℝ => Δ (.quark f) x Q2) (Set.Icc 0 1))
    (hiqbar : ∀ f Q2, IntegrableOn (fun x : ℝ => Δ (.antiquark f) x Q2) (Set.Icc 0 1)) :
    Assumptions (partonModel charge Δ) :=
  assumptions_iff.2 ⟨hasPhysicalSupport_partonModel charge hq hqbar,
    regularity_partonModel charge hmq hmqbar hiq hiqbar⟩

/-- The parton-model pair satisfies the polarized structural assumptions whenever the quark and
antiquark helicity distributions are supported in the physical interval and their restrictions
`PDF.comap Species.quark Δ` and `PDF.comap Species.antiquark Δ` are regular. The support
hypotheses are the `support` clause of `PDF.IsPartonDensity` read on the quark and antiquark
entries (the `nonneg` clause has no counterpart: a helicity distribution is not nonnegative), and
`PDF.Regularity` supplies the measurability together with the integrability on the physical
support. A user holding `hr : PDF.Regularity Δ` on all species supplies
`hr.comap Species.quark` and `hr.comap Species.antiquark`. -/
theorem assumptions_partonModel_of_pdfRegularity (charge : Flavor → ℝ)
    {Δ : Pdf (Species Flavor)}
    (hq : ∀ f x Q2, x < 0 ∨ 1 < x → Δ (.quark f) x Q2 = 0)
    (hqbar : ∀ f x Q2, x < 0 ∨ 1 < x → Δ (.antiquark f) x Q2 = 0)
    (hrq : PDF.Regularity (PDF.comap Species.quark Δ))
    (hrqbar : PDF.Regularity (PDF.comap Species.antiquark Δ)) :
    Assumptions (partonModel charge Δ) :=
  assumptions_partonModel charge hq hqbar
    (fun f Q2 => by simpa only [PDF.comap_apply] using hrq.measurable f Q2)
    (fun f Q2 => by simpa only [PDF.comap_apply] using hrqbar.measurable f Q2)
    (fun f Q2 => by simpa only [PDF.comap_apply] using hrq.integrableOn f Q2)
    fun f Q2 => by simpa only [PDF.comap_apply] using hrqbar.integrableOn f Q2

/-- **The parton-model `g₁` built from spin-density matrices satisfies the polarized
assumptions**, with support and integrability discharged rather than assumed: they follow from
the structural assumptions of the quark and of the antiquark spin-density families through
helicity dominance `|Δq| ≤ q`. Only the measurability of their helicity densities in `x` is
supplied. The gluon entry `ρ gluon` is unconstrained: it does not enter `g₁`. A family `h`
satisfying `SpinDensityAssumptions` on all species supplies `h.comap Species.quark` and
`h.comap Species.antiquark`. This is the polarized counterpart of
`PDF.assumptions_pdfOfSpinDensity`. -/
theorem assumptions_partonModel_helicityPdfOfSpinDensity (charge : Flavor → ℝ)
    {ρ : Species Flavor → ℝ → ℝ → SpinDensity}
    (hq : SpinDensityAssumptions fun f => ρ (.quark f))
    (hqbar : SpinDensityAssumptions fun f => ρ (.antiquark f))
    (hmq : ∀ f Q2, AEStronglyMeasurable (fun x : ℝ => helicityPdfOfSpinDensity ρ (.quark f) x Q2))
    (hmqbar : ∀ f Q2,
      AEStronglyMeasurable (fun x : ℝ => helicityPdfOfSpinDensity ρ (.antiquark f) x Q2)) :
    Assumptions (partonModel charge (helicityPdfOfSpinDensity ρ)) := by
  have hA := PDF.assumptions_pdfOfSpinDensity _ hq
  have hAbar := PDF.assumptions_pdfOfSpinDensity _ hqbar
  have hr := PDF.regularity_helicityPdfOfSpinDensity hA.regularity fun f Q2 => by
    simpa only [PDF.helicityPdfOfSpinDensity_apply] using hmq f Q2
  have hrbar := PDF.regularity_helicityPdfOfSpinDensity hAbar.regularity fun f Q2 => by
    simpa only [PDF.helicityPdfOfSpinDensity_apply] using hmqbar f Q2
  rw [← PDF.comap_helicityPdfOfSpinDensity] at hr hrbar
  refine assumptions_partonModel_of_pdfRegularity charge (fun f x Q2 hx => ?_)
    (fun f x Q2 hx => ?_) hr hrbar
  · simpa only [PDF.helicityPdfOfSpinDensity_apply] using
      PDF.g1_eq_zero_of_f1_eq_zero _ (hq.support f x Q2 hx)
  · simpa only [PDF.helicityPdfOfSpinDensity_apply] using
      PDF.g1_eq_zero_of_f1_eq_zero _ (hqbar.support f x Q2 hx)

/-- **The first moment of the parton-model `g₁`** is half the charge-weighted sum of the helicity
charges `PDF.helicityCharge Δ q = ∫₀¹ dx (Δq + Δqbar)`. Only the quark and antiquark densities
need be integrable. -/
theorem firstMomentG1_partonModel (charge : Flavor → ℝ) {Δ : Pdf (Species Flavor)} {Q2 : ℝ}
    (hiq : ∀ f, IntegrableOn (fun x : ℝ => Δ (.quark f) x Q2) (Set.Icc 0 1))
    (hiqbar : ∀ f, IntegrableOn (fun x : ℝ => Δ (.antiquark f) x Q2) (Set.Icc 0 1)) :
    firstMomentG1 (partonModel charge Δ) Q2 =
      (1 / 2) * ∑ f, charge f ^ 2 * helicityCharge Δ f Q2 := by
  simp only [firstMomentG1, g1_partonModel, PDF.helicityCharge_eq_integral (hiq _) (hiqbar _)]
  rw [integral_const_mul, integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun f _ => ((hiq f).add (hiqbar f)).const_mul _

/-! ### The light flavours in the charge basis

For the light flavours the helicity charges of a helicity distribution are the fields of a
`HelicityCharges` record, `HelicityCharges.ofHelicityPdf`, and the parton-model first moment is
that record's `HelicityCharges.partonFirstMomentG1`: the bridge through which the charge-basis
API of `Polarized.AxialCharges` — the axial charges `a₀`, `a₃`, `a₈` and the Ellis–Jaffe and
Bjorken statements restated in terms of them — applies to the parton model. -/

namespace HelicityCharges

/-- The helicity charges of a light-flavour helicity distribution `Δ` as a `HelicityCharges`
record: the bridge from the density-level charges `PDF.helicityCharge Δ q = ∫₀¹ dx (Δq + Δqbar)`
to the charge basis of `Polarized.AxialCharges`. -/
def ofHelicityPdf (Δ : Pdf (Species LightFlavor)) : HelicityCharges where
  deltaU := helicityCharge Δ .u
  deltaD := helicityCharge Δ .d
  deltaS := helicityCharge Δ .s

@[simp]
theorem deltaU_ofHelicityPdf (Δ : Pdf (Species LightFlavor)) :
    (ofHelicityPdf Δ).deltaU = helicityCharge Δ .u :=
  (rfl)

@[simp]
theorem deltaD_ofHelicityPdf (Δ : Pdf (Species LightFlavor)) :
    (ofHelicityPdf Δ).deltaD = helicityCharge Δ .d :=
  (rfl)

@[simp]
theorem deltaS_ofHelicityPdf (Δ : Pdf (Species LightFlavor)) :
    (ofHelicityPdf Δ).deltaS = helicityCharge Δ .s :=
  (rfl)

/-- The flavour charges of the bridge record are the helicity charges of the distribution. -/
theorem delta_ofHelicityPdf (Δ : Pdf (Species LightFlavor)) (f : LightFlavor) :
    (ofHelicityPdf Δ).delta f = helicityCharge Δ f := by
  cases f <;> simp

/-- The singlet axial charge of the light flavours is the first moment of their helicity singlet. -/
theorem a0_ofHelicityPdf_eq_integral_quarkSinglet
    {Δ : Pdf (Species LightFlavor)} {Q2 : ℝ}
    (hq : ∀ f, IntegrableOn (fun x => Δ (.quark f) x Q2) (Set.Icc 0 1))
    (hqbar : ∀ f, IntegrableOn (fun x => Δ (.antiquark f) x Q2) (Set.Icc 0 1)) :
    (ofHelicityPdf Δ).a0 Q2 = ∫ x in Set.Icc (0 : ℝ) 1, PDF.quarkSinglet Δ x Q2 := by
  rw [PDF.integral_quarkSinglet_eq_sum_helicityCharge hq hqbar, LightFlavor.sum_univ, a0_apply]
  simp only [deltaU_ofHelicityPdf, deltaD_ofHelicityPdf, deltaS_ofHelicityPdf]

end HelicityCharges

/-- **The light-flavour first moment in the charge basis.** For the light flavours with their
physical charges, the first moment of the parton-model `g₁` is the leading-twist value
`HelicityCharges.partonFirstMomentG1` of the helicity charges of `Δ`: the bridge from the
density-level moment to the charge-basis API of `Polarized.AxialCharges`. Combined with
`HelicityCharges.partonFirstMomentG1_eq_helicityCharges` it evaluates to
`(1/2) ((4/9) Δu + (1/9) Δd + (1/9) Δs)` in the helicity charges
`Δq = ∫₀¹ dx (Δq + Δqbar)`. -/
theorem firstMomentG1_partonModel_lightFlavor {Δ : Pdf (Species LightFlavor)} {Q2 : ℝ}
    (hiq : ∀ f, IntegrableOn (fun x : ℝ => Δ (.quark f) x Q2) (Set.Icc 0 1))
    (hiqbar : ∀ f, IntegrableOn (fun x : ℝ => Δ (.antiquark f) x Q2) (Set.Icc 0 1)) :
    firstMomentG1 (partonModel LightFlavor.charge Δ) Q2 =
      (HelicityCharges.ofHelicityPdf Δ).partonFirstMomentG1 Q2 := by
  rw [firstMomentG1_partonModel _ hiq hiqbar, HelicityCharges.partonFirstMomentG1_apply]
  simp only [HelicityCharges.delta_ofHelicityPdf]

/-- **The first moment of the parton-model `g₂`** vanishes at every scale, unconditionally:
`g₂` is identically zero at leading order, so no integrability hypothesis is needed. -/
@[simp]
theorem firstMomentG2_partonModel_eq_zero (charge : Flavor → ℝ) (Δ : Pdf (Species Flavor))
    (Q2 : ℝ) : firstMomentG2 (partonModel charge Δ) Q2 = 0 := by
  simp [firstMomentG2]

/-- **The parton model satisfies the Burkhardt-Cottingham sum rule**, unconditionally: `g₂`
vanishes identically at leading order, so its first moment vanishes at every scale. -/
theorem burkhardtCottingham_partonModel (charge : Flavor → ℝ) (Δ : Pdf (Species Flavor)) :
    BurkhardtCottingham (partonModel charge Δ) :=
  ⟨fun Q2 => firstMomentG2_partonModel_eq_zero charge Δ Q2⟩

/-- **The parton model and the Ellis–Jaffe sum rule.** For the light flavours, the leading-order
parton-model `g₁` carries the flavour decomposition of `EllisJaffeSumRule` with vanishing
perturbative correction, its helicity charges being `∫₀¹ dx (Δq + Δqbar)`. The sum rule therefore
holds if and only if the strange helicity charge vanishes at every scale: that is the one
hypothesis the parton model does not supply. This is `ellisJaffeSumRule_iff` at the charge
record `HelicityCharges.ofHelicityPdf Δ` with zero correction. -/
theorem ellisJaffeSumRule_partonModel_iff {Δ : Pdf (Species LightFlavor)}
    (hiq : ∀ f Q2, IntegrableOn (fun x : ℝ => Δ (.quark f) x Q2) (Set.Icc 0 1))
    (hiqbar : ∀ f Q2, IntegrableOn (fun x : ℝ => Δ (.antiquark f) x Q2) (Set.Icc 0 1)) :
    EllisJaffeSumRule (partonModel LightFlavor.charge Δ) (helicityCharge Δ .u)
        (helicityCharge Δ .d) (helicityCharge Δ .s) (fun _ => 0) ↔
      ∀ Q2, helicityCharge Δ .s Q2 = 0 := by
  simp only [← HelicityCharges.deltaU_ofHelicityPdf, ← HelicityCharges.deltaD_ofHelicityPdf,
    ← HelicityCharges.deltaS_ofHelicityPdf]
  rw [ellisJaffeSumRule_iff]
  refine ⟨fun h Q2 => (HelicityCharges.deltaS_eq_zero_iff_a0_eq_a8 _ Q2).2 (h.2 Q2),
    fun h => ⟨fun Q2 => ?_, fun Q2 =>
      (HelicityCharges.deltaS_eq_zero_iff_a0_eq_a8 _ Q2).1 (h Q2)⟩⟩
  rw [firstMomentG1_partonModel_lightFlavor (hiq · Q2) (hiqbar · Q2)]
  simp

end Polarized
end DIS
end Scattering
end QFT
end EpsilonEridani
