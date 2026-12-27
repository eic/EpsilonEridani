/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.InvSeaModel
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.Moment
public import EpsilonEridani.QFT.Scattering.DIS.Isospin

/-!
# The Gottfried sum rule

The Gottfried sum of a proton and a neutron structure function `F₂^p`, `F₂^n` is the `dx / x`
moment (`momentF` with the weight `1/x`) of their difference,

  `S_G(Q²) = ∫₀¹ (dx / x) (F₂^p(x, Q²) - F₂^n(x, Q²))`.

In the quark-parton model, `F₂ = DIS.f2LO`, with the neutron the isospin conjugate of the
proton, which is a modelling input rather than part of the definition, the integrand is
`(e_u² - e_d²) (u + ubar - d - dbar)` (`DIS.f2LO_sub_f2LO_isospinConj`), and splitting
`u + ubar - d - dbar = (u - ubar) - (d - dbar) + 2 (ubar - dbar)` turns the sum into the
integrals of the valence differences and of the antiquark difference `ubar - dbar`, minus the
light-sea asymmetry `dbar - ubar`. For the light-quark charges,
`e_u² - e_d² = 1/3`, and a proton with `∫₀¹ (u - ubar) = 2` and `∫₀¹ (d - dbar) = 1` this is the
**Gottfried sum rule**

  `S_G = 1/3 + (2/3) ∫₀¹ (ubar - dbar) dx`.

It is an identity, not an approximation: the value is `1/3` exactly when the light sea is
flavour-symmetric in the sense `∫₀¹ (ubar - dbar) = 0`, and a measured departure from `1/3` is a
measurement of that integral rather than a failure of the parton model. Flavour symmetry of the
light sea is therefore never assumed here; it appears only as one side of the equivalence
`gottfriedSum_lightFlavorCharge_quarkAddAntiquark_eq_one_third_iff`.

## Convergence

The `1/x` weight is the one that can fail to converge, and a sea that rises like `1/x` at small
`x` has no zeroth moment: it is not integrable on the unit interval. What the sum rule needs is
weaker: only the nonsinglet differences `u - ubar`, `d - dbar` and `ubar - dbar` have to be
integrable, and these are the fields of `GottfriedIntegrable`, the hypothesis of the general
identity. In the light-flavour sum rule the valence integrals are prescribed and nonzero, which
already makes the valence differences integrable, so only `ubar - dbar` is assumed integrable there.
Regular densities (`PDF.Regularity`) supply all three (`PDF.Regularity.gottfriedIntegrable`), but
the convergence hypotheses are strictly weaker than regularity: `PDF.invSeaModelPdf` is a density
whose every species rises like `1/x`, so that the up antiquark density is not integrable and
`PDF.Regularity` fails (`PDF.not_regularity_invSeaModelPdf`), while the differences are constants,
the convergence hypotheses hold and the sum rule evaluates the Gottfried sum to `1/3 - 2a/3` for
the sea asymmetry `dbar - ubar = a`.

For flavours with distinct squared charges and integrable valence differences,
convergence of the `1/x` moment of the proton–neutron structure-function difference gives
convergence of the antiquark difference (`GottfriedIntegrable.of_intervalIntegrable`). A locally
integrable difference on `(0, 1]` that is `O(x ^ δ)` as `x → 0⁺` for some `δ > 0` has a convergent
moment by `intervalIntegrable_div_of_isBigO_rpow`.
This gives `GottfriedIntegrable.of_isBigO` and the light-flavour sum rule
`gottfriedSum_lightFlavorCharge_quarkAddAntiquark_of_isBigO`.

## Main definitions

* `gottfriedSum`: the Gottfried sum `∫₀¹ (dx / x) (F₂^p - F₂^n)` of two structure functions, as
  a `momentF`.
* `GottfriedIntegrable`: integrability of the three nonsinglet differences on the unit interval.

## Main statements

* `gottfriedSum_eq_sub_momentF`: when each `1/x` moment converges, the Gottfried sum is their
  difference.
* `gottfriedSum_eq_mul_integral_sub`: for the parton-model `F₂` of any density `q` and of its
  isospin conjugate, the structure-function form is the density form,
  `S_G = (e_u² - e_d²) ∫₀¹ (q_u - q_d)`, with no hypothesis; the physical case is
  `q = PDF.quarkAddAntiquark f`.
* `gottfriedSum_quarkAddAntiquark`: the general identity
  `S_G = (e_u² - e_d²) (∫(u - ubar) - ∫(d - dbar) + 2 ∫(ubar - dbar))`.
* `gottfriedSum_lightFlavorCharge_quarkAddAntiquark`: the Gottfried sum rule
  `S_G = 1/3 + (2/3) ∫(ubar - dbar)`, and
  `gottfriedSum_lightFlavorCharge_quarkAddAntiquark_eq_one_third_iff`: `S_G = 1/3` exactly for a
  flavour-symmetric light sea.
* `gottfriedSum_lightFlavorCharge_quarkAddAntiquark_mellinMoment`: the same in terms of
  `PDF.valenceNumber` and `PDF.mellinMoment`, for integrable up and down densities, and
  `gottfriedSum_lightFlavorCharge_quarkAddAntiquark_mellinMoment_of_regularity` for regular
  densities.
* `gottfriedIntegrable_invSeaModelPdf`, `gottfriedSum_invSeaModelPdf`: the sum rule applies to
  `PDF.invSeaModelPdf`, a density none of whose species is integrable.

## References

* K. Gottfried, *Sum rule for high-energy electron-proton scattering*,
  Phys. Rev. Lett. **18** (1967) 1174.
* New Muon Collaboration (P. Amaudruz et al.), *Gottfried sum from the ratio `F₂ⁿ/F₂ᵖ`*,
  Phys. Rev. Lett. **66** (1991) 2712.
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

open _root_.MeasureTheory
open scoped Asymptotics Topology
open Particles.Parton (Species LightFlavor)
open Particles.Parton.PDF (Pdf Regularity isospinConj mellinMoment
  mellinMoment_zero_sub_mellinMoment_zero quarkAddAntiquark quarkAddAntiquark_apply valenceNumber
  valenceNumber_eq_intervalIntegral
  invSeaModelPdf invSeaModelShift_antiquark_u invSeaModelShift_antiquark_d
  intervalIntegrable_invSeaModelPdf_sub integral_invSeaModelPdf_sub)

/-!
## The Gottfried sum and its parton-model form
-/

section General

variable {ι : Type}

/-- **The convergence hypotheses of the Gottfried sum rule.** The two valence differences
`u - ubar` and `d - dbar` and the antiquark difference `ubar - dbar` of the density `f` are
integrable on the unit interval at the scale `Q2`. The hypotheses are on differences, not on the
densities: a sea rising like `1/x` in both `ubar` and `dbar` with an integrable difference
satisfies them (`gottfriedIntegrable_invSeaModelPdf`). -/
structure GottfriedIntegrable (f : Pdf (Species ι)) (u d : ι) (Q2 : ℝ) : Prop where
  /-- The up valence density `u - ubar` is integrable on the unit interval. -/
  valenceUp_intervalIntegrable :
    IntervalIntegrable (fun x => f (.quark u) x Q2 - f (.antiquark u) x Q2) volume 0 1
  /-- The down valence density `d - dbar` is integrable on the unit interval. -/
  valenceDown_intervalIntegrable :
    IntervalIntegrable (fun x => f (.quark d) x Q2 - f (.antiquark d) x Q2) volume 0 1
  /-- The antiquark difference `ubar - dbar` is integrable on the unit interval. -/
  antiquarkSub_intervalIntegrable :
    IntervalIntegrable (fun x => f (.antiquark u) x Q2 - f (.antiquark d) x Q2) volume 0 1

/-- Regular densities satisfy the convergence hypotheses of the Gottfried sum rule
at every scale. -/
theorem _root_.EpsilonEridani.Particles.Parton.PDF.Regularity.gottfriedIntegrable
    {f : Pdf (Species ι)} (h : Regularity f) (u d : ι) (Q2 : ℝ) :
    GottfriedIntegrable f u d Q2 where
  valenceUp_intervalIntegrable :=
    (h.intervalIntegrable _ Q2 0 1).sub (h.intervalIntegrable _ Q2 0 1)
  valenceDown_intervalIntegrable :=
    (h.intervalIntegrable _ Q2 0 1).sub (h.intervalIntegrable _ Q2 0 1)
  antiquarkSub_intervalIntegrable :=
    (h.intervalIntegrable _ Q2 0 1).sub (h.intervalIntegrable _ Q2 0 1)

/-- **The Gottfried sum** `S_G(Q²) = ∫₀¹ (dx / x) (F₂^p - F₂^n)` at the scale `Q2`, of the proton
and neutron structure functions `F2p` and `F2n`, each a function of `x` and `Q²`: the `momentF` of
their difference at the weight `1/x`. -/
def gottfriedSum (F2p F2n : ℝ → ℝ → ℝ) (Q2 : ℝ) : ℝ :=
  momentF (fun x Q2 => F2p x Q2 - F2n x Q2) (fun x => x⁻¹) Q2

theorem gottfriedSum_def (F2p F2n : ℝ → ℝ → ℝ) (Q2 : ℝ) :
    gottfriedSum F2p F2n Q2 = momentF (fun x Q2 => F2p x Q2 - F2n x Q2) (fun x => x⁻¹) Q2 :=
  (rfl)

/-- When each `1/x`-weighted structure function is integrable on the unit interval, the Gottfried
sum is the difference of the proton and the neutron `1/x` moments. The convergence hypotheses of
the sum rule (`GottfriedIntegrable`) are weaker: they ask only for the difference to converge. -/
theorem gottfriedSum_eq_sub_momentF {F2p F2n : ℝ → ℝ → ℝ} {Q2 : ℝ}
    (hp : IntervalIntegrable (fun x => x⁻¹ * F2p x Q2) volume 0 1)
    (hn : IntervalIntegrable (fun x => x⁻¹ * F2n x Q2) volume 0 1) :
    gottfriedSum F2p F2n Q2 = momentF F2p (fun x => x⁻¹) Q2 - momentF F2n (fun x => x⁻¹) Q2 :=
  momentF_sub hp hn

/-- The Gottfried sum is `0` when the `1/x`-weighted difference of the structure functions is not
integrable on the unit interval. -/
theorem gottfriedSum_eq_zero_of_not_intervalIntegrable {F2p F2n : ℝ → ℝ → ℝ} {Q2 : ℝ}
    (h : ¬ IntervalIntegrable (fun x => x⁻¹ * (F2p x Q2 - F2n x Q2)) volume 0 1) :
    gottfriedSum F2p F2n Q2 = 0 :=
  momentF_eq_zero_of_not_intervalIntegrable h

variable [Fintype ι] [DecidableEq ι]

/-- For distinct squared charges, convergence of the `1/x` moment of the leading-order
structure-function difference and integrability of both valence differences imply the
Gottfried convergence hypotheses. -/
theorem GottfriedIntegrable.of_intervalIntegrable {f : Pdf (Species ι)} {u d : ι} {Q2 : ℝ}
    {e : ι → ℝ} (he : e u ^ 2 ≠ e d ^ 2)
    (huv : IntervalIntegrable (fun x => f (.quark u) x Q2 - f (.antiquark u) x Q2) volume 0 1)
    (hdv : IntervalIntegrable (fun x => f (.quark d) x Q2 - f (.antiquark d) x Q2) volume 0 1)
    (hmoment : IntervalIntegrable (fun x => x⁻¹ * (f2LO e (quarkAddAntiquark f) x Q2 -
      f2LO e (isospinConj u d (quarkAddAntiquark f)) x Q2)) volume 0 1) :
    GottfriedIntegrable f u d Q2 := by
  have htotal : IntervalIntegrable
      (fun x => quarkAddAntiquark f u x Q2 - quarkAddAntiquark f d x Q2) volume 0 1 := by
    refine (hmoment.const_mul (e u ^ 2 - e d ^ 2)⁻¹).congr fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    rw [f2LO_sub_f2LO_isospinConj]
    field_simp [hx.1.ne', sub_ne_zero.mpr he]
  refine ⟨huv, hdv, (((htotal.sub huv).add hdv).const_mul (1 / 2)).congr fun x _ => ?_⟩
  simp only [quarkAddAntiquark_apply]
  ring

/-- For distinct squared charges and integrable valence differences, the Gottfried convergence
hypotheses follow when the leading-order structure-function difference is locally integrable on
`(0, 1]` and decays as `O(x ^ δ)` for `δ > 0` at small `x`. -/
theorem GottfriedIntegrable.of_isBigO {f : Pdf (Species ι)} {u d : ι} {Q2 δ : ℝ} {e : ι → ℝ}
    (he : e u ^ 2 ≠ e d ^ 2) (hδ : 0 < δ)
    (huv : IntervalIntegrable (fun x => f (.quark u) x Q2 - f (.antiquark u) x Q2) volume 0 1)
    (hdv : IntervalIntegrable (fun x => f (.quark d) x Q2 - f (.antiquark d) x Q2) volume 0 1)
    (hloc : LocallyIntegrableOn (fun x => f2LO e (quarkAddAntiquark f) x Q2 -
      f2LO e (isospinConj u d (quarkAddAntiquark f)) x Q2) (Set.Ioc 0 1) volume)
    (h : (fun x => f2LO e (quarkAddAntiquark f) x Q2 -
      f2LO e (isospinConj u d (quarkAddAntiquark f)) x Q2) =O[𝓝[>] 0] fun x => x ^ δ) :
    GottfriedIntegrable f u d Q2 := by
  apply of_intervalIntegrable he huv hdv
  simpa only [div_eq_inv_mul] using intervalIntegrable_div_of_isBigO_rpow hδ hloc h

/-- **The Gottfried sum in terms of the densities.** For the parton-model structure function
`F₂ = DIS.f2LO` with the quark charges `e`, of any density `q` and of its isospin conjugate
(exchanging the flavours `u` and `d`), dividing the
proton-neutron difference `x (e_u² - e_d²) (q_u - q_d)` by `x` gives
`S_G = (e_u² - e_d²) ∫₀¹ (q_u - q_d)`. No hypothesis is needed: the two integrands agree on
`(0, 1]`, so either both integrals exist or both are `0`. The physical case is a proton's quark
plus antiquark density, `q = PDF.quarkAddAntiquark f` (`gottfriedSum_quarkAddAntiquark`). -/
theorem gottfriedSum_eq_mul_integral_sub (e : ι → ℝ) (u d : ι) (q : Pdf ι) (Q2 : ℝ) :
    gottfriedSum (f2LO e q) (f2LO e (isospinConj u d q)) Q2
      = (e u ^ 2 - e d ^ 2) * ∫ x in (0 : ℝ)..1, (q u x Q2 - q d x Q2) := by
  have key : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      x⁻¹ * (f2LO e q x Q2 - f2LO e (isospinConj u d q) x Q2)
        = (e u ^ 2 - e d ^ 2) * (q u x Q2 - q d x Q2) := fun x hx => by
    rw [f2LO_sub_f2LO_isospinConj]
    field_simp [hx.1.ne']
  rw [gottfriedSum_def, momentF_congr (G := fun x Q2 => q u x Q2 - q d x Q2)
    (v := fun _ => e u ^ 2 - e d ^ 2) key, momentF_def, intervalIntegral.integral_const_mul]

/-- **The Gottfried identity.** Under the convergence hypotheses, the parton-model Gottfried sum
of a density splits into the integrals of its valence differences and its antiquark difference,
`S_G = (e_u² - e_d²) (∫₀¹ (u - ubar) - ∫₀¹ (d - dbar) + 2 ∫₀¹ (ubar - dbar))`. -/
theorem gottfriedSum_quarkAddAntiquark {f : Pdf (Species ι)} {u d : ι} {Q2 : ℝ}
    (h : GottfriedIntegrable f u d Q2) (e : ι → ℝ) :
    gottfriedSum (f2LO e (quarkAddAntiquark f)) (f2LO e (isospinConj u d (quarkAddAntiquark f)))
        Q2
      = (e u ^ 2 - e d ^ 2) *
          ((∫ x in (0 : ℝ)..1, (f (.quark u) x Q2 - f (.antiquark u) x Q2))
            - (∫ x in (0 : ℝ)..1, (f (.quark d) x Q2 - f (.antiquark d) x Q2))
            + 2 * ∫ x in (0 : ℝ)..1, (f (.antiquark u) x Q2 - f (.antiquark d) x Q2)) := by
  rw [gottfriedSum_eq_mul_integral_sub]
  congr 1
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub h.valenceUp_intervalIntegrable
      h.valenceDown_intervalIntegrable,
    ← intervalIntegral.integral_add
      (h.valenceUp_intervalIntegrable.sub h.valenceDown_intervalIntegrable)
      (h.antiquarkSub_intervalIntegrable.const_mul 2)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [quarkAddAntiquark_apply]
  ring

end General

/-!
## The light flavours: the Gottfried sum rule
-/

section LightFlavor

open Particles.Parton.LightFlavor

variable {f : Pdf (Species LightFlavor)} {Q2 : ℝ}

/-- **The Gottfried sum rule.** For the light-quark charges and a proton with
`∫₀¹ (u - ubar) = 2` and `∫₀¹ (d - dbar) = 1`, when the antiquark difference `ubar - dbar` is
integrable on the unit interval,
`∫₀¹ (dx / x) (F₂^p - F₂^n) = 1/3 + (2/3) ∫₀¹ (ubar - dbar)`. The two valence differences need no
separate convergence hypothesis: their integrals are nonzero, so they are integrable. -/
theorem gottfriedSum_lightFlavorCharge_quarkAddAntiquark
    (h : IntervalIntegrable (fun x => f (.antiquark u) x Q2 - f (.antiquark d) x Q2) volume 0 1)
    (hu : ∫ x in (0 : ℝ)..1, (f (.quark u) x Q2 - f (.antiquark u) x Q2) = 2)
    (hd : ∫ x in (0 : ℝ)..1, (f (.quark d) x Q2 - f (.antiquark d) x Q2) = 1) :
    gottfriedSum (f2LO charge (quarkAddAntiquark f))
        (f2LO charge (isospinConj u d (quarkAddAntiquark f))) Q2
      = 1 / 3 + 2 / 3 * ∫ x in (0 : ℝ)..1, (f (.antiquark u) x Q2 - f (.antiquark d) x Q2) := by
  rw [gottfriedSum_quarkAddAntiquark
    ⟨intervalIntegral.intervalIntegrable_of_integral_ne_zero (by norm_num [hu]),
      intervalIntegral.intervalIntegrable_of_integral_ne_zero (by norm_num [hd]), h⟩,
    hu, hd, charge_u, charge_d]
  ring

/-- The light-flavour Gottfried identity under a positive power bound at small `x` on
the proton–neutron difference of `F₂`, with local integrability on `(0, 1]` and the proton
valence integrals. -/
theorem gottfriedSum_lightFlavorCharge_quarkAddAntiquark_of_isBigO {δ : ℝ}
    (hδ : 0 < δ)
    (hloc : LocallyIntegrableOn (fun x =>
      f2LO charge (quarkAddAntiquark f) x Q2 -
        f2LO charge (isospinConj u d (quarkAddAntiquark f)) x Q2) (Set.Ioc 0 1) volume)
    (h : (fun x => f2LO charge (quarkAddAntiquark f) x Q2 -
        f2LO charge (isospinConj u d (quarkAddAntiquark f)) x Q2) =O[𝓝[>] 0] fun x => x ^ δ)
    (hu : ∫ x in (0 : ℝ)..1, (f (.quark u) x Q2 - f (.antiquark u) x Q2) = 2)
    (hd : ∫ x in (0 : ℝ)..1, (f (.quark d) x Q2 - f (.antiquark d) x Q2) = 1) :
    gottfriedSum (f2LO charge (quarkAddAntiquark f))
        (f2LO charge (isospinConj u d (quarkAddAntiquark f))) Q2
      = 1 / 3 + 2 / 3 * ∫ x in (0 : ℝ)..1, (f (.antiquark u) x Q2 - f (.antiquark d) x Q2) := by
  have hg := GottfriedIntegrable.of_isBigO (e := charge) (by norm_num [charge_u, charge_d]) hδ
    (intervalIntegral.intervalIntegrable_of_integral_ne_zero (hu.trans_ne (by norm_num)))
    (intervalIntegral.intervalIntegrable_of_integral_ne_zero (hd.trans_ne (by norm_num))) hloc h
  exact gottfriedSum_lightFlavorCharge_quarkAddAntiquark hg.antiquarkSub_intervalIntegrable hu hd

/-- **The Gottfried sum is `1/3` exactly for a flavour-symmetric light sea.** Under the hypotheses
of the Gottfried sum rule, `S_G = 1/3` if and only if `∫₀¹ (ubar - dbar) = 0`. -/
theorem gottfriedSum_lightFlavorCharge_quarkAddAntiquark_eq_one_third_iff
    (h : IntervalIntegrable (fun x => f (.antiquark u) x Q2 - f (.antiquark d) x Q2) volume 0 1)
    (hu : ∫ x in (0 : ℝ)..1, (f (.quark u) x Q2 - f (.antiquark u) x Q2) = 2)
    (hd : ∫ x in (0 : ℝ)..1, (f (.quark d) x Q2 - f (.antiquark d) x Q2) = 1) :
    gottfriedSum (f2LO charge (quarkAddAntiquark f))
        (f2LO charge (isospinConj u d (quarkAddAntiquark f))) Q2 = 1 / 3
      ↔ ∫ x in (0 : ℝ)..1, (f (.antiquark u) x Q2 - f (.antiquark d) x Q2) = 0 := by
  rw [gottfriedSum_lightFlavorCharge_quarkAddAntiquark h hu hd]
  constructor <;> intro h' <;> linarith

/-- **The Gottfried sum rule in terms of moments.** If the up and down quark and antiquark
densities are integrable on the unit interval at the scale `Q2` and the up and down valence
numbers are `2` and `1`, the antiquark difference integrates to the difference of the zeroth
moments of the antiquark densities: `S_G = 1/3 + (2/3) (∫₀¹ ubar - ∫₀¹ dbar)`. -/
theorem gottfriedSum_lightFlavorCharge_quarkAddAntiquark_mellinMoment
    (hqu : IntervalIntegrable (fun x => f (.quark u) x Q2) volume 0 1)
    (hqbaru : IntervalIntegrable (fun x => f (.antiquark u) x Q2) volume 0 1)
    (hqd : IntervalIntegrable (fun x => f (.quark d) x Q2) volume 0 1)
    (hqbard : IntervalIntegrable (fun x => f (.antiquark d) x Q2) volume 0 1)
    (hu : valenceNumber f u Q2 = 2) (hd : valenceNumber f d Q2 = 1) :
    gottfriedSum (f2LO charge (quarkAddAntiquark f))
        (f2LO charge (isospinConj u d (quarkAddAntiquark f))) Q2
      = 1 / 3 + 2 / 3 *
          (mellinMoment f 0 (.antiquark u) Q2 - mellinMoment f 0 (.antiquark d) Q2) := by
  rw [valenceNumber_eq_intervalIntegral hqu hqbaru] at hu
  rw [valenceNumber_eq_intervalIntegral hqd hqbard] at hd
  rw [gottfriedSum_lightFlavorCharge_quarkAddAntiquark (hqbaru.sub hqbard) hu hd,
    mellinMoment_zero_sub_mellinMoment_zero hqbaru hqbard]

/-- **The Gottfried sum rule for regular densities.** If the density is regular (`PDF.Regularity`)
and the up and down valence numbers are `2` and `1`, the antiquark difference integrates to the
difference of the zeroth moments of the antiquark densities:
`S_G = 1/3 + (2/3) (∫₀¹ ubar - ∫₀¹ dbar)`. -/
theorem gottfriedSum_lightFlavorCharge_quarkAddAntiquark_mellinMoment_of_regularity
    (h : Regularity f)
    (hu : valenceNumber f u Q2 = 2) (hd : valenceNumber f d Q2 = 1) :
    gottfriedSum (f2LO charge (quarkAddAntiquark f))
        (f2LO charge (isospinConj u d (quarkAddAntiquark f))) Q2
      = 1 / 3 + 2 / 3 *
          (mellinMoment f 0 (.antiquark u) Q2 - mellinMoment f 0 (.antiquark d) Q2) :=
  gottfriedSum_lightFlavorCharge_quarkAddAntiquark_mellinMoment (h.intervalIntegrable _ Q2 0 1)
    (h.intervalIntegrable _ Q2 0 1) (h.intervalIntegrable _ Q2 0 1)
    (h.intervalIntegrable _ Q2 0 1) hu hd

/-!
## A density none of whose species is integrable
-/

/-- `invSeaModelPdf a` satisfies the convergence hypotheses of the Gottfried sum rule, for every
pair of flavours. -/
theorem gottfriedIntegrable_invSeaModelPdf (a Q2 : ℝ) (i j : LightFlavor) :
    GottfriedIntegrable (invSeaModelPdf a) i j Q2 where
  valenceUp_intervalIntegrable := intervalIntegrable_invSeaModelPdf_sub a Q2 _ _
  valenceDown_intervalIntegrable := intervalIntegrable_invSeaModelPdf_sub a Q2 _ _
  antiquarkSub_intervalIntegrable := intervalIntegrable_invSeaModelPdf_sub a Q2 _ _

/-- **The Gottfried sum of the `1/x`-sea model** is `1/3 - 2a/3`: it differs from `1/3` by `2/3`
times `∫₀¹ (ubar - dbar) = -a`, minus the light-sea asymmetry, although no antiquark density of
the model has a zeroth moment. -/
@[simp]
theorem gottfriedSum_invSeaModelPdf (a Q2 : ℝ) :
    gottfriedSum (f2LO charge (quarkAddAntiquark (invSeaModelPdf a)))
        (f2LO charge (isospinConj u d (quarkAddAntiquark (invSeaModelPdf a)))) Q2
      = 1 / 3 - 2 / 3 * a := by
  have hu : ∫ x in (0 : ℝ)..1,
      (invSeaModelPdf a (.quark u) x Q2 - invSeaModelPdf a (.antiquark u) x Q2) = 2 := by
    simp
  have hd : ∫ x in (0 : ℝ)..1,
      (invSeaModelPdf a (.quark d) x Q2 - invSeaModelPdf a (.antiquark d) x Q2) = 1 := by
    simp
  rw [gottfriedSum_lightFlavorCharge_quarkAddAntiquark
    (intervalIntegrable_invSeaModelPdf_sub a Q2 _ _) hu hd, integral_invSeaModelPdf_sub,
    invSeaModelShift_antiquark_u, invSeaModelShift_antiquark_d]
  ring

end LightFlavor

end Inclusive
end DIS
end Scattering
end QFT
end EpsilonEridani
